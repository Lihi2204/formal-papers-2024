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

public import Papers.arxiv_2405_17797.MinDegreeSixKTwo

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Minimum Out-Degree Bound for Seymour Vertices (Kaneko–Locke Theorem)

This module proves Theorem 1.1 (`\label{t.1}`, Kaneko and Locke 2001) of Mezher and Daamouch
(`arXiv:2405.17797`): every finite nonempty oriented graph `D` with minimum out-degree
`D.minOutDegree ≤ 6` contains a Seymour vertex.

The proof treats `D.minOutDegree ≤ 3` via Proposition 2.1 (`hasSeymourVertex_of_isMFree` applied
to the automatic `2`-freeness of oriented digraphs) and establishes `D.minOutDegree ∈ {4, 5, 6}`
by analyzing second-neighborhood expansions and arc-sum bounds between `R = D.outNeighborSet v`
(for a minimum out-degree vertex `v`) and `X = D.secondOutNeighborSet v`.

## Main declarations

- `hasSeymourVertex_of_minOutDegree_le_six`

## Source correspondence

- `main.tex` (Section 1, Theorem 1.1, line 66):
  `hasSeymourVertex_of_minOutDegree_le_six`.

## Formalization Notes

None.
-/

public section

open Digraph Finset Function

namespace Papers.arxiv_2405_17797

section MinDegreeBoundProofs

variable {V : Type*}

/-- Every `z ∈ X` satisfies `outDegreeIn D R z + outDegreeIn D X z + extOutDegree D v z ≥ δ`,
and `sum_R_X_ext_ge_mul` + `sum_outDegreeIn_R_on_X_le` yield an impossibility for `δ = 4`. -/
private lemma not_minOutDegree_eq_four [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hno : ¬ HasSeymourVertex D) {v : V} (hv : D.outDegree v = D.minOutDegree)
    (hδ : D.minOutDegree = 4) :
    False := by
  classical
  have hsumRX := sum_outDegreeIn_R_on_X_le hD hv
  have hsum_tot := sum_R_X_ext_ge_mul hD v
  set R := D.outNeighborSet v
  set X := D.secondOutNeighborSet v
  set EX := unionExtOutSet D v X
  have hRcard : R.ncard = 4 := by rw [← D.outDegree_def, hv, hδ]
  have hv_not : ¬ D.IsSeymourVertex v := fun h ↦ hno ⟨v, h⟩
  have hX_le3 : X.ncard ≤ 3 := by
    have hXdef : D.secondOutDegree v = X.ncard := D.secondOutDegree_def v
    rw [Digraph.isSeymourVertex_iff, hv, hXdef, hδ] at hv_not; omega
  have hsumR_ub : ∑ r ∈ toFinsetUniv R, outDegreeIn D R r ≤ 6 := by
    have h := two_mul_sum_outDegreeIn_le hD R; rw [hRcard] at h; omega
  have hmin_eq1 : ∃ r₀ ∈ R, outDegreeIn D R r₀ = 1 := by
    by_contra hno1
    push Not at hno1
    have hR_ge2 : ∀ r ∈ R, 2 ≤ outDegreeIn D R r := fun r hr ↦ by
      have h1 := one_le_outDegreeIn_R hD hno hv hr
      have h2 := hno1 r hr
      change 1 ≤ outDegreeIn D R r at h1
      omega
    have hsum_ge8 : ∑ _r ∈ toFinsetUniv R, 2 ≤ ∑ r ∈ toFinsetUniv R, outDegreeIn D R r :=
      Finset.sum_le_sum fun r hr ↦ hR_ge2 r (mem_toFinsetUniv.mp hr)
    rw [Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hRcard] at hsum_ge8
    omega
  obtain ⟨r₀, hr₀R, hr₀_deg1⟩ := hmin_eq1
  have hr₀_X_eq3 : outDegreeIn D X r₀ = 3 := by
    have h1 := minOutDegree_le_R_add_X hD hr₀R
    have h2 : outDegreeIn D X r₀ ≤ X.ncard := by
      rw [outDegreeIn_def]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
    change D.minOutDegree ≤ outDegreeIn D R r₀ + outDegreeIn D X r₀ at h1
    omega
  have hXcard : X.ncard = 3 := by
    have h2 : outDegreeIn D X r₀ ≤ X.ncard := by
      rw [outDegreeIn_def]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
    omega
  obtain ⟨hr₀_setX, _⟩ := outNeighborIn_eq_and_inDegreeFrom_zero hD (hr₀_X_eq3.trans hXcard.symm)
  obtain ⟨r₁, hr₁R, hr₀_N⟩ := exists_eq_singleton_of_outDegreeIn_eq_one hr₀_deg1
  have hr₂_eq : secondLayerIn D R r₀ = outNeighborIn D R r₁ :=
    secondLayerIn_eq_of_outNeighborIn_singleton hD hr₀_N
  have h1 : 1 ≤ (secondLayerIn D R r₀).ncard := by
    rw [hr₂_eq, ← outDegreeIn_def]; exact one_le_outDegreeIn_R hD hno hv hr₁R
  have hm₀ := master_bound_R hD hno hr₀R
  rw [hr₀_setX, hr₀_deg1, hr₀_X_eq3] at hm₀
  change (secondLayerIn D R r₀).ncard + (reachBackR D v r₀).ncard +
    (secondLayerX D v r₀).ncard + EX.ncard + 1 ≤ 1 + 3 at hm₀
  have hsumX_ub : ∑ z ∈ toFinsetUniv X, outDegreeIn D X z ≤ 3 := by
    have h := two_mul_sum_outDegreeIn_le hD X; rw [hXcard] at h; omega
  have hext_ub : ∑ z ∈ toFinsetUniv X, extOutDegree D v z ≤ X.ncard * EX.ncard :=
    sum_extOutDegree_le_mul_union D v X
  rw [hδ, hXcard] at hsumRX hsum_tot
  rw [hXcard] at hext_ub
  omega

/-- Eliminates `D.minOutDegree = 5` under `¬ HasSeymourVertex D`. -/
private lemma not_minOutDegree_eq_five [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hno : ¬ HasSeymourVertex D) {v : V} (hv : D.outDegree v = D.minOutDegree)
    (hδ : D.minOutDegree = 5) :
    False := by
  classical
  have hsumRX := sum_outDegreeIn_R_on_X_le hD hv
  have hsum_tot := sum_R_X_ext_ge_mul hD v
  set R := D.outNeighborSet v
  set X := D.secondOutNeighborSet v
  set EX := unionExtOutSet D v X
  have hRcard : R.ncard = 5 := by rw [← D.outDegree_def, hv, hδ]
  have hv_not : ¬ D.IsSeymourVertex v := fun h ↦ hno ⟨v, h⟩
  have hX_le4 : X.ncard ≤ 4 := by
    have hXdef : D.secondOutDegree v = X.ncard := D.secondOutDegree_def v
    rw [Digraph.isSeymourVertex_iff, hv, hXdef, hδ] at hv_not; omega
  have hsumR_ub : ∑ r ∈ toFinsetUniv R, outDegreeIn D R r ≤ 10 := by
    have h := two_mul_sum_outDegreeIn_le hD R; rw [hRcard] at h; omega
  have hX_ge3 : 3 ≤ X.ncard := by
    by_contra hlt
    have hX_le2 : X.ncard ≤ 2 := by omega
    have hR_ge3 : ∀ r ∈ R, 3 ≤ outDegreeIn D R r := fun r hr ↦ by
      have h1 := minOutDegree_le_R_add_X hD hr
      have h2 : outDegreeIn D X r ≤ X.ncard := by
        rw [outDegreeIn_def]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
      change D.minOutDegree ≤ outDegreeIn D R r + outDegreeIn D X r at h1
      omega
    have hsum_ge15 : ∑ _r ∈ toFinsetUniv R, 3 ≤ ∑ r ∈ toFinsetUniv R, outDegreeIn D R r :=
      Finset.sum_le_sum fun r hr ↦ hR_ge3 r (mem_toFinsetUniv.mp hr)
    rw [Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hRcard] at hsum_ge15
    omega
  by_cases hX3 : X.ncard = 3
  · have hR_ge2 : ∀ r ∈ R, 2 ≤ outDegreeIn D R r := fun r hr ↦ by
      have h1 := minOutDegree_le_R_add_X hD hr
      have h2 : outDegreeIn D X r ≤ X.ncard := by
        rw [outDegreeIn_def]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
      change D.minOutDegree ≤ outDegreeIn D R r + outDegreeIn D X r at h1
      omega
    have hR_eq2 : ∀ r ∈ R, outDegreeIn D R r = 2 := fun r hr ↦ by
      by_contra hne
      have hgt : 2 < outDegreeIn D R r := by have := hR_ge2 r hr; omega
      have hlt := Finset.sum_lt_sum (fun x hx ↦ hR_ge2 x (mem_toFinsetUniv.mp hx))
        ⟨r, mem_toFinsetUniv.mpr hr, hgt⟩
      rw [Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hRcard] at hlt
      omega
    obtain ⟨r₀, hr₀R⟩ : R.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    have hr₀X : outDegreeIn D X r₀ = 3 := by
      have h1 := minOutDegree_le_R_add_X hD hr₀R
      have h2 : outDegreeIn D X r₀ ≤ X.ncard := by
        rw [outDegreeIn_def]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
      change D.minOutDegree ≤ outDegreeIn D R r₀ + outDegreeIn D X r₀ at h1
      have := hR_eq2 r₀ hr₀R
      omega
    obtain ⟨hr₀_setX, _⟩ := outNeighborIn_eq_and_inDegreeFrom_zero hD (hr₀X.trans hX3.symm)
    obtain ⟨r₁, hr₁R, hr₁_le⟩ := exists_adj_R2_bound hD (R := R) (r := r₀)
      (by rw [hR_eq2 r₀ hr₀R]; omega)
    rw [hR_eq2 r₀ hr₀R, hR_eq2 r₁ hr₁R.2] at hr₁_le
    have hm₀ := master_bound_R hD hno hr₀R
    rw [hr₀_setX, hR_eq2 r₀ hr₀R, hr₀X] at hm₀
    change (secondLayerIn D R r₀).ncard + (reachBackR D v r₀).ncard +
      (secondLayerX D v r₀).ncard + EX.ncard + 1 ≤ 2 + 3 at hm₀
    have hsumX_ub : ∑ z ∈ toFinsetUniv X, outDegreeIn D X z ≤ 3 := by
      have h := two_mul_sum_outDegreeIn_le hD X; rw [hX3] at h; omega
    have hext_ub : ∑ z ∈ toFinsetUniv X, extOutDegree D v z ≤ X.ncard * EX.ncard :=
      sum_extOutDegree_le_mul_union D v X
    rw [hδ, hX3] at hsumRX hsum_tot
    rw [hX3] at hext_ub
    omega
  · have hXcard : X.ncard = 4 := by omega
    have hsumX_ub : ∑ z ∈ toFinsetUniv X, outDegreeIn D X z ≤ 6 := by
      have h := two_mul_sum_outDegreeIn_le hD X; rw [hXcard] at h; omega
    by_cases hex1 : ∃ r₀ ∈ R, outDegreeIn D R r₀ = 1
    · obtain ⟨r₀, hr₀R, hr₀_deg1⟩ := hex1
      have hr₀X : outDegreeIn D X r₀ = 4 := by
        have h1 := minOutDegree_le_R_add_X hD hr₀R
        have h2 : outDegreeIn D X r₀ ≤ X.ncard := by
          rw [outDegreeIn_def]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
        change D.minOutDegree ≤ outDegreeIn D R r₀ + outDegreeIn D X r₀ at h1
        omega
      obtain ⟨hr₀_setX, hr₀_in0⟩ := outNeighborIn_eq_and_inDegreeFrom_zero hD
        (hr₀X.trans hXcard.symm)
      obtain ⟨r₁, hr₁R, hr₀_N⟩ := exists_eq_singleton_of_outDegreeIn_eq_one hr₀_deg1
      have hr₂_eq : secondLayerIn D R r₀ = outNeighborIn D R r₁ :=
        secondLayerIn_eq_of_outNeighborIn_singleton hD hr₀_N
      have h1 : 1 ≤ outDegreeIn D R r₁ := one_le_outDegreeIn_R hD hno hv hr₁R
      have hm₀ := master_bound_R hD hno hr₀R
      rw [hr₂_eq, ← outDegreeIn_def, hr₀_setX, hr₀_deg1, hr₀X] at hm₀
      change outDegreeIn D R r₁ + (reachBackR D v r₀).ncard + (secondLayerX D v r₀).ncard +
        EX.ncard + 1 ≤ 1 + 4 at hm₀
      have hext_ub : ∑ z ∈ toFinsetUniv X, extOutDegree D v z ≤ X.ncard * EX.ncard :=
        sum_extOutDegree_le_mul_union D v X
      rw [hδ, hXcard] at hsumRX hsum_tot
      rw [hXcard] at hext_ub
      have hEX_eq3 : EX.ncard = 3 := by omega
      have hr₁_deg1 : outDegreeIn D R r₁ = 1 := by omega
      have hrb_emp : reachBackR D v r₀ = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
      have hr₁X : outDegreeIn D X r₁ = 4 := by
        have h1 := minOutDegree_le_R_add_X hD hr₁R
        have h2 : outDegreeIn D X r₁ ≤ X.ncard := by
          rw [outDegreeIn_def]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
        change D.minOutDegree ≤ outDegreeIn D R r₁ + outDegreeIn D X r₁ at h1
        omega
      obtain ⟨hr₁_setX, hr₁_in0⟩ := outNeighborIn_eq_and_inDegreeFrom_zero hD
        (hr₁X.trans hXcard.symm)
      obtain ⟨r₂, hr₂R, hr₁_N⟩ := exists_eq_singleton_of_outDegreeIn_eq_one hr₁_deg1
      have hr₁_2_eq : secondLayerIn D R r₁ = outNeighborIn D R r₂ :=
        secondLayerIn_eq_of_outNeighborIn_singleton hD hr₁_N
      have hm₁ := master_bound_R hD hno hr₁R
      rw [hr₁_2_eq, ← outDegreeIn_def, hr₁_setX, hr₁_deg1, hr₁X] at hm₁
      change outDegreeIn D R r₂ + (reachBackR D v r₁).ncard + (secondLayerX D v r₁).ncard +
        EX.ncard + 1 ≤ 1 + 4 at hm₁
      have hr₂_ge1 : 1 ≤ outDegreeIn D R r₂ := one_le_outDegreeIn_R hD hno hv hr₂R
      have hr₂_deg1 : outDegreeIn D R r₂ = 1 := by omega
      have hr₂X : outDegreeIn D X r₂ = 4 := by
        have h1 := minOutDegree_le_R_add_X hD hr₂R
        have h2 : outDegreeIn D X r₂ ≤ X.ncard := by
          rw [outDegreeIn_def]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
        change D.minOutDegree ≤ outDegreeIn D R r₂ + outDegreeIn D X r₂ at h1
        omega
      obtain ⟨_, hr₂_in0⟩ := outNeighborIn_eq_and_inDegreeFrom_zero hD (hr₂X.trans hXcard.symm)
      have hinR_all0 : ∀ w ∈ R, inDegreeFrom D X w = 0 := by
        intro w hwR
        by_cases hw0 : w = r₀
        · exact hw0 ▸ hr₀_in0
        by_cases hw1 : w = r₁
        · exact hw1 ▸ hr₁_in0
        by_cases hw2 : w = r₂
        · exact hw2 ▸ hr₂_in0
        rw [inDegreeFrom_def, Set.ncard_eq_zero (Set.toFinite _)]
        ext z
        simp only [mem_inNeighborFrom_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hzX hzw
        have hnot_r₀w : ¬ D.Adj r₀ w := fun hadj ↦
          hw1 (Set.mem_singleton_iff.mp (hr₀_N ▸ ⟨hadj, hwR⟩))
        have hw_not2 : w ∉ secondLayerIn D R r₀ := fun hm ↦
          hw2 (Set.mem_singleton_iff.mp (hr₁_N ▸ hr₂_eq ▸ hm))
        exact Set.notMem_empty w (hrb_emp ▸ mem_reachBackR_iff.mpr
          ⟨hwR, hw0, hnot_r₀w, hw_not2, z, hr₀_setX.symm ▸ hzX, hzw⟩)
      have hzR0 : ∀ z ∈ X, outDegreeIn D R z = 0 := by
        have hsum0 : ∑ z ∈ toFinsetUniv X, outDegreeIn D R z = 0 := by
          rw [sum_outDegreeIn_eq_sum_inDegreeFrom]
          exact Finset.sum_eq_zero fun w hw ↦ hinR_all0 w (mem_toFinsetUniv.mp hw)
        intro z hz
        exact (Finset.sum_eq_zero_iff.mp hsum0) z (mem_toFinsetUniv.mpr hz)
      have hsumR0 : ∑ z ∈ toFinsetUniv X, outDegreeIn D R z = 0 :=
        Finset.sum_eq_zero fun z hz ↦ hzR0 z (mem_toFinsetUniv.mp hz)
      omega
    · push Not at hex1
      have hR_ge2 : ∀ r ∈ R, 2 ≤ outDegreeIn D R r := fun r hr ↦ by
        have h1 := one_le_outDegreeIn_R hD hno hv hr
        have h2 := hex1 r hr
        change 1 ≤ outDegreeIn D R r at h1
        omega
      have hR_eq2 : ∀ r ∈ R, outDegreeIn D R r = 2 := fun r hr ↦ by
        by_contra hne
        have hgt : 2 < outDegreeIn D R r := by have := hR_ge2 r hr; omega
        have hlt := Finset.sum_lt_sum (fun x hx ↦ hR_ge2 x (mem_toFinsetUniv.mp hx))
          ⟨r, mem_toFinsetUniv.mpr hr, hgt⟩
        rw [Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hRcard] at hlt
        omega
      by_cases hex3 : ∃ r₀ ∈ R, outDegreeIn D X r₀ ≤ 3
      · obtain ⟨r₀, hr₀R, hr₀X_le3⟩ := hex3
        have hr₀X3 : outDegreeIn D X r₀ = 3 := by
          have h1 := minOutDegree_le_R_add_X hD hr₀R
          change D.minOutDegree ≤ outDegreeIn D R r₀ + outDegreeIn D X r₀ at h1
          have := hR_eq2 r₀ hr₀R
          omega
        have hdiff1 : (X \ outNeighborIn D X r₀).ncard = 1 := by
          have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard X (outNeighborIn D X r₀)
            (Set.toFinite _)
          have hi : X ∩ outNeighborIn D X r₀ = outNeighborIn D X r₀ :=
            Set.inter_eq_right.mpr fun _ h ↦ h.2
          rw [hi, ← outDegreeIn_def, hr₀X3, hXcard] at hp; omega
        obtain ⟨z₀, hz₀_eq⟩ := Set.ncard_eq_one.mp hdiff1
        have hz₀_mem : z₀ ∈ X \ outNeighborIn D X r₀ := hz₀_eq ▸ Set.mem_singleton z₀
        have hz₀X : z₀ ∈ X := hz₀_mem.1
        have hz₀_not : ¬ D.Adj r₀ z₀ := fun h ↦ hz₀_mem.2 ⟨h, hz₀X⟩
        have hpartX : toFinsetUniv X = insert z₀ (toFinsetUniv (outNeighborIn D X r₀)) := by
          ext z
          simp only [mem_toFinsetUniv, Finset.mem_insert, mem_outNeighborIn_iff]
          refine ⟨fun hz ↦ ?_, fun h ↦ h.elim (fun heq ↦ heq ▸ hz₀X) (fun hs ↦ hs.2)⟩
          by_cases h : z = z₀
          · exact .inl h
          · refine .inr ⟨?_, hz⟩
            by_contra hnot
            exact h (Set.mem_singleton_iff.mp (hz₀_eq ▸ ⟨hz, fun h' ↦ hnot h'.1⟩))
        have hz₀_not_S : z₀ ∉ toFinsetUniv (outNeighborIn D X r₀) := by
          rw [mem_toFinsetUniv]; exact fun h ↦ hz₀_not h.1
        have hr₀_lay2 : 2 ≤ (secondLayerIn D R r₀).ncard := by
          obtain ⟨r₁, hr₁, hle⟩ := exists_adj_R2_bound hD (R := R) (r := r₀)
            (by rw [hR_eq2 r₀ hr₀R]; omega)
          rw [hR_eq2 r₀ hr₀R, hR_eq2 r₁ hr₁.2] at hle
          omega
        have hm₀ := master_bound_R hD hno hr₀R
        rw [hR_eq2 r₀ hr₀R, hr₀X3] at hm₀
        have hm₀' : (secondLayerIn D R r₀).ncard + (reachBackR D v r₀).ncard +
            (secondLayerX D v r₀).ncard +
            (unionExtOutSet D v (outNeighborIn D X r₀)).ncard + 1 ≤ 5 := by
          change (secondLayerIn D R r₀).ncard + (reachBackR D v r₀).ncard +
            (secondLayerX D v r₀).ncard +
            (unionExtOutSet D v (outNeighborIn D X r₀)).ncard + 1 ≤ 2 + 3 at hm₀
          exact hm₀
        have hsum_in_ge15 : 15 ≤ ∑ z ∈ toFinsetUniv X, inDegreeFrom D R z := by
          have hlb : ∑ _r ∈ toFinsetUniv R, 3 ≤ ∑ r ∈ toFinsetUniv R, outDegreeIn D X r :=
            Finset.sum_le_sum fun r hr ↦ by
              have h1 := minOutDegree_le_R_add_X hD (mem_toFinsetUniv.mp hr)
              change D.minOutDegree ≤ outDegreeIn D R r + outDegreeIn D X r at h1
              have := hR_eq2 r (mem_toFinsetUniv.mp hr); omega
          rw [Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hRcard] at hlb
          rw [← sum_outDegreeIn_eq_sum_inDegreeFrom]
          omega
        by_cases hX2_0 : (secondLayerX D v r₀).ncard = 0
        · have hX2_emp : secondLayerX D v r₀ = ∅ :=
            (Set.ncard_eq_zero (Set.toFinite _)).mp hX2_0
          have hz₀_inR : inDegreeFrom D R z₀ ≤ 2 := by
            have hsub : inNeighborFrom D R z₀ ⊆ R \ insert r₀ (outNeighborIn D R r₀) := by
              intro w hw
              refine ⟨(mem_inNeighborFrom_iff.mp hw).1, ?_⟩
              rintro (rfl | hwN)
              · exact hz₀_not (mem_inNeighborFrom_iff.mp hw).2
              · exact Set.notMem_empty z₀ (hX2_emp ▸ mem_secondLayerX_iff.mpr
                  ⟨hz₀X, hz₀_not, w, .inl hwN, (mem_inNeighborFrom_iff.mp hw).2⟩)
            have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
            have hcard_ins : (insert r₀ (outNeighborIn D R r₀)).ncard = 3 := by
              have hnot : r₀ ∉ outNeighborIn D R r₀ := fun h ↦ hD.isLoopless.not_adj_self _ h.1
              rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), ← outDegreeIn_def,
                hR_eq2 r₀ hr₀R]
            have hsub_ins : insert r₀ (outNeighborIn D R r₀) ⊆ R := by
              rintro w (rfl | hw); exacts [hr₀R, hw.2]
            have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard R
              (insert r₀ (outNeighborIn D R r₀)) (Set.toFinite _)
            rw [Set.inter_eq_right.mpr hsub_ins, hcard_ins, hRcard] at hp
            rw [inDegreeFrom_def]; omega
          have hS_sumX : ∑ z ∈ toFinsetUniv (outNeighborIn D X r₀), outDegreeIn D X z ≤ 3 := by
            have heq_inS : ∀ z ∈ outNeighborIn D X r₀,
                outDegreeIn D X z = outDegreeIn D (outNeighborIn D X r₀) z := by
              intro z hz
              rw [outDegreeIn_def, outDegreeIn_def]
              congr 1
              ext w
              simp only [mem_outNeighborIn_iff, and_congr_right_iff]
              intro hzw
              refine ⟨fun hwX ↦ ⟨?_, hwX⟩, fun hwS ↦ hwS.2⟩
              by_contra hnot
              have hw_eq : w = z₀ :=
                Set.mem_singleton_iff.mp (hz₀_eq ▸ ⟨hwX, fun h' ↦ hnot h'.1⟩)
              exact Set.notMem_empty z₀ (hX2_emp ▸ mem_secondLayerX_iff.mpr
                ⟨hz₀X, hz₀_not, z, .inr hz, hw_eq ▸ hzw⟩)
            have hsum_eq : ∑ z ∈ toFinsetUniv (outNeighborIn D X r₀), outDegreeIn D X z =
                ∑ z ∈ toFinsetUniv (outNeighborIn D X r₀),
                  outDegreeIn D (outNeighborIn D X r₀) z :=
              Finset.sum_congr rfl fun z hz ↦ heq_inS z (mem_toFinsetUniv.mp hz)
            have h2 := two_mul_sum_outDegreeIn_le hD (outNeighborIn D X r₀)
            rw [← outDegreeIn_def, hr₀X3] at h2
            omega
          have hS_E_le2 : (unionExtOutSet D v (outNeighborIn D X r₀)).ncard ≤ 2 := by omega
          have hS_inR_ub : ∑ z ∈ toFinsetUniv (outNeighborIn D X r₀), inDegreeFrom D R z ≤ 9 := by
            have hs : ∑ z ∈ toFinsetUniv (outNeighborIn D X r₀), inDegreeFrom D R z ≤
                ∑ z ∈ toFinsetUniv (outNeighborIn D X r₀), (outDegreeIn D X z + 2) := by
              refine Finset.sum_le_sum fun z hz ↦ ?_
              have h1 := inDegreeFrom_R_le_X_add_ext hD hv z
              have h2 := extOutDegree_le_unionExtOutSet (D := D) (v := v)
                (mem_toFinsetUniv.mp hz)
              change inDegreeFrom D R z ≤ outDegreeIn D X z + extOutDegree D v z at h1
              change extOutDegree D v z ≤
                (unionExtOutSet D v (outNeighborIn D X r₀)).ncard at h2
              omega
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_toFinsetUniv,
              ← outDegreeIn_def, hr₀X3] at hs
            omega
          rw [hpartX, Finset.sum_insert hz₀_not_S] at hsum_in_ge15
          omega
        · have hS_E_le1 : (unionExtOutSet D v (outNeighborIn D X r₀)).ncard ≤ 1 := by omega
          have hz₀_inR : inDegreeFrom D R z₀ ≤ 4 := by
            have hsub : inNeighborFrom D R z₀ ⊆ R \ {r₀} := fun a ha ↦
              ⟨(mem_inNeighborFrom_iff.mp ha).1,
                by rintro rfl; exact hz₀_not (mem_inNeighborFrom_iff.mp ha).2⟩
            have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
            have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard R {r₀} (Set.toFinite _)
            rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hr₀R), Set.ncard_singleton,
              hRcard] at hp
            rw [inDegreeFrom_def]; omega
          have hS_inR_ub : ∑ z ∈ toFinsetUniv (outNeighborIn D X r₀), inDegreeFrom D R z ≤ 9 := by
            have hs : ∑ z ∈ toFinsetUniv (outNeighborIn D X r₀), inDegreeFrom D R z ≤
                ∑ z ∈ toFinsetUniv (outNeighborIn D X r₀), (outDegreeIn D X z + 1) := by
              refine Finset.sum_le_sum fun z hz ↦ ?_
              have h1 := inDegreeFrom_R_le_X_add_ext hD hv z
              have h2 := extOutDegree_le_unionExtOutSet (D := D) (v := v)
                (mem_toFinsetUniv.mp hz)
              change inDegreeFrom D R z ≤ outDegreeIn D X z + extOutDegree D v z at h1
              change extOutDegree D v z ≤
                (unionExtOutSet D v (outNeighborIn D X r₀)).ncard at h2
              omega
            have hS_sumX : ∑ z ∈ toFinsetUniv (outNeighborIn D X r₀), outDegreeIn D X z ≤ 6 := by
              refine (Finset.sum_le_sum_of_subset fun z hz ↦ ?_).trans hsumX_ub
              exact mem_toFinsetUniv.mpr (mem_toFinsetUniv.mp hz).2
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_toFinsetUniv,
              ← outDegreeIn_def, hr₀X3] at hs
            omega
          rw [hpartX, Finset.sum_insert hz₀_not_S] at hsum_in_ge15
          omega
      · push Not at hex3
        obtain ⟨r₀, hr₀R⟩ : R.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
        have hr₀X4 : outDegreeIn D X r₀ = 4 := by
          have h1 := hex3 r₀ hr₀R
          have h2 : outDegreeIn D X r₀ ≤ X.ncard := by
            rw [outDegreeIn_def]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
          omega
        have hr₀_lay2 : 2 ≤ (secondLayerIn D R r₀).ncard := by
          obtain ⟨r₁, hr₁, hle⟩ := exists_adj_R2_bound hD (R := R) (r := r₀)
            (by rw [hR_eq2 r₀ hr₀R]; omega)
          rw [hR_eq2 r₀ hr₀R, hR_eq2 r₁ hr₁.2] at hle
          omega
        obtain ⟨hr₀_setX, hr₀_in0⟩ :=
          outNeighborIn_eq_and_inDegreeFrom_zero hD (hr₀X4.trans hXcard.symm)
        have hm₀ := master_bound_R hD hno hr₀R
        rw [hr₀_setX, hR_eq2 r₀ hr₀R, hr₀X4] at hm₀
        change (secondLayerIn D R r₀).ncard + (reachBackR D v r₀).ncard +
          (secondLayerX D v r₀).ncard + EX.ncard + 1 ≤ 2 + 4 at hm₀
        have hext_ub : ∑ z ∈ toFinsetUniv X, extOutDegree D v z ≤ X.ncard * EX.ncard :=
          sum_extOutDegree_le_mul_union D v X
        have hsumR_eq10 : ∑ r ∈ toFinsetUniv R, outDegreeIn D R r = 10 := by
          calc
            ∑ r ∈ toFinsetUniv R, outDegreeIn D R r
              = ∑ _r ∈ toFinsetUniv R, 2 :=
                Finset.sum_congr rfl fun r hr ↦ hR_eq2 r (mem_toFinsetUniv.mp hr)
            _ = 10 := by rw [Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hRcard]
        rw [hδ, hXcard] at hsumRX hsum_tot
        rw [hXcard] at hext_ub
        have hEX_eq3 : EX.ncard = 3 := by omega
        have hr₀_lay2_eq2 : (secondLayerIn D R r₀).ncard = 2 := by omega
        have hrb_emp : reachBackR D v r₀ = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
        have h_all_X4 : ∀ r ∈ R, outDegreeIn D X r = 4 := fun r hr ↦ by
          have h1 := hex3 r hr
          have h2 : outDegreeIn D X r ≤ X.ncard := by
            rw [outDegreeIn_def]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
          omega
        have h_all_in0 : ∀ r ∈ R, inDegreeFrom D X r = 0 := fun r hr ↦
          (outNeighborIn_eq_and_inDegreeFrom_zero hD ((h_all_X4 r hr).trans hXcard.symm)).2
        have hzR0 : ∑ z ∈ toFinsetUniv X, outDegreeIn D R z = 0 := by
          rw [sum_outDegreeIn_eq_sum_inDegreeFrom]
          exact Finset.sum_eq_zero fun r hr ↦ h_all_in0 r (mem_toFinsetUniv.mp hr)
        omega

end MinDegreeBoundProofs

/-- Every finite nonempty oriented graph `D` with minimum out-degree `D.minOutDegree ≤ 6`
contains a Seymour vertex. -/
theorem hasSeymourVertex_of_minOutDegree_le_six {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsOriented) (hδ : D.minOutDegree ≤ 6) :
    HasSeymourVertex D := by
  classical
  by_cases hle3 : D.minOutDegree ≤ 3
  · exact hasSeymourVertex_of_isMFree hD (isMFree_two_of_isOriented hD) (by omega)
  · by_contra hno
    obtain ⟨v, hv⟩ :=
      Finset.exists_min_image (Finset.univ : Finset V) (fun u ↦ D.outDegree u) Finset.univ_nonempty
    have hv_eq : D.outDegree v = D.minOutDegree := by
      refine Nat.le_antisymm ?_ (D.minOutDegree_le v)
      rw [Digraph.minOutDegree_def]
      exact le_csInf (Set.range_nonempty D.outDegree) fun _ ⟨w, hw⟩ ↦
        hw ▸ hv.2 w (Finset.mem_univ w)
    rcases (show D.minOutDegree = 4 ∨ D.minOutDegree = 5 ∨ D.minOutDegree = 6 by omega) with
      h4 | h5 | h6
    · exact not_minOutDegree_eq_four hD hno hv_eq h4
    · exact not_minOutDegree_eq_five hD hno hv_eq h5
    · by_cases hex1 : ∃ r₀ ∈ D.outNeighborSet v, outDegreeIn D (D.outNeighborSet v) r₀ = 1
      · obtain ⟨r₀, hr₀, hr₀_deg⟩ := hex1
        exact not_minOutDegree_eq_six_of_exists_outDegreeIn_eq_one hD hno hv_eq h6 hr₀ hr₀_deg
      · push Not at hex1
        have hR_ge2 : ∀ x ∈ D.outNeighborSet v, 2 ≤ outDegreeIn D (D.outNeighborSet v) x :=
          fun x hx ↦ by
            have := one_le_outDegreeIn_R hD hno hv_eq hx; have := hex1 x hx; omega
        exact not_minOutDegree_eq_six_of_forall_two_le hD hno hv_eq h6 hR_ge2

end Papers.arxiv_2405_17797
