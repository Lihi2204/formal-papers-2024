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

public import Papers.arxiv_2405_17797.MinDegreeSix

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Minimum Out-Degree Six Analysis (`k = 2` Branch, Step A: `d^+_X(r) = 5` on `R_2`)

This module proves `two_le_secondLayerIn_of_eq_two` and Step A (`outDegreeIn_X_eq_five_of_R2`)
for the `∀ r ∈ R, 2 ≤ d^+_R(r)` branch of `D.minOutDegree = 6` under `¬ HasSeymourVertex D`,
supporting `MinDegreeSixKTwo.lean` and `MinDegreeBound.lean`.

## Main declarations

- `two_le_secondLayerIn_of_eq_two`
- `outDegreeIn_X_eq_five_of_R2`
-/

public section

open Digraph Finset Function

namespace Papers.arxiv_2405_17797

section MinDegreeSixKTwoStepA

variable {V : Type*}

/-- If `2 ≤ d^+_R(x)` for all `x ∈ R`, then `d^+_R(r) = 2` implies `2 ≤ |R₂(r)|`. -/
lemma two_le_secondLayerIn_of_eq_two [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {R : Set V} (hR_ge2 : ∀ x ∈ R, 2 ≤ outDegreeIn D R x) {r : V}
    (hr_deg : outDegreeIn D R r = 2) :
    2 ≤ (secondLayerIn D R r).ncard := by
  obtain ⟨r₁, hr₁, hle⟩ := exists_adj_R2_bound hD (R := R) (r := r) (by omega)
  have h1 := hR_ge2 r₁ hr₁.2
  rw [hr_deg] at hle
  omega

private lemma outDegreeIn_eq_sum_boole [Fintype V] (D : Digraph V) (S : Set V) (w : V)
    [DecidablePred (D.Adj w)] :
    outDegreeIn D S w = ∑ z ∈ toFinsetUniv S, if D.Adj w z then 1 else 0 := by
  classical
  rw [outDegreeIn_def, ← card_toFinsetUniv, Finset.sum_boole]
  simp only [Nat.cast_id]
  congr 1
  ext z
  simp [outNeighborIn_def, and_comm]

private lemma sdiff_singleton_partition [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Set V} {u z₀ : V}
    (hXcard : X.ncard = 5) (hz₀X : z₀ ∈ X) (hz₀_not : ¬ D.Adj u z₀)
    (hu_X4 : outDegreeIn D X u = 4) :
    outNeighborIn D X u = X \ {z₀} ∧
      toFinsetUniv X = insert z₀ (toFinsetUniv (outNeighborIn D X u)) ∧
      z₀ ∉ toFinsetUniv (outNeighborIn D X u) := by
  classical
  have hS_eq : outNeighborIn D X u = X \ {z₀} := by
    have hsub : outNeighborIn D X u ⊆ X \ {z₀} := fun z ⟨huz, hzX⟩ ↦
      ⟨hzX, fun h ↦ hz₀_not (h ▸ huz)⟩
    have hc : (X \ {z₀}).ncard = 4 := by
      have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard X {z₀} (Set.toFinite _)
      rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hz₀X), Set.ncard_singleton,
        hXcard] at hp
      omega
    exact Set.eq_of_subset_of_ncard_le hsub (by rw [← outDegreeIn_def, hu_X4, hc]) (Set.toFinite _)
  have hpartX : toFinsetUniv X = insert z₀ (toFinsetUniv (outNeighborIn D X u)) := by
    ext z
    simp only [mem_toFinsetUniv, Finset.mem_insert, hS_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun h ↦ h.elim (fun heq ↦ heq ▸ hz₀X) (fun hs ↦ hs.1)⟩
    by_cases h : z = z₀
    · exact .inl h
    · exact .inr ⟨hz, h⟩
  have hnot_mem : z₀ ∉ toFinsetUniv (outNeighborIn D X u) := by
    rw [mem_toFinsetUniv, hS_eq]; simp
  exact ⟨hS_eq, hpartX, hnot_mem⟩

private lemma unique_rem_of_R2 [Fintype V] {D : Digraph V} (hD : D.IsOriented) {R : Set V}
    (hRcard : R.ncard = 6) {u : V} (huR : u ∈ R) (hu_R2 : outDegreeIn D R u = 2)
    (hu_R2_eq2 : (secondLayerIn D R u).ncard = 2) :
    ∃ w ∈ R, w ≠ u ∧ w ∉ outNeighborIn D R u ∧ w ∉ secondLayerIn D R u ∧
      ∀ x ∈ R, x ≠ u → x ∉ outNeighborIn D R u → x ∉ secondLayerIn D R u → x = w := by
  let rem := R \ ({u} ∪ outNeighborIn D R u ∪ secondLayerIn D R u)
  have hd1 : Disjoint {u} (outNeighborIn D R u) :=
    Set.disjoint_singleton_left.mpr fun h ↦ hD.isLoopless.not_adj_self _ h.1
  have hd2 : Disjoint ({u} ∪ outNeighborIn D R u) (secondLayerIn D R u) :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_singleton_left.mpr not_mem_secondLayerIn_self,
      secondLayerIn_disjoint_outNeighborIn.symm⟩
  have hsub_rem : {u} ∪ outNeighborIn D R u ∪ secondLayerIn D R u ⊆ R := by
    rintro a ((rfl | ha1) | ha2)
    exacts [huR, ha1.2, (mem_secondLayerIn_iff.mp ha2).1]
  have hcard_u : ({u} ∪ outNeighborIn D R u ∪ secondLayerIn D R u).ncard = 5 := by
    rw [Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_singleton, ← outDegreeIn_def, hu_R2, hu_R2_eq2]
  have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard R
    ({u} ∪ outNeighborIn D R u ∪ secondLayerIn D R u) (Set.toFinite _)
  rw [Set.inter_eq_right.mpr hsub_rem, hcard_u, hRcard] at hp
  have hrem_card : rem.ncard = 1 := by change (R \ _).ncard = 1; omega
  obtain ⟨w, hw_eq⟩ := Set.ncard_eq_one.mp hrem_card
  have hw_mem : w ∈ rem := hw_eq ▸ Set.mem_singleton w
  refine ⟨w, hw_mem.1, fun h ↦ hw_mem.2 (.inl (.inl (Set.mem_singleton_iff.mpr h))),
    fun h ↦ hw_mem.2 (.inl (.inr h)), fun h ↦ hw_mem.2 (.inr h), fun x hx hx1 hx2 hx3 ↦ ?_⟩
  refine Set.mem_singleton_iff.mp (hw_eq ▸ ⟨hx, ?_⟩)
  rintro ((rfl | h1) | h2)
  exacts [hx1 rfl, hx2 h1, hx3 h2]

private lemma sum_R_add_inR_ge [Fintype V] {D : Digraph V} (hD : D.IsOriented) {v : V}
    (hRcard : (D.outNeighborSet v).ncard = 6) (hδ : D.minOutDegree = 6) :
    36 ≤ (∑ r ∈ toFinsetUniv (D.outNeighborSet v), outDegreeIn D (D.outNeighborSet v) r) +
      (∑ z ∈ toFinsetUniv (D.secondOutNeighborSet v),
        inDegreeFrom D (D.outNeighborSet v) z) := by
  rw [← sum_outDegreeIn_eq_sum_inDegreeFrom]
  have h1 : ∑ _r ∈ toFinsetUniv (D.outNeighborSet v), 6 ≤
      ∑ r ∈ toFinsetUniv (D.outNeighborSet v),
        (outDegreeIn D (D.outNeighborSet v) r +
          outDegreeIn D (D.secondOutNeighborSet v) r) :=
    Finset.sum_le_sum fun r hr ↦ by
      have := minOutDegree_le_R_add_X hD (mem_toFinsetUniv.mp hr); omega
  rw [Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hRcard, Finset.sum_add_distrib] at h1
  omega

private lemma outDegreeIn_add_inDegreeFrom_le_five_of_not_reachBack [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {v u w z : V} (hRcard : (D.outNeighborSet v).ncard = 6)
    (hwR : w ∈ D.outNeighborSet v) (hw_u : w ≠ u)
    (hw_NR : w ∉ outNeighborIn D (D.outNeighborSet v) u)
    (hw_R2 : w ∉ secondLayerIn D (D.outNeighborSet v) u) (hrb_emp : reachBackR D v u = ∅)
    (hzS : z ∈ outNeighborIn D (D.secondOutNeighborSet v) u) (hwz : ¬ D.Adj w z) :
    outDegreeIn D (D.outNeighborSet v) z + inDegreeFrom D (D.outNeighborSet v) z ≤ 5 := by
  have hzw_not : ¬ D.Adj z w := fun hzw ↦
    Set.notMem_empty w (hrb_emp ▸ mem_reachBackR_iff.mpr
      ⟨hwR, hw_u, fun huw ↦ hw_NR ⟨huw, hwR⟩, hw_R2, z, hzS, hzw⟩)
  have hdisj : Disjoint (outNeighborIn D (D.outNeighborSet v) z)
      (inNeighborFrom D (D.outNeighborSet v) z) :=
    Set.disjoint_left.mpr fun a h1 h2 ↦ hD h1.1 (mem_inNeighborFrom_iff.mp h2).2
  have hsub : outNeighborIn D (D.outNeighborSet v) z ∪
      inNeighborFrom D (D.outNeighborSet v) z ⊆ D.outNeighborSet v \ {w} := by
    rintro a (ha | ha)
    · exact ⟨ha.2, fun heq ↦ hzw_not (heq ▸ ha.1)⟩
    · exact ⟨(mem_inNeighborFrom_iff.mp ha).1,
        fun heq ↦ hwz (heq ▸ (mem_inNeighborFrom_iff.mp ha).2)⟩
  have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← outDegreeIn_def,
    ← inDegreeFrom_def] at hc
  have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard (D.outNeighborSet v) {w} (Set.toFinite _)
  rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hwR), Set.ncard_singleton, hRcard] at hp
  omega

private lemma nonadj_slack_of_R2 [Fintype V] {D : Digraph V} (hD : D.IsOriented) {R : Set V}
    (hRcard : R.ncard = 6) {u w : V} (huR : u ∈ R) (hu_R2 : outDegreeIn D R u = 2)
    (hwR : w ∈ R) (hw_u : w ≠ u) (hw_NR : w ∉ outNeighborIn D R u)
    (hw_R2 : w ∉ secondLayerIn D R u) :
    3 + ∑ x ∈ toFinsetUniv R, outDegreeIn D R x ≤ outDegreeIn D R w + 15 := by
  classical
  set A := insert u (outNeighborIn D R u)
  have hA_card : A.ncard = 3 := by
    have hnot : u ∉ outNeighborIn D R u := fun h ↦ hD.isLoopless.not_adj_self _ h.1
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), ← outDegreeIn_def, hu_R2]
  have hA_sub_R : A ⊆ R := by
    rintro x (rfl | hx)
    exacts [huR, hx.2]
  have hw_not_A : w ∉ A := by
    rintro (rfl | hwN)
    · exact hw_u rfl
    · exact hw_NR hwN
  have hw_nonadj_A : ∀ x ∈ A, ¬ D.Adj x w := by
    rintro x (rfl | hx)
    · exact fun huw ↦ hw_NR ⟨huw, hwR⟩
    · exact fun hxw ↦ hw_R2 (mem_secondLayerIn_iff.mpr
        ⟨hwR, hw_u, fun huw ↦ hw_NR ⟨huw, hwR⟩, x, hx, hxw⟩)
  set B := {x ∈ A | ¬ D.Adj w x}
  have hB_sub_A : B ⊆ A := fun _ h ↦ h.1
  have hA_sdiff_sub : A \ B ⊆ outNeighborIn D R w := by
    intro x ⟨hxA, hxB⟩
    have hwx : D.Adj w x := by by_contra h; exact hxB ⟨hxA, h⟩
    exact ⟨hwx, hA_sub_R hxA⟩
  have hB_le_w : 3 ≤ outDegreeIn D R w + B.ncard := by
    have hc := Set.ncard_le_ncard hA_sdiff_sub (Set.toFinite _)
    have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B (Set.toFinite _)
    have hi : A ∩ B = B := Set.inter_eq_right.mpr hB_sub_A
    rw [hi, hA_card] at hp
    rw [outDegreeIn_def]
    omega
  have hle_w : outDegreeIn D R w + inDegreeFrom D R w + B.ncard ≤ 5 := by
    have hdisj : Disjoint (outNeighborIn D R w) (inNeighborFrom D R w) :=
      Set.disjoint_left.mpr fun a h1 h2 ↦ hD h1.1 (mem_inNeighborFrom_iff.mp h2).2
    have hsub : outNeighborIn D R w ∪ inNeighborFrom D R w ⊆ R \ insert w B := by
      rintro a (ha | ha)
      · refine ⟨ha.2, ?_⟩
        rintro (rfl | haB)
        · exact hD.isLoopless.not_adj_self _ ha.1
        · exact haB.2 ha.1
      · refine ⟨(mem_inNeighborFrom_iff.mp ha).1, ?_⟩
        rintro (rfl | haB)
        · exact hD.isLoopless.not_adj_self _ (mem_inNeighborFrom_iff.mp ha).2
        · exact hw_nonadj_A a haB.1 (mem_inNeighborFrom_iff.mp ha).2
    have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← outDegreeIn_def,
      ← inDegreeFrom_def] at hc
    have hnot_wB : w ∉ B := fun h ↦ hw_not_A h.1
    have hB_sub_R : insert w B ⊆ R := by
      rintro a (rfl | haB)
      exacts [hwR, hA_sub_R haB.1]
    have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard R (insert w B) (Set.toFinite _)
    rw [Set.inter_eq_right.mpr hB_sub_R,
      Set.ncard_insert_of_notMem hnot_wB (Set.toFinite _), hRcard] at hp
    omega
  have hle_B : ∀ x ∈ B, outDegreeIn D R x + inDegreeFrom D R x + 1 ≤ 5 := by
    intro x hxB
    have hxR : x ∈ R := hA_sub_R hxB.1
    have hdisj : Disjoint (outNeighborIn D R x) (inNeighborFrom D R x) :=
      Set.disjoint_left.mpr fun a h1 h2 ↦ hD h1.1 (mem_inNeighborFrom_iff.mp h2).2
    have hsub : outNeighborIn D R x ∪ inNeighborFrom D R x ⊆ R \ {x, w} := by
      rintro a (ha | ha)
      · refine ⟨ha.2, ?_⟩
        rintro (rfl | rfl)
        · exact hD.isLoopless.not_adj_self _ ha.1
        · exact hw_nonadj_A x hxB.1 ha.1
      · refine ⟨(mem_inNeighborFrom_iff.mp ha).1, ?_⟩
        rintro (rfl | rfl)
        · exact hD.isLoopless.not_adj_self _ (mem_inNeighborFrom_iff.mp ha).2
        · exact hxB.2 (mem_inNeighborFrom_iff.mp ha).2
    have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← outDegreeIn_def,
      ← inDegreeFrom_def] at hc
    have hxw : x ≠ w := fun h ↦ hw_not_A (h ▸ hxB.1)
    have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard R {x, w} (Set.toFinite _)
    rw [Set.inter_eq_right.mpr (Set.pair_subset hxR hwR), Set.ncard_pair hxw, hRcard] at hp
    omega
  have hle_all : ∀ x ∈ toFinsetUniv R,
      outDegreeIn D R x + inDegreeFrom D R x + (if x = w then B.ncard else 0) +
        (if x ∈ B then 1 else 0) ≤ 5 := by
    intro x hx
    have hxR := mem_toFinsetUniv.mp hx
    have h5 : outDegreeIn D R x + inDegreeFrom D R x ≤ 5 := by
      have hdisj : Disjoint (outNeighborIn D R x) (inNeighborFrom D R x) :=
        Set.disjoint_left.mpr fun a h1 h2 ↦ hD h1.1 (mem_inNeighborFrom_iff.mp h2).2
      have hsub : outNeighborIn D R x ∪ inNeighborFrom D R x ⊆ R \ {x} := by
        rintro a (ha | ha)
        · exact ⟨ha.2, (hD.isLoopless.ne_of_adj ha.1).symm⟩
        · exact ⟨(mem_inNeighborFrom_iff.mp ha).1,
            hD.isLoopless.ne_of_adj (mem_inNeighborFrom_iff.mp ha).2⟩
      have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← outDegreeIn_def,
        ← inDegreeFrom_def] at hc
      have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard R {x} (Set.toFinite _)
      rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxR), Set.ncard_singleton,
        hRcard] at hp
      omega
    by_cases hxw : x = w
    · subst hxw
      have hnb : x ∉ B := fun h ↦ hw_not_A h.1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_right_iff.mpr (fun h ↦ absurd h hnb)]
      omega
    · by_cases hxB : x ∈ B
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxw), ite_eq_left_iff.mpr (fun h ↦ absurd hxB h)]
        have := hle_B x hxB; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxw),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hxB)]
        omega
  have hsum := Finset.sum_le_sum hle_all
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hRcard,
    Finset.sum_ite_eq', mem_toFinsetUniv, hwR, ite_true, Finset.sum_boole, Nat.cast_id] at hsum
  have hfilt : (toFinsetUniv R).filter (· ∈ B) = toFinsetUniv B := by
    ext x
    simp only [Finset.mem_filter, mem_toFinsetUniv, and_iff_right_iff_imp]
    exact fun hxB ↦ hA_sub_R hxB.1
  rw [hfilt, card_toFinsetUniv] at hsum
  have hbridge : ∑ x ∈ toFinsetUniv R, inDegreeFrom D R x =
      ∑ x ∈ toFinsetUniv R, outDegreeIn D R x := (sum_outDegreeIn_eq_sum_inDegreeFrom D R R).symm
  omega

/-- Helper: when `d^+_R(u) = 2`, `d^+_X(u) = 4`, `|X| = 5`, and `|X₂(u)| = 0`, we get `False`. -/
private lemma absurd_of_X2_empty [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hno : ¬ HasSeymourVertex D) {v u z₀ : V} (hv : D.outDegree v = D.minOutDegree)
    (hδ : D.minOutDegree = 6) (hXcard : (D.secondOutNeighborSet v).ncard = 5)
    (hR_ge2 : ∀ x ∈ D.outNeighborSet v, 2 ≤ outDegreeIn D (D.outNeighborSet v) x)
    (huR : u ∈ D.outNeighborSet v) (hu_R2 : outDegreeIn D (D.outNeighborSet v) u = 2)
    (hu_X4 : outDegreeIn D (D.secondOutNeighborSet v) u = 4)
    (hz₀X : z₀ ∈ D.secondOutNeighborSet v) (hz₀_not : ¬ D.Adj u z₀)
    (hX2_zero : (secondLayerX D v u).ncard = 0) :
    False := by
  classical
  set R := D.outNeighborSet v
  set X := D.secondOutNeighborSet v
  have hRcard : R.ncard = 6 := by rw [← D.outDegree_def, hv, hδ]
  have hsumR_ub : ∑ r ∈ toFinsetUniv R, outDegreeIn D R r ≤ 15 := by
    have h := two_mul_sum_outDegreeIn_le hD R; rw [hRcard] at h; omega
  obtain ⟨hS_eq, hpartX, hz₀_not_S⟩ := sdiff_singleton_partition hXcard hz₀X hz₀_not hu_X4
  set S := outNeighborIn D X u
  have hS_card : S.ncard = 4 := by rw [← outDegreeIn_def]; exact hu_X4
  have hX2_emp : secondLayerX D v u = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hX2_zero
  have hz₀_inS : ∀ z ∈ S, ¬ D.Adj z z₀ := fun z hz hzz₀ ↦
    Set.notMem_empty z₀ (hX2_emp ▸ mem_secondLayerX_iff.mpr ⟨hz₀X, hz₀_not, z, .inr hz, hzz₀⟩)
  have hz₀_inNR : ∀ r' ∈ outNeighborIn D R u, ¬ D.Adj r' z₀ := fun r' hr' hr'z₀ ↦
    Set.notMem_empty z₀ (hX2_emp ▸ mem_secondLayerX_iff.mpr ⟨hz₀X, hz₀_not, r', .inl hr', hr'z₀⟩)
  have hz₀_inR : inDegreeFrom D R z₀ ≤ 3 := by
    have hsub : inNeighborFrom D R z₀ ⊆ R \ insert u (outNeighborIn D R u) := by
      intro w hw
      refine ⟨(mem_inNeighborFrom_iff.mp hw).1, ?_⟩
      rintro (rfl | hwN)
      · exact hz₀_not (mem_inNeighborFrom_iff.mp hw).2
      · exact hz₀_inNR w hwN (mem_inNeighborFrom_iff.mp hw).2
    have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hcard_ins : (insert u (outNeighborIn D R u)).ncard = 3 := by
      have hnot : u ∉ outNeighborIn D R u := fun h ↦ hD.isLoopless.not_adj_self _ h.1
      rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), ← outDegreeIn_def, hu_R2]
    have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard R (insert u (outNeighborIn D R u))
      (Set.toFinite _)
    have hi : R ∩ insert u (outNeighborIn D R u) = insert u (outNeighborIn D R u) :=
      Set.inter_eq_right.mpr (by rintro w (rfl | hw); exacts [huR, hw.2])
    rw [hi, hcard_ins, hRcard] at hp
    rw [inDegreeFrom_def]; omega
  have hsumS_le6 : ∑ z ∈ toFinsetUniv S, outDegreeIn D X z ≤ 6 := by
    have heq_inS : ∀ z ∈ S, outDegreeIn D X z = outDegreeIn D S z := by
      intro z hz
      rw [outDegreeIn_def, outDegreeIn_def]
      congr 1
      ext w
      simp only [mem_outNeighborIn_iff, and_congr_right_iff]
      intro hzw
      refine ⟨fun hwX ↦ ?_, fun hwS ↦ hwS.2⟩
      rw [hS_eq]
      exact ⟨hwX, fun heq ↦ hz₀_inS z hz (heq ▸ hzw)⟩
    have hsum_eq : ∑ z ∈ toFinsetUniv S, outDegreeIn D X z =
        ∑ z ∈ toFinsetUniv S, outDegreeIn D S z :=
      Finset.sum_congr rfl fun z hz ↦ heq_inS z (mem_toFinsetUniv.mp hz)
    have h2 := two_mul_sum_outDegreeIn_le hD S
    rw [hS_card] at h2
    omega
  have hu_R2_ge2 : 2 ≤ (secondLayerIn D R u).ncard :=
    two_le_secondLayerIn_of_eq_two hD hR_ge2 hu_R2
  have hm_u : (secondLayerIn D R u).ncard + (reachBackR D v u).ncard +
      (secondLayerX D v u).ncard + (unionExtOutSet D v S).ncard + 1 ≤
      outDegreeIn D R u + outDegreeIn D X u := master_bound_R hD hno huR
  rw [hu_R2, hu_X4, hX2_zero] at hm_u
  have hinR_S : ∀ z ∈ S, inDegreeFrom D R z ≤ outDegreeIn D X z + (unionExtOutSet D v S).ncard := by
    intro z hz
    have h1 := inDegreeFrom_R_le_X_add_ext hD hv z
    have h2 := extOutDegree_le_unionExtOutSet (D := D) (v := v) hz
    change inDegreeFrom D R z ≤ outDegreeIn D X z + extOutDegree D v z at h1
    omega
  have hsum_inR_ub : ∑ z ∈ toFinsetUniv X, inDegreeFrom D R z ≤
      3 + 6 + 4 * (unionExtOutSet D v S).ncard := by
    rw [hpartX, Finset.sum_insert hz₀_not_S]
    have hs := Finset.sum_le_sum fun z hz ↦ hinR_S z (mem_toFinsetUniv.mp hz)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hS_card] at hs
    omega
  have hsum_ge36 : 36 ≤ (∑ r ∈ toFinsetUniv R, outDegreeIn D R r) +
      (∑ z ∈ toFinsetUniv X, inDegreeFrom D R z) := sum_R_add_inR_ge hD hRcard hδ
  have hES_eq3 : (unionExtOutSet D v S).ncard = 3 := by omega
  have hu_R2_eq2 : (secondLayerIn D R u).ncard = 2 := by omega
  have hrb_emp : reachBackR D v u = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
  have hsumR_eq15 : ∑ r ∈ toFinsetUniv R, outDegreeIn D R r = 15 := by omega
  have hsum_inR_eq21 : ∑ z ∈ toFinsetUniv X, inDegreeFrom D R z = 21 := by omega
  have hR_deg6 : ∀ x ∈ R, outDegreeIn D R x + outDegreeIn D X x = 6 := by
    intro x hxR
    by_contra hne
    have hge6 : ∀ y ∈ toFinsetUniv R, 6 ≤ outDegreeIn D R y + outDegreeIn D X y := fun y hy ↦ by
      have h1 := minOutDegree_le_R_add_X hD (mem_toFinsetUniv.mp hy)
      change D.minOutDegree ≤ outDegreeIn D R y + outDegreeIn D X y at h1
      omega
    have hgt : 6 < outDegreeIn D R x + outDegreeIn D X x := by
      have := hge6 x (mem_toFinsetUniv.mpr hxR); omega
    have hlt := Finset.sum_lt_sum hge6 ⟨x, mem_toFinsetUniv.mpr hxR, hgt⟩
    rw [Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hRcard, Finset.sum_add_distrib,
      sum_outDegreeIn_eq_sum_inDegreeFrom D R X, sum_outDegreeIn_eq_sum_inDegreeFrom D R R,
      hsum_inR_eq21] at hlt
    have hbridge : ∑ w ∈ toFinsetUniv R, inDegreeFrom D R w =
        ∑ r ∈ toFinsetUniv R, outDegreeIn D R r := (sum_outDegreeIn_eq_sum_inDegreeFrom D R R).symm
    omega
  have hz₀_inR_eq3 : inDegreeFrom D R z₀ = 3 := by
    have h1 := hsum_inR_eq21
    rw [hpartX, Finset.sum_insert hz₀_not_S] at h1
    have hs := Finset.sum_le_sum fun z hz ↦ hinR_S z (mem_toFinsetUniv.mp hz)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hS_card,
      hES_eq3] at hs
    omega
  obtain ⟨w, hwR, hw_u, hw_NR, hw_R2, hw_uniq⟩ := unique_rem_of_R2 hD hRcard huR hu_R2 hu_R2_eq2
  have hw_z₀ : D.Adj w z₀ := by
    have hsub : inNeighborFrom D R z₀ ⊆ insert w (secondLayerIn D R u) := by
      intro x hx
      have hxR : x ∈ R := (mem_inNeighborFrom_iff.mp hx).1
      have hxz₀ : D.Adj x z₀ := (mem_inNeighborFrom_iff.mp hx).2
      have hxu : x ≠ u := by rintro rfl; exact hz₀_not hxz₀
      have hxNR : x ∉ outNeighborIn D R u := fun h ↦ hz₀_inNR x h hxz₀
      by_cases hx2 : x ∈ secondLayerIn D R u
      · exact .inr hx2
      · exact .inl (hw_uniq x hxR hxu hxNR hx2)
    by_contra hwnot
    have hsub2 : inNeighborFrom D R z₀ ⊆ secondLayerIn D R u := fun x hx ↦ by
      rcases hsub hx with rfl | hx2
      · exact absurd (mem_inNeighborFrom_iff.mp hx).2 hwnot
      · exact hx2
    have hc2 := Set.ncard_le_ncard hsub2 (Set.toFinite _)
    rw [← inDegreeFrom_def, hz₀_inR_eq3, hu_R2_eq2] at hc2
    omega
  have hw_S : ∀ z ∈ S, D.Adj w z := by
    intro z hzS
    have hsum6 : outDegreeIn D R z + inDegreeFrom D R z = 6 := by
      have h1 := outDegreeIn_add_inDegreeFrom_le hD R z
      have h2 := D.minOutDegree_le z
      have h3 := outDegree_eq_sum_three hD v z
      have h4 := extOutDegree_le_unionExtOutSet (D := D) (v := v) hzS
      have h5 := hinR_S z hzS
      have h6 := hR_deg6 w hwR
      have h7 : ∀ a ∈ toFinsetUniv S, inDegreeFrom D R a ≤ outDegreeIn D X a + 3 := fun a ha ↦
        (hinR_S a (mem_toFinsetUniv.mp ha)).trans (by omega)
      have hsum_all := hsum_inR_eq21
      rw [hpartX, Finset.sum_insert hz₀_not_S, hz₀_inR_eq3] at hsum_all
      have hlt_check : inDegreeFrom D R z = outDegreeIn D X z + 3 := by
        by_contra hne
        have hlt : inDegreeFrom D R z < outDegreeIn D X z + 3 := by
          have := h7 z (mem_toFinsetUniv.mpr hzS); omega
        have hlt_s := Finset.sum_lt_sum h7 ⟨z, mem_toFinsetUniv.mpr hzS, hlt⟩
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_toFinsetUniv,
          hS_card] at hlt_s
        omega
      change D.outDegree z = outDegreeIn D R z + outDegreeIn D X z + extOutDegree D v z at h3
      rw [hRcard] at h1; rw [hδ] at h2; rw [hES_eq3] at h4
      omega
    by_contra hnot_wz
    have h5 : outDegreeIn D R z + inDegreeFrom D R z ≤ 5 :=
      outDegreeIn_add_inDegreeFrom_le_five_of_not_reachBack hD hRcard hwR hw_u hw_NR
        hw_R2 hrb_emp hzS hnot_wz
    omega
  have hw_X5 : outDegreeIn D X w = 5 := by
    have hsub : X ⊆ outNeighborIn D X w := fun z hzX ↦ by
      by_cases hzz₀ : z = z₀
      · exact ⟨hzz₀ ▸ hw_z₀, hzX⟩
      · exact ⟨hw_S z (hS_eq.symm ▸ ⟨hzX, hzz₀⟩), hzX⟩
    have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hle := Set.ncard_le_ncard (Set.inter_subset_right (s := D.outNeighborSet w) (t := X))
      (Set.toFinite _)
    rw [outDegreeIn_def]
    change X.ncard ≤ (outNeighborIn D X w).ncard at hc
    change (outNeighborIn D X w).ncard ≤ X.ncard at hle
    omega
  have hw6 := hR_deg6 w hwR
  have hw2 := hR_ge2 w hwR
  omega

/-- Step A: under `D.minOutDegree = 6`, `|X| = 5`, and `∀ r ∈ R, 2 ≤ d^+_R(r)`, every `u ∈ R`
with `d^+_R(u) = 2` satisfies `d^+_X(u) = 5` (so `outNeighborIn D X u = X`). -/
lemma outDegreeIn_X_eq_five_of_R2 [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hno : ¬ HasSeymourVertex D) {v : V} (hv : D.outDegree v = D.minOutDegree)
    (hδ : D.minOutDegree = 6) (hXcard : (D.secondOutNeighborSet v).ncard = 5)
    (hR_ge2 : ∀ x ∈ D.outNeighborSet v, 2 ≤ outDegreeIn D (D.outNeighborSet v) x) :
    ∀ u ∈ D.outNeighborSet v, outDegreeIn D (D.outNeighborSet v) u = 2 →
      outDegreeIn D (D.secondOutNeighborSet v) u = 5 := by
  classical
  set R := D.outNeighborSet v
  set X := D.secondOutNeighborSet v
  have hRcard : R.ncard = 6 := by rw [← D.outDegree_def, hv, hδ]
  have hsumR_ub : ∑ r ∈ toFinsetUniv R, outDegreeIn D R r ≤ 15 := by
    have h := two_mul_sum_outDegreeIn_le hD R; rw [hRcard] at h; omega
  have hsumX_ub : ∑ z ∈ toFinsetUniv X, outDegreeIn D X z ≤ 10 := by
    have h := two_mul_sum_outDegreeIn_le hD X; rw [hXcard] at h; omega
  have hclaim : ∀ u ∈ R, outDegreeIn D R u = 2 → outDegreeIn D X u = 4 →
      ∃ z₀ ∈ X, ¬ D.Adj u z₀ ∧ outDegreeIn D X z₀ = 0 ∧
        (∀ a ∈ X, ∀ b ∈ X, a ≠ b → D.Adj a b ∨ D.Adj b a) ∧
        (∃ r₁ ∈ outNeighborIn D R u, outDegreeIn D R r₁ = 2 ∧
          outDegreeIn D R r₁ + outDegreeIn D X r₁ = 6) ∧
        (∃ w ∈ R, w ≠ u ∧ (∀ r₁ ∈ outNeighborIn D R u, r₁ ≠ w) ∧
          inDegreeFrom D R z₀ = 4 + (if D.Adj w z₀ then 1 else 0)) := by
    intro u huR hu_R2 hu_X4
    have hdiff1 : (X \ outNeighborIn D X u).ncard = 1 := by
      have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard X (outNeighborIn D X u) (Set.toFinite _)
      have hi : X ∩ outNeighborIn D X u = outNeighborIn D X u :=
        Set.inter_eq_right.mpr fun _ h ↦ h.2
      rw [hi, ← outDegreeIn_def, hu_X4, hXcard] at hp; omega
    obtain ⟨z₀, hz₀_eq⟩ := Set.ncard_eq_one.mp hdiff1
    have hz₀_mem : z₀ ∈ X \ outNeighborIn D X u := hz₀_eq ▸ Set.mem_singleton z₀
    have hz₀X : z₀ ∈ X := hz₀_mem.1
    have hz₀_not : ¬ D.Adj u z₀ := fun h ↦ hz₀_mem.2 ⟨h, hz₀X⟩
    have hx2_pos : 1 ≤ (secondLayerX D v u).ncard := by
      by_contra h0
      exact absurd_of_X2_empty hD hno hv hδ hXcard hR_ge2 huR hu_R2 hu_X4 hz₀X hz₀_not
        (by omega)
    have hu_R2_ge2 : 2 ≤ (secondLayerIn D R u).ncard :=
      two_le_secondLayerIn_of_eq_two hD hR_ge2 hu_R2
    obtain ⟨hS_eq, hpartX, hz₀_not_S⟩ := sdiff_singleton_partition hXcard hz₀X hz₀_not hu_X4
    set S := outNeighborIn D X u
    have hS_card : S.ncard = 4 := by rw [← outDegreeIn_def]; exact hu_X4
    have hm_u : (secondLayerIn D R u).ncard + (reachBackR D v u).ncard +
        (secondLayerX D v u).ncard + (unionExtOutSet D v S).ncard + 1 ≤
        outDegreeIn D R u + outDegreeIn D X u := master_bound_R hD hno huR
    rw [hu_R2, hu_X4] at hm_u
    have hsum_ge36 : 36 ≤ (∑ r ∈ toFinsetUniv R, outDegreeIn D R r) +
        (∑ z ∈ toFinsetUniv X, inDegreeFrom D R z) := sum_R_add_inR_ge hD hRcard hδ
    have hES_eq2 : (unionExtOutSet D v S).ncard = 2 := by
      by_contra hlt2
      have hES_le1 : (unionExtOutSet D v S).ncard ≤ 1 := by omega
      have hz₀_in_le5 : inDegreeFrom D R z₀ ≤ 5 := by
        have hsub : inNeighborFrom D R z₀ ⊆ R \ {u} := fun a ha ↦
          ⟨(mem_inNeighborFrom_iff.mp ha).1,
            by rintro rfl; exact hz₀_not (mem_inNeighborFrom_iff.mp ha).2⟩
        have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
        have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard R {u} (Set.toFinite _)
        rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr huR), Set.ncard_singleton,
          hRcard] at hp
        rw [inDegreeFrom_def]; omega
      have hS_in_ub : ∑ z ∈ toFinsetUniv S, inDegreeFrom D R z ≤ 14 := by
        have hs : ∑ z ∈ toFinsetUniv S, inDegreeFrom D R z ≤
            ∑ z ∈ toFinsetUniv S, (outDegreeIn D X z + (unionExtOutSet D v S).ncard) :=
          Finset.sum_le_sum fun z hz ↦ by
            have h1 := inDegreeFrom_R_le_X_add_ext hD hv z
            have h2 := extOutDegree_le_unionExtOutSet (D := D) (v := v) (mem_toFinsetUniv.mp hz)
            change inDegreeFrom D R z ≤ outDegreeIn D X z + extOutDegree D v z at h1
            omega
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_toFinsetUniv,
          hS_card] at hs
        have hS_sumX : ∑ z ∈ toFinsetUniv S, outDegreeIn D X z ≤ 10 := by
          refine (Finset.sum_le_sum_of_subset fun z hz ↦ ?_).trans hsumX_ub
          exact mem_toFinsetUniv.mpr (mem_toFinsetUniv.mp hz).2
        omega
      rw [hpartX, Finset.sum_insert hz₀_not_S] at hsum_ge36
      omega
    have hu_R2_eq2 : (secondLayerIn D R u).ncard = 2 := by omega
    have hrb_emp : reachBackR D v u = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    obtain ⟨w, hwR, hw_u, hw_NR, hw_R2, _⟩ := unique_rem_of_R2 hD hRcard huR hu_R2 hu_R2_eq2
    have hslack := nonadj_slack_of_R2 hD hRcard huR hu_R2 hwR hw_u hw_NR hw_R2
    have hz₀_in_bound : inDegreeFrom D R z₀ ≤ 4 + (if D.Adj w z₀ then 1 else 0) := by
      by_cases hwz₀ : D.Adj w z₀
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hwz₀ h)]
        have hsub : inNeighborFrom D R z₀ ⊆ R \ {u} := fun a ha ↦
          ⟨(mem_inNeighborFrom_iff.mp ha).1,
            by rintro rfl; exact hz₀_not (mem_inNeighborFrom_iff.mp ha).2⟩
        have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
        have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard R {u} (Set.toFinite _)
        rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr huR), Set.ncard_singleton,
          hRcard] at hp
        rw [inDegreeFrom_def]; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hwz₀)]
        have hsub : inNeighborFrom D R z₀ ⊆ R \ {u, w} := by
          intro a ha
          refine ⟨(mem_inNeighborFrom_iff.mp ha).1, ?_⟩
          rintro (rfl | rfl)
          · exact hz₀_not (mem_inNeighborFrom_iff.mp ha).2
          · exact hwz₀ (mem_inNeighborFrom_iff.mp ha).2
        have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
        have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard R {u, w} (Set.toFinite _)
        rw [Set.inter_eq_right.mpr (Set.pair_subset huR hwR), Set.ncard_pair hw_u.symm,
          hRcard] at hp
        rw [inDegreeFrom_def]; omega
    have hS_in_ub : ∑ z ∈ toFinsetUniv S, inDegreeFrom D R z ≤
        (∑ z ∈ toFinsetUniv S, outDegreeIn D X z) + 4 + outDegreeIn D S w := by
      have hs : ∑ z ∈ toFinsetUniv S, inDegreeFrom D R z ≤
          ∑ z ∈ toFinsetUniv S, (outDegreeIn D X z + 1 + (if D.Adj w z then 1 else 0)) := by
        refine Finset.sum_le_sum fun z hz ↦ ?_
        have hzS := mem_toFinsetUniv.mp hz
        have h1 := inDegreeFrom_R_le_X_add_ext hD hv z
        have h2 := extOutDegree_le_unionExtOutSet (D := D) (v := v) hzS
        change inDegreeFrom D R z ≤ outDegreeIn D X z + extOutDegree D v z at h1
        by_cases hwz : D.Adj w z
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hwz h)]; omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hwz)]
          have h5 : outDegreeIn D R z + inDegreeFrom D R z ≤ 5 :=
            outDegreeIn_add_inDegreeFrom_le_five_of_not_reachBack hD hRcard hwR hw_u
              hw_NR hw_R2 hrb_emp hzS hwz
          have hdeg6 : 6 ≤ outDegreeIn D R z + outDegreeIn D X z + extOutDegree D v z := by
            have := D.minOutDegree_le z
            have h3 := outDegree_eq_sum_three hD v z
            change D.outDegree z =
              outDegreeIn D R z + outDegreeIn D X z + extOutDegree D v z at h3
            omega
          omega
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_toFinsetUniv,
        hS_card] at hs
      have hboole : ∑ z ∈ toFinsetUniv S, (if D.Adj w z then 1 else 0) = outDegreeIn D S w := by
        simp [outDegreeIn_eq_sum_boole]
      omega
    have hw_X_split : outDegreeIn D X w = outDegreeIn D S w + (if D.Adj w z₀ then 1 else 0) := by
      have h1 := outDegreeIn_eq_sum_boole D X w
      have h2 := outDegreeIn_eq_sum_boole D S w
      rw [hpartX, Finset.sum_insert hz₀_not_S] at h1
      omega
    have hsumX_split : ∑ z ∈ toFinsetUniv X, outDegreeIn D X z =
        outDegreeIn D X z₀ + ∑ z ∈ toFinsetUniv S, outDegreeIn D X z := by
      rw [hpartX, Finset.sum_insert hz₀_not_S]
    have hwF : w ∈ toFinsetUniv R := mem_toFinsetUniv.mpr hwR
    have hR_split : (outDegreeIn D R w + outDegreeIn D X w) +
        ∑ x ∈ (toFinsetUniv R).erase w, (outDegreeIn D R x + outDegreeIn D X x) =
        (∑ x ∈ toFinsetUniv R, outDegreeIn D R x) + (∑ x ∈ toFinsetUniv R, outDegreeIn D X x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.add_sum_erase (toFinsetUniv R)
        (fun x ↦ outDegreeIn D R x + outDegreeIn D X x) hwF
    have hR_er_ge30 : 30 ≤ ∑ x ∈ (toFinsetUniv R).erase w,
        (outDegreeIn D R x + outDegreeIn D X x) := by
      have hcard_er : #((toFinsetUniv R).erase w) = 5 := by
        rw [Finset.card_erase_of_mem hwF, card_toFinsetUniv, hRcard]
      have hs := Finset.sum_le_sum (s := (toFinsetUniv R).erase w)
        (f := fun _ ↦ 6) (g := fun x ↦ outDegreeIn D R x + outDegreeIn D X x) fun x hx ↦ by
        have h1 := minOutDegree_le_R_add_X hD (mem_toFinsetUniv.mp (Finset.mem_of_mem_erase hx))
        change D.minOutDegree ≤ outDegreeIn D R x + outDegreeIn D X x at h1
        omega
      rw [Finset.sum_const, smul_eq_mul, hcard_er] at hs
      exact hs
    have hsum_bridge : ∑ x ∈ toFinsetUniv R, outDegreeIn D X x =
        inDegreeFrom D R z₀ + ∑ z ∈ toFinsetUniv S, inDegreeFrom D R z := by
      rw [sum_outDegreeIn_eq_sum_inDegreeFrom, hpartX, Finset.sum_insert hz₀_not_S]
    have hw_R_ge2 := hR_ge2 w hwR
    have hz₀_X0 : outDegreeIn D X z₀ = 0 := by omega
    have hsumX_eq10 : ∑ z ∈ toFinsetUniv X, outDegreeIn D X z = 10 := by omega
    have hz₀_in_eq : inDegreeFrom D R z₀ = 4 + (if D.Adj w z₀ then 1 else 0) := by omega
    have hR_er_eq30 : ∑ x ∈ (toFinsetUniv R).erase w,
        (outDegreeIn D R x + outDegreeIn D X x) = 30 := by omega
    have hR_er_each : ∀ x ∈ (toFinsetUniv R).erase w,
        outDegreeIn D R x + outDegreeIn D X x = 6 := by
      intro x hx
      by_contra hne
      have hge6 : ∀ y ∈ (toFinsetUniv R).erase w, 6 ≤ outDegreeIn D R y + outDegreeIn D X y :=
        fun y hy ↦ by
          have h1 := minOutDegree_le_R_add_X hD (mem_toFinsetUniv.mp (Finset.mem_of_mem_erase hy))
          change D.minOutDegree ≤ outDegreeIn D R y + outDegreeIn D X y at h1
          omega
      have hgt : 6 < outDegreeIn D R x + outDegreeIn D X x := by have := hge6 x hx; omega
      have hlt := Finset.sum_lt_sum hge6 ⟨x, hx, hgt⟩
      have hcard_er : #((toFinsetUniv R).erase w) = 5 := by
        rw [Finset.card_erase_of_mem hwF, card_toFinsetUniv, hRcard]
      rw [Finset.sum_const, smul_eq_mul, hcard_er] at hlt
      omega
    have htourn : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → D.Adj a b ∨ D.Adj b a :=
      tournament_of_two_mul_sum_outDegreeIn_eq hD (by rw [hsumX_eq10, hXcard])
    obtain ⟨r₁, hr₁_in, hr₁_le⟩ := exists_adj_R2_bound hD (R := R) (r := u) (by omega)
    rw [hu_R2, hu_R2_eq2] at hr₁_le
    have hr₁_ge2 := hR_ge2 r₁ hr₁_in.2
    have hr₁_R2 : outDegreeIn D R r₁ = 2 := by omega
    have hr₁_ne_w : r₁ ≠ w := fun h ↦ hw_NR (h ▸ hr₁_in)
    have hr₁_6 := hR_er_each r₁ (Finset.mem_erase.mpr ⟨hr₁_ne_w, mem_toFinsetUniv.mpr hr₁_in.2⟩)
    refine ⟨z₀, hz₀X, hz₀_not, hz₀_X0, htourn, ⟨r₁, hr₁_in, hr₁_R2, hr₁_6⟩,
      ⟨w, hwR, hw_u, fun a ha heq ↦ hw_NR (heq ▸ ha), hz₀_in_eq⟩⟩
  intro u huR hu_R2
  by_contra hne5
  have hu_ge6 : 6 ≤ outDegreeIn D R u + outDegreeIn D X u := by
    have h1 := minOutDegree_le_R_add_X hD huR
    change D.minOutDegree ≤ outDegreeIn D R u + outDegreeIn D X u at h1
    omega
  have hu_le5 : outDegreeIn D X u ≤ 5 := by
    rw [outDegreeIn_def]
    exact (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans (by omega)
  have hu_X4 : outDegreeIn D X u = 4 := by omega
  obtain ⟨z₀, hz₀X, hz₀_not, hz₀_X0, htourn, ⟨r₁, hr₁_in, hr₁_R2, hr₁_6⟩,
    ⟨w, hwR, hw_u, hr₁_ne_w_all, hz₀_in_eq⟩⟩ := hclaim u huR hu_R2 hu_X4
  have hr₁_X4 : outDegreeIn D X r₁ = 4 := by omega
  obtain ⟨z₁, hz₁X, hz₁_not, hz₁_X0, _, _, _⟩ := hclaim r₁ hr₁_in.2 hr₁_R2 hr₁_X4
  have hz₁_eq : z₁ = z₀ := by
    by_contra hne
    rcases htourn z₁ hz₁X z₀ hz₀X hne with h10 | h01
    · have : 1 ≤ outDegreeIn D X z₁ := by
        rw [outDegreeIn_def]
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨z₀, mem_outNeighborIn_iff.mpr ⟨h10, hz₀X⟩⟩
      omega
    · have : 1 ≤ outDegreeIn D X z₀ := by
        rw [outDegreeIn_def]
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨z₁, mem_outNeighborIn_iff.mpr ⟨h01, hz₁X⟩⟩
      omega
  have hr₁_not_z₀ : ¬ D.Adj r₁ z₀ := hz₁_eq ▸ hz₁_not
  have hr₁_ne_u : r₁ ≠ u := (hD.isLoopless.ne_of_adj hr₁_in.1).symm
  have hr₁_ne_w : r₁ ≠ w := hr₁_ne_w_all r₁ hr₁_in
  have hc_le : inDegreeFrom D R z₀ ≤ 3 + (if D.Adj w z₀ then 1 else 0) := by
    by_cases hwz₀ : D.Adj w z₀
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hwz₀ h)]
      have hsub : inNeighborFrom D R z₀ ⊆ R \ {u, r₁} := by
        intro x hx
        refine ⟨(mem_inNeighborFrom_iff.mp hx).1, ?_⟩
        rintro (rfl | rfl)
        · exact hz₀_not (mem_inNeighborFrom_iff.mp hx).2
        · exact hr₁_not_z₀ (mem_inNeighborFrom_iff.mp hx).2
      have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard R {u, r₁} (Set.toFinite _)
      rw [Set.inter_eq_right.mpr (Set.pair_subset huR hr₁_in.2),
        Set.ncard_pair hr₁_ne_u.symm, hRcard] at hp
      rw [inDegreeFrom_def]; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hwz₀)]
      have hsub : inNeighborFrom D R z₀ ⊆ R \ insert w {u, r₁} := by
        intro x hx
        refine ⟨(mem_inNeighborFrom_iff.mp hx).1, ?_⟩
        rintro (rfl | rfl | rfl)
        · exact hwz₀ (mem_inNeighborFrom_iff.mp hx).2
        · exact hz₀_not (mem_inNeighborFrom_iff.mp hx).2
        · exact hr₁_not_z₀ (mem_inNeighborFrom_iff.mp hx).2
      have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hw_not_ur : w ∉ ({u, r₁} : Set V) := by
        rintro (rfl | rfl); exacts [hw_u rfl, hr₁_ne_w rfl]
      have hcard3 : (insert w ({u, r₁} : Set V)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem hw_not_ur (Set.toFinite _), Set.ncard_pair hr₁_ne_u.symm]
      have hsub3 : insert w ({u, r₁} : Set V) ⊆ R := by
        rintro x (rfl | rfl | rfl); exacts [hwR, huR, hr₁_in.2]
      have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard R (insert w {u, r₁}) (Set.toFinite _)
      rw [Set.inter_eq_right.mpr hsub3, hcard3, hRcard] at hp
      rw [inDegreeFrom_def]; omega
  omega

end MinDegreeSixKTwoStepA

end Papers.arxiv_2405_17797
