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

public import Papers.arxiv_2405_17797.MinDegreeHelpers

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Minimum Out-Degree Six Analysis (`k = 1` Branch and Shared `E_X` Bounds)

This module proves shared degree-sum inequalities and settles the `min_{r ∈ R} d^+_R(r) = 1`
case (`not_minOutDegree_eq_six_of_exists_outDegreeIn_eq_one`) for `D.minOutDegree = 6` under
`¬ HasSeymourVertex D`, supporting `MinDegreeBound.lean`.

## Main declarations

- `one_le_outDegreeIn_R`, `minOutDegree_le_R_add_X`
- `sum_R_X_ext_ge_mul`, `sum_outDegreeIn_R_on_X_le`
- `contradiction_of_all_outDegreeIn_R_zero_six`
- `contradiction_of_EX_three_sumR_le_five`
- `not_minOutDegree_eq_six_of_exists_outDegreeIn_eq_one`
-/

public section

open Digraph Finset Function

namespace Papers.arxiv_2405_17797

section MinDegreeSixKOne

variable {V : Type*}

/-- Under `¬ HasSeymourVertex D` and `D.outDegree v = D.minOutDegree`, every `r ∈ N^+(v)` has
positive restricted out-degree inside `N^+(v)`. -/
lemma one_le_outDegreeIn_R [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hno : ¬ HasSeymourVertex D) {v r : V} (hv : D.outDegree v = D.minOutDegree)
    (hr : r ∈ D.outNeighborSet v) :
    1 ≤ outDegreeIn D (D.outNeighborSet v) r := by
  classical
  by_contra h0
  have heq : outDegreeIn D (D.outNeighborSet v) r = 0 := by omega
  have hsink : (D.induce (D.outNeighborSet v)).outDegree ⟨r, hr⟩ = 0 := by
    rwa [outDegree_induce_eq_outDegreeIn]
  exact hno ⟨v, seymourVertex_of_outDegree_induce_eq_zero hD hv hsink⟩

/-- Every `r ∈ R` satisfies `D.minOutDegree ≤ d^+_R(r) + d^+_X(r)`. -/
lemma minOutDegree_le_R_add_X [Fintype V] {D : Digraph V} (hD : D.IsOriented) {v r : V}
    (hr : r ∈ D.outNeighborSet v) :
    D.minOutDegree ≤ outDegreeIn D (D.outNeighborSet v) r +
      outDegreeIn D (D.secondOutNeighborSet v) r := by
  have h1 := D.minOutDegree_le r
  have h2 := outDegree_eq_R_add_X_of_mem_R hD hr
  omega

/-- Each `z ∈ S` satisfies `extOutDegree D v z ≤ (unionExtOutSet D v S).ncard`. -/
lemma extOutDegree_le_unionExtOutSet [Finite V] {D : Digraph V} {v z : V} {S : Set V}
    (hz : z ∈ S) :
    extOutDegree D v z ≤ (unionExtOutSet D v S).ncard := by
  rw [extOutDegree_def]
  exact Set.ncard_le_ncard (fun _ hy ↦ mem_unionExtOutSet_iff.mpr ⟨z, hz, hy⟩) (Set.toFinite _)

/-- Sum of `extOutDegree D v z` over `z ∈ S` is at most `S.ncard * (unionExtOutSet D v S).ncard`. -/
lemma sum_extOutDegree_le_mul_union [Fintype V] (D : Digraph V) (v : V) (S : Set V) :
    ∑ z ∈ toFinsetUniv S, extOutDegree D v z ≤ S.ncard * (unionExtOutSet D v S).ncard := by
  rw [← card_toFinsetUniv S, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun z hz ↦
    extOutDegree_le_unionExtOutSet (mem_toFinsetUniv.mp hz)

/-- Global sum lower bound relating `∑_{z ∈ X} d^+_R(z)`, `∑_{z ∈ X} d^+_X(z)`, and
`∑_{z ∈ X} e(z)`. -/
lemma sum_R_X_ext_ge_mul [Fintype V] {D : Digraph V} (hD : D.IsOriented) (v : V) :
    (D.secondOutNeighborSet v).ncard * D.minOutDegree ≤
      (∑ z ∈ toFinsetUniv (D.secondOutNeighborSet v), outDegreeIn D (D.outNeighborSet v) z) +
      (∑ z ∈ toFinsetUniv (D.secondOutNeighborSet v),
        outDegreeIn D (D.secondOutNeighborSet v) z) +
      (∑ z ∈ toFinsetUniv (D.secondOutNeighborSet v), extOutDegree D v z) := by
  let R := D.outNeighborSet v
  let X := D.secondOutNeighborSet v
  have hle : ∑ _z ∈ toFinsetUniv X, D.minOutDegree ≤ ∑ z ∈ toFinsetUniv X, D.outDegree z :=
    Finset.sum_le_sum fun z _ ↦ D.minOutDegree_le z
  rw [Finset.sum_const, smul_eq_mul, card_toFinsetUniv] at hle
  have heq : ∑ z ∈ toFinsetUniv X, D.outDegree z =
      (∑ z ∈ toFinsetUniv X, outDegreeIn D R z) +
      (∑ z ∈ toFinsetUniv X, outDegreeIn D X z) +
      (∑ z ∈ toFinsetUniv X, extOutDegree D v z) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ outDegree_eq_sum_three hD v z
  dsimp only [R, X] at hle heq
  omega

/-- Upper bound on `∑_{z ∈ X} d^+_R(z)` in terms of `∑_{r ∈ R} d^+_R(r)`. -/
lemma sum_outDegreeIn_R_on_X_le [Fintype V] {D : Digraph V} (hD : D.IsOriented) {v : V}
    (hv : D.outDegree v = D.minOutDegree) :
    (∑ z ∈ toFinsetUniv (D.secondOutNeighborSet v), outDegreeIn D (D.outNeighborSet v) z) +
      D.minOutDegree * D.minOutDegree ≤
      D.minOutDegree * (D.secondOutNeighborSet v).ncard +
        ∑ r ∈ toFinsetUniv (D.outNeighborSet v), outDegreeIn D (D.outNeighborSet v) r := by
  let R := D.outNeighborSet v
  let X := D.secondOutNeighborSet v
  have hRcard : R.ncard = D.minOutDegree := by rw [← D.outDegree_def, hv]
  have hcompl := sum_outDegreeIn_compl_le_mul hD R X
  rw [hRcard] at hcompl
  have hsumR : D.minOutDegree * D.minOutDegree ≤
      (∑ r ∈ toFinsetUniv R, outDegreeIn D R r) +
      (∑ r ∈ toFinsetUniv R, outDegreeIn D X r) := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∑ _r ∈ toFinsetUniv R, D.minOutDegree ≤
        ∑ r ∈ toFinsetUniv R, (outDegreeIn D R r + outDegreeIn D X r) :=
      Finset.sum_le_sum fun r hr ↦ minOutDegree_le_R_add_X hD (mem_toFinsetUniv.mp hr)
    rwa [Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hRcard] at h1
  dsimp only [R, X] at hcompl hsumR
  omega

/-- If `outNeighborIn D R r` has size `1`, it is a singleton `{r₁}` with `r₁ ∈ R`. -/
lemma exists_eq_singleton_of_outDegreeIn_eq_one [Fintype V] {D : Digraph V} {R : Set V} {r : V}
    (h1 : outDegreeIn D R r = 1) :
    ∃ r₁ ∈ R, outNeighborIn D R r = {r₁} := by
  rw [outDegreeIn_def, Set.ncard_eq_one] at h1
  obtain ⟨r₁, hr₁⟩ := h1
  have hmem : r₁ ∈ outNeighborIn D R r := hr₁ ▸ Set.mem_singleton r₁
  exact ⟨r₁, hmem.2, hr₁⟩

/-- If `outDegreeIn D X r = X.ncard`, then `outNeighborIn D X r = X` and
`inDegreeFrom D X r = 0`. -/
lemma outNeighborIn_eq_and_inDegreeFrom_zero [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {X : Set V} {r : V} (heq : outDegreeIn D X r = X.ncard) :
    outNeighborIn D X r = X ∧ inDegreeFrom D X r = 0 := by
  have hsub : outNeighborIn D X r ⊆ X := fun _ h ↦ h.2
  have hset : outNeighborIn D X r = X :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [← outDegreeIn_def, heq]) (Set.toFinite X)
  have hin := outDegreeIn_add_inDegreeFrom_le hD X r
  exact ⟨hset, by omega⟩

/-- Helper when `extOutDegree D v z = k = EX.ncard` on `X`: every `z ∈ X` has `extOutSet D v z = EX`
and every `y ∈ EX` has `inDegreeFrom D X y = X.ncard`. -/
private lemma extOutSet_eq_and_inDegreeFrom_eq [Fintype V] {D : Digraph V} {v : V} {k : ℕ}
    (hEX : (unionExtOutSet D v (D.secondOutNeighborSet v)).ncard = k)
    (hsum : ∑ z ∈ toFinsetUniv (D.secondOutNeighborSet v), extOutDegree D v z =
      (D.secondOutNeighborSet v).ncard * k) :
    (∀ z ∈ D.secondOutNeighborSet v, extOutDegree D v z = k ∧
      extOutSet D v z = unionExtOutSet D v (D.secondOutNeighborSet v)) ∧
      ∀ y ∈ unionExtOutSet D v (D.secondOutNeighborSet v),
        inDegreeFrom D (D.secondOutNeighborSet v) y = (D.secondOutNeighborSet v).ncard := by
  set X := D.secondOutNeighborSet v
  set EX := unionExtOutSet D v X
  have hext_each : ∀ z ∈ X, extOutDegree D v z = k ∧ extOutSet D v z = EX := by
    intro z hz
    have hzF : z ∈ toFinsetUniv X := mem_toFinsetUniv.mpr hz
    have hle_all : ∀ w ∈ toFinsetUniv X, extOutDegree D v w ≤ k := fun w hw ↦
      (extOutDegree_le_unionExtOutSet (mem_toFinsetUniv.mp hw)).trans (le_of_eq hEX)
    have heqk : extOutDegree D v z = k := by
      by_contra hne
      have hlt : extOutDegree D v z < k := by have := hle_all z hzF; omega
      have hlt_sum : ∑ w ∈ toFinsetUniv X, extOutDegree D v w < ∑ _w ∈ toFinsetUniv X, k :=
        Finset.sum_lt_sum hle_all ⟨z, hzF, hlt⟩
      rw [Finset.sum_const, smul_eq_mul, card_toFinsetUniv] at hlt_sum
      omega
    refine ⟨heqk, Set.eq_of_subset_of_ncard_le
      (fun _ hy ↦ mem_unionExtOutSet_iff.mpr ⟨z, hz, hy⟩) ?_ (Set.toFinite EX)⟩
    rw [← extOutDegree_def D v z]; omega
  refine ⟨hext_each, fun y hyEX ↦ ?_⟩
  have heqX : inNeighborFrom D X y = X := by
    ext z
    simp only [mem_inNeighborFrom_iff]
    exact ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, (mem_extOutSet_iff.mp ((hext_each z hz).2.symm ▸ hyEX)).1⟩⟩
  rw [inDegreeFrom_def, heqX]

/-- When `X.ncard = 5`, `2 * ∑ z ∈ toFinsetUniv X, outDegreeIn D X z ≤ 20`. -/
private lemma two_mul_sum_X_le_twenty [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {X : Set V} (hXcard : X.ncard = 5) :
    2 * ∑ z ∈ toFinsetUniv X, outDegreeIn D X z ≤ 20 := by
  have h := two_mul_sum_outDegreeIn_le hD X; rw [hXcard] at h; omega

/-- Contradiction when `D.minOutDegree = 6`, `|X| = 5`, `|E_X| ≤ 4`, and every `z ∈ X` has
`d^+_R(z) = 0`. -/
lemma contradiction_of_all_outDegreeIn_R_zero_six [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hno : ¬ HasSeymourVertex D) {v : V} (hδ : D.minOutDegree = 6)
    (hXcard : (D.secondOutNeighborSet v).ncard = 5)
    (hEX_le : (unionExtOutSet D v (D.secondOutNeighborSet v)).ncard ≤ 4)
    (hzR0 : ∀ z ∈ D.secondOutNeighborSet v, outDegreeIn D (D.outNeighborSet v) z = 0) :
    False := by
  have hsum_tot := sum_R_X_ext_ge_mul hD v
  set R := D.outNeighborSet v
  set X := D.secondOutNeighborSet v
  set EX := unionExtOutSet D v X
  have hext_ub : ∑ z ∈ toFinsetUniv X, extOutDegree D v z ≤ X.ncard * EX.ncard :=
    sum_extOutDegree_le_mul_union D v X
  have hsumR0 : ∑ z ∈ toFinsetUniv X, outDegreeIn D R z = 0 :=
    Finset.sum_eq_zero fun z hz ↦ hzR0 z (mem_toFinsetUniv.mp hz)
  have hsumX_le : 2 * ∑ z ∈ toFinsetUniv X, outDegreeIn D X z ≤ 20 :=
    two_mul_sum_X_le_twenty hD hXcard
  rw [hXcard, hδ, hsumR0, zero_add] at hsum_tot
  rw [hXcard] at hext_ub
  have hEX_eq : EX.ncard = 4 := by omega
  have hsumX_eq : ∑ z ∈ toFinsetUniv X, outDegreeIn D X z = 10 := by omega
  have hsumE_eq : ∑ z ∈ toFinsetUniv X, extOutDegree D v z = X.ncard * 4 := by
    rw [hXcard]; omega
  have hpair := extOutSet_eq_and_inDegreeFrom_eq (D := D) (v := v) (k := 4) hEX_eq hsumE_eq
  have hext_each : ∀ z ∈ X, extOutDegree D v z = 4 ∧ extOutSet D v z = EX := hpair.1
  have hin_each : ∀ y ∈ EX, inDegreeFrom D X y = X.ncard := hpair.2
  have hdX_ge2 : ∀ z ∈ X, 2 ≤ outDegreeIn D X z := by
    intro z hz
    have h1 := D.minOutDegree_le z
    have h2 : D.outDegree z = outDegreeIn D R z + outDegreeIn D X z + extOutDegree D v z :=
      outDegree_eq_sum_three hD v z
    rw [hzR0 z hz, (hext_each z hz).1] at h2
    omega
  have hdX_eq2 : ∀ z ∈ X, outDegreeIn D X z = 2 := by
    intro z hz
    by_contra hne
    have hgt : 2 < outDegreeIn D X z := by have := hdX_ge2 z hz; omega
    have hlt_sum : ∑ _w ∈ toFinsetUniv X, 2 < ∑ w ∈ toFinsetUniv X, outDegreeIn D X w :=
      Finset.sum_lt_sum (fun w hw ↦ hdX_ge2 w (mem_toFinsetUniv.mp hw))
        ⟨z, mem_toFinsetUniv.mpr hz, hgt⟩
    rw [Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hXcard] at hlt_sum
    omega
  obtain ⟨y, hyEX, hymin⟩ := exists_min_outDegreeIn D
    ((Set.ncard_pos (Set.toFinite EX)).mp (by omega))
  have hy_degEX : outDegreeIn D EX y ≤ 1 := by
    have h2 := two_mul_sum_outDegreeIn_le hD EX
    have hle_s : EX.ncard * outDegreeIn D EX y ≤ ∑ u ∈ toFinsetUniv EX, outDegreeIn D EX u := by
      rw [← card_toFinsetUniv, ← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun u hu ↦ hymin u (mem_toFinsetUniv.mp hu)
    rw [hEX_eq] at h2 hle_s; omega
  obtain ⟨z₀, hz₀⟩ : X.Nonempty := (Set.ncard_pos (Set.toFinite X)).mp (by omega)
  have hy_z₀ : y ∈ extOutSet D v z₀ := (hext_each z₀ hz₀).2 ▸ hyEX
  have hz₀_y : D.Adj z₀ y := (mem_extOutSet_iff.mp hy_z₀).1
  obtain ⟨z₁, hz₁, hz₁_b⟩ := exists_adj_R2_bound hD (R := X) (r := z₀)
    (by rw [hdX_eq2 z₀ hz₀]; omega)
  have hqX : 2 ≤ (secondLayerIn D X z₀).ncard := by
    rw [hdX_eq2 z₀ hz₀, hdX_eq2 z₁ hz₁.2] at hz₁_b; omega
  have hm : (secondLayerIn D X z₀).ncard + D.minOutDegree + inDegreeFrom D X y + 1 ≤
      X.ncard + outDegreeIn D EX y + 2 * outDegreeIn D R z₀ + outDegreeIn D X z₀ +
        extOutDegree D v z₀ := master_bound_y_in_ext hD hno hz₀ hz₀_y
  rw [hδ, hin_each y hyEX, hXcard, hzR0 z₀ hz₀, hdX_eq2 z₀ hz₀, (hext_each z₀ hz₀).1] at hm
  omega

/-- Contradiction for `D.minOutDegree = 6`, `|X| = 5`, `|E_X| = 3`, when
`∑_{z ∈ X} d^+_R(z) ≤ 5`. -/
lemma contradiction_of_EX_three_sumR_le_five [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hno : ¬ HasSeymourVertex D) {v : V} (hδ : D.minOutDegree = 6)
    (hXcard : (D.secondOutNeighborSet v).ncard = 5)
    (hEX_eq : (unionExtOutSet D v (D.secondOutNeighborSet v)).ncard = 3)
    (hsumR_le : ∑ z ∈ toFinsetUniv (D.secondOutNeighborSet v),
      outDegreeIn D (D.outNeighborSet v) z ≤ 5) :
    False := by
  classical
  set X := D.secondOutNeighborSet v
  set R := D.outNeighborSet v
  set EX := unionExtOutSet D v X
  have hsumX_le : 2 * ∑ z ∈ toFinsetUniv X, outDegreeIn D X z ≤ 20 :=
    two_mul_sum_X_le_twenty hD hXcard
  have hsum_tot : X.ncard * D.minOutDegree ≤
      (∑ z ∈ toFinsetUniv X, outDegreeIn D R z) + (∑ z ∈ toFinsetUniv X, outDegreeIn D X z) +
        (∑ z ∈ toFinsetUniv X, extOutDegree D v z) := sum_R_X_ext_ge_mul hD v
  have hext_ub : ∑ z ∈ toFinsetUniv X, extOutDegree D v z ≤ X.ncard * EX.ncard :=
    sum_extOutDegree_le_mul_union D v X
  rw [hXcard, hδ] at hsum_tot
  rw [hXcard, hEX_eq] at hext_ub
  have hsumR_eq : ∑ z ∈ toFinsetUniv X, outDegreeIn D R z = 5 := by omega
  have hsumX_eq : ∑ z ∈ toFinsetUniv X, outDegreeIn D X z = 10 := by omega
  have htourn : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → D.Adj a b ∨ D.Adj b a :=
    tournament_of_two_mul_sum_outDegreeIn_eq hD (by rw [hsumX_eq, hXcard])
  have hsumE_eq : ∑ z ∈ toFinsetUniv X, extOutDegree D v z = X.ncard * 3 := by
    rw [hXcard]; omega
  have hpair := extOutSet_eq_and_inDegreeFrom_eq (D := D) (v := v) (k := 3) hEX_eq hsumE_eq
  have hext_each : ∀ z ∈ X, extOutDegree D v z = 3 ∧ extOutSet D v z = EX := hpair.1
  have hin_each : ∀ y ∈ EX, inDegreeFrom D X y = X.ncard := hpair.2
  have hd_sum_ge3 : ∀ z ∈ X, 3 ≤ outDegreeIn D R z + outDegreeIn D X z := by
    intro z hz
    have h1 := D.minOutDegree_le z
    have h2 : D.outDegree z = outDegreeIn D R z + outDegreeIn D X z + extOutDegree D v z :=
      outDegree_eq_sum_three hD v z
    rw [hδ] at h1; rw [(hext_each z hz).1] at h2; omega
  obtain ⟨y, hyEX, hymin⟩ := exists_min_outDegreeIn D
    ((Set.ncard_pos (Set.toFinite EX)).mp (by omega))
  have hy_degEX : outDegreeIn D EX y ≤ 1 := by
    have h2 := two_mul_sum_outDegreeIn_le hD EX
    have hle_s : EX.ncard * outDegreeIn D EX y ≤ ∑ u ∈ toFinsetUniv EX, outDegreeIn D EX u := by
      rw [← card_toFinsetUniv, ← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun u hu ↦ hymin u (mem_toFinsetUniv.mp hu)
    rw [hEX_eq] at h2 hle_s; omega
  have hm_each : ∀ z ∈ X, (secondLayerIn D X z).ncard + 3 ≤
      2 * outDegreeIn D R z + outDegreeIn D X z := by
    intro z hz
    have hy_z : y ∈ extOutSet D v z := (hext_each z hz).2 ▸ hyEX
    have hzy : D.Adj z y := (mem_extOutSet_iff.mp hy_z).1
    have hm : (secondLayerIn D X z).ncard + D.minOutDegree + inDegreeFrom D X y + 1 ≤
        X.ncard + outDegreeIn D EX y + 2 * outDegreeIn D R z + outDegreeIn D X z +
          extOutDegree D v z := master_bound_y_in_ext hD hno hz hzy
    rw [hδ, hin_each y hyEX, hXcard, (hext_each z hz).1] at hm
    omega
  by_cases hex4 : ∃ t ∈ X, 4 ≤ outDegreeIn D X t
  · obtain ⟨t, htX, ht4⟩ := hex4
    set F := toFinsetUniv X
    have htF : t ∈ F := mem_toFinsetUniv.mpr htX
    have hcard_er : #(F.erase t) = 4 := by
      rw [Finset.card_erase_of_mem htF, card_toFinsetUniv, hXcard]
    have hR_er : ∑ z ∈ F.erase t, outDegreeIn D R z ≤ 5 := by
      have h := Finset.add_sum_erase F (fun z ↦ outDegreeIn D R z) htF
      rw [hsumR_eq] at h; omega
    have hX_er : ∑ z ∈ F.erase t, outDegreeIn D X z ≤ 6 := by
      have h := Finset.add_sum_erase F (fun z ↦ outDegreeIn D X z) htF
      rw [hsumX_eq] at h; omega
    have hsum_er : ∑ _z ∈ F.erase t, 3 ≤
        ∑ z ∈ F.erase t, (outDegreeIn D R z + outDegreeIn D X z) :=
      Finset.sum_le_sum fun z hz ↦
        hd_sum_ge3 z (mem_toFinsetUniv.mp (Finset.mem_of_mem_erase hz))
    rw [Finset.sum_const, smul_eq_mul, hcard_er, Finset.sum_add_distrib] at hsum_er
    omega
  · push Not at hex4
    have hdR_ge1 : ∀ z ∈ X, 1 ≤ outDegreeIn D R z := by
      intro z hz
      have hle3 : outDegreeIn D X z ≤ 3 := by have := hex4 z hz; omega
      by_cases hdX2 : outDegreeIn D X z ≤ 2
      · have := hd_sum_ge3 z hz; omega
      · have hdX3 : outDegreeIn D X z = 3 := by omega
        have hin_z : (inNeighborFrom D X z).ncard = 1 := by
          rw [← inDegreeFrom_def]
          have h := outDegreeIn_add_inDegreeFrom_eq_of_tournament hD htourn hz
          omega
        obtain ⟨w, hw_eq⟩ := Set.ncard_eq_one.mp hin_z
        have hw_mem : w ∈ inNeighborFrom D X z := hw_eq ▸ Set.mem_singleton w
        have hwX : w ∈ X := (mem_inNeighborFrom_iff.mp hw_mem).1
        have hwz : D.Adj w z := (mem_inNeighborFrom_iff.mp hw_mem).2
        have hin_w : 1 ≤ inDegreeFrom D X w := by
          have h1 := outDegreeIn_add_inDegreeFrom_eq_of_tournament hD htourn hwX
          have h2 : outDegreeIn D X w ≤ 3 := by have := hex4 w hwX; omega
          omega
        obtain ⟨u, hu_mem⟩ : (inNeighborFrom D X w).Nonempty :=
          (Set.ncard_pos (Set.toFinite _)).mp (by rw [← inDegreeFrom_def]; omega)
        have huX : u ∈ X := (mem_inNeighborFrom_iff.mp hu_mem).1
        have huw : D.Adj u w := (mem_inNeighborFrom_iff.mp hu_mem).2
        have huz_ne : z ≠ u := by
          rintro rfl
          exact hD hwz huw
        have hzu : D.Adj z u := by
          rcases htourn z hz u huX huz_ne with hzu | huz
          · exact hzu
          · exfalso
            have hu_in_z : u ∈ inNeighborFrom D X z := mem_inNeighborFrom_iff.mpr ⟨huX, huz⟩
            have hu_eq_w : u = w := Set.mem_singleton_iff.mp (hw_eq ▸ hu_in_z)
            exact hD.isLoopless.not_adj_self w (hu_eq_w ▸ huw)
        have hw_in_X2 : w ∈ secondLayerIn D X z :=
          mem_secondLayerIn_iff.mpr ⟨hwX, hD.isLoopless.ne_of_adj hwz, hD hwz, u, ⟨hzu, huX⟩, huw⟩
        have hqX_pos : 1 ≤ (secondLayerIn D X z).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hw_in_X2⟩
        have hm := hm_each z hz
        omega
    have hdR_eq1 : ∀ z ∈ X, outDegreeIn D R z = 1 := by
      intro z hz
      by_contra hne
      have hgt : 1 < outDegreeIn D R z := by have := hdR_ge1 z hz; omega
      have hlt_s : ∑ _w ∈ toFinsetUniv X, 1 < ∑ w ∈ toFinsetUniv X, outDegreeIn D R w :=
        Finset.sum_lt_sum (fun w hw ↦ hdR_ge1 w (mem_toFinsetUniv.mp hw))
          ⟨z, mem_toFinsetUniv.mpr hz, hgt⟩
      rw [Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hXcard] at hlt_s
      omega
    have hdX_ge2 : ∀ z ∈ X, 2 ≤ outDegreeIn D X z := by
      intro z hz
      have h1 := hd_sum_ge3 z hz
      have h2 := hdR_eq1 z hz
      omega
    have hdX_eq2 : ∀ z ∈ X, outDegreeIn D X z = 2 := by
      intro z hz
      by_contra hne
      have hgt : 2 < outDegreeIn D X z := by have := hdX_ge2 z hz; omega
      have hlt_s : ∑ _w ∈ toFinsetUniv X, 2 < ∑ w ∈ toFinsetUniv X, outDegreeIn D X w :=
        Finset.sum_lt_sum (fun w hw ↦ hdX_ge2 w (mem_toFinsetUniv.mp hw))
          ⟨z, mem_toFinsetUniv.mpr hz, hgt⟩
      rw [Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hXcard] at hlt_s
      omega
    obtain ⟨z₀, hz₀⟩ : X.Nonempty := (Set.ncard_pos (Set.toFinite X)).mp (by omega)
    obtain ⟨z₁, hz₁, hz₁_b⟩ := exists_adj_R2_bound hD (R := X) (r := z₀)
      (by rw [hdX_eq2 z₀ hz₀]; omega)
    have hqX2 : 2 ≤ (secondLayerIn D X z₀).ncard := by
      rw [hdX_eq2 z₀ hz₀, hdX_eq2 z₁ hz₁.2] at hz₁_b; omega
    have hm₀ := hm_each z₀ hz₀
    rw [hdR_eq1 z₀ hz₀, hdX_eq2 z₀ hz₀] at hm₀
    omega

/-- Auxiliary bound on `∑_{u ∈ S} inDegreeFrom D X u` when `inDegreeFrom D X w = 0` outside `S`. -/
private lemma sum_outDegreeIn_R_eq_sum_sub [Fintype V] {D : Digraph V} {X R S : Set V}
    (hS : S ⊆ R) (hzero : ∀ w ∈ R, w ∉ S → inDegreeFrom D X w = 0) :
    ∑ z ∈ toFinsetUniv X, outDegreeIn D R z = ∑ u ∈ toFinsetUniv S, inDegreeFrom D X u := by
  classical
  rw [sum_outDegreeIn_eq_sum_inDegreeFrom]
  symm
  refine Finset.sum_subset (fun u hu ↦ mem_toFinsetUniv.mpr (hS (mem_toFinsetUniv.mp hu))) ?_
  intro w hwR hwS
  exact hzero w (mem_toFinsetUniv.mp hwR) fun h ↦ hwS (mem_toFinsetUniv.mpr h)

/-- Helper showing `inDegreeFrom D X w = 0` when `w ∉ {r₀, r₁} ∪ secondLayerIn D R r₀ ∪
reachBackR D v r₀` and `outNeighborIn D X r₀ = X`. -/
private lemma inDegreeFrom_eq_zero_of_not_reachBack {D : Digraph V} {v r₀ r₁ w : V}
    (hwR : w ∈ D.outNeighborSet v) (hw0 : w ≠ r₀) (hw1 : w ≠ r₁)
    (hr₀_N : outNeighborIn D (D.outNeighborSet v) r₀ = {r₁})
    (hr₀_setX : outNeighborIn D (D.secondOutNeighborSet v) r₀ = D.secondOutNeighborSet v)
    (hw_not2 : w ∉ secondLayerIn D (D.outNeighborSet v) r₀)
    (hw_not_rb : w ∉ reachBackR D v r₀) :
    inDegreeFrom D (D.secondOutNeighborSet v) w = 0 := by
  have hemp : inNeighborFrom D (D.secondOutNeighborSet v) w = ∅ := by
    ext z
    simp only [mem_inNeighborFrom_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hzX hzw
    have hnot_r₀w : ¬ D.Adj r₀ w := fun hadj ↦
      hw1 (Set.mem_singleton_iff.mp (hr₀_N ▸ ⟨hadj, hwR⟩))
    exact hw_not_rb (mem_reachBackR_iff.mpr
      ⟨hwR, hw0, hnot_r₀w, hw_not2, z, hr₀_setX.symm ▸ hzX, hzw⟩)
  rw [inDegreeFrom_def, hemp, Set.ncard_empty]

/-- Settles the `k = 1` branch (`∃ r₀ ∈ R, outDegreeIn D R r₀ = 1`) for `D.minOutDegree = 6`. -/
lemma not_minOutDegree_eq_six_of_exists_outDegreeIn_eq_one [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) (hno : ¬ HasSeymourVertex D) {v r₀ : V}
    (hv : D.outDegree v = D.minOutDegree) (hδ : D.minOutDegree = 6)
    (hr₀ : r₀ ∈ D.outNeighborSet v) (hr₀_deg : outDegreeIn D (D.outNeighborSet v) r₀ = 1) :
    False := by
  classical
  have hsumRX_ub := sum_outDegreeIn_R_on_X_le hD hv
  have hsum_tot := sum_R_X_ext_ge_mul hD v
  set R := D.outNeighborSet v
  set X := D.secondOutNeighborSet v
  set EX := unionExtOutSet D v X
  have hext_ub : ∑ z ∈ toFinsetUniv X, extOutDegree D v z ≤ X.ncard * EX.ncard :=
    sum_extOutDegree_le_mul_union D v X
  have hRcard : R.ncard = 6 := by rw [← D.outDegree_def, hv, hδ]
  have hv_not : ¬ D.IsSeymourVertex v := fun h ↦ hno ⟨v, h⟩
  have hX_le5 : X.ncard ≤ 5 := by
    have hXdef : D.secondOutDegree v = X.ncard := D.secondOutDegree_def v
    rw [Digraph.isSeymourVertex_iff, hv, hXdef, hδ] at hv_not; omega
  have hr₀_X_ge5 : 5 ≤ outDegreeIn D X r₀ := by
    have h : D.minOutDegree ≤ outDegreeIn D R r₀ + outDegreeIn D X r₀ :=
      minOutDegree_le_R_add_X hD hr₀
    omega
  have hr₀_X_le : outDegreeIn D X r₀ ≤ X.ncard := by
    rw [outDegreeIn_def]
    exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
  have hXcard : X.ncard = 5 := by omega
  have hr₀_X_eq5 : outDegreeIn D X r₀ = 5 := by omega
  obtain ⟨hr₀_setX, hr₀_in0⟩ := outNeighborIn_eq_and_inDegreeFrom_zero hD
    (hr₀_X_eq5.trans hXcard.symm)
  obtain ⟨r₁, hr₁R, hr₀_N⟩ := exists_eq_singleton_of_outDegreeIn_eq_one hr₀_deg
  have hr₂_eq : secondLayerIn D R r₀ = outNeighborIn D R r₁ :=
    secondLayerIn_eq_of_outNeighborIn_singleton hD hr₀_N
  set q := outDegreeIn D R r₁
  have hq_ge1 : 1 ≤ q := one_le_outDegreeIn_R hD hno hv hr₁R
  have hq_eq : (secondLayerIn D R r₀).ncard = q := by rw [hr₂_eq, ← outDegreeIn_def]
  have hm₀ : (secondLayerIn D R r₀).ncard + (reachBackR D v r₀).ncard +
      (secondLayerX D v r₀).ncard + (unionExtOutSet D v (outNeighborIn D X r₀)).ncard + 1 ≤
      outDegreeIn D R r₀ + outDegreeIn D X r₀ := master_bound_R hD hno hr₀
  rw [hq_eq, hr₀_setX, hr₀_deg, hr₀_X_eq5] at hm₀
  change q + (reachBackR D v r₀).ncard + (secondLayerX D v r₀).ncard + EX.ncard + 1 ≤ 1 + 5 at hm₀
  have hsumR_2 : 2 * ∑ r ∈ toFinsetUniv R, outDegreeIn D R r ≤ 30 := by
    have h := two_mul_sum_outDegreeIn_le hD R; rw [hRcard] at h; omega
  have hsumX_2 : 2 * ∑ z ∈ toFinsetUniv X, outDegreeIn D X z ≤ 20 := by
    have h := two_mul_sum_outDegreeIn_le hD X; rw [hXcard] at h; omega
  rw [hδ, hXcard] at hsumRX_ub hsum_tot
  rw [hXcard] at hext_ub
  rcases (show EX.ncard = 4 ∨ EX.ncard = 3 by omega) with hEX4 | hEX3
  · -- Subcase `EX.ncard = 4`: forces `q = 1` and `(reachBackR D v r₀).ncard = 0`.
    have hq1 : q = 1 := by omega
    have hreach0 : reachBackR D v r₀ = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    have hr₁_X_eq5 : outDegreeIn D X r₁ = 5 := by
      have h1 : D.minOutDegree ≤ q + outDegreeIn D X r₁ := minOutDegree_le_R_add_X hD hr₁R
      have h2 : outDegreeIn D X r₁ ≤ X.ncard := by
        rw [outDegreeIn_def]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
      omega
    obtain ⟨hr₁_setX, hr₁_in0⟩ := outNeighborIn_eq_and_inDegreeFrom_zero hD
      (hr₁_X_eq5.trans hXcard.symm)
    obtain ⟨r₂, hr₂R, hr₁_N⟩ := exists_eq_singleton_of_outDegreeIn_eq_one hq1
    have hr₁_2_eq : secondLayerIn D R r₁ = outNeighborIn D R r₂ :=
      secondLayerIn_eq_of_outNeighborIn_singleton hD hr₁_N
    have hm₁ : (secondLayerIn D R r₁).ncard + (reachBackR D v r₁).ncard +
        (secondLayerX D v r₁).ncard + (unionExtOutSet D v (outNeighborIn D X r₁)).ncard + 1 ≤
        q + outDegreeIn D X r₁ := master_bound_R hD hno hr₁R
    rw [hr₁_2_eq, ← outDegreeIn_def, hr₁_setX, hq1, hr₁_X_eq5] at hm₁
    change outDegreeIn D R r₂ + (reachBackR D v r₁).ncard + (secondLayerX D v r₁).ncard +
      EX.ncard + 1 ≤ 1 + 5 at hm₁
    have hr₂_ge1 : 1 ≤ outDegreeIn D R r₂ := one_le_outDegreeIn_R hD hno hv hr₂R
    have hr₂_deg1 : outDegreeIn D R r₂ = 1 := by omega
    have hr₂_X_eq5 : outDegreeIn D X r₂ = 5 := by
      have h1 : D.minOutDegree ≤ outDegreeIn D R r₂ + outDegreeIn D X r₂ :=
        minOutDegree_le_R_add_X hD hr₂R
      have h2 : outDegreeIn D X r₂ ≤ X.ncard := by
        rw [outDegreeIn_def]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
      omega
    obtain ⟨_, hr₂_in0⟩ := outNeighborIn_eq_and_inDegreeFrom_zero hD
      (hr₂_X_eq5.trans hXcard.symm)
    have hinR_all0 : ∀ w ∈ R, inDegreeFrom D X w = 0 := by
      intro w hwR
      by_cases hw0 : w = r₀
      · exact hw0 ▸ hr₀_in0
      by_cases hw1 : w = r₁
      · exact hw1 ▸ hr₁_in0
      by_cases hw2 : w = r₂
      · exact hw2 ▸ hr₂_in0
      refine inDegreeFrom_eq_zero_of_not_reachBack hwR hw0 hw1 hr₀_N hr₀_setX
        (fun hm ↦ hw2 (Set.mem_singleton_iff.mp (hr₁_N ▸ hr₂_eq ▸ hm)))
        (fun hm ↦ Set.notMem_empty w (hreach0 ▸ hm))
    have hzR0 : ∀ z ∈ X, outDegreeIn D R z = 0 := by
      have hsum0 : ∑ z ∈ toFinsetUniv X, outDegreeIn D R z = 0 := by
        rw [sum_outDegreeIn_eq_sum_inDegreeFrom]
        exact Finset.sum_eq_zero fun w hw ↦ hinR_all0 w (mem_toFinsetUniv.mp hw)
      intro z hz
      exact (Finset.sum_eq_zero_iff.mp hsum0) z (mem_toFinsetUniv.mpr hz)
    have hEX_le4 : (unionExtOutSet D v (D.secondOutNeighborSet v)).ncard ≤ 4 := by
      change EX.ncard ≤ 4; omega
    exact contradiction_of_all_outDegreeIn_R_zero_six hD hno hδ hXcard hEX_le4 hzR0
  · -- Subcase `EX.ncard = 3`: `q + (reachBackR D v r₀).ncard ≤ 2` and `q ≥ 1`.
    have hqr_le2 : q + (reachBackR D v r₀).ncard ≤ 2 := by omega
    have hin_le_sub : ∀ u ∈ R, inDegreeFrom D X u ≤ outDegreeIn D R u - 1 := by
      intro u huR
      have h1 : D.minOutDegree ≤ outDegreeIn D R u + outDegreeIn D X u :=
        minOutDegree_le_R_add_X hD huR
      have h2 := outDegreeIn_add_inDegreeFrom_le hD X u
      omega
    rcases (show (q = 1 ∧ (reachBackR D v r₀).ncard = 0) ∨
        (q = 1 ∧ (reachBackR D v r₀).ncard = 1) ∨
        (q = 2 ∧ (reachBackR D v r₀).ncard = 0) by omega) with
      ⟨hq1, hrb0⟩ | ⟨hq1, hrb1⟩ | ⟨hq2, hrb0⟩
    · have hreach0 : reachBackR D v r₀ = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp hrb0
      have hr₁_X_eq5 : outDegreeIn D X r₁ = 5 := by
        have h1 : D.minOutDegree ≤ q + outDegreeIn D X r₁ := minOutDegree_le_R_add_X hD hr₁R
        have h2 : outDegreeIn D X r₁ ≤ X.ncard := by
          rw [outDegreeIn_def]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
        omega
      obtain ⟨_, hr₁_in0⟩ := outNeighborIn_eq_and_inDegreeFrom_zero hD
        (hr₁_X_eq5.trans hXcard.symm)
      obtain ⟨r₂, hr₂R, hr₁_N⟩ := exists_eq_singleton_of_outDegreeIn_eq_one hq1
      have hsumR_le5 : ∑ z ∈ toFinsetUniv X, outDegreeIn D R z ≤ 5 := by
        rw [sum_outDegreeIn_R_eq_sum_sub (Set.singleton_subset_iff.mpr hr₂R)]
        · have hsing : toFinsetUniv ({r₂} : Set V) = {r₂} := by ext x; simp
          rw [hsing, Finset.sum_singleton]
          have hle := hin_le_sub r₂ hr₂R
          have hdeg_le5 : outDegreeIn D R r₂ ≤ 5 := by
            have h := outDegreeIn_add_secondLayerIn_le_R hr₂R hD; omega
          omega
        · intro w hwR hw_ne
          have hw2 : w ≠ r₂ := fun h ↦ hw_ne (Set.mem_singleton_iff.mpr h)
          by_cases hw0 : w = r₀
          · exact hw0 ▸ hr₀_in0
          by_cases hw1 : w = r₁
          · exact hw1 ▸ hr₁_in0
          exact inDegreeFrom_eq_zero_of_not_reachBack hwR hw0 hw1 hr₀_N hr₀_setX
            (fun hm ↦ hw2 (Set.mem_singleton_iff.mp (hr₁_N ▸ hr₂_eq ▸ hm)))
            (fun hm ↦ Set.notMem_empty w (hreach0 ▸ hm))
      exact contradiction_of_EX_three_sumR_le_five hD hno hδ hXcard hEX3 hsumR_le5
    · obtain ⟨r₃, hr₃_eq⟩ := Set.ncard_eq_one.mp hrb1
      have hr₃_mem : r₃ ∈ reachBackR D v r₀ := hr₃_eq ▸ Set.mem_singleton r₃
      have hr₃R : r₃ ∈ R := (mem_reachBackR_iff.mp hr₃_mem).1
      have hr₁_X_eq5 : outDegreeIn D X r₁ = 5 := by
        have h1 : D.minOutDegree ≤ q + outDegreeIn D X r₁ := minOutDegree_le_R_add_X hD hr₁R
        have h2 : outDegreeIn D X r₁ ≤ X.ncard := by
          rw [outDegreeIn_def]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
        omega
      obtain ⟨hr₁_setX, hr₁_in0⟩ := outNeighborIn_eq_and_inDegreeFrom_zero hD
        (hr₁_X_eq5.trans hXcard.symm)
      obtain ⟨r₂, hr₂R, hr₁_N⟩ := exists_eq_singleton_of_outDegreeIn_eq_one hq1
      have hr₁_2_eq : secondLayerIn D R r₁ = outNeighborIn D R r₂ :=
        secondLayerIn_eq_of_outNeighborIn_singleton hD hr₁_N
      have hm₁ : (secondLayerIn D R r₁).ncard + (reachBackR D v r₁).ncard +
          (secondLayerX D v r₁).ncard + (unionExtOutSet D v (outNeighborIn D X r₁)).ncard + 1 ≤
          q + outDegreeIn D X r₁ := master_bound_R hD hno hr₁R
      rw [hr₁_2_eq, ← outDegreeIn_def, hr₁_setX, hq1, hr₁_X_eq5] at hm₁
      change outDegreeIn D R r₂ + (reachBackR D v r₁).ncard + (secondLayerX D v r₁).ncard +
        EX.ncard + 1 ≤ 1 + 5 at hm₁
      have hr₂_deg_le2 : outDegreeIn D R r₂ ≤ 2 := by omega
      have hsumR_le5 : ∑ z ∈ toFinsetUniv X, outDegreeIn D R z ≤ 5 := by
        rw [sum_outDegreeIn_R_eq_sum_sub (Set.pair_subset hr₂R hr₃R)]
        · have hne23 : r₂ ≠ r₃ := by
            rintro rfl
            exact (mem_reachBackR_iff.mp hr₃_mem).2.2.2.1
              (hr₂_eq.symm ▸ hr₁_N.symm ▸ Set.mem_singleton r₂)
          have hpair : toFinsetUniv ({r₂, r₃} : Set V) = {r₂, r₃} := by ext x; simp
          rw [hpair, Finset.sum_pair hne23]
          have hle2 := hin_le_sub r₂ hr₂R
          have hle3 := hin_le_sub r₃ hr₃R
          have hdeg3_le5 : outDegreeIn D R r₃ ≤ 5 := by
            have h := outDegreeIn_add_secondLayerIn_le_R hr₃R hD; omega
          omega
        · intro w hwR hw_not
          have hw2 : w ≠ r₂ := fun h ↦ hw_not (by simp [h])
          have hw3 : w ≠ r₃ := fun h ↦ hw_not (by simp [h])
          by_cases hw0 : w = r₀
          · exact hw0 ▸ hr₀_in0
          by_cases hw1 : w = r₁
          · exact hw1 ▸ hr₁_in0
          exact inDegreeFrom_eq_zero_of_not_reachBack hwR hw0 hw1 hr₀_N hr₀_setX
            (fun hm ↦ hw2 (Set.mem_singleton_iff.mp (hr₁_N ▸ hr₂_eq ▸ hm)))
            (fun hm ↦ hw3 (Set.mem_singleton_iff.mp (hr₃_eq ▸ hm)))
      exact contradiction_of_EX_three_sumR_le_five hD hno hδ hXcard hEX3 hsumR_le5
    · have hreach0 : reachBackR D v r₀ = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp hrb0
      have hq2_nc : (outNeighborIn D R r₁).ncard = 2 := by
        rw [← outDegreeIn_def D R r₁]; exact hq2
      obtain ⟨r₂, r₃, hne23, hr₁_N⟩ := Set.ncard_eq_two.mp hq2_nc
      have hr₂_mem : r₂ ∈ outNeighborIn D R r₁ := hr₁_N ▸ by simp
      have hr₃_mem : r₃ ∈ outNeighborIn D R r₁ := hr₁_N ▸ by simp
      have hr₂R : r₂ ∈ R := hr₂_mem.2
      have hr₃R : r₃ ∈ R := hr₃_mem.2
      have hr₁_X_ge4 : 4 ≤ outDegreeIn D X r₁ := by
        have h1 : D.minOutDegree ≤ q + outDegreeIn D X r₁ := minOutDegree_le_R_add_X hD hr₁R
        omega
      have hr₁_X_le5 : outDegreeIn D X r₁ ≤ 5 := by
        rw [outDegreeIn_def]
        exact (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans (by omega)
      have hdeg23_le_R2 : outDegreeIn D R r₂ + outDegreeIn D R r₃ ≤
          2 * (secondLayerIn D R r₁).ncard + 1 := by
        have hs2 : outNeighborIn D R r₂ \ {r₃} ⊆ secondLayerIn D R r₁ := by
          intro w ⟨hw, hw_ne3⟩
          refine outNeighborIn_diff_subset_secondLayerIn hD hr₂_mem ⟨hw, ?_⟩
          rw [hr₁_N]
          rintro (h_eq | h_eq)
          · exact hD.isLoopless.not_adj_self r₂ (h_eq ▸ hw.1)
          · exact hw_ne3 h_eq
        have hs3 : outNeighborIn D R r₃ \ {r₂} ⊆ secondLayerIn D R r₁ := by
          intro w ⟨hw, hw_ne2⟩
          refine outNeighborIn_diff_subset_secondLayerIn hD hr₃_mem ⟨hw, ?_⟩
          rw [hr₁_N]
          rintro (h_eq | h_eq)
          · exact hw_ne2 h_eq
          · exact hD.isLoopless.not_adj_self r₃ (h_eq ▸ hw.1)
        have hc2 := Set.ncard_le_ncard hs2 (Set.toFinite _)
        have hc3 := Set.ncard_le_ncard hs3 (Set.toFinite _)
        have hp2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard
          (outNeighborIn D R r₂) {r₃} (Set.toFinite _)
        have hp3 := Set.ncard_inter_add_ncard_sdiff_eq_ncard
          (outNeighborIn D R r₃) {r₂} (Set.toFinite _)
        have hinter_sum : (outNeighborIn D R r₂ ∩ {r₃}).ncard +
            (outNeighborIn D R r₃ ∩ {r₂}).ncard ≤ 1 := by
          by_cases h23 : D.Adj r₂ r₃
          · have hnot32 : ¬ D.Adj r₃ r₂ := hD h23
            have hi2 : outNeighborIn D R r₂ ∩ {r₃} = {r₃} :=
              Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ⟨h23, hr₃R⟩)
            have hi3 : outNeighborIn D R r₃ ∩ {r₂} = ∅ := by
              ext x; simp only [Set.mem_inter_iff, mem_outNeighborIn_iff, Set.mem_singleton_iff,
                Set.mem_empty_iff_false, iff_false, not_and]
              rintro ⟨h3x, _⟩ rfl; exact hnot32 h3x
            rw [hi2, hi3, Set.ncard_singleton, Set.ncard_empty]
          · have hi2 : outNeighborIn D R r₂ ∩ {r₃} = ∅ := by
              ext x; simp only [Set.mem_inter_iff, mem_outNeighborIn_iff, Set.mem_singleton_iff,
                Set.mem_empty_iff_false, iff_false, not_and]
              rintro ⟨h2x, _⟩ rfl; exact h23 h2x
            have hi3 : (outNeighborIn D R r₃ ∩ {r₂}).ncard ≤ ({r₂} : Set V).ncard :=
              Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
            rw [Set.ncard_singleton] at hi3
            rw [hi2, Set.ncard_empty]; omega
        rw [← outDegreeIn_def] at hp2 hp3
        omega
      have hr₁_R2_le3 : (secondLayerIn D R r₁).ncard ≤ 3 := by
        have h : q + (secondLayerIn D R r₁).ncard + 1 ≤ R.ncard :=
          outDegreeIn_add_secondLayerIn_le_R hr₁R hD
        omega
      have hzero_outside : ∀ w ∈ R, w ∉ ({r₁, r₂, r₃} : Set V) → inDegreeFrom D X w = 0 := by
        intro w hwR hw_not
        by_cases hw0 : w = r₀
        · exact hw0 ▸ hr₀_in0
        have hw1 : w ≠ r₁ := fun h ↦ hw_not (by simp [h])
        refine inDegreeFrom_eq_zero_of_not_reachBack hwR hw0 hw1 hr₀_N hr₀_setX
          (fun hm ↦ ?_) (fun hm ↦ Set.notMem_empty w (hreach0 ▸ hm))
        have hm' : w ∈ ({r₂, r₃} : Set V) := hr₁_N ▸ hr₂_eq ▸ hm
        rcases hm' with rfl | rfl <;> exact hw_not (by simp)
      have hS123_sub : ({r₁, r₂, r₃} : Set V) ⊆ R := by
        rintro w (rfl | rfl | rfl)
        exacts [hr₁R, hr₂R, hr₃R]
      have hne12 : r₁ ≠ r₂ := hD.isLoopless.ne_of_adj hr₂_mem.1
      have hne13 : r₁ ≠ r₃ := hD.isLoopless.ne_of_adj hr₃_mem.1
      have hsum_triple : ∑ z ∈ toFinsetUniv X, outDegreeIn D R z =
          inDegreeFrom D X r₁ + inDegreeFrom D X r₂ + inDegreeFrom D X r₃ := by
        rw [sum_outDegreeIn_R_eq_sum_sub hS123_sub hzero_outside]
        have hset : toFinsetUniv ({r₁, r₂, r₃} : Set V) = {r₁, r₂, r₃} := by ext x; simp
        rw [hset, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23, add_assoc]
      have hin23_le : inDegreeFrom D X r₂ + inDegreeFrom D X r₃ + 2 ≤
          outDegreeIn D R r₂ + outDegreeIn D R r₃ := by
        have hd2 : 1 ≤ outDegreeIn D R r₂ := one_le_outDegreeIn_R hD hno hv hr₂R
        have hd3 : 1 ≤ outDegreeIn D R r₃ := one_le_outDegreeIn_R hD hno hv hr₃R
        have h2 := hin_le_sub r₂ hr₂R
        have h3 := hin_le_sub r₃ hr₃R
        omega
      rcases (show outDegreeIn D X r₁ = 5 ∨ outDegreeIn D X r₁ = 4 by omega) with hb5 | hb4
      · obtain ⟨_, hr₁_in0⟩ := outNeighborIn_eq_and_inDegreeFrom_zero hD (hb5.trans hXcard.symm)
        have hsumR_le5 : ∑ z ∈ toFinsetUniv X, outDegreeIn D R z ≤ 5 := by omega
        exact contradiction_of_EX_three_sumR_le_five hD hno hδ hXcard hEX3 hsumR_le5
      · have hm₁ : (secondLayerIn D R r₁).ncard + (reachBackR D v r₁).ncard +
            (secondLayerX D v r₁).ncard + (unionExtOutSet D v (outNeighborIn D X r₁)).ncard + 1 ≤
            q + outDegreeIn D X r₁ := master_bound_R hD hno hr₁R
        rw [hq2, hb4] at hm₁
        set E₁ := unionExtOutSet D v (outNeighborIn D X r₁)
        by_cases hE₁_le2 : E₁.ncard ≤ 2
        · have hin1_le1 : inDegreeFrom D X r₁ ≤ 1 := by
            have := outDegreeIn_add_inDegreeFrom_le hD X r₁; omega
          have hsumR_le6 : ∑ z ∈ toFinsetUniv X, outDegreeIn D R z ≤ 6 := by omega
          have hdiff1 : (X \ outNeighborIn D X r₁).ncard = 1 := by
            have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard X (outNeighborIn D X r₁)
              (Set.toFinite _)
            have hi : X ∩ outNeighborIn D X r₁ = outNeighborIn D X r₁ :=
              Set.inter_eq_right.mpr fun _ h ↦ h.2
            rw [hi, ← outDegreeIn_def, hb4, hXcard] at hp; omega
          have hpartX : toFinsetUniv X =
              toFinsetUniv (outNeighborIn D X r₁) ∪ toFinsetUniv (X \ outNeighborIn D X r₁) := by
            ext z; simp only [mem_toFinsetUniv, Finset.mem_union, Set.mem_sdiff]
            refine ⟨fun hz ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ h2.1)⟩
            by_cases h : z ∈ outNeighborIn D X r₁
            · exact .inl h
            · exact .inr ⟨hz, h⟩
          have hdisjF : Disjoint (toFinsetUniv (outNeighborIn D X r₁))
              (toFinsetUniv (X \ outNeighborIn D X r₁)) := by
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            exact (mem_toFinsetUniv.mp hz2).2 (mem_toFinsetUniv.mp hz1)
          have hsum_e_split : ∑ z ∈ toFinsetUniv X, extOutDegree D v z ≤ 11 := by
            rw [hpartX, Finset.sum_union hdisjF]
            have hs1 : ∑ z ∈ toFinsetUniv (outNeighborIn D X r₁), extOutDegree D v z ≤
                (outNeighborIn D X r₁).ncard * E₁.ncard :=
              sum_extOutDegree_le_mul_union D v (outNeighborIn D X r₁)
            rw [← outDegreeIn_def, hb4] at hs1
            have hs2 : ∑ z ∈ toFinsetUniv (X \ outNeighborIn D X r₁), extOutDegree D v z ≤
                (X \ outNeighborIn D X r₁).ncard * EX.ncard := by
              rw [← card_toFinsetUniv, ← smul_eq_mul]
              exact Finset.sum_le_card_nsmul _ _ _ fun z hz ↦
                extOutDegree_le_unionExtOutSet (mem_toFinsetUniv.mp hz).1
            rw [hdiff1, hEX3] at hs2
            omega
          omega
        · have hr₁_R2_le2 : (secondLayerIn D R r₁).ncard ≤ 2 := by omega
          have hin1_le1 : inDegreeFrom D X r₁ ≤ 1 := by
            have := outDegreeIn_add_inDegreeFrom_le hD X r₁; omega
          have hsumR_le5 : ∑ z ∈ toFinsetUniv X, outDegreeIn D R z ≤ 5 := by omega
          exact contradiction_of_EX_three_sumR_le_five hD hno hδ hXcard hEX3 hsumR_le5

end MinDegreeSixKOne

end Papers.arxiv_2405_17797
