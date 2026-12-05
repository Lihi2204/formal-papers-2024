

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Ma, Jianfeng Wang, Sandi Klavžar, "On
   $\{1,2\}$-distance-balancedness of generalized Petersen graphs", arXiv:2407.02635,
   https://arxiv.org/abs/2407.02635, DOI: https://doi.org/10.1016/j.disc.2025.114579. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.DistanceBalanced

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Distance-Balancedness of Generalized Petersen Graphs above $k(k + 2)$

This module formalizes Section 1 and Section 2 of Gang Ma, Jianfeng Wang, and Sandi Klavžar,
*On $\{1, 2\}$-distance-balancedness of generalized Petersen graphs* (`arXiv:2407.02635`,
`main.tex`), establishing the exact sharp threshold for classical
($1$-)distance-balancedness of generalized Petersen graphs `SimpleGraph.generalizedPetersenGraph`:

1. **Exact $1$-distance-balancedness threshold for `k ≥ 3`**:
   `GP(n, k)` is not distance-balanced whenever `k ≥ 3` and `n > k * (k + 2)`, whereas
   `GP(k * (k + 2), k)` is distance-balanced for every `k ≥ 3`.
2. **Exact $1$-distance-balancedness threshold for `k = 2`**:
   `GP(n, 2)` is not distance-balanced for every `n > 10`, whereas `GP(10, 2)` is
   distance-balanced.
3. **Corollaries for earlier bounds and conjectures**:
   recovers the quadratic bound `n > 6 * k ^ 2` of Yang et al., positively resolves the
   Jerebic–Klavžar–Rall eventual non-distance-balancedness conjecture for all `k ≥ 2`, and
   confirms the $\ell = 1$ upper-tail bound of the Miklavič–Šparl conjecture above
   `SimpleGraph.miklavicSparlThreshold k` for every `k ≥ 2`.
4. **Intended-domain joint non-vacuity witnesses**:
   explicit positive and negative instances at and one step above the boundary for
   `k ∈ {2, 3, 4}` (`GP(10, 2)` vs. `GP(11, 2)`, `GP(15, 3)` vs. `GP(16, 3)`, and
   `GP(24, 4)` vs. `GP(25, 4)`).

## Main declarations

- `Papers.arxiv_2407_02635.not_isDistanceBalanced_gp_of_mul_add_two_lt`
- `Papers.arxiv_2407_02635.isDistanceBalanced_gp_mul_add_two`
- `Papers.arxiv_2407_02635.not_isDistanceBalanced_gp_two_of_ten_lt`
- `Papers.arxiv_2407_02635.isDistanceBalanced_gp_ten_two`
- `Papers.arxiv_2407_02635.not_isDistanceBalanced_gp_of_six_mul_sq_lt`
- `Papers.arxiv_2407_02635.exists_pos_forall_not_isDistanceBalanced_gp`
- `Papers.arxiv_2407_02635.not_isDistanceBalanced_gp_of_miklavicSparlThreshold_lt`
- `Papers.arxiv_2407_02635.not_isDistanceBalanced_gp_sixteen_three`
- `Papers.arxiv_2407_02635.isDistanceBalanced_gp_fifteen_three`
- `Papers.arxiv_2407_02635.not_isDistanceBalanced_gp_twentyfive_four`
- `Papers.arxiv_2407_02635.isDistanceBalanced_gp_twentyfour_four`
- `Papers.arxiv_2407_02635.not_isDistanceBalanced_gp_eleven_two`

## Source correspondence

Corresponds to Section 1 and Section 2 of `main.tex`
(lines 58–222):
- Conjecture 1 (Jerebic–Klavžar–Rall):
  `Papers.arxiv_2407_02635.exists_pos_forall_not_isDistanceBalanced_gp`.
- Theorem 2 (Yang et al.):
  `Papers.arxiv_2407_02635.not_isDistanceBalanced_gp_of_six_mul_sq_lt`.
- Conjecture 3 (Miklavič–Šparl, $\ell = 1$ upper-tail case):
  `Papers.arxiv_2407_02635.not_isDistanceBalanced_gp_of_miklavicSparlThreshold_lt`
  (building on `SimpleGraph.miklavicSparlThreshold` and `SimpleGraph.MiklavicSparlConjecture` in
  `PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.DistanceBalanced`).
- Lemma 6 (strict-majority obstruction):
  imported from `PaperLib.Combinatorics.SimpleGraph.DistanceBalanced` as
  `SimpleGraph.not_isLDistanceBalanced_of_card_lt` and
  `SimpleGraph.not_isDistanceBalanced_of_adj_of_card_lt`.
- Theorem 4(i) and Theorem 4(ii):
  `Papers.arxiv_2407_02635.not_isDistanceBalanced_gp_of_mul_add_two_lt`,
  `Papers.arxiv_2407_02635.isDistanceBalanced_gp_mul_add_two`,
  `Papers.arxiv_2407_02635.not_isDistanceBalanced_gp_two_of_ten_lt`,
  `Papers.arxiv_2407_02635.isDistanceBalanced_gp_ten_two`.
-/

@[expose] public section

namespace Papers.arxiv_2407_02635

open SimpleGraph

/-! ### 1. Closer-Set Membership and Finset Counting Helpers -/

section CloserHelpers

private lemma mem_closerSet_spoke_inl_of_le {n k x : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (hx : x < n) (h : min x (n - x) ≤ gpMixedDist n k x) :
    .inl (x : ZMod n) ∈ (generalizedPetersenGraph n k).closerSet (.inl 0) (.inr 0) := by
  have hconn := connected_generalizedPetersenGraph (n := n) (k := k) (by omega)
  rw [hconn.mem_closerSet_iff,
    (generalizedPetersenGraph n k).dist_comm (u := .inl (x : ZMod n)) (v := .inl 0),
    (generalizedPetersenGraph n k).dist_comm (u := .inl (x : ZMod n)) (v := .inr 0),
    dist_generalizedPetersenGraph_inl_zero_inl hk hnk hsq hx,
    dist_generalizedPetersenGraph_inr_zero_inl hk hnk hsq hx]
  omega

private lemma mem_closerSet_spoke_symm_inl_of_le {n k x : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (hx : x < n) (h : gpMixedDist n k x + 2 ≤ min x (n - x)) :
    .inl (x : ZMod n) ∈ (generalizedPetersenGraph n k).closerSet (.inr 0) (.inl 0) := by
  have hconn := connected_generalizedPetersenGraph (n := n) (k := k) (by omega)
  rw [hconn.mem_closerSet_iff,
    (generalizedPetersenGraph n k).dist_comm (u := .inl (x : ZMod n)) (v := .inr 0),
    (generalizedPetersenGraph n k).dist_comm (u := .inl (x : ZMod n)) (v := .inl 0),
    dist_generalizedPetersenGraph_inr_zero_inl hk hnk hsq hx,
    dist_generalizedPetersenGraph_inl_zero_inl hk hnk hsq hx]
  omega

private lemma mem_equidistantSet_spoke_inl_of_eq {n k x : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (hx : x < n) (h : min x (n - x) = gpMixedDist n k x + 1) :
    .inl (x : ZMod n) ∈ (generalizedPetersenGraph n k).equidistantSet (.inr 0) (.inl 0) := by
  have hconn := connected_generalizedPetersenGraph (n := n) (k := k) (by omega)
  rw [hconn.mem_equidistantSet_iff,
    (generalizedPetersenGraph n k).dist_comm (u := .inl (x : ZMod n)) (v := .inr 0),
    (generalizedPetersenGraph n k).dist_comm (u := .inl (x : ZMod n)) (v := .inl 0),
    dist_generalizedPetersenGraph_inr_zero_inl hk hnk hsq hx,
    dist_generalizedPetersenGraph_inl_zero_inl hk hnk hsq hx]
  omega

private lemma mem_closerSet_spoke_symm_inr_of_le {n k x : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (hx : x < n) (h : gpPureInnerDist n k x ≤ gpMixedDist n k x) :
    .inr (x : ZMod n) ∈ (generalizedPetersenGraph n k).closerSet (.inr 0) (.inl 0) := by
  have hconn := connected_generalizedPetersenGraph (n := n) (k := k) (by omega)
  rw [hconn.mem_closerSet_iff,
    (generalizedPetersenGraph n k).dist_comm (u := .inr (x : ZMod n)) (v := .inr 0),
    (generalizedPetersenGraph n k).dist_comm (u := .inr (x : ZMod n)) (v := .inl 0),
    dist_generalizedPetersenGraph_inr_zero_inr hk hnk hsq hx,
    dist_generalizedPetersenGraph_inl_zero_inr hk hnk hsq hx]
  omega

private lemma mem_closerSet_spoke_inr_of_le {n k x : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (hx : x < n) (h : gpMixedDist n k x + 2 ≤ gpPureInnerDist n k x) :
    .inr (x : ZMod n) ∈ (generalizedPetersenGraph n k).closerSet (.inl 0) (.inr 0) := by
  have hconn := connected_generalizedPetersenGraph (n := n) (k := k) (by omega)
  rw [hconn.mem_closerSet_iff,
    (generalizedPetersenGraph n k).dist_comm (u := .inr (x : ZMod n)) (v := .inl 0),
    (generalizedPetersenGraph n k).dist_comm (u := .inr (x : ZMod n)) (v := .inr 0),
    dist_generalizedPetersenGraph_inl_zero_inr hk hnk hsq hx,
    dist_generalizedPetersenGraph_inr_zero_inr hk hnk hsq hx]
  omega

private lemma natCast_zmod_injOn {n : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x < n) :
    Set.InjOn (fun x : ℕ ↦ (x : ZMod n)) (S : Set ℕ) := by
  intro x hx y hy hxy
  have hn : NeZero n := ⟨by have := hS x hx; omega⟩
  have hval := congrArg ZMod.val hxy
  rwa [ZMod.val_natCast_of_lt (hS x hx), ZMod.val_natCast_of_lt (hS y hy)] at hval

private lemma card_image_inl_of_lt {n : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x < n) :
    (S.image (fun x : ℕ ↦ (Sum.inl (x : ZMod n) : ZMod n ⊕ ZMod n))).card = S.card :=
  Finset.card_image_of_injOn fun _ hx _ hy hxy ↦
    natCast_zmod_injOn hS hx hy (Sum.inl.inj hxy)

private lemma card_image_inr_of_lt {n : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x < n) :
    (S.image (fun x : ℕ ↦ (Sum.inr (x : ZMod n) : ZMod n ⊕ ZMod n))).card = S.card :=
  Finset.card_image_of_injOn fun _ hx _ hy hxy ↦
    natCast_zmod_injOn hS hx hy (Sum.inr.inj hxy)

private lemma card_add_le_ncard_of_inl_inr {n : ℕ} {S_out S_in : Finset ℕ}
    {T : Set (ZMod n ⊕ ZMod n)} [Finite (ZMod n ⊕ ZMod n)]
    (h_out_lt : ∀ x ∈ S_out, x < n) (h_in_lt : ∀ x ∈ S_in, x < n)
    (h_out_mem : ∀ x ∈ S_out, .inl (x : ZMod n) ∈ T)
    (h_in_mem : ∀ x ∈ S_in, .inr (x : ZMod n) ∈ T) :
    S_out.card + S_in.card ≤ T.ncard := by
  let F_out : Finset (ZMod n ⊕ ZMod n) := S_out.image fun x : ℕ ↦ .inl (x : ZMod n)
  let F_in : Finset (ZMod n ⊕ ZMod n) := S_in.image fun x : ℕ ↦ .inr (x : ZMod n)
  have hdisj : Disjoint F_out F_in := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [F_out, F_in, Finset.mem_image] at hw1 hw2
    rcases hw1 with ⟨_, _, rfl⟩; rcases hw2 with ⟨_, _, h⟩; cases h
  have hsub : ((F_out ∪ F_in : Finset (ZMod n ⊕ ZMod n)) : Set (ZMod n ⊕ ZMod n)) ⊆ T := by
    intro w hw
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, F_out, F_in,
      Finset.mem_image] at hw
    rcases hw with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact h_out_mem x hx
    · exact h_in_mem x hx
  calc S_out.card + S_in.card
      = F_out.card + F_in.card := by
        rw [card_image_inl_of_lt h_out_lt, card_image_inr_of_lt h_in_lt]
    _ = (F_out ∪ F_in).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = ((F_out ∪ F_in : Finset (ZMod n ⊕ ZMod n)) : Set (ZMod n ⊕ ZMod n)).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ T.ncard := Set.ncard_le_ncard hsub (Set.toFinite T)

private lemma card_inl_le_ncard {n : ℕ} {S_out : Finset ℕ}
    {T : Set (ZMod n ⊕ ZMod n)} [Finite (ZMod n ⊕ ZMod n)]
    (h_out_lt : ∀ x ∈ S_out, x < n)
    (h_out_mem : ∀ x ∈ S_out, .inl (x : ZMod n) ∈ T) :
    S_out.card ≤ T.ncard := by
  simpa using card_add_le_ncard_of_inl_inr (S_in := ∅) h_out_lt
    (fun _ h ↦ False.elim (by simp at h)) h_out_mem (fun _ h ↦ False.elim (by simp at h))

private lemma symm_inner_triplet_card {n k q : ℕ} (hk : 1 ≤ k) (h2kq : 2 * q * k < n) :
    let S_in : Finset ℕ := ({0} : Finset ℕ) ∪ (Finset.Icc 1 q).image (· * k) ∪
      (Finset.Icc 1 q).image (fun i ↦ n - i * k)
    (∀ x ∈ S_in, x < n) ∧ S_in.card = 2 * q + 1 := by
  intro S_in
  let S1 := (Finset.Icc 1 q).image (· * k)
  let S2 := (Finset.Icc 1 q).image (fun i ↦ n - i * k)
  have hS1_card : S1.card = q := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Nat.eq_of_mul_eq_mul_right hk h),
      Nat.card_Icc]
    omega
  have hS2_card : S2.card = q := by
    rw [Finset.card_image_of_injOn ?_, Nat.card_Icc]
    · omega
    · intro a ha b hb hab
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      dsimp only at hab
      have ha_le : a * k ≤ q * k := Nat.mul_le_mul_right k ha.2
      have hb_le : b * k ≤ q * k := Nat.mul_le_mul_right k hb.2
      have h2qk : 2 * q * k = q * k + q * k := by ring
      have hmul : a * k = b * k := by omega
      exact Nat.eq_of_mul_eq_mul_right hk hmul
  have hd01 : Disjoint ({0} : Finset ℕ) S1 := by
    rw [Finset.disjoint_singleton_left]
    simp only [S1, Finset.mem_image, Finset.mem_Icc]
    rintro ⟨i, hi, h0⟩
    nlinarith
  have hd012 : Disjoint (({0} : Finset ℕ) ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_union, Finset.mem_singleton, S1, S2, Finset.mem_image,
      Finset.mem_Icc] at hx1 hx2
    rcases hx2 with ⟨j, hj, rfl⟩
    have hj_le : j * k ≤ q * k := Nat.mul_le_mul_right k hj.2
    have h2qk : 2 * q * k = q * k + q * k := by ring
    rcases hx1 with h0 | ⟨i, hi, hi_eq⟩
    · omega
    · have hi_le : i * k ≤ q * k := Nat.mul_le_mul_right k hi.2
      omega
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · simp only [S_in, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_Icc] at hx
    rcases hx with (rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · omega
    · nlinarith
    · have : 1 ≤ i * k := Nat.mul_pos hi.1 hk
      have : i * k < n := by nlinarith
      omega
  · change (({0} : Finset ℕ) ∪ S1 ∪ S2).card = 2 * q + 1
    rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      Finset.card_singleton, hS1_card, hS2_card]
    omega

end CloserHelpers

/-! ### 2. Step-Cost Arithmetic and Outer/Inner Closer-Set Classification -/

section StepCostArithmetic

private lemma gpStepCost_two (y : ℕ) : gpStepCost 2 y = (y + 1) / 2 := by
  rw [gpStepCost_def]; omega

private lemma div_le_gpStepCost (k y : ℕ) : y / k ≤ gpStepCost k y := by
  rw [gpStepCost_def]; omega

private lemma gpStepCost_le_self {k : ℕ} (hk : 1 ≤ k) (y : ℕ) : gpStepCost k y ≤ y := by
  rw [gpStepCost_def]
  have h1 : y / k + y % k ≤ k * (y / k) + y % k :=
    Nat.add_le_add_right (Nat.le_mul_of_pos_left (y / k) hk) (y % k)
  rw [Nat.div_add_mod] at h1
  exact (min_le_left _ _).trans h1

private lemma gpStepCost_add_two_le_of_le {k y : ℕ} (hk : 3 ≤ k) (hy : k ≤ y) :
    gpStepCost k y + 2 ≤ y := by
  rw [gpStepCost_def]
  have hpos : 1 ≤ y / k := Nat.div_pos hy (by omega)
  have hmul : 3 * (y / k) ≤ k * (y / k) := Nat.mul_le_mul_right (y / k) hk
  have hdiv := Nat.div_add_mod y k
  exact (Nat.add_le_add_right (min_le_left _ _) 2).trans (by omega)

private lemma gpStepCost_eq_of_two_mul_le {k y : ℕ} (hk : 3 ≤ k) (hy : 2 * y ≤ k + 1) :
    gpStepCost k y = y := by
  have hlt : y < k := by omega
  rw [gpStepCost_def, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; omega

private lemma gpStepCost_eq_div_two_of_even {k y : ℕ} (hk : 3 ≤ k) (heven : Even k)
    (hy : y = k / 2 + 1) : gpStepCost k y = k / 2 := by
  obtain ⟨t, rfl⟩ := heven
  have hlt : y < t + t := by omega
  rw [gpStepCost_def, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; omega

private lemma gpStepCost_add_two_le_of_add_three_le {k y : ℕ} (hk : 3 ≤ k)
    (hy : k + 3 ≤ 2 * y) : gpStepCost k y + 2 ≤ y := by
  by_cases hky : k ≤ y
  · exact gpStepCost_add_two_le_of_le hk hky
  · have hlt : y < k := by omega
    rw [gpStepCost_def, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; omega

private lemma gpMixedDist_sub_eq {n k x : ℕ} (hx : x ≤ n) :
    gpMixedDist n k (n - x) = gpMixedDist n k x := by
  rw [gpMixedDist_def, gpMixedDist_def, Nat.sub_sub_self hx, min_comm]

private lemma gpPureInnerDist_sub_eq {n k x : ℕ} (hx : x ≤ n) :
    gpPureInnerDist n k (n - x) = gpPureInnerDist n k x := by
  rw [gpPureInnerDist_def, gpPureInnerDist_def, Nat.sub_sub_self hx, min_comm]

private lemma gpMixedDist_eq_gpStepCost_min {n k x : ℕ} (hk : 3 ≤ k) (hn : k * (k + 2) ≤ n)
    (hx : x < n) (hd : min x (n - x) ≤ k) :
    gpMixedDist n k x = gpStepCost k (min x (n - x)) := by
  rw [gpMixedDist_def]
  have hsplit : k * (k + 2) = k * (k + 1) + k := by ring
  by_cases hle : x ≤ n - x
  · have hmin : min x (n - x) = x := min_eq_left hle
    have hx_le : gpStepCost k x ≤ k := (gpStepCost_le_self (by omega) x).trans (hmin ▸ hd)
    have hdiv : k + 1 ≤ (n - x) / k := by
      have := Nat.div_le_div_right (c := k) (by omega : k * (k + 1) ≤ n - x)
      rwa [Nat.mul_div_cancel_left (k + 1) (by omega)] at this
    have hsc : k + 1 ≤ gpStepCost k (n - x) := hdiv.trans (div_le_gpStepCost k (n - x))
    rw [hmin]
    exact min_eq_left (hx_le.trans (by omega))
  · have hmin : min x (n - x) = n - x := min_eq_right (le_of_not_ge hle)
    have hnx_le : gpStepCost k (n - x) ≤ k :=
      (gpStepCost_le_self (by omega) (n - x)).trans (hmin ▸ hd)
    have hdiv : k + 1 ≤ x / k := by
      have := Nat.div_le_div_right (c := k) (by omega : k * (k + 1) ≤ x)
      rwa [Nat.mul_div_cancel_left (k + 1) (by omega)] at this
    have hsc : k + 1 ≤ gpStepCost k x := hdiv.trans (div_le_gpStepCost k x)
    rw [hmin]
    exact min_eq_right (hnx_le.trans (by omega))

private lemma gpMixedDist_add_two_le_min {n k x : ℕ} (hk : 3 ≤ k) (hx : x < n)
    (hd : k + 3 ≤ 2 * min x (n - x)) : gpMixedDist n k x + 2 ≤ min x (n - x) := by
  rw [gpMixedDist_def]
  have h1 : gpStepCost k x + 2 ≤ x := gpStepCost_add_two_le_of_add_three_le hk (by omega)
  have h2 : gpStepCost k (n - x) + 2 ≤ n - x :=
    gpStepCost_add_two_le_of_add_three_le hk (by omega)
  omega

private lemma gpStepCost_mul {k i : ℕ} (hk : 1 ≤ k) : gpStepCost k (i * k) = i := by
  rw [gpStepCost_def, Nat.mul_div_cancel i hk, Nat.mul_mod_left]; omega

private lemma gpMixedDist_mul_le {n k i : ℕ} (hk : 1 ≤ k) (hi : 2 * i * k ≤ n) :
    gpMixedDist n k (i * k) = i := by
  rw [gpMixedDist_def, gpStepCost_mul hk]
  have hdiv : i ≤ (n - i * k) / k := by
    have h2 : 2 * i * k = i * k + i * k := by ring
    have h1 := Nat.div_le_div_right (c := k) (by omega : i * k ≤ n - i * k)
    rwa [Nat.mul_div_cancel i hk] at h1
  exact min_eq_left (hdiv.trans (div_le_gpStepCost k (n - i * k)))

private lemma gpPureInnerDist_mul_le {n k i : ℕ} (hk : 1 ≤ k) :
    gpPureInnerDist n k (i * k) ≤ i := by
  rw [gpPureInnerDist_def]
  refine (min_le_left _ _).trans_eq ?_
  simp [Nat.mul_mod_left, Nat.mul_div_cancel i hk]

private lemma outer_closer_symm_finset {n k : ℕ} (hk : 3 ≤ k) (hn : k * (k + 2) ≤ n) :
    let s := (k + 2) / 2 + 1
    let S_out := Finset.Icc s (n - s)
    (∀ x ∈ S_out, x < n) ∧
    (∀ x ∈ S_out, .inl (x : ZMod n) ∈
      (generalizedPetersenGraph n k).closerSet (.inr 0) (.inl 0)) ∧
    S_out.card = if Even k then n - (k + 3) else n - (k + 2) := by
  have hnk : 2 * k < n := by nlinarith
  have hsq : k ^ 2 ≤ n := by nlinarith
  intro s S_out
  have hs_le : 2 * s ≤ n := by
    have : 2 * s ≤ k + 4 := by dsimp [s]; omega
    have hk4 : k + 4 ≤ k * (k + 2) := by nlinarith
    omega
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · simp only [S_out, Finset.mem_Icc] at hx
    have hs1 : 1 ≤ s := by dsimp [s]; omega
    omega
  · simp only [S_out, Finset.mem_Icc] at hx
    have hs1 : 1 ≤ s := by dsimp [s]; omega
    have hxn : x < n := by omega
    exact mem_closerSet_spoke_symm_inl_of_le (by omega) hnk hsq hxn
      (gpMixedDist_add_two_le_min hk hxn (by dsimp [s] at hx; omega))
  · rw [Nat.card_Icc]
    rcases Nat.even_or_odd k with heven | hodd
    · simp only [heven, ↓reduceIte]
      obtain ⟨t, rfl⟩ := heven
      have hs_eq : s = t + 2 := by dsimp [s]; omega
      rw [hs_eq]; omega
    · simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]
      obtain ⟨t, rfl⟩ := hodd
      have hs_eq : s = t + 2 := by dsimp [s]; omega
      rw [hs_eq]; omega

private lemma outer_closer_left_finset {n k : ℕ} (hk : 3 ≤ k) (hn : k * (k + 2) ≤ n) :
    let t := (k + 1) / 2
    let S_out := Finset.Icc 0 t ∪ Finset.Icc (n - t) (n - 1)
    (∀ x ∈ S_out, x < n) ∧
    (∀ x ∈ S_out, .inl (x : ZMod n) ∈
      (generalizedPetersenGraph n k).closerSet (.inl 0) (.inr 0)) ∧
    S_out.card = if Even k then k + 1 else k + 2 := by
  have hnk : 2 * k < n := by nlinarith
  have hsq : k ^ 2 ≤ n := by nlinarith
  intro t S_out
  have ht_le : 2 * t ≤ k + 1 := by dsimp [t]; omega
  have ht_lt : 2 * t < n := by omega
  have hdisj : Disjoint (Finset.Icc 0 t) (Finset.Icc (n - t) (n - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · simp only [S_out, Finset.mem_union, Finset.mem_Icc] at hx; omega
  · simp only [S_out, Finset.mem_union, Finset.mem_Icc] at hx
    have hxn : x < n := by omega
    have hmin : min x (n - x) ≤ t := by omega
    have hmin_k : min x (n - x) ≤ k := hmin.trans (by dsimp [t]; omega)
    have h2m : 2 * min x (n - x) ≤ k + 1 := by dsimp [t] at hmin; omega
    have hgm : gpMixedDist n k x = min x (n - x) := by
      rw [gpMixedDist_eq_gpStepCost_min hk hn hxn hmin_k, gpStepCost_eq_of_two_mul_le hk h2m]
    exact mem_closerSet_spoke_inl_of_le (by omega) hnk hsq hxn hgm.ge
  · rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc, Nat.card_Icc]
    rcases Nat.even_or_odd k with heven | hodd
    · simp only [heven, ↓reduceIte]
      obtain ⟨r, rfl⟩ := heven; have ht_eq : t = r := by dsimp [t]; omega
      rw [ht_eq]; omega
    · simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]
      obtain ⟨r, rfl⟩ := hodd; have ht_eq : t = r + 1 := by dsimp [t]; omega
      rw [ht_eq]; omega

private lemma outer_equidistant_even_finset {n k : ℕ} (hk : 3 ≤ k) (hn : k * (k + 2) ≤ n)
    (heven : Even k) :
    let m := k / 2 + 1
    let S_eq : Finset ℕ := {m, n - m}
    (∀ x ∈ S_eq, x < n) ∧
    (∀ x ∈ S_eq, .inl (x : ZMod n) ∈
      (generalizedPetersenGraph n k).equidistantSet (.inr 0) (.inl 0)) ∧
    S_eq.card = 2 := by
  have hnk : 2 * k < n := by nlinarith
  have hsq : k ^ 2 ≤ n := by nlinarith
  intro m S_eq
  have hm_lt : 2 * m < n := by
    obtain ⟨r, rfl⟩ := heven
    have hm_eq : m = r + 1 := by dsimp [m]; omega
    omega
  have hm_le_k : m ≤ k := by dsimp [m]; omega
  have hmin : min m (n - m) = m := min_eq_left (by omega)
  have hgm : gpMixedDist n k m = k / 2 := by
    rw [gpMixedDist_eq_gpStepCost_min hk hn (by omega) (by rw [hmin]; exact hm_le_k), hmin]
    exact gpStepCost_eq_div_two_of_even hk heven rfl
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, Finset.card_pair (by omega)⟩
  · simp only [S_eq, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega
  · simp only [S_eq, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_equidistantSet_spoke_inl_of_eq (by omega) hnk hsq (by omega) (by rw [hmin, hgm])
    · refine mem_equidistantSet_spoke_inl_of_eq (by omega) hnk hsq (by omega) ?_
      rw [gpMixedDist_sub_eq (by omega), Nat.sub_sub_self (by omega), min_comm, hmin, hgm]

end StepCostArithmetic

/-! ### 3. Case `k = 2` (Theorem 4(ii)) -/

section CaseTwo

private lemma not_isDistanceBalanced_gp_twelve_two :
    ¬ (generalizedPetersenGraph 12 2).IsDistanceBalanced := by
  rw [isDistanceBalanced_generalizedPetersenGraph_iff (by decide),
    areDistanceBalanced_gp_iff_card_gpCloserFinset_eq (by decide) (by decide) (by decide)]
  decide

private lemma mem_closerSet_symm_inr_two_even {m j : ℕ} (hm : 7 ≤ m) (hj : j < m) :
    .inr ((2 * j : ℕ) : ZMod (2 * m)) ∈
      (generalizedPetersenGraph (2 * m) 2).closerSet (.inr 0) (.inl 0) := by
  refine mem_closerSet_spoke_symm_inr_of_le (by decide) (by omega) (by omega) (by omega) ?_
  have hsub : 2 * m - 2 * j = 2 * (m - j) := by omega
  have hp : gpPureInnerDist (2 * m) 2 (2 * j) ≤ min j (m - j) := by
    rw [gpPureInnerDist_def, hsub]
    simp [Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hm_eq : gpMixedDist (2 * m) 2 (2 * j) = min j (m - j) := by
    rw [gpMixedDist_def, gpStepCost_two, gpStepCost_two]; omega
  omega

private lemma mem_closerSet_symm_inr_two_of_le {n i : ℕ} (hn : 13 ≤ n) (hi : 2 * i ≤ n / 2) :
    .inr ((2 * i : ℕ) : ZMod n) ∈
      (generalizedPetersenGraph n 2).closerSet (.inr 0) (.inl 0) := by
  refine mem_closerSet_spoke_symm_inr_of_le (by decide) (by omega) (by omega) (by omega) ?_
  have hp : gpPureInnerDist n 2 (2 * i) ≤ i := by
    rw [mul_comm 2 i]; exact gpPureInnerDist_mul_le (by decide)
  have hm : gpMixedDist n 2 (2 * i) = i := by
    rw [gpMixedDist_def, gpStepCost_two, gpStepCost_two]; omega
  omega

private lemma card_inner_two_odd {n : ℕ} (hn : 13 ≤ n) (hodd : ¬ 2 ∣ n) :
    let q := n / 4
    let S_in : Finset ℕ := ({0} : Finset ℕ) ∪ (Finset.Icc 1 q).image (· * 2) ∪
      (Finset.Icc 1 q).image (fun i ↦ n - i * 2)
    (∀ x ∈ S_in, x < n) ∧
    (∀ x ∈ S_in, .inr (x : ZMod n) ∈
      (generalizedPetersenGraph n 2).closerSet (.inr 0) (.inl 0)) ∧
    7 ≤ S_in.card := by
  intro q S_in
  have hq3 : 3 ≤ q := by dsimp [q]; omega
  have h4q : 2 * q * 2 < n := by
    have h4nd : ¬ 4 ∣ n := fun h ↦ hodd (dvd_trans (by decide : 2 ∣ 4) h)
    have hmod : n % 4 ≠ 0 := fun h ↦ h4nd (Nat.dvd_of_mod_eq_zero h)
    have hdiv := Nat.div_add_mod n 4
    omega
  obtain ⟨h_lt, h_card⟩ := symm_inner_triplet_card (n := n) (k := 2) (q := q) (by decide) h4q
  refine ⟨h_lt, fun x hx ↦ ?_, by rw [h_card]; omega⟩
  simp only [S_in, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_Icc] at hx
  rcases hx with (rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · simpa using mem_closerSet_symm_inr_two_of_le (i := 0) hn (by omega)
  · rw [mul_comm i 2]
    exact mem_closerSet_symm_inr_two_of_le hn (by dsimp [q] at hi; omega)
  · refine mem_closerSet_spoke_symm_inr_of_le (by decide) (by omega) (by omega) (by omega) ?_
    rw [gpPureInnerDist_sub_eq (by omega), gpMixedDist_sub_eq (by omega)]
    have hp : gpPureInnerDist n 2 (i * 2) ≤ i := gpPureInnerDist_mul_le (by decide)
    have hm : gpMixedDist n 2 (i * 2) = i :=
      gpMixedDist_mul_le (by decide) (by dsimp [q] at hi; omega)
    omega

private lemma outer_two_closer_and_eq {n : ℕ} (hn : 13 ≤ n) :
    let S_out := Finset.Icc 4 (n - 4)
    (∀ x ∈ S_out, x < n) ∧
    (∀ x ∈ S_out, .inl (x : ZMod n) ∈
      (generalizedPetersenGraph n 2).closerSet (.inr 0) (.inl 0)) ∧
    S_out.card = n - 7 ∧
    4 ≤ ((generalizedPetersenGraph n 2).equidistantSet (.inr 0) (.inl 0)).ncard := by
  intro S_out
  let S_eq : Finset ℕ := {2, 3, n - 3, n - 2}
  have : NeZero n := ⟨by omega⟩
  have h_eq_lt : ∀ x ∈ S_eq, x < n := by
    intro x hx; simp only [S_eq, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have h_eq_mem : ∀ x ∈ S_eq, .inl (x : ZMod n) ∈
      (generalizedPetersenGraph n 2).equidistantSet (.inr 0) (.inl 0) := by
    intro x hx
    refine mem_equidistantSet_spoke_inl_of_eq (by decide) (by omega) (by omega) (h_eq_lt x hx) ?_
    rw [gpMixedDist_def, gpStepCost_two, gpStepCost_two]
    simp only [S_eq, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have h_eq_card : S_eq.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
  have h_eq_ncard :
      4 ≤ ((generalizedPetersenGraph n 2).equidistantSet (.inr 0) (.inl 0)).ncard := by
    rw [← h_eq_card]; exact card_inl_le_ncard h_eq_lt h_eq_mem
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, h_eq_ncard⟩
  · simp only [S_out, Finset.mem_Icc] at hx; omega
  · simp only [S_out, Finset.mem_Icc] at hx
    refine mem_closerSet_spoke_symm_inl_of_le (by decide) (by omega) (by omega) (by omega) ?_
    rw [gpMixedDist_def, gpStepCost_two, gpStepCost_two]; omega
  · rw [Nat.card_Icc]; omega

private lemma not_isDistanceBalanced_gp_two_of_thirteen_le {n : ℕ} (hn : 13 ≤ n) :
    ¬ (generalizedPetersenGraph n 2).IsDistanceBalanced := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨h_out_lt, h_out_mem, h_out_card, h_eq_ncard⟩ := outer_two_closer_and_eq hn
  let S_out := Finset.Icc 4 (n - 4)
  refine not_isDistanceBalanced_of_adj_of_card_lt (generalizedPetersenGraph_adj_spoke 0).symm ?_
  rw [card_generalizedPetersenVertex (by omega)]
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    let S_in := (Finset.range m).image (2 * ·)
    have h_in_lt : ∀ x ∈ S_in, x < 2 * m := by
      intro x hx; simp only [S_in, Finset.mem_image, Finset.mem_range] at hx
      rcases hx with ⟨j, hj, rfl⟩; omega
    have h_in_mem : ∀ x ∈ S_in, .inr (x : ZMod (2 * m)) ∈
        (generalizedPetersenGraph (2 * m) 2).closerSet (.inr 0) (.inl 0) := by
      intro x hx; simp only [S_in, Finset.mem_image, Finset.mem_range] at hx
      rcases hx with ⟨j, hj, rfl⟩; exact mem_closerSet_symm_inr_two_even (by omega) hj
    have h_in_card : S_in.card = m := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
    have h_clos := card_add_le_ncard_of_inl_inr h_out_lt h_in_lt h_out_mem h_in_mem
    have h_out_card' : S_out.card = 2 * m - 7 := h_out_card
    omega
  · obtain ⟨h_in_lt, h_in_mem, h_in_card⟩ := card_inner_two_odd hn h2
    have h_clos := card_add_le_ncard_of_inl_inr h_out_lt h_in_lt h_out_mem h_in_mem
    have h_out_card' : S_out.card = n - 7 := h_out_card
    omega

/-- The generalized Petersen graph `GP(10, 2)` is distance-balanced. -/
theorem isDistanceBalanced_gp_ten_two : (generalizedPetersenGraph 10 2).IsDistanceBalanced := by
  rw [isDistanceBalanced_generalizedPetersenGraph_iff (by decide),
    areDistanceBalanced_gp_iff_card_gpCloserFinset_eq (by decide) (by decide) (by decide)]
  decide

/-- The generalized Petersen graph `GP(11, 2)` is not distance-balanced. -/
theorem not_isDistanceBalanced_gp_eleven_two :
    ¬ (generalizedPetersenGraph 11 2).IsDistanceBalanced := by
  rw [isDistanceBalanced_generalizedPetersenGraph_iff (by decide),
    areDistanceBalanced_gp_iff_card_gpCloserFinset_eq (by decide) (by decide) (by decide)]
  decide

/-- For every `n > 10`, the generalized Petersen graph `GP(n, 2)` is not distance-balanced. -/
theorem not_isDistanceBalanced_gp_two_of_ten_lt {n : ℕ} (hn : 10 < n) :
    ¬ (generalizedPetersenGraph n 2).IsDistanceBalanced := by
  rcases eq_or_ne n 11 with rfl | h11
  · exact not_isDistanceBalanced_gp_eleven_two
  · rcases eq_or_ne n 12 with rfl | h12
    · exact not_isDistanceBalanced_gp_twelve_two
    · exact not_isDistanceBalanced_gp_two_of_thirteen_le (by omega)

end CaseTwo

/-! ### 4. Case `k ≥ 3` (Theorem 4(i)) -/

section CaseThreeLe

private lemma inner_dvd_finsets {n k m : ℕ} (hk : 3 ≤ k) (hm : k + 2 ≤ m) (hn_eq : n = m * k) :
    let S_in_R := (Finset.range m).image (· * k)
    let S_in_L := (Finset.range n).filter (fun x ↦ x % k ≠ 0)
    (∀ x ∈ S_in_R, x < n) ∧
    (∀ x ∈ S_in_R, .inr (x : ZMod n) ∈
      (generalizedPetersenGraph n k).closerSet (.inr 0) (.inl 0)) ∧
    S_in_R.card = m ∧
    (∀ x ∈ S_in_L, x < n) ∧
    (∀ x ∈ S_in_L, .inr (x : ZMod n) ∈
      (generalizedPetersenGraph n k).closerSet (.inl 0) (.inr 0)) ∧
    S_in_L.card = n - m := by
  have hn : k * (k + 2) ≤ n := by nlinarith
  have hnk : 2 * k < n := by nlinarith
  have hsq : k ^ 2 ≤ n := by nlinarith
  intro S_in_R S_in_L
  have hR_lt : ∀ x ∈ S_in_R, x < n := by
    intro x hx; simp only [S_in_R, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩; nlinarith
  have hR_mem : ∀ x ∈ S_in_R, .inr (x : ZMod n) ∈
      (generalizedPetersenGraph n k).closerSet (.inr 0) (.inl 0) := by
    intro x hx; simp only [S_in_R, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    refine mem_closerSet_spoke_symm_inr_of_le (by omega) hnk hsq (by nlinarith) ?_
    rw [gpPureInnerDist_def, gpMixedDist_def, gpStepCost_mul (by omega)]
    have hnx : n - i * k = (m - i) * k := by rw [hn_eq, ← Nat.sub_mul]
    rw [hnx, gpStepCost_mul (by omega)]
    simp [Nat.mul_mod_left, Nat.mul_div_cancel _ (by omega : 0 < k)]
  have hR_card : S_in_R.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Nat.eq_of_mul_eq_mul_right (by omega) h),
      Finset.card_range]
  have h_union : S_in_R ∪ S_in_L = Finset.range n := by
    ext x
    simp only [S_in_R, S_in_L, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_filter]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨hxn, _⟩)
      · nlinarith
      · exact hxn
    · intro hxn
      by_cases hmod : x % k = 0
      · have hdiv := Nat.div_add_mod x k
        rw [hmod, add_zero, mul_comm] at hdiv
        exact Or.inl ⟨x / k, by nlinarith, hdiv⟩
      · exact Or.inr ⟨hxn, hmod⟩
  have h_disj : Disjoint S_in_R S_in_L := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S_in_R, S_in_L, Finset.mem_image, Finset.mem_range, Finset.mem_filter] at hx1 hx2
    rcases hx1 with ⟨i, _, rfl⟩; exact hx2.2 (Nat.mul_mod_left i k)
  have hL_card : S_in_L.card = n - m := by
    have hsum := Finset.card_union_of_disjoint h_disj
    rw [h_union, Finset.card_range, hR_card] at hsum; omega
  have hL_lt : ∀ x ∈ S_in_L, x < n := by
    intro x hx; simp only [S_in_L, Finset.mem_filter, Finset.mem_range] at hx; exact hx.1
  have hL_mem : ∀ x ∈ S_in_L, .inr (x : ZMod n) ∈
      (generalizedPetersenGraph n k).closerSet (.inl 0) (.inr 0) := by
    intro x hx; simp only [S_in_L, Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with ⟨hxn, hmod1⟩
    refine mem_closerSet_spoke_inr_of_le (by omega) hnk hsq hxn ?_
    have hmod2 : (n - x) % k ≠ 0 := by
      intro h0
      have h1 : k ∣ n := ⟨m, by rw [hn_eq, mul_comm]⟩
      have h3 : k ∣ x := by
        rw [← show n - (n - x) = x by omega]
        exact Nat.dvd_sub h1 (Nat.dvd_of_mod_eq_zero h0)
      exact hmod1 (Nat.mod_eq_zero_of_dvd h3)
    have hp : gpPureInnerDist n k x = n := by rw [gpPureInnerDist_def]; simp [hmod1, hmod2]
    have hm : gpMixedDist n k x ≤ n / 2 := by
      rw [gpMixedDist_def]
      have h1 := gpStepCost_le_self (k := k) (by omega) x
      have h2 := gpStepCost_le_self (k := k) (by omega) (n - x)
      omega
    have hn15 : 15 ≤ n := by nlinarith
    omega
  exact ⟨hR_lt, hR_mem, hR_card, hL_lt, hL_mem, hL_card⟩

private lemma closer_ncard_eq_of_dvd {n k m : ℕ} (hk : 3 ≤ k) (hm : k + 2 ≤ m) (hn_eq : n = m * k) :
    ((generalizedPetersenGraph n k).closerSet (.inl 0) (.inr 0)).ncard =
      (if Even k then k + 1 else k + 2) + (n - m) ∧
    ((generalizedPetersenGraph n k).closerSet (.inr 0) (.inl 0)).ncard =
      (if Even k then n - (k + 3) else n - (k + 2)) + m := by
  have hn : k * (k + 2) ≤ n := by nlinarith
  have : NeZero n := ⟨by nlinarith⟩
  have hpart :=
    (generalizedPetersenGraph n k).ncard_closerSet_add_ncard_closerSet_add_ncard_equidistantSet
      (.inl 0) (.inr 0)
  rw [card_generalizedPetersenVertex (by nlinarith)] at hpart
  obtain ⟨h_out_L_lt, h_out_L_mem, h_out_L_card⟩ := outer_closer_left_finset hk hn
  obtain ⟨h_out_R_lt, h_out_R_mem, h_out_R_card⟩ := outer_closer_symm_finset hk hn
  obtain ⟨h_in_R_lt, h_in_R_mem, h_in_R_card, h_in_L_lt, h_in_L_mem, h_in_L_card⟩ :=
    inner_dvd_finsets hk hm hn_eq
  have hL_le := card_add_le_ncard_of_inl_inr h_out_L_lt h_in_L_lt h_out_L_mem h_in_L_mem
  have hR_le := card_add_le_ncard_of_inl_inr h_out_R_lt h_in_R_lt h_out_R_mem h_in_R_mem
  rw [h_out_L_card, h_in_L_card] at hL_le
  rw [h_out_R_card, h_in_R_card] at hR_le
  have hmn : m ≤ n := by nlinarith
  rcases Nat.even_or_odd k with heven | hodd
  · obtain ⟨h_eq_lt, h_eq_mem, h_eq_card⟩ := outer_equidistant_even_finset hk hn heven
    have hE_le : 2 ≤ ((generalizedPetersenGraph n k).equidistantSet (.inl 0) (.inr 0)).ncard := by
      rw [equidistantSet_comm, ← h_eq_card]; exact card_inl_le_ncard h_eq_lt h_eq_mem
    simp only [heven, ↓reduceIte] at hL_le hR_le ⊢
    have hkn : k + 3 ≤ n := by nlinarith
    omega
  · simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte] at hL_le hR_le ⊢
    have hkn : k + 2 ≤ n := by nlinarith
    omega

/-- For every `k ≥ 3`, the generalized Petersen graph `GP(k * (k + 2), k)` is
distance-balanced. -/
theorem isDistanceBalanced_gp_mul_add_two {k : ℕ} (hk : 3 ≤ k) :
    (generalizedPetersenGraph (k * (k + 2)) k).IsDistanceBalanced := by
  have hn1 : 1 ≤ k * (k + 2) := by nlinarith
  have : NeZero (k * (k + 2)) := ⟨by nlinarith⟩
  rw [isDistanceBalanced_generalizedPetersenGraph_iff hn1, areDistanceBalanced_iff_ncard_eq]
  obtain ⟨hL, hR⟩ := closer_ncard_eq_of_dvd hk le_rfl (mul_comm k (k + 2))
  rw [hL, hR]
  by_cases heven : Even k
  · simp only [heven, ↓reduceIte]
    have h1 : k + 3 ≤ k * (k + 2) := by nlinarith
    have h2 : k + 2 ≤ k * (k + 2) := by nlinarith
    omega
  · simp only [heven, ↓reduceIte]
    have h1 : k + 2 ≤ k * (k + 2) := by nlinarith
    omega

private lemma inner_not_dvd_base_finset {n k : ℕ} (hk : 3 ≤ k) (hn : k * (k + 2) < n)
    (hndvd : ¬ k ∣ n) :
    let q := n / (2 * k)
    let S_in : Finset ℕ := ({0} : Finset ℕ) ∪ (Finset.Icc 1 q).image (· * k) ∪
      (Finset.Icc 1 q).image (fun i ↦ n - i * k)
    (∀ x ∈ S_in, x < n) ∧
    (∀ x ∈ S_in, .inr (x : ZMod n) ∈
      (generalizedPetersenGraph n k).closerSet (.inr 0) (.inl 0)) ∧
    S_in.card = 2 * q + 1 := by
  have hnk : 2 * k < n := by nlinarith
  have hsq : k ^ 2 ≤ n := by nlinarith
  intro q S_in
  have h2k_ndvd : ¬ 2 * k ∣ n := fun h ↦ hndvd (dvd_trans (dvd_mul_left k 2) h)
  have h2kq : 2 * q * k < n := by
    have hmod : n % (2 * k) ≠ 0 := fun h ↦ h2k_ndvd (Nat.dvd_of_mod_eq_zero h)
    have hdiv := Nat.div_add_mod n (2 * k)
    change 2 * k * q + n % (2 * k) = n at hdiv
    have hcomm : 2 * k * q = 2 * q * k := by ring
    omega
  obtain ⟨h_lt, h_card⟩ := symm_inner_triplet_card (n := n) (k := k) (q := q) (by omega) h2kq
  refine ⟨h_lt, fun x hx ↦ ?_, h_card⟩
  simp only [S_in, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_Icc] at hx
  rcases hx with (rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · refine mem_closerSet_spoke_symm_inr_of_le (by omega) hnk hsq (by omega) (by simp)
  · refine mem_closerSet_spoke_symm_inr_of_le (by omega) hnk hsq (by nlinarith) ?_
    rw [gpMixedDist_mul_le (by omega) (by nlinarith)]
    exact gpPureInnerDist_mul_le (by omega)
  · have hik_pos : 1 ≤ i * k := Nat.mul_pos hi.1 (by omega)
    have hik_lt : i * k < n := by nlinarith
    have hlt : n - i * k < n := by omega
    refine mem_closerSet_spoke_symm_inr_of_le (by omega) hnk hsq hlt ?_
    rw [gpPureInnerDist_sub_eq (by nlinarith), gpMixedDist_sub_eq (by nlinarith),
      gpMixedDist_mul_le (by omega) (by nlinarith)]
    exact gpPureInnerDist_mul_le (by omega)

private lemma inner_odd_boundary_finset {n k : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    (hn : k * (k + 2) < n) (hndvd : ¬ k ∣ n) (hq : n / (2 * k) = (k + 1) / 2) :
    ∃ S_in : Finset ℕ,
      (∀ x ∈ S_in, x < n) ∧
      (∀ x ∈ S_in, .inr (x : ZMod n) ∈
        (generalizedPetersenGraph n k).closerSet (.inr 0) (.inl 0)) ∧
      S_in.card = k + 4 := by
  have hnk : 2 * k < n := by nlinarith
  have hsq : k ^ 2 ≤ n := by nlinarith
  obtain ⟨h_lt_b, h_mem_b, h_card_b⟩ := inner_not_dvd_base_finset hk hn hndvd
  let q := n / (2 * k)
  let S_base : Finset ℕ := ({0} : Finset ℕ) ∪ (Finset.Icc 1 q).image (· * k) ∪
    (Finset.Icc 1 q).image (fun i ↦ n - i * k)
  let x₁ := (q + 1) * k
  let x₂ := n - (q + 1) * k
  have hk_eq : k + 1 = 2 * q := by obtain ⟨t, rfl⟩ := hodd; omega
  have hlow : 2 * q * k + k < n := by
    have : k * (k + 2) = 2 * q * k + k := by
      calc k * (k + 2) = k * ((k + 1) + 1) := by ring
        _ = k * (2 * q + 1) := by rw [hk_eq]
        _ = 2 * q * k + k := by ring
    omega
  have h2qk : 2 * q * k = q * k + q * k := by ring
  have hhigh : n < q * k + q * k + 2 * k := by
    have hrem := Nat.div_add_mod n (2 * k)
    have hlt := Nat.mod_lt n (by omega : 0 < 2 * k)
    change 2 * k * q + n % (2 * k) = n at hrem
    have hcomm : 2 * k * q = q * k + q * k := by ring
    omega
  have hx1_eq : x₁ = q * k + k := by dsimp [x₁]; ring
  have hx₂_gt : q * k < x₂ := by dsimp [x₂]; omega
  have hx₂_lt : x₂ < x₁ := by dsimp [x₂]; omega
  have hx₁_lt : x₁ < n - q * k := by omega
  have hx₂_div : x₂ / k = q := Nat.div_eq_of_lt_le hx₂_gt.le hx₂_lt
  have hsc_x₂ : q + 1 ≤ gpStepCost k x₂ := by
    have hdm := Nat.div_add_mod x₂ k
    rw [hx₂_div] at hdm
    have hmod_pos : 1 ≤ x₂ % k := by nlinarith
    have hmod_lt : x₂ % k < k := Nat.mod_lt x₂ (by omega)
    rw [gpStepCost_def, hx₂_div]; omega
  have hgm_x₁ : gpMixedDist n k x₁ = q + 1 := by
    rw [gpMixedDist_def, show x₁ = (q + 1) * k from rfl, gpStepCost_mul (by omega),
      show n - (q + 1) * k = x₂ from rfl]
    exact min_eq_left hsc_x₂
  have hx₁_mem : .inr (x₁ : ZMod n) ∈
      (generalizedPetersenGraph n k).closerSet (.inr 0) (.inl 0) := by
    refine mem_closerSet_spoke_symm_inr_of_le (by omega) hnk hsq (by omega) ?_
    rw [hgm_x₁]; exact gpPureInnerDist_mul_le (by omega)
  have hx₂_mem : .inr (x₂ : ZMod n) ∈
      (generalizedPetersenGraph n k).closerSet (.inr 0) (.inl 0) := by
    refine mem_closerSet_spoke_symm_inr_of_le (by omega) hnk hsq (by dsimp [x₂]; omega) ?_
    rw [gpPureInnerDist_sub_eq (by omega), gpMixedDist_sub_eq (by omega), hgm_x₁]
    exact gpPureInnerDist_mul_le (by omega)
  have h_notMem : ∀ x, q * k < x → x < n - q * k → x ∉ S_base := by
    intro x hlo hhi hmem
    simp only [S_base, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_Icc] at hmem
    rcases hmem with (h0 | ⟨i, hi, hi_eq⟩) | ⟨i, hi, hi_eq⟩
    · omega
    · have := Nat.mul_le_mul_right k hi.2; omega
    · have := Nat.sub_le_sub_left (Nat.mul_le_mul_right k hi.2) n; omega
  have h_disj : Disjoint S_base {x₁, x₂} := by
    rw [Finset.disjoint_right]
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact h_notMem x₁ (hx₂_gt.trans hx₂_lt) hx₁_lt
    · exact h_notMem x₂ hx₂_gt (hx₂_lt.trans hx₁_lt)
  refine ⟨S_base ∪ {x₁, x₂}, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | rfl | rfl
    · exact h_lt_b x hx
    · omega
    · dsimp [x₂]; omega
  · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | rfl | rfl
    · exact h_mem_b x hx
    · exact hx₁_mem
    · exact hx₂_mem
  · rw [Finset.card_union_of_disjoint h_disj, h_card_b, Finset.card_pair hx₂_lt.ne']
    omega

private lemma not_isDistanceBalanced_gp_of_mul_add_two_lt_not_dvd {n k : ℕ} (hk : 3 ≤ k)
    (hn : k * (k + 2) < n) (hndvd : ¬ k ∣ n) :
    ¬ (generalizedPetersenGraph n k).IsDistanceBalanced := by
  have : NeZero n := ⟨by nlinarith⟩
  refine not_isDistanceBalanced_of_adj_of_card_lt (generalizedPetersenGraph_adj_spoke 0).symm ?_
  rw [card_generalizedPetersenVertex (by nlinarith)]
  obtain ⟨h_out_lt, h_out_mem, h_out_card⟩ := outer_closer_symm_finset hk hn.le
  obtain ⟨h_in_lt, h_in_mem, h_in_card⟩ := inner_not_dvd_base_finset hk hn hndvd
  let S_out := Finset.Icc ((k + 2) / 2 + 1) (n - ((k + 2) / 2 + 1))
  let q := n / (2 * k)
  rcases Nat.even_or_odd k with heven | hodd
  · obtain ⟨t, rfl⟩ := heven
    have hq_ge : t + 1 ≤ q := by
      have heq : 2 * (t + t) * (t + 1) = (t + t) * (t + t + 2) := by ring
      have hdiv := Nat.div_le_div_right (c := 2 * (t + t)) (by omega : 2 * (t + t) * (t + 1) ≤ n)
      rwa [Nat.mul_div_cancel_left (t + 1) (by omega)] at hdiv
    obtain ⟨h_eq_lt, h_eq_mem, h_eq_card⟩ := outer_equidistant_even_finset hk hn.le ⟨t, rfl⟩
    have h_clos := card_add_le_ncard_of_inl_inr h_out_lt h_in_lt h_out_mem h_in_mem
    have h_eq : 2 ≤
        ((generalizedPetersenGraph n (t + t)).equidistantSet (.inr 0) (.inl 0)).ncard := by
      rw [← h_eq_card]; exact card_inl_le_ncard h_eq_lt h_eq_mem
    rw [h_out_card, h_in_card] at h_clos
    simp only [show Even (t + t) from ⟨t, rfl⟩, ↓reduceIte] at h_clos
    have hkn : t + t + 3 ≤ n := by nlinarith
    omega
  · have h_out_card' : S_out.card = n - (k + 2) := by
      rw [h_out_card]
      simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]
    have hq_ge : (k + 1) / 2 ≤ q := by
      obtain ⟨r, rfl⟩ := hodd
      have hmul : 2 * (2 * r + 1) * (r + 1) ≤ n := by nlinarith
      have hdiv := Nat.div_le_div_right (c := 2 * (2 * r + 1)) hmul
      rw [Nat.mul_div_cancel_left (r + 1) (by omega)] at hdiv
      omega
    have hkn : k + 2 ≤ n := by nlinarith
    by_cases hq_gt : (k + 1) / 2 < q
    · have h_clos := card_add_le_ncard_of_inl_inr h_out_lt h_in_lt h_out_mem h_in_mem
      rw [h_out_card', h_in_card] at h_clos
      have h2q : k + 3 ≤ 2 * q := by obtain ⟨r, rfl⟩ := hodd; omega
      omega
    · -- In `main.tex` line 213, the inner vertex `i = q + 1` is only needed (and only guaranteed
      -- to lie in `W_{v_0 u_0}`) when `q = (k + 1) / 2`, proved here via `2 * q * k + k < n`.
      obtain ⟨S_in, h_in_lt', h_in_mem', h_in_card'⟩ :=
        inner_odd_boundary_finset hk hodd hn hndvd (by omega)
      have h_clos := card_add_le_ncard_of_inl_inr h_out_lt h_in_lt' h_out_mem h_in_mem'
      rw [h_out_card', h_in_card'] at h_clos
      omega

/-- For `k ≥ 3` and `n > k * (k + 2)`, the generalized Petersen graph `GP(n, k)` is not
distance-balanced. -/
theorem not_isDistanceBalanced_gp_of_mul_add_two_lt {n k : ℕ} (hk : 3 ≤ k)
    (hn : k * (k + 2) < n) : ¬ (generalizedPetersenGraph n k).IsDistanceBalanced := by
  have : NeZero n := ⟨by nlinarith⟩
  by_cases hdvd : k ∣ n
  · obtain ⟨m, hm_eq⟩ := hdvd
    have hm_gt : k + 2 < m := by nlinarith
    have hn_eq : n = m * k := by rw [hm_eq, mul_comm]
    obtain ⟨hL, hR⟩ := closer_ncard_eq_of_dvd hk hm_gt.le hn_eq
    refine not_isDistanceBalanced_of_adj_of_ncard_ne (generalizedPetersenGraph_adj_spoke 0) ?_
    rw [hL, hR]
    have hmn : m ≤ n := by nlinarith
    by_cases heven : Even k
    · simp only [heven, ↓reduceIte]
      have hk3 : k + 3 ≤ n := by nlinarith
      omega
    · simp only [heven, ↓reduceIte]
      have hk2 : k + 2 ≤ n := by nlinarith
      omega
  · exact not_isDistanceBalanced_gp_of_mul_add_two_lt_not_dvd hk hn hdvd

end CaseThreeLe

/-! ### 5. Classical Corollaries, Conjectures, and Non-Vacuity Witnesses -/

section CorollariesAndWitnesses

/-- For every `k ≥ 2` and `n > 6 * k ^ 2`, the generalized Petersen graph `GP(n, k)` is not
distance-balanced. -/
theorem not_isDistanceBalanced_gp_of_six_mul_sq_lt {n k : ℕ} (hk : 2 ≤ k) (hn : 6 * k ^ 2 < n) :
    ¬ (generalizedPetersenGraph n k).IsDistanceBalanced := by
  by_cases hk2 : k = 2
  · subst hk2; exact not_isDistanceBalanced_gp_two_of_ten_lt (by omega)
  · exact not_isDistanceBalanced_gp_of_mul_add_two_lt (by omega) (by nlinarith)

/-- For every `k ≥ 2`, there exists a positive integer `n₀` such that `GP(n, k)` is not
distance-balanced for all `n ≥ n₀`. -/
theorem exists_pos_forall_not_isDistanceBalanced_gp {k : ℕ} (hk : 2 ≤ k) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ¬ (generalizedPetersenGraph n k).IsDistanceBalanced :=
  ⟨6 * k ^ 2 + 1, Nat.succ_pos _, fun _ hn ↦
    not_isDistanceBalanced_gp_of_six_mul_sq_lt hk (by omega)⟩

/-- For every `k ≥ 2` and `n > miklavicSparlThreshold k`, the generalized Petersen graph `GP(n, k)`
is not distance-balanced (confirming the $\ell = 1$ upper-tail case of the Miklavič–Šparl
conjecture). -/
theorem not_isDistanceBalanced_gp_of_miklavicSparlThreshold_lt {n k : ℕ} (hk : 2 ≤ k)
    (hn : miklavicSparlThreshold k < n) :
    ¬ (generalizedPetersenGraph n k).IsDistanceBalanced := by
  by_cases hk2 : k = 2
  · subst hk2; rw [miklavicSparlThreshold_two] at hn
    exact not_isDistanceBalanced_gp_two_of_ten_lt (by omega)
  · have hk3 : 3 ≤ k := by omega
    apply not_isDistanceBalanced_gp_of_mul_add_two_lt hk3
    rcases Nat.even_or_odd k with heven | hodd
    · rwa [miklavicSparlThreshold_of_even hk3 heven] at hn
    · rw [miklavicSparlThreshold_of_odd hodd] at hn; nlinarith

/-- Non-vacuity witness: `GP(16, 3)` is not distance-balanced. -/
theorem not_isDistanceBalanced_gp_sixteen_three :
    ¬ (generalizedPetersenGraph 16 3).IsDistanceBalanced :=
  not_isDistanceBalanced_gp_of_mul_add_two_lt (by decide) (by decide)

/-- Non-vacuity witness: `GP(15, 3)` is distance-balanced. -/
theorem isDistanceBalanced_gp_fifteen_three :
    (generalizedPetersenGraph 15 3).IsDistanceBalanced :=
  isDistanceBalanced_gp_mul_add_two (k := 3) (by decide)

/-- Non-vacuity witness: `GP(25, 4)` is not distance-balanced. -/
theorem not_isDistanceBalanced_gp_twentyfive_four :
    ¬ (generalizedPetersenGraph 25 4).IsDistanceBalanced :=
  not_isDistanceBalanced_gp_of_mul_add_two_lt (by decide) (by decide)

/-- Non-vacuity witness: `GP(24, 4)` is distance-balanced. -/
theorem isDistanceBalanced_gp_twentyfour_four :
    (generalizedPetersenGraph 24 4).IsDistanceBalanced :=
  isDistanceBalanced_gp_mul_add_two (k := 4) (by decide)

end CorollariesAndWitnesses

end Papers.arxiv_2407_02635
