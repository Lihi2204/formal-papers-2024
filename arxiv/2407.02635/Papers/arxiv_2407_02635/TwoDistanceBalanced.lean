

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

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $2$-Distance-Balanced Generalized Petersen Graphs

This module formalizes the classification of $2$-distance-balancedness for generalized Petersen
graphs `SimpleGraph.generalizedPetersenGraph n k` ($2 \le k < n / 2$), establishing Theorem 5
and the $\ell = 2$ case of Conjecture 3 (Miklavič–Šparl) from `main.tex`:

1. **Finite small-$k$ boundary witnesses and small-parameter obstructions (`k ∈ {2, 3, 4}`)**:
   `Papers.arxiv_2407_02635.isLDistanceBalanced_two_gp_ten_two`,
   `Papers.arxiv_2407_02635.isLDistanceBalanced_two_gp_ten_three`, and
   `Papers.arxiv_2407_02635.isLDistanceBalanced_two_gp_twentyOne_four` establish
   $2$-distance-balancedness at the three boundary parameters via `SimpleGraph.gpCloserFinset`
   cardinality checks, while `GP(11, 2)`, `GP(12, 2)`, `GP(11, 3)`, `GP(12, 3)`, `GP(22, 4)`,
   `GP(23, 4)`, and `GP(24, 4)` are refuted analogously.
2. **Dihedral-swap imbalance and sharp general parity bounds**:
   for $k = 2$ ($n \ge 13$), odd $k \ge 3$ ($n > k(k + 1)$), and even $k \ge 4$ ($n > k(k + 2)$),
   an explicit dihedral reflection `SimpleGraph.gpDihedralSwap n k (-(k : ZMod n))` swaps inner-star
   closer sets around the distance-$2$ pair `(.inl 0, .inr (-(k : ZMod n)))` and reduces strict
   cardinality imbalance to four elementary bounds on the outer and inner vertex partitions.
   Note that this dihedral-swap bijection strengthens Theorem 5(i)–(ii) to $n > k(k + 2)$ for
   even $k \ge 4$ and $n > k(k + 1)$ for odd $k \ge 3$ while bypassing the source proof's
   block-count arithmetic.
3. **Verbatim rational-bound theorems, Miklavič–Šparl $\ell = 2$ confirmation, and witnesses**:
   specializations over `ℚ` for even $k \ge 6$ and odd $k \ge 5$, complete small-$k$ results for
   $k \in \{2, 3, 4\}$, unconditional confirmation of the $\ell = 2$ upper tail above
   `SimpleGraph.miklavicSparlThreshold k` for all $k \ge 2$, and concrete non-vacuity witnesses
   (`GP(58, 6)`, `GP(48, 5)`, `GP(11, 2)`, `GP(11, 3)`, `GP(22, 4)`).

## Main declarations

- `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_of_even_of_mul_add_two_lt`
- `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_of_odd_of_mul_add_one_lt`
- `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_of_even`
- `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_of_odd`
- `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_two_of_ten_lt`
- `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_three_of_ten_lt`
- `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_four_of_twentyOne_lt`
- `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_of_small_k`
- `Papers.arxiv_2407_02635.isLDistanceBalanced_two_gp_ten_two`
- `Papers.arxiv_2407_02635.isLDistanceBalanced_two_gp_ten_three`
- `Papers.arxiv_2407_02635.isLDistanceBalanced_two_gp_twentyOne_four`
- `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_of_miklavicSparlThreshold_lt`
- `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_fiftyEight_six`
- `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_fortyEight_five`
- `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_eleven_two`
- `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_eleven_three`
- `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_twentyTwo_four`

## Source correspondence

Corresponds to Theorem 5 (Section 3) and the $\ell = 2$ case of Conjecture 3 in `main.tex`:
- Theorem 5(i): `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_of_even` (strengthened via
  the dihedral-swap bijection to
  `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_of_even_of_mul_add_two_lt` for all even
  $k \ge 4$ and $n > k(k + 2)$).
- Theorem 5(ii): `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_of_odd` (strengthened via
  the dihedral-swap bijection to
  `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_of_odd_of_mul_add_one_lt` for all odd
  $k \ge 3$ and $n > k(k + 1)$).
- Theorem 5(iii): `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_two_of_ten_lt`,
  `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_three_of_ten_lt`,
  `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_four_of_twentyOne_lt`,
  `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_of_small_k`,
  `Papers.arxiv_2407_02635.isLDistanceBalanced_two_gp_ten_two`,
  `Papers.arxiv_2407_02635.isLDistanceBalanced_two_gp_ten_three`, and
  `Papers.arxiv_2407_02635.isLDistanceBalanced_two_gp_twentyOne_four`.
- Conjecture 3 ($\ell = 2$):
  `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_of_miklavicSparlThreshold_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2407_02635

open SimpleGraph

/-! ### 1. Finite Small-Parameter Computations via `gpCloserFinset` -/

section SmallFiniteCases

private lemma isLDistanceBalanced_two_gp_of_card_eq {n k : ℕ} [NeZero n] (hk : 2 ≤ k)
    (hnk : 2 * k < n) (hsq : k ^ 2 ≤ n)
    (h1 : (gpCloserFinset n k (.inl 0) (.inr 1)).card =
      (gpCloserFinset n k (.inr 1) (.inl 0)).card)
    (h2 : (gpCloserFinset n k (.inl 0) (.inr (-(k : ZMod n)))).card =
      (gpCloserFinset n k (.inr (-(k : ZMod n))) (.inl 0)).card) :
    (generalizedPetersenGraph n k).IsLDistanceBalanced 2 := by
  rw [isLDistanceBalanced_two_generalizedPetersenGraph_iff (by omega) hnk,
    areDistanceBalanced_gp_iff_card_gpCloserFinset_eq hk hnk hsq,
    areDistanceBalanced_gp_iff_card_gpCloserFinset_eq hk hnk hsq]
  exact ⟨h1, h2⟩

private lemma not_isLDistanceBalanced_two_gp_of_card_ne {n k : ℕ} [NeZero n] (hk : 2 ≤ k)
    (hnk : 2 * k < n) (hsq : k ^ 2 ≤ n)
    (hne : (gpCloserFinset n k (.inl 0) (.inr 1)).card ≠
      (gpCloserFinset n k (.inr 1) (.inl 0)).card) :
    ¬ (generalizedPetersenGraph n k).IsLDistanceBalanced 2 := by
  rw [isLDistanceBalanced_two_generalizedPetersenGraph_iff (by omega) hnk]
  rintro ⟨h1, _⟩
  rw [areDistanceBalanced_gp_iff_card_gpCloserFinset_eq hk hnk hsq] at h1
  exact hne h1

/-- The generalized Petersen graph `GP(10, 2)` is $2$-distance-balanced. -/
theorem isLDistanceBalanced_two_gp_ten_two :
    (generalizedPetersenGraph 10 2).IsLDistanceBalanced 2 :=
  isLDistanceBalanced_two_gp_of_card_eq (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The generalized Petersen graph `GP(10, 3)` is $2$-distance-balanced. -/
theorem isLDistanceBalanced_two_gp_ten_three :
    (generalizedPetersenGraph 10 3).IsLDistanceBalanced 2 :=
  isLDistanceBalanced_two_gp_of_card_eq (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The generalized Petersen graph `GP(21, 4)` is $2$-distance-balanced. -/
theorem isLDistanceBalanced_two_gp_twentyOne_four :
    (generalizedPetersenGraph 21 4).IsLDistanceBalanced 2 :=
  isLDistanceBalanced_two_gp_of_card_eq (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The generalized Petersen graph `GP(11, 2)` is not $2$-distance-balanced. -/
theorem not_isLDistanceBalanced_two_gp_eleven_two :
    ¬ (generalizedPetersenGraph 11 2).IsLDistanceBalanced 2 :=
  not_isLDistanceBalanced_two_gp_of_card_ne (by decide) (by decide) (by decide) (by decide)

private lemma not_isLDistanceBalanced_two_gp_twelve_two :
    ¬ (generalizedPetersenGraph 12 2).IsLDistanceBalanced 2 :=
  not_isLDistanceBalanced_two_gp_of_card_ne (by decide) (by decide) (by decide) (by decide)

/-- The generalized Petersen graph `GP(11, 3)` is not $2$-distance-balanced. -/
theorem not_isLDistanceBalanced_two_gp_eleven_three :
    ¬ (generalizedPetersenGraph 11 3).IsLDistanceBalanced 2 :=
  not_isLDistanceBalanced_two_gp_of_card_ne (by decide) (by decide) (by decide) (by decide)

private lemma not_isLDistanceBalanced_two_gp_twelve_three :
    ¬ (generalizedPetersenGraph 12 3).IsLDistanceBalanced 2 :=
  not_isLDistanceBalanced_two_gp_of_card_ne (by decide) (by decide) (by decide) (by decide)

/-- The generalized Petersen graph `GP(22, 4)` is not $2$-distance-balanced. -/
theorem not_isLDistanceBalanced_two_gp_twentyTwo_four :
    ¬ (generalizedPetersenGraph 22 4).IsLDistanceBalanced 2 :=
  not_isLDistanceBalanced_two_gp_of_card_ne (by decide) (by decide) (by decide) (by decide)

private lemma not_isLDistanceBalanced_two_gp_twentyThree_four :
    ¬ (generalizedPetersenGraph 23 4).IsLDistanceBalanced 2 :=
  not_isLDistanceBalanced_two_gp_of_card_ne (by decide) (by decide) (by decide) (by decide)

private lemma not_isLDistanceBalanced_two_gp_twentyFour_four :
    ¬ (generalizedPetersenGraph 24 4).IsLDistanceBalanced 2 :=
  not_isLDistanceBalanced_two_gp_of_card_ne (by decide) (by decide) (by decide) (by decide)

end SmallFiniteCases

/-! ### 2. Arithmetic and Distance Evaluators for the Dihedral-Swap Proof -/

section DihedralSwapHelpers

private lemma gpStepCost_ge_div (k y : ℕ) : y / k ≤ gpStepCost k y := by
  rw [gpStepCost_def]
  exact le_min (Nat.le_add_right _ _) (by omega)

private lemma gpStepCost_add_two_le_of_three_le {k y : ℕ} (hk : 3 ≤ k) (hy : k ≤ y) :
    gpStepCost k y + 2 ≤ y := by
  have hkpos : 0 < k := by omega
  have hq : 1 ≤ y / k := Nat.div_pos hy hkpos
  have hdiv : k * (y / k) + y % k = y := Nat.div_add_mod y k
  have hsc : gpStepCost k y ≤ y / k + y % k := by
    rw [gpStepCost_def]
    exact min_le_left _ _
  nlinarith

private lemma gpStepCost_add_two_le_two {y : ℕ} (hy : 4 ≤ y) : gpStepCost 2 y + 2 ≤ y := by
  have hdiv : 2 * (y / 2) + y % 2 = y := Nat.div_add_mod y 2
  have hsc : gpStepCost 2 y ≤ y / 2 + y % 2 := by
    rw [gpStepCost_def]
    exact min_le_left _ _
  omega

private lemma gpStepCost_of_lt {k y : ℕ} (hy : y < k) :
    gpStepCost k y = min y (1 + k - y) := by
  rw [gpStepCost_def, Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hy]
  omega

private lemma gpStepCost_add_self_of_lt {k y : ℕ} (hk : 1 ≤ k) (hy : y < k) :
    gpStepCost k (y + k) = min (1 + y) (2 + k - y) := by
  have hdiv : (y + k) / k = 1 := by
    rw [Nat.add_div_right _ hk, Nat.div_eq_of_lt hy]
  have hmod : (y + k) % k = y := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  rw [gpStepCost_def, hdiv, hmod]
  omega

private lemma gpStepCost_mul (k s : ℕ) (hk : 1 ≤ k) : gpStepCost k (s * k) = s := by
  rw [gpStepCost_def, Nat.mul_div_left s hk, Nat.mul_mod_left]
  omega

private lemma gpStepCost_three_ge_three {y : ℕ} (hy : 8 ≤ y) : 3 ≤ gpStepCost 3 y := by
  rcases eq_or_ne y 8 with rfl | hne
  · rw [gpStepCost_def]
    decide
  · have hdiv : 3 ≤ y / 3 := by
      calc 3 = 9 / 3 := by decide
        _ ≤ y / 3 := Nat.div_le_div_right (by omega)
    exact hdiv.trans (gpStepCost_ge_div 3 y)

private lemma gpStepCost_four_ge_three {y : ℕ} (hy : 14 ≤ y) : 3 ≤ gpStepCost 4 y := by
  rcases Nat.lt_or_ge y 16 with hlt | hge
  · interval_cases y <;> rw [gpStepCost_def] <;> decide
  · have hdiv : 4 ≤ y / 4 := by
      calc 4 = 16 / 4 := by decide
        _ ≤ y / 4 := Nat.div_le_div_right hge
    have h4 := hdiv.trans (gpStepCost_ge_div 4 y)
    omega

private lemma zmod_val_neg_of_ne_zero {n : ℕ} [NeZero n] {z : ZMod n} (hz : z ≠ 0) :
    (-z).val = n - z.val := by
  have h0 : 0 < z.val := Nat.pos_of_ne_zero fun hv ↦
    hz ((ZMod.val_eq_zero z).mp hv)
  have hlt : n - z.val < n := Nat.sub_lt (NeZero.pos n) h0
  have hcast : (((n - z.val : ℕ) : ZMod n)) = -z := by
    have hsum : ((n - z.val + z.val : ℕ) : ZMod n) = (n : ZMod n) :=
      congrArg Nat.cast (Nat.sub_add_cancel (ZMod.val_lt z).le)
    push_cast at hsum
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  rw [← hcast, ZMod.val_natCast_of_lt hlt]

private lemma zmod_val_neg_natCast {n a : ℕ} [NeZero n] (ha1 : 1 ≤ a) (han : a < n) :
    (-((a : ℕ) : ZMod n)).val = n - a := by
  have hne : ((a : ℕ) : ZMod n) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt han] at hv
    omega
  rw [zmod_val_neg_of_ne_zero hne, ZMod.val_natCast_of_lt han]

private lemma zmod_eq_neg_natCast_sub {n : ℕ} [NeZero n] (i : ZMod n) :
    i = -(((n - i.val : ℕ) : ZMod n)) := by
  have hsum : ((i.val + (n - i.val) : ℕ) : ZMod n) = (n : ZMod n) :=
    congrArg Nat.cast (Nat.add_sub_cancel' (ZMod.val_lt i).le)
  push_cast at hsum
  rw [ZMod.natCast_zmod_val, ZMod.natCast_self] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

private lemma gpMixedDist_neg_val {n k : ℕ} [NeZero n] (z : ZMod n) :
    gpMixedDist n k (-z).val = gpMixedDist n k z.val := by
  by_cases hz : z = 0
  · subst hz
    simp
  · have hlt : z.val < n := ZMod.val_lt z
    have hneg : (-z).val = n - z.val := zmod_val_neg_of_ne_zero hz
    rw [gpMixedDist_def, gpMixedDist_def, hneg, Nat.sub_sub_self hlt.le, min_comm]

private lemma gpPureInnerDist_mul_le (n k s : ℕ) (hk : 1 ≤ k) :
    gpPureInnerDist n k (s * k) ≤ s := by
  rw [gpPureInnerDist_def]
  refine le_trans (min_le_left _ _) ?_
  simp [Nat.mul_mod_left, Nat.mul_div_left s hk]

private lemma gpPureInnerDist_mul_sub_le {n k s : ℕ} (hk : 1 ≤ k) (hs : s * k ≤ n) :
    gpPureInnerDist n k (n - s * k) ≤ s := by
  rw [gpPureInnerDist_def]
  refine le_trans (min_le_right _ _) ?_
  rw [Nat.sub_sub_self hs]
  simp [Nat.mul_mod_left, Nat.mul_div_left s hk]

private lemma dist_gp_inl_inl_zero {n k : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (i : ZMod n) :
    (generalizedPetersenGraph n k).dist (.inl i) (.inl 0) =
      min (min i.val (n - i.val)) (gpMixedDist n k i.val + 2) := by
  rw [dist_comm, dist_generalizedPetersenGraph_eq_gpClosedDist hk hnk hsq, gpClosedDist_inl_inl,
    sub_zero]

private lemma dist_gp_inr_inl_zero {n k : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (i : ZMod n) :
    (generalizedPetersenGraph n k).dist (.inr i) (.inl 0) = gpMixedDist n k i.val + 1 := by
  rw [dist_comm, dist_generalizedPetersenGraph_eq_gpClosedDist hk hnk hsq, gpClosedDist_inl_inr,
    sub_zero]

private lemma dist_gp_inr_inr_zero {n k : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (i : ZMod n) :
    (generalizedPetersenGraph n k).dist (.inr i) (.inr 0) =
      min (gpPureInnerDist n k i.val) (gpMixedDist n k i.val + 2) := by
  rw [dist_comm, dist_generalizedPetersenGraph_eq_gpClosedDist hk hnk hsq, gpClosedDist_inr_inr,
    sub_zero]

private lemma dist_gp_inl_inr_neg_k {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (i : ZMod n) :
    (generalizedPetersenGraph n k).dist (.inl i) (.inr (-(k : ZMod n))) =
      gpMixedDist n k (i + (k : ZMod n)).val + 1 := by
  rw [dist_generalizedPetersenGraph_eq_gpClosedDist hk hnk hsq, gpClosedDist_inl_inr]
  have heq : -(k : ZMod n) - i = -(i + (k : ZMod n)) := by ring
  rw [heq, gpMixedDist_neg_val]

private lemma dist_gp_inr_inl_neg_k {n k : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (i : ZMod n) :
    (generalizedPetersenGraph n k).dist (.inr i) (.inl (-(k : ZMod n))) =
      (generalizedPetersenGraph n k).dist (.inl i) (.inr (-(k : ZMod n))) := by
  rw [dist_generalizedPetersenGraph_eq_gpClosedDist hk hnk hsq,
    dist_generalizedPetersenGraph_eq_gpClosedDist hk hnk hsq,
    gpClosedDist_inr_inl, gpClosedDist_inl_inr]

private lemma dist_gp_inr_inr_neg_k {n k : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (i : ZMod n) :
    (generalizedPetersenGraph n k).dist (.inr i) (.inr (-(k : ZMod n))) =
      min (gpPureInnerDist n k (-(k : ZMod n) - i).val)
        (gpMixedDist n k (-(k : ZMod n) - i).val + 2) := by
  rw [dist_generalizedPetersenGraph_eq_gpClosedDist hk hnk hsq, gpClosedDist_inr_inr]

private lemma gpMixedDist_small_eq_stepCost {n k z : ℕ} (hk : 3 ≤ k) (hz : 1 ≤ z) (hzk : z < k)
    (hn : (k = 3 ∧ 13 ≤ n) ∨ (4 ≤ k ∧ k * (k + 1) < n)) :
    gpMixedDist n k z = min z (1 + k - z) := by
  have hlt : z < n := by rcases hn with ⟨rfl, hn13⟩ | ⟨hk4, hn⟩ <;> nlinarith
  have hsc_z : gpStepCost k z = min z (1 + k - z) := gpStepCost_of_lt hzk
  have hsc_nz : min z (1 + k - z) ≤ gpStepCost k (n - z) := by
    rcases hn with ⟨rfl, hn13⟩ | ⟨hk4, hnk⟩
    · have hdiv : 3 ≤ (n - z) / 3 := by
        calc 3 = 9 / 3 := by decide
          _ ≤ (n - z) / 3 := Nat.div_le_div_right (by omega)
      have hge := hdiv.trans (gpStepCost_ge_div 3 (n - z))
      omega
    · have hnz_add : k ^ 2 + 2 + z ≤ n := by nlinarith
      have hnz : k ^ 2 + 2 ≤ n - z := by omega
      have hdiv : k ≤ (n - z) / k := by
        calc k = (k * k) / k := (Nat.mul_div_right k (by omega)).symm
          _ ≤ (n - z) / k := Nat.div_le_div_right (by nlinarith)
      have hge := hdiv.trans (gpStepCost_ge_div k (n - z))
      omega
  rw [gpMixedDist_def, hsc_z]
  exact min_eq_left hsc_nz

private lemma gpMixedDist_add_k_eq_for_three_le {n k x : ℕ} (hk : 3 ≤ k) (hx : 1 ≤ x)
    (hxk : x < k) (hn : (k = 3 ∧ 13 ≤ n) ∨ (4 ≤ k ∧ k * (k + 1) < n)) :
    gpMixedDist n k (x + k) = min (1 + x) (2 + k - x) := by
  have hsc_xk : gpStepCost k (x + k) = min (1 + x) (2 + k - x) :=
    gpStepCost_add_self_of_lt (by omega) hxk
  have hsc_nxk : min (1 + x) (2 + k - x) ≤ gpStepCost k (n - (x + k)) := by
    rcases hn with ⟨rfl, hn13⟩ | ⟨hk4, hnk⟩
    · have h3 := gpStepCost_three_ge_three (y := n - (x + 3)) (by omega)
      omega
    · rcases eq_or_ne k 4 with rfl | hk4_ne
      · have h4 := gpStepCost_four_ge_three (y := n - (x + 4)) (by omega)
        omega
      · have hk5 : 5 ≤ k := by omega
        have hk1 : k - 1 + 1 = k := by omega
        have hsub_add : (k - 1) * k + (x + k) ≤ n := by nlinarith
        have hsub : (k - 1) * k ≤ n - (x + k) := by omega
        have hkpos : 0 < k := by omega
        have hdiv : k - 1 ≤ (n - (x + k)) / k := by
          calc k - 1 = ((k - 1) * k) / k := (Nat.mul_div_left (k - 1) hkpos).symm
            _ ≤ (n - (x + k)) / k := Nat.div_le_div_right hsub
        have hge := hdiv.trans (gpStepCost_ge_div k (n - (x + k)))
        have hmin : min (1 + x) (2 + k - x) ≤ k - 1 := by
          rcases le_or_gt (1 + x) (k - 1) with hle1 | hgt1
          · exact min_le_of_left_le hle1
          · exact min_le_of_right_le (by omega)
        exact hmin.trans hge
  rw [gpMixedDist_def, hsc_xk]
  exact min_eq_left hsc_nxk

private lemma gpMixedDist_two_neg_one {n : ℕ} (hn13 : 13 ≤ n) :
    gpMixedDist n 2 (n - 1) = 1 := by
  rw [gpMixedDist_def, Nat.sub_sub_self (by omega)]
  have h1 : gpStepCost 2 1 = 1 := by rw [gpStepCost_def]; decide
  have hdiv : 4 ≤ (n - 1) / 2 := by
    calc 4 = 8 / 2 := by decide
      _ ≤ (n - 1) / 2 := Nat.div_le_div_right (by omega)
  have h2 := hdiv.trans (gpStepCost_ge_div 2 (n - 1))
  rw [h1]
  omega

private lemma gpMixedDist_two_neg_two_ge {n : ℕ} (hn13 : 13 ≤ n) :
    1 ≤ gpMixedDist n 2 (n - 2) := by
  rw [gpMixedDist_def, Nat.sub_sub_self (by omega)]
  have h2 : gpStepCost 2 2 = 1 := by rw [gpStepCost_def]; decide
  have hdiv : 4 ≤ (n - 2) / 2 := by
    calc 4 = 8 / 2 := by decide
      _ ≤ (n - 2) / 2 := Nat.div_le_div_right (by omega)
  have h1 := hdiv.trans (gpStepCost_ge_div 2 (n - 2))
  rw [h2]
  omega

private lemma gpMixedDist_two_neg_three_ge {n : ℕ} (hn13 : 13 ≤ n) :
    2 ≤ gpMixedDist n 2 (n - 3) := by
  rw [gpMixedDist_def, Nat.sub_sub_self (by omega)]
  have h2 : gpStepCost 2 3 = 2 := by rw [gpStepCost_def]; decide
  have hdiv : 4 ≤ (n - 3) / 2 := by
    calc 4 = 8 / 2 := by decide
      _ ≤ (n - 3) / 2 := Nat.div_le_div_right (by omega)
  have h1 := hdiv.trans (gpStepCost_ge_div 2 (n - 3))
  rw [h2]
  omega

private lemma gpMixedDist_add_two_eq_for_two {n x : ℕ} (hn : 13 ≤ n) (hx : 1 ≤ x) (hx3 : x ≤ 3) :
    gpMixedDist n 2 (x + 2) = gpStepCost 2 x + 1 := by
  have hdiv2 : 4 ≤ (n - (x + 2)) / 2 := by
    calc 4 = 8 / 2 := by decide
      _ ≤ (n - (x + 2)) / 2 := Nat.div_le_div_right (by omega)
  have hge := hdiv2.trans (gpStepCost_ge_div 2 (n - (x + 2)))
  rw [gpStepCost_def] at hge
  rw [gpMixedDist_def]
  interval_cases x <;> simp only [gpStepCost_def] at hge ⊢ <;> omega

end DihedralSwapHelpers

/-! ### 3. The Four Set Bounds for the Dihedral-Swap Refutation -/

section DihedralSwapBounds

private lemma bound_a_vMinusTilde_sdiff_uPlus {n k : ℕ} [NeZero n] (hk : 2 ≤ k)
    (hn13 : 13 ≤ n) (hnk : 2 * k < n) (hsq : k ^ 2 ≤ n)
    (hreg : (k = 2 ∧ 13 ≤ n) ∨ (3 ≤ k ∧ k * (k + 1) < n)) :
    (Finset.univ.filter fun i : ZMod n ↦
      (generalizedPetersenGraph n k).dist (.inl i) (.inr (-(k : ZMod n))) <
        (generalizedPetersenGraph n k).dist (.inr i) (.inr 0) ∧
      (generalizedPetersenGraph n k).dist (.inl i) (.inl 0) ≤
        (generalizedPetersenGraph n k).dist (.inl i) (.inr (-(k : ZMod n)))).card ≤ 1 := by
  refine le_trans (Finset.card_le_card (t := {-(((k + 1) / 2 : ℕ) : ZMod n)}) ?_)
    (by simp)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
  rcases hi with ⟨hlt, hle⟩
  have h0 := hle.trans_lt hlt
  rw [dist_gp_inl_inl_zero hk hnk hsq, dist_gp_inr_inr_zero hk hnk hsq] at h0
  have hmin : min i.val (n - i.val) < gpMixedDist n k i.val + 2 := by
    have hlt2 : min (min i.val (n - i.val)) (gpMixedDist n k i.val + 2) <
        gpMixedDist n k i.val + 2 := lt_of_lt_of_le h0 (min_le_right _ _)
    by_contra hge
    rw [min_eq_right (not_lt.mp hge)] at hlt2
    exact lt_irrefl _ hlt2
  have hi_ne0 : i ≠ 0 := by
    rintro rfl
    rw [dist_gp_inr_inr_zero hk hnk hsq] at hlt
    simp at hlt
  have hval_pos : 1 ≤ i.val := Nat.pos_of_ne_zero fun hv ↦ hi_ne0 ((ZMod.val_eq_zero i).mp hv)
  have hval_lt : i.val < n := ZMod.val_lt i
  have hmin_bound : (k = 2 → min i.val (n - i.val) < 4) ∧
      (3 ≤ k → min i.val (n - i.val) < k) := by
    constructor
    · rintro rfl
      by_contra hge
      push Not at hge
      have hsc : gpMixedDist n 2 i.val + 2 ≤ min i.val (n - i.val) := by
        rw [gpMixedDist_def]
        rcases le_total i.val (n - i.val) with hxy | hyx
        · exact (Nat.add_le_add_right (min_le_left _ _) 2).trans
            ((gpStepCost_add_two_le_two (by omega)).trans (by omega))
        · exact (Nat.add_le_add_right (min_le_right _ _) 2).trans
            ((gpStepCost_add_two_le_two (by omega)).trans (by omega))
      omega
    · intro hk3
      by_contra hge
      push Not at hge
      have hsc : gpMixedDist n k i.val + 2 ≤ min i.val (n - i.val) := by
        rw [gpMixedDist_def]
        rcases le_total i.val (n - i.val) with hxy | hyx
        · exact (Nat.add_le_add_right (min_le_left _ _) 2).trans
            ((gpStepCost_add_two_le_of_three_le hk3 (by omega)).trans (by omega))
        · exact (Nat.add_le_add_right (min_le_right _ _) 2).trans
            ((gpStepCost_add_two_le_of_three_le hk3 (by omega)).trans (by omega))
      omega
  rcases hreg with ⟨rfl, _⟩ | ⟨hk3, hnk1⟩
  · have hlt4 : min i.val (n - i.val) < 4 := hmin_bound.1 rfl
    rcases Nat.lt_or_ge i.val 4 with hx4 | hnx4
    · exfalso
      have hadd : (i + ((2 : ℕ) : ZMod n)).val = i.val + 2 := by
        have hcast : (((i.val + 2 : ℕ) : ZMod n)) = i + ((2 : ℕ) : ZMod n) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
        rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
      rw [dist_gp_inl_inr_neg_k hk hnk hsq, hadd, gpMixedDist_add_two_eq_for_two hn13 hval_pos
        (by omega), dist_gp_inr_inr_zero hk hnk hsq] at hlt
      have h1 : min (gpPureInnerDist n 2 i.val) (gpMixedDist n 2 i.val + 2) ≤
          gpStepCost 2 i.val + 2 := by
        refine (min_le_right _ _).trans ?_
        rw [gpMixedDist_def]
        exact Nat.add_le_add_right (min_le_left _ _) 2
      omega
    · let r := n - i.val
      have hr1 : 1 ≤ r := by omega
      have hr3 : r ≤ 3 := by omega
      have hir : i = -((r : ℕ) : ZMod n) := zmod_eq_neg_natCast_sub i
      interval_cases hr_val : r
      · simpa [hr_val] using hir
      · exfalso
        have hneg2 : i = -((2 : ℕ) : ZMod n) := by simpa [hr_val] using hir
        rw [hneg2] at hle
        have hval2 : (-((2 : ℕ) : ZMod n)).val = n - 2 :=
          zmod_val_neg_natCast (by decide) (by omega)
        have h21 : (generalizedPetersenGraph n 2).dist (.inl (-((2 : ℕ) : ZMod n)))
            (.inr (-((2 : ℕ) : ZMod n))) = 1 :=
          dist_generalizedPetersenGraph_spoke (-((2 : ℕ) : ZMod n))
        rw [dist_gp_inl_inl_zero hk hnk hsq, h21, hval2] at hle
        have hsc2 := gpMixedDist_two_neg_two_ge hn13
        omega
      · exfalso
        have hneg3 : i = -((3 : ℕ) : ZMod n) := by simpa [hr_val] using hir
        rw [hneg3] at hle
        rw [dist_gp_inl_inl_zero hk hnk hsq, dist_gp_inl_inr_neg_k hk hnk hsq] at hle
        have h10 : (-((3 : ℕ) : ZMod n) + ((2 : ℕ) : ZMod n)).val = n - 1 := by
          have heq : -((3 : ℕ) : ZMod n) + ((2 : ℕ) : ZMod n) = -((1 : ℕ) : ZMod n) := by
            push_cast
            ring
          rw [heq]
          exact zmod_val_neg_natCast (by decide) (by omega)
        have hval3 : (-((3 : ℕ) : ZMod n)).val = n - 3 :=
          zmod_val_neg_natCast (by decide) (by omega)
        rw [h10, hval3, gpMixedDist_two_neg_one hn13] at hle
        have hsc3 := gpMixedDist_two_neg_three_ge hn13
        omega
  · have hltk : min i.val (n - i.val) < k := hmin_bound.2 hk3
    have hreg3 : (k = 3 ∧ 13 ≤ n) ∨ (4 ≤ k ∧ k * (k + 1) < n) := by
      rcases eq_or_ne k 3 with rfl | hne3
      · exact Or.inl ⟨rfl, hn13⟩
      · exact Or.inr ⟨by omega, hnk1⟩
    rcases Nat.lt_or_ge i.val k with hxk | hnxk
    · exfalso
      have hadd : (i + (k : ZMod n)).val = i.val + k := by
        have hcast : (((i.val + k : ℕ) : ZMod n)) = i + (k : ZMod n) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
        rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
      rw [dist_gp_inl_inr_neg_k hk hnk hsq, hadd,
        gpMixedDist_add_k_eq_for_three_le hk3 hval_pos hxk hreg3,
        dist_gp_inr_inr_zero hk hnk hsq] at hlt
      have h1 : min (gpPureInnerDist n k i.val) (gpMixedDist n k i.val + 2) ≤
          gpMixedDist n k i.val + 2 := min_le_right _ _
      have hlt' := hlt.trans_le h1
      rw [gpMixedDist_small_eq_stepCost hk3 hval_pos hxk hreg3] at hlt'
      omega
    · let r := n - i.val
      have hr1 : 1 ≤ r := by omega
      have hrk : r < k := by omega
      have hir : i = -((r : ℕ) : ZMod n) := zmod_eq_neg_natCast_sub i
      have hadd_val : (i + (k : ZMod n)).val = k - r := by
        have hcast : (((k - r : ℕ) : ZMod n)) = i + (k : ZMod n) := by
          rw [hir, Nat.cast_sub hrk.le]
          ring
        rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
      have hkr1 : 1 ≤ k - r := by omega
      have hkrk : k - r < k := by omega
      have hm_nr : gpMixedDist n k i.val = min r (1 + k - r) := by
        have hsymm : gpMixedDist n k i.val = gpMixedDist n k r := by
          rw [gpMixedDist_def, gpMixedDist_def, Nat.sub_sub_self hval_lt.le, min_comm]
        rw [hsymm, gpMixedDist_small_eq_stepCost hk3 hr1 hrk hreg3]
      have hm_kr : gpMixedDist n k (i + (k : ZMod n)).val = min (k - r) (1 + k - (k - r)) := by
        rw [hadd_val, gpMixedDist_small_eq_stepCost hk3 hkr1 hkrk hreg3]
      rw [dist_gp_inl_inr_neg_k hk hnk hsq, dist_gp_inr_inr_zero hk hnk hsq] at hlt
      rw [dist_gp_inl_inl_zero hk hnk hsq, dist_gp_inl_inr_neg_k hk hnk hsq] at hle
      have hinr_le : min (gpPureInnerDist n k i.val) (gpMixedDist n k i.val + 2) ≤
          gpMixedDist n k i.val + 2 := min_le_right _ _
      have hlt' := hlt.trans_le hinr_le
      rw [hm_nr, hm_kr] at hlt' hle
      have hr_eq : r = (k + 1) / 2 := by
        have hmin_r : min i.val (n - i.val) = r := by omega
        omega
      rw [hir, hr_eq]

private lemma not_mem_uMinus_of_mixed_add_two_le {n k : ℕ} (hk : 2 ≤ k)
    (hnk : 2 * k < n) (hsq : k ^ 2 ≤ n) (i : ZMod n)
    (h : gpMixedDist n k i.val + 2 ≤ min i.val (n - i.val)) :
    ¬ ((generalizedPetersenGraph n k).dist (.inl i) (.inl 0) <
      (generalizedPetersenGraph n k).dist (.inl i) (.inr (-(k : ZMod n)))) := by
  have hconn := connected_generalizedPetersenGraph (n := n) (k := k) (by omega)
  have h0 : (generalizedPetersenGraph n k).dist (.inl i) (.inl 0) = gpMixedDist n k i.val + 2 := by
    rw [dist_gp_inl_inl_zero hk hnk hsq]
    exact min_eq_right h
  have hadj : (generalizedPetersenGraph n k).Adj (.inr 0) (.inr (-(k : ZMod n))) := by
    have := generalizedPetersenGraph_adj_inner_sub (n := n) (by omega) hnk 0
    simpa [zero_sub] using this
  have htri : (generalizedPetersenGraph n k).dist (.inl i) (.inr (-(k : ZMod n))) ≤
      (generalizedPetersenGraph n k).dist (.inl i) (.inr 0) +
        (generalizedPetersenGraph n k).dist (.inr 0) (.inr (-(k : ZMod n))) :=
    hconn.dist_triangle
  have h1 : (generalizedPetersenGraph n k).dist (.inl i) (.inr 0) = gpMixedDist n k i.val + 1 := by
    rw [dist_comm, dist_generalizedPetersenGraph_eq_gpClosedDist hk hnk hsq, gpClosedDist_inr_inl,
      sub_zero]
  have h2 : (generalizedPetersenGraph n k).dist (.inr 0) (.inr (-(k : ZMod n))) = 1 :=
    dist_eq_one_iff_adj.mpr hadj
  omega

private lemma bound_b_uMinus_two {n : ℕ} [NeZero n] (hn13 : 13 ≤ n) :
    (Finset.univ.filter fun i : ZMod n ↦
      (generalizedPetersenGraph n 2).dist (.inl i) (.inl 0) <
        (generalizedPetersenGraph n 2).dist (.inl i) (.inr (-((2 : ℕ) : ZMod n)))).card ≤ 5 := by
  have hnk : 2 * 2 < n := by omega
  have hsq : 2 ^ 2 ≤ n := by omega
  refine le_trans (Finset.card_le_card (t := {0, 1, 2, 3, (-1 : ZMod n)}) ?_) ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hi ⊢
    by_contra hnot
    have hlt4 : min i.val (n - i.val) < 4 := by
      by_contra hge
      push Not at hge
      have hsc : gpMixedDist n 2 i.val + 2 ≤ min i.val (n - i.val) := by
        rw [gpMixedDist_def]
        rcases le_total i.val (n - i.val) with hxy | hyx
        · exact (Nat.add_le_add_right (min_le_left _ _) 2).trans
            ((gpStepCost_add_two_le_two (by omega)).trans (by omega))
        · exact (Nat.add_le_add_right (min_le_right _ _) 2).trans
            ((gpStepCost_add_two_le_two (by omega)).trans (by omega))
      exact not_mem_uMinus_of_mixed_add_two_le (by omega) hnk hsq i hsc hi
    rcases Nat.lt_or_ge i.val 4 with hx4 | hnx4
    · have hval : i = (i.val : ZMod n) := (ZMod.natCast_zmod_val i).symm
      interval_cases i.val <;> simp [hval] at hnot
    · have hval_lt : i.val < n := ZMod.val_lt i
      let r := n - i.val
      have hr1 : 1 ≤ r := by omega
      have hr3 : r ≤ 3 := by omega
      have hir : i = -((r : ℕ) : ZMod n) := zmod_eq_neg_natCast_sub i
      interval_cases hr_val : r
      · simp [hir] at hnot
      · have hneg2 : i = -((2 : ℕ) : ZMod n) := by simpa [hr_val] using hir
        rw [hneg2] at hi
        have h21 : (generalizedPetersenGraph n 2).dist (.inl (-((2 : ℕ) : ZMod n)))
            (.inr (-((2 : ℕ) : ZMod n))) = 1 :=
          dist_generalizedPetersenGraph_spoke (-((2 : ℕ) : ZMod n))
        have hval2 : (-((2 : ℕ) : ZMod n)).val = n - 2 :=
          zmod_val_neg_natCast (by decide) (by omega)
        rw [dist_gp_inl_inl_zero (by omega) hnk hsq, h21, hval2] at hi
        have hsc2 := gpMixedDist_two_neg_two_ge hn13
        omega
      · have hneg3 : i = -((3 : ℕ) : ZMod n) := by simpa [hr_val] using hir
        rw [hneg3, dist_gp_inl_inl_zero (by omega) hnk hsq,
          dist_gp_inl_inr_neg_k (by omega) hnk hsq] at hi
        have h10 : (-((3 : ℕ) : ZMod n) + ((2 : ℕ) : ZMod n)).val = n - 1 := by
          have heq : -((3 : ℕ) : ZMod n) + ((2 : ℕ) : ZMod n) = -((1 : ℕ) : ZMod n) := by
            push_cast
            ring
          rw [heq]
          exact zmod_val_neg_natCast (by decide) (by omega)
        have hval3 : (-((3 : ℕ) : ZMod n)).val = n - 3 :=
          zmod_val_neg_natCast (by decide) (by omega)
        rw [h10, hval3, gpMixedDist_two_neg_one hn13] at hi
        have hsc3 := gpMixedDist_two_neg_three_ge hn13
        omega
  · exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
          (le_trans (Finset.card_insert_le _ _) (by simp)))))))

private lemma bound_b_uMinus_three_le {n k : ℕ} [NeZero n] (hk : 3 ≤ k)
    (hn : k * (k + 1) < n) :
    (Finset.univ.filter fun i : ZMod n ↦
      (generalizedPetersenGraph n k).dist (.inl i) (.inl 0) <
        (generalizedPetersenGraph n k).dist (.inl i) (.inr (-(k : ZMod n)))).card ≤
      2 * (k / 2) + 2 := by
  have hnk : 2 * k < n := by nlinarith
  have hsq : k ^ 2 ≤ n := by nlinarith
  let b := k / 2
  have hb1 : 1 ≤ b := by omega
  have hb_lt_k : b + 1 < k := by omega
  have hk_ub : k ≤ 2 * b + 1 := by omega
  let S : Finset (ZMod n) :=
    ((Finset.range (b + 2)).image (Nat.cast : ℕ → ZMod n)) ∪
      ((Finset.Icc 1 b).image fun r : ℕ ↦ -((r : ℕ) : ZMod n))
  have hS : S.card ≤ 2 * b + 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := Finset.range (b + 2)) (f := (Nat.cast : ℕ → ZMod n))
    have h2 := Finset.card_image_le (s := Finset.Icc 1 b)
      (f := fun r : ℕ ↦ -((r : ℕ) : ZMod n))
    rw [Finset.card_range] at h1
    rw [Nat.card_Icc] at h2
    omega
  refine le_trans (Finset.card_le_card (t := S) ?_) hS
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hlt_bound : min i.val (n - i.val) < b + 2 := by
    by_contra hge
    push Not at hge
    have hstep : ∀ y, b + 2 ≤ y → gpStepCost k y + 2 ≤ y := by
      intro y hy
      rcases le_or_gt k y with hle_k | hlt_k
      · exact gpStepCost_add_two_le_of_three_le hk hle_k
      · rw [gpStepCost_of_lt hlt_k]
        omega
    have hsc : gpMixedDist n k i.val + 2 ≤ min i.val (n - i.val) := by
      rw [gpMixedDist_def]
      rcases le_total i.val (n - i.val) with hxy | hyx
      · exact (Nat.add_le_add_right (min_le_left _ _) 2).trans
          ((hstep i.val (by omega)).trans (by omega))
      · exact (Nat.add_le_add_right (min_le_right _ _) 2).trans
          ((hstep (n - i.val) (by omega)).trans (by omega))
    exact not_mem_uMinus_of_mixed_add_two_le (by omega) hnk hsq i hsc hi
  simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  rcases Nat.lt_or_ge i.val (b + 2) with hx | hnx
  · exact Or.inl ⟨i.val, hx, ZMod.natCast_zmod_val i⟩
  · have hval_lt : i.val < n := ZMod.val_lt i
    let r := n - i.val
    have hr1 : 1 ≤ r := by omega
    have hr_le : r ≤ b + 1 := by omega
    have hir : i = -((r : ℕ) : ZMod n) := zmod_eq_neg_natCast_sub i
    by_cases hr_top : r = b + 1
    · exfalso
      have hneg_t1 : i = -(((b + 1 : ℕ) : ZMod n)) := by simpa [hr_top] using hir
      have hadd_val : (i + (k : ZMod n)).val = k - (b + 1) := by
        have hcast : (((k - (b + 1) : ℕ) : ZMod n)) = i + (k : ZMod n) := by
          rw [hneg_t1, Nat.cast_sub hb_lt_k.le]
          ring
        rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
      have hub : (generalizedPetersenGraph n k).dist (.inl i) (.inr (-(k : ZMod n))) ≤
          k - b := by
        rw [dist_gp_inl_inr_neg_k (by omega) hnk hsq, hadd_val, gpMixedDist_def]
        have hsc : gpStepCost k (k - (b + 1)) = k - (b + 1) := by
          rw [gpStepCost_of_lt (by omega)]
          omega
        have hmin : min (gpStepCost k (k - (b + 1))) (gpStepCost k (n - (k - (b + 1)))) ≤
            gpStepCost k (k - (b + 1)) := min_le_left _ _
        omega
      have hlb : k - b ≤ (generalizedPetersenGraph n k).dist (.inl i) (.inl 0) := by
        rw [dist_gp_inl_inl_zero (by omega) hnk hsq]
        have hiv : i.val = n - (b + 1) := by
          rw [hneg_t1]
          exact zmod_val_neg_natCast (by omega) (by omega)
        rw [hiv]
        refine le_min (by omega) ?_
        rw [gpMixedDist_def, Nat.sub_sub_self (by omega)]
        have h1 : gpStepCost k (b + 1) = min (b + 1) (1 + k - (b + 1)) :=
          gpStepCost_of_lt hb_lt_k
        have h2 : b + 1 ≤ gpStepCost k (n - (b + 1)) := by
          have hmul_le : (b + 1) * k + (b + 1) ≤ n := by
            calc (b + 1) * k + (b + 1) = (b + 1) * (k + 1) := by ring
              _ ≤ k * (k + 1) := Nat.mul_le_mul_right (k + 1) hb_lt_k.le
              _ ≤ n := hn.le
          have hdiv : b + 1 ≤ (n - (b + 1)) / k := by
            calc b + 1 = ((b + 1) * k) / k := (Nat.mul_div_left (b + 1) (by omega)).symm
              _ ≤ (n - (b + 1)) / k := Nat.div_le_div_right (by omega)
          exact hdiv.trans (gpStepCost_ge_div k (n - (b + 1)))
        omega
      omega
    · exact Or.inr ⟨r, ⟨hr1, by omega⟩, hir.symm⟩

private lemma bound_c_mk_lt {n k : ℕ} (hk : 2 ≤ k)
    (hreg : (k = 2 ∧ 13 ≤ n) ∨ (3 ≤ k ∧ k * (k + 1) < n)) :
    (if 2 * k ∣ n then n / (2 * k) else n / (2 * k) + 1) * k < n := by
  have hq : 2 ≤ n / (2 * k) := by
    rcases hreg with ⟨rfl, hn⟩ | ⟨hk3, hnk1⟩
    · exact (by decide : 2 ≤ 13 / (2 * 2)).trans (Nat.div_le_div_right hn)
    · have h4k : 2 * (2 * k) ≤ n := by nlinarith
      calc 2 = (2 * (2 * k)) / (2 * k) := (Nat.mul_div_left 2 (by omega)).symm
        _ ≤ n / (2 * k) := Nat.div_le_div_right h4k
  split_ifs with hdvd
  · obtain ⟨c, hc⟩ := hdvd
    have hc0 : 0 < c := by
      rcases eq_or_ne c 0 with rfl | hne
      · simp at hc; rcases hreg with ⟨rfl, _⟩ | ⟨_, _⟩ <;> omega
      · omega
    rw [hc, Nat.mul_div_cancel_left c (by omega)]
    calc c * k < 2 * c * k := by nlinarith
      _ = 2 * k * c := by ring
  · have hmod : 1 ≤ n % (2 * k) := Nat.pos_of_ne_zero fun hz ↦ hdvd (Nat.dvd_of_mod_eq_zero hz)
    have hdiv : 2 * k * (n / (2 * k)) + n % (2 * k) = n := Nat.div_add_mod n (2 * k)
    have h1 : k < n / (2 * k) * k := by nlinarith
    calc (n / (2 * k) + 1) * k = n / (2 * k) * k + k := by ring
      _ < 2 * k * (n / (2 * k)) + n % (2 * k) := by linarith
      _ = n := hdiv

private lemma bound_c_gpMixedDist_sub_mul_ge {n k s : ℕ} (hk : 2 ≤ k) (hs1 : 1 ≤ s)
    (hsm : s ≤ if 2 * k ∣ n then n / (2 * k) else n / (2 * k) + 1) (hsk_lt : s * k < n) :
    s - 1 ≤ gpMixedDist n k (n - s * k) := by
  let q := n / (2 * k)
  rw [gpMixedDist_def, Nat.sub_sub_self hsk_lt.le, gpStepCost_mul k s (by omega)]
  refine le_min ?_ (by omega)
  by_cases hsq_le : s ≤ q
  · have hmul_q : 2 * k * q ≤ n := Nat.mul_div_le n (2 * k)
    have hsk2 : 2 * (s * k) ≤ n := by
      calc 2 * (s * k) ≤ 2 * (q * k) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right k hsq_le)
        _ = 2 * k * q := by ring
        _ ≤ n := hmul_q
    have hdiv : s ≤ (n - s * k) / k := by
      calc s = (s * k) / k := (Nat.mul_div_left s (by omega)).symm
        _ ≤ (n - s * k) / k := Nat.div_le_div_right (by omega)
    exact (Nat.sub_le s 1).trans (hdiv.trans (gpStepCost_ge_div k (n - s * k)))
  · have hsq1 : s = q + 1 := by
      dsimp [q] at hsq_le ⊢
      split_ifs at hsm <;> omega
    have hnotdvd : ¬ 2 * k ∣ n := by
      dsimp [q] at hsq_le
      split_ifs at hsm with hdvd
      · omega
      · exact hdvd
    have hrem1 : 1 ≤ n % (2 * k) :=
      Nat.pos_of_ne_zero fun hz ↦ hnotdvd (Nat.dvd_of_mod_eq_zero hz)
    have hrem_lt : n % (2 * k) < 2 * k := Nat.mod_lt n (by omega)
    have hdiv_n : 2 * k * q + n % (2 * k) = n := Nat.div_add_mod n (2 * k)
    rcases eq_or_ne q 0 with hq0 | hq_ne0
    · have hs1' : s - 1 = 0 := by omega
      rw [hs1']
      exact Nat.zero_le _
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq_ne0
      have hxs_eq : n - s * k = (q - 1) * k + n % (2 * k) := by
        have hsk_eq : s * k = q * k + k := by rw [hsq1, add_one_mul]
        have hqk_eq : q * k = (q - 1) * k + k := by
          calc q * k = (q - 1 + 1) * k := by rw [Nat.sub_add_cancel hq1]
            _ = (q - 1) * k + k := add_one_mul _ _
        have h2kq : 2 * k * q = q * k + q * k := by ring
        omega
      rcases le_or_gt k (n % (2 * k)) with hrk | hrk
      · have hge_qk : q * k ≤ n - s * k := by
          have hqk_eq : q * k = (q - 1) * k + k := by
            calc q * k = (q - 1 + 1) * k := by rw [Nat.sub_add_cancel hq1]
              _ = (q - 1) * k + k := add_one_mul _ _
          omega
        have hdiv : q ≤ (n - s * k) / k := by
          calc q = (q * k) / k := (Nat.mul_div_left q (by omega)).symm
            _ ≤ (n - s * k) / k := Nat.div_le_div_right hge_qk
        have hge := hdiv.trans (gpStepCost_ge_div k (n - s * k))
        omega
      · have hdiv_xs : (n - s * k) / k = q - 1 := by
          have heq : n - s * k = n % (2 * k) + k * (q - 1) := by rw [hxs_eq]; ring
          rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrk, zero_add]
        have hmod_xs : (n - s * k) % k = n % (2 * k) := by
          have heq : n - s * k = n % (2 * k) + k * (q - 1) := by rw [hxs_eq]; ring
          rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrk]
        rw [gpStepCost_def, hdiv_xs, hmod_xs]
        omega

private lemma bound_c_min_xs_ge {n k s : ℕ} (hk : 2 ≤ k) (hs1 : 1 ≤ s)
    (hsm : s ≤ if 2 * k ∣ n then n / (2 * k) else n / (2 * k) + 1)
    (hreg : (k = 2 ∧ 13 ≤ n) ∨ (3 ≤ k ∧ k * (k + 1) < n)) :
    s + 1 ≤ min (n - s * k) (s * k) := by
  let q := n / (2 * k)
  refine le_min ?_ (by nlinarith)
  rcases hreg with ⟨rfl, hn⟩ | ⟨hk3, hnk1⟩
  · have hq3 : 3 ≤ q := (by decide : 3 ≤ 13 / (2 * 2)).trans (Nat.div_le_div_right hn)
    by_cases hsq_le : s ≤ q
    · have hmul_q : 2 * 2 * q ≤ n := Nat.mul_div_le n (2 * 2)
      omega
    · have hsq1 : s = q + 1 := by
        dsimp [q] at hsq_le ⊢
        split_ifs at hsm <;> omega
      have hnotdvd : ¬ 2 * 2 ∣ n := by
        dsimp [q] at hsq_le
        split_ifs at hsm with hdvd
        · omega
        · exact hdvd
      have hrem1 : 1 ≤ n % (2 * 2) :=
        Nat.pos_of_ne_zero fun hz ↦ hnotdvd (Nat.dvd_of_mod_eq_zero hz)
      have hdiv_n : 2 * 2 * q + n % (2 * 2) = n := Nat.div_add_mod n (2 * 2)
      omega
  · have hq2 : 2 ≤ q := by
      have h4k : 2 * (2 * k) ≤ n := by nlinarith
      calc 2 = (2 * (2 * k)) / (2 * k) := (Nat.mul_div_left 2 (by omega)).symm
        _ ≤ n / (2 * k) := Nat.div_le_div_right h4k
    by_cases hsq_le : s ≤ q
    · have hmul_q : 2 * k * q ≤ n := Nat.mul_div_le n (2 * k)
      have hsk2 : 2 * (s * k) ≤ n := by
        calc 2 * (s * k) ≤ 2 * (q * k) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right k hsq_le)
          _ = 2 * k * q := by ring
          _ ≤ n := hmul_q
      have hsk_ge : s + 1 ≤ s * k := by nlinarith
      omega
    · have hsq1 : s = q + 1 := by
        dsimp [q] at hsq_le ⊢
        split_ifs at hsm <;> omega
      have hnotdvd : ¬ 2 * k ∣ n := by
        dsimp [q] at hsq_le
        split_ifs at hsm with hdvd
        · omega
        · exact hdvd
      have hrem1 : 1 ≤ n % (2 * k) :=
        Nat.pos_of_ne_zero fun hz ↦ hnotdvd (Nat.dvd_of_mod_eq_zero hz)
      have hdiv_n : 2 * k * q + n % (2 * k) = n := Nat.div_add_mod n (2 * k)
      have hqm1_mul : 3 * (q - 1) ≤ (q - 1) * k := by
        calc 3 * (q - 1) = (q - 1) * 3 := by ring
          _ ≤ (q - 1) * k := Nat.mul_le_mul_left (q - 1) hk3
      have h2kq_eq : 2 * k * q = (q + 1) * k + (q - 1) * k := by
        have h1 : (q + 1) + (q - 1) = 2 * q := by omega
        calc 2 * k * q = 2 * q * k := by ring
          _ = ((q + 1) + (q - 1)) * k := by rw [h1]
          _ = (q + 1) * k + (q - 1) * k := add_mul _ _ _
      rw [hsq1]
      omega

private lemma bound_c_plus_ge {n k : ℕ} [NeZero n] (hk : 2 ≤ k)
    (hnk : 2 * k < n) (hsq : k ^ 2 ≤ n)
    (hreg : (k = 2 ∧ 13 ≤ n) ∨ (3 ≤ k ∧ k * (k + 1) < n)) :
    let q := n / (2 * k)
    let m := if 2 * k ∣ n then q else q + 1
    m ≤ (Finset.univ.filter fun i : ZMod n ↦
      (generalizedPetersenGraph n k).dist (.inl i) (.inr (-(k : ZMod n))) <
        (generalizedPetersenGraph n k).dist (.inl i) (.inl 0) ∧
      ¬ ((generalizedPetersenGraph n k).dist (.inl i) (.inr (-(k : ZMod n))) <
        (generalizedPetersenGraph n k).dist (.inr i) (.inr 0))).card ∧
    m ≤ (Finset.univ.filter fun j : ZMod n ↦
      (generalizedPetersenGraph n k).dist (.inr j) (.inr (-(k : ZMod n))) <
        (generalizedPetersenGraph n k).dist (.inr j) (.inl 0)).card := by
  intro q m
  have hmk_lt : m * k < n := bound_c_mk_lt hk hreg
  let f : ℕ → ZMod n := fun s ↦ -((s * k : ℕ) : ZMod n)
  have hinj : Set.InjOn f (Finset.Icc 1 m : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have hcast : ((a * k : ℕ) : ZMod n) = ((b * k : ℕ) : ZMod n) := neg_inj.mp hab
    have hval := congrArg ZMod.val hcast
    have ha_lt : a * k < n := lt_of_le_of_lt (Nat.mul_le_mul_right k ha.2) hmk_lt
    have hb_lt : b * k < n := lt_of_le_of_lt (Nat.mul_le_mul_right k hb.2) hmk_lt
    rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
    exact mul_right_cancel₀ (by omega) hval
  have hcard_img : ((Finset.Icc 1 m).image f).card = m := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have hstep : ∀ s ∈ Finset.Icc 1 m,
      (generalizedPetersenGraph n k).dist (.inl (f s)) (.inr (-(k : ZMod n))) = s ∧
      (generalizedPetersenGraph n k).dist (.inr (f s)) (.inr 0) ≤ s ∧
      s + 1 ≤ (generalizedPetersenGraph n k).dist (.inl (f s)) (.inl 0) ∧
      (generalizedPetersenGraph n k).dist (.inr (f s)) (.inr (-(k : ZMod n))) ≤ s - 1 ∧
      s ≤ (generalizedPetersenGraph n k).dist (.inr (f s)) (.inl 0) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    obtain ⟨hs1, hsm⟩ := hs
    have hsk_lt : s * k < n := lt_of_le_of_lt (Nat.mul_le_mul_right k hsm) hmk_lt
    have hs1k_lt : (s - 1) * k < n :=
      lt_of_le_of_lt (Nat.mul_le_mul_right k (Nat.sub_le s 1)) hsk_lt
    have hxs_val : (f s).val = n - s * k := by
      have hsk_pos : 1 ≤ s * k := by nlinarith
      exact zmod_val_neg_natCast hsk_pos hsk_lt
    have hadd_eq : f s + (k : ZMod n) = -(((s - 1) * k : ℕ) : ZMod n) := by
      dsimp [f]
      have hmul : (s - 1) * k + k = s * k := by
        calc (s - 1) * k + k = (s - 1 + 1) * k := by rw [add_one_mul]
          _ = s * k := by rw [Nat.sub_add_cancel hs1]
      have hcast : (((s - 1) * k + k : ℕ) : ZMod n) = ((s * k : ℕ) : ZMod n) :=
        congrArg Nat.cast hmul
      rw [← hcast]
      push_cast
      ring
    have hsub_val : (-(k : ZMod n) - f s).val = (s - 1) * k := by
      have heq : -(k : ZMod n) - f s = (((s - 1) * k : ℕ) : ZMod n) := by
        have h1 := congrArg Neg.neg hadd_eq
        simpa [sub_eq_add_neg, add_comm] using h1
      rw [heq, ZMod.val_natCast_of_lt hs1k_lt]
    have hadd_val : gpMixedDist n k (f s + (k : ZMod n)).val = s - 1 := by
      rw [hadd_eq, gpMixedDist_neg_val, ZMod.val_natCast_of_lt hs1k_lt, gpMixedDist_def,
        gpStepCost_mul k (s - 1) (by omega)]
      refine min_eq_left ?_
      have hs1_le_q : s - 1 ≤ q := by
        dsimp [m, q] at hsm ⊢
        split_ifs at hsm <;> omega
      have hmul_q : 2 * k * q ≤ n := Nat.mul_div_le n (2 * k)
      have hs1k2 : 2 * ((s - 1) * k) ≤ n := by
        calc 2 * ((s - 1) * k) ≤ 2 * (q * k) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right k hs1_le_q)
          _ = 2 * k * q := by ring
          _ ≤ n := hmul_q
      have hdiv : s - 1 ≤ (n - (s - 1) * k) / k := by
        calc s - 1 = ((s - 1) * k) / k := (Nat.mul_div_left (s - 1) (by omega)).symm
          _ ≤ (n - (s - 1) * k) / k := Nat.div_le_div_right (by omega)
      exact hdiv.trans (gpStepCost_ge_div k (n - (s - 1) * k))
    have hdist_inl_negk :
        (generalizedPetersenGraph n k).dist (.inl (f s)) (.inr (-(k : ZMod n))) = s := by
      rw [dist_gp_inl_inr_neg_k hk hnk hsq, hadd_val]
      omega
    have hdist_inr_zero : (generalizedPetersenGraph n k).dist (.inr (f s)) (.inr 0) ≤ s := by
      rw [dist_gp_inr_inr_zero hk hnk hsq, hxs_val]
      exact (min_le_left _ _).trans (gpPureInnerDist_mul_sub_le (by omega) hsk_lt.le)
    have hdist_inr_negk :
        (generalizedPetersenGraph n k).dist (.inr (f s)) (.inr (-(k : ZMod n))) ≤ s - 1 := by
      rw [dist_gp_inr_inr_neg_k hk hnk hsq, hsub_val]
      exact (min_le_left _ _).trans (gpPureInnerDist_mul_le n k (s - 1) (by omega))
    have hmixed_xs := bound_c_gpMixedDist_sub_mul_ge hk hs1 hsm hsk_lt
    have hmin_xs := bound_c_min_xs_ge hk hs1 hsm hreg
    have hdist_inl_zero : s + 1 ≤ (generalizedPetersenGraph n k).dist (.inl (f s)) (.inl 0) := by
      rw [dist_gp_inl_inl_zero hk hnk hsq, hxs_val, Nat.sub_sub_self hsk_lt.le]
      exact le_min hmin_xs (by omega)
    have hdist_inr_zero_inl : s ≤ (generalizedPetersenGraph n k).dist (.inr (f s)) (.inl 0) := by
      rw [dist_gp_inr_inl_zero hk hnk hsq, hxs_val]
      omega
    exact ⟨hdist_inl_negk, hdist_inr_zero, hdist_inl_zero, hdist_inr_negk, hdist_inr_zero_inl⟩
  refine ⟨?_, ?_⟩
  · rw [← hcard_img]
    refine Finset.card_le_card fun i hi ↦ ?_
    rw [Finset.mem_image] at hi
    rcases hi with ⟨s, hs, rfl⟩
    obtain ⟨h1, h2, h3, _, _⟩ := hstep s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · rw [← hcard_img]
    refine Finset.card_le_card fun i hi ↦ ?_
    rw [Finset.mem_image] at hi
    rcases hi with ⟨s, hs, rfl⟩
    obtain ⟨_, _, _, h4, h5⟩ := hstep s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    omega

end DihedralSwapBounds

/-! ### 4. Unified Dihedral-Swap Refutation & Sharp Parity Theorems -/

section UnifiedRefutation

private lemma card_gpCloserFinset_eq_add {n k : ℕ} [NeZero n] (x y : ZMod n ⊕ ZMod n) :
    (gpCloserFinset n k x y).card =
      (Finset.univ.filter fun i : ZMod n ↦
        gpClosedDist n k (.inl i) x < gpClosedDist n k (.inl i) y).card +
      (Finset.univ.filter fun j : ZMod n ↦
        gpClosedDist n k (.inr j) x < gpClosedDist n k (.inr j) y).card := by
  let U : Finset (ZMod n) :=
    Finset.univ.filter fun i : ZMod n ↦ gpClosedDist n k (.inl i) x < gpClosedDist n k (.inl i) y
  let V : Finset (ZMod n) :=
    Finset.univ.filter fun j : ZMod n ↦ gpClosedDist n k (.inr j) x < gpClosedDist n k (.inr j) y
  let fL : ZMod n ↪ ZMod n ⊕ ZMod n := ⟨Sum.inl, Sum.inl_injective⟩
  let fR : ZMod n ↪ ZMod n ⊕ ZMod n := ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint (U.map fL) (V.map fR) := by
    rw [Finset.disjoint_left]
    rintro w hw1 hw2
    simp only [Finset.mem_map, fL, fR, Function.Embedding.coeFn_mk] at hw1 hw2
    rcases hw1 with ⟨i, _, rfl⟩
    rcases hw2 with ⟨j, _, h⟩
    cases h
  have hset : gpCloserFinset n k x y = U.map fL ∪ V.map fR := by
    ext (i | j) <;> simp [mem_gpCloserFinset, U, V, fL, fR]
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private lemma not_isLDistanceBalanced_two_gp_of_dihedralSwap {n k : ℕ} [NeZero n]
    (hk : 2 ≤ k) (hn13 : 13 ≤ n) (hnk : 2 * k < n) (hsq : k ^ 2 ≤ n)
    (hreg : (k = 2 ∧ 13 ≤ n) ∨ (3 ≤ k ∧ k * (k + 1) < n))
    (hm : let q := n / (2 * k); let m := if 2 * k ∣ n then q else q + 1
      (Finset.univ.filter fun i : ZMod n ↦
        (generalizedPetersenGraph n k).dist (.inl i) (.inl 0) <
          (generalizedPetersenGraph n k).dist (.inl i) (.inr (-(k : ZMod n)))).card + 1 <
        2 * m) :
    ¬ (generalizedPetersenGraph n k).IsLDistanceBalanced 2 := by
  classical
  rw [isLDistanceBalanced_two_generalizedPetersenGraph_iff (by omega) hnk]
  rintro ⟨_, hk0⟩
  rw [areDistanceBalanced_iff_ncard_eq,
    ncard_closerSet_gp_eq_card_gpCloserFinset hk hnk hsq,
    ncard_closerSet_gp_eq_card_gpCloserFinset hk hnk hsq,
    card_gpCloserFinset_eq_add, card_gpCloserFinset_eq_add] at hk0
  have hconv : ∀ (P : ZMod n → Prop) [DecidablePred P] (Q : ZMod n → Prop) [DecidablePred Q],
      (∀ i, P i ↔ Q i) → (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
    intro P _ Q _ hpq
    congr 1
    ext i
    simp [hpq i]
  let Uplus := Finset.univ.filter fun i : ZMod n ↦
    (generalizedPetersenGraph n k).dist (.inl i) (.inr (-(k : ZMod n))) <
      (generalizedPetersenGraph n k).dist (.inl i) (.inl 0)
  let Vplus := Finset.univ.filter fun j : ZMod n ↦
    (generalizedPetersenGraph n k).dist (.inr j) (.inr (-(k : ZMod n))) <
      (generalizedPetersenGraph n k).dist (.inr j) (.inl 0)
  let Uminus := Finset.univ.filter fun i : ZMod n ↦
    (generalizedPetersenGraph n k).dist (.inl i) (.inl 0) <
      (generalizedPetersenGraph n k).dist (.inl i) (.inr (-(k : ZMod n)))
  let Vminus := Finset.univ.filter fun j : ZMod n ↦
    (generalizedPetersenGraph n k).dist (.inr j) (.inl 0) <
      (generalizedPetersenGraph n k).dist (.inr j) (.inr (-(k : ZMod n)))
  let VminusTilde := Finset.univ.filter fun i : ZMod n ↦
    (generalizedPetersenGraph n k).dist (.inl i) (.inr (-(k : ZMod n))) <
      (generalizedPetersenGraph n k).dist (.inr i) (.inr 0)
  have hcard_eq : Uminus.card + Vminus.card = Uplus.card + Vplus.card := by
    have h1 := hconv
      (fun i : ZMod n ↦ gpClosedDist n k (.inl i) (.inl 0) <
        gpClosedDist n k (.inl i) (.inr (-(k : ZMod n))))
      (fun i : ZMod n ↦ (generalizedPetersenGraph n k).dist (.inl i) (.inl 0) <
        (generalizedPetersenGraph n k).dist (.inl i) (.inr (-(k : ZMod n))))
      fun i ↦ by simp [dist_generalizedPetersenGraph_eq_gpClosedDist hk hnk hsq]
    have h2 := hconv
      (fun j : ZMod n ↦ gpClosedDist n k (.inr j) (.inl 0) <
        gpClosedDist n k (.inr j) (.inr (-(k : ZMod n))))
      (fun j : ZMod n ↦ (generalizedPetersenGraph n k).dist (.inr j) (.inl 0) <
        (generalizedPetersenGraph n k).dist (.inr j) (.inr (-(k : ZMod n))))
      fun j ↦ by simp [dist_generalizedPetersenGraph_eq_gpClosedDist hk hnk hsq]
    have h3 := hconv
      (fun i : ZMod n ↦ gpClosedDist n k (.inl i) (.inr (-(k : ZMod n))) <
        gpClosedDist n k (.inl i) (.inl 0))
      (fun i : ZMod n ↦ (generalizedPetersenGraph n k).dist (.inl i) (.inr (-(k : ZMod n))) <
        (generalizedPetersenGraph n k).dist (.inl i) (.inl 0))
      fun i ↦ by simp [dist_generalizedPetersenGraph_eq_gpClosedDist hk hnk hsq]
    have h4 := hconv
      (fun j : ZMod n ↦ gpClosedDist n k (.inr j) (.inr (-(k : ZMod n))) <
        gpClosedDist n k (.inr j) (.inl 0))
      (fun j : ZMod n ↦ (generalizedPetersenGraph n k).dist (.inr j) (.inr (-(k : ZMod n))) <
        (generalizedPetersenGraph n k).dist (.inr j) (.inl 0))
      fun j ↦ by simp [dist_generalizedPetersenGraph_eq_gpClosedDist hk hnk hsq]
    rw [h1, h2, h3, h4] at hk0
    exact hk0
  have hswap : Vminus.card = VminusTilde.card := by
    let φ := gpDihedralSwap n k (-(k : ZMod n))
    let f : ZMod n → ZMod n := fun i ↦ -(k : ZMod n) - i
    have hinj : Function.Injective f := fun a b hab ↦ by
      have hsub := congrArg f hab
      dsimp [f] at hsub
      simpa [sub_sub_cancel] using hsub
    have himg : VminusTilde.image f = Vminus := by
      ext j
      rw [Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp only [VminusTilde, Vminus, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hd1 : (generalizedPetersenGraph n k).dist (.inr (f i)) (.inl 0) =
            (generalizedPetersenGraph n k).dist (.inl i) (.inr (-(k : ZMod n))) := by
          have h := φ.dist_eq (.inr i) (.inl (-(k : ZMod n)))
          simp only [φ, gpDihedralSwap_apply_inr, gpDihedralSwap_apply_inl, sub_self] at h
          rw [h, dist_gp_inr_inl_neg_k hk hnk hsq]
        have hd2 : (generalizedPetersenGraph n k).dist (.inr (f i)) (.inr (-(k : ZMod n))) =
            (generalizedPetersenGraph n k).dist (.inr i) (.inr 0) := by
          have h := φ.dist_eq (.inr i) (.inr 0)
          simp only [φ, gpDihedralSwap_apply_inr, sub_zero] at h
          exact h
        rw [hd1, hd2]
        exact hi
      · intro hj
        refine ⟨f j, ?_, by dsimp [f]; ring⟩
        simp only [VminusTilde, Vminus, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hd1 : (generalizedPetersenGraph n k).dist (.inl (f j)) (.inr (-(k : ZMod n))) =
            (generalizedPetersenGraph n k).dist (.inr j) (.inl 0) := by
          rw [← dist_gp_inr_inl_neg_k hk hnk hsq]
          have h := φ.dist_eq (.inr j) (.inl 0)
          simpa [φ, f, gpDihedralSwap_apply_inr, gpDihedralSwap_apply_inl, sub_zero] using h
        have hd2 : (generalizedPetersenGraph n k).dist (.inr (f j)) (.inr 0) =
            (generalizedPetersenGraph n k).dist (.inr j) (.inr (-(k : ZMod n))) := by
          have h := φ.dist_eq (.inr j) (.inr (-(k : ZMod n)))
          simpa [φ, f, gpDihedralSwap_apply_inr, sub_self] using h
        rw [hd1, hd2]
        exact hj
    rw [← himg, Finset.card_image_of_injective _ hinj]
  have ha := bound_a_vMinusTilde_sdiff_uPlus hk hn13 hnk hsq hreg
  have hc := bound_c_plus_ge hk hnk hsq hreg
  have ha' : (VminusTilde \ Uplus).card ≤ 1 := by
    convert ha using 2
    ext i
    simp [Uplus, VminusTilde]
  have hc1 : (if 2 * k ∣ n then n / (2 * k) else n / (2 * k) + 1) ≤ (Uplus \ VminusTilde).card := by
    convert hc.1 using 2
    ext i
    simp [Uplus, VminusTilde]
  have hc2 : (if 2 * k ∣ n then n / (2 * k) else n / (2 * k) + 1) ≤ Vplus.card := hc.2
  have hm' : Uminus.card + 1 < 2 * (if 2 * k ∣ n then n / (2 * k) else n / (2 * k) + 1) := by
    convert hm using 2
  have h1 : VminusTilde.card = (VminusTilde \ Uplus).card + (VminusTilde ∩ Uplus).card :=
    (Finset.card_sdiff_add_card_inter VminusTilde Uplus).symm
  have h2 : Uplus.card = (Uplus \ VminusTilde).card + (Uplus ∩ VminusTilde).card :=
    (Finset.card_sdiff_add_card_inter Uplus VminusTilde).symm
  have h3 : (VminusTilde ∩ Uplus).card = (Uplus ∩ VminusTilde).card := by
    rw [Finset.inter_comm]
  omega

private lemma two_mul_m_ge_of_mul_lt {n k t : ℕ} (hk : 1 ≤ k)
    (hn : (t + 1) * (2 * k) < n) :
    2 * (t + 2) ≤ 2 * (if 2 * k ∣ n then n / (2 * k) else n / (2 * k) + 1) := by
  split_ifs with hdvd
  · obtain ⟨c, hc⟩ := hdvd
    rw [hc, Nat.mul_div_cancel_left c (by omega)]
    have hc_ge : t + 2 ≤ c := by nlinarith
    omega
  · have hdiv : t + 1 ≤ n / (2 * k) := by
      calc t + 1 = ((t + 1) * (2 * k)) / (2 * k) := (Nat.mul_div_left (t + 1) (by omega)).symm
        _ ≤ n / (2 * k) := Nat.div_le_div_right (by omega)
    omega

/-- Sharp general parity bound for even shifts: if `4 ≤ k` is even and `k * (k + 2) < n`, then
`GP(n, k)` is not $2$-distance-balanced. -/
theorem not_isLDistanceBalanced_two_gp_of_even_of_mul_add_two_lt {n k : ℕ} (hk : 4 ≤ k)
    (heven : Even k) (hn : k * (k + 2) < n) :
    ¬ (generalizedPetersenGraph n k).IsLDistanceBalanced 2 := by
  have : NeZero n := ⟨by nlinarith⟩
  have hn13 : 13 ≤ n := by nlinarith
  have hnk : 2 * k < n := by nlinarith
  have hsq : k ^ 2 ≤ n := by nlinarith
  have hk3 : 3 ≤ k := by omega
  have hkn : k * (k + 1) < n := by nlinarith
  have hub := bound_b_uMinus_three_le hk3 hkn
  obtain ⟨t, rfl⟩ := heven
  have hmul : (t + 1) * (2 * (t + t)) < n := by
    have : (t + t) * (t + t + 2) = (t + 1) * (2 * (t + t)) := by ring
    omega
  have h2m := two_mul_m_ge_of_mul_lt (by omega) hmul
  exact not_isLDistanceBalanced_two_gp_of_dihedralSwap (by omega) hn13 hnk hsq
    (Or.inr ⟨by omega, by nlinarith⟩) (by omega)

/-- Sharp general parity bound for odd shifts: if `3 ≤ k` is odd and `k * (k + 1) < n`, then
`GP(n, k)` is not $2$-distance-balanced. -/
theorem not_isLDistanceBalanced_two_gp_of_odd_of_mul_add_one_lt {n k : ℕ} (hk : 3 ≤ k)
    (hodd : Odd k) (hn : k * (k + 1) < n) :
    ¬ (generalizedPetersenGraph n k).IsLDistanceBalanced 2 := by
  have : NeZero n := ⟨by nlinarith⟩
  have hn13 : 13 ≤ n := by nlinarith
  have hnk : 2 * k < n := by nlinarith
  have hsq : k ^ 2 ≤ n := by nlinarith
  have hub := bound_b_uMinus_three_le hk hn
  obtain ⟨t, rfl⟩ := hodd
  have hmul : (t + 1) * (2 * (2 * t + 1)) < n := by
    have : (2 * t + 1) * (2 * t + 1 + 1) = (t + 1) * (2 * (2 * t + 1)) := by ring
    omega
  have h2m := two_mul_m_ge_of_mul_lt (by omega) hmul
  exact not_isLDistanceBalanced_two_gp_of_dihedralSwap (by omega) hn13 hnk hsq
    (Or.inr ⟨hk, hn⟩) (by omega)

end UnifiedRefutation

/-! ### 5. Main Theorems and Intended-Domain Witnesses -/

section MainTheorems

/-- For even `k ≥ 6` and `(5 : ℚ) / 4 * (k : ℚ) ^ 2 + 2 * (k : ℚ) < (n : ℚ)`, the generalized
Petersen graph `GP(n, k)` is not $2$-distance-balanced. -/
theorem not_isLDistanceBalanced_two_gp_of_even {n k : ℕ} (hk : 6 ≤ k) (heven : Even k)
    (hn : (5 : ℚ) / 4 * (k : ℚ) ^ 2 + 2 * (k : ℚ) < (n : ℚ)) :
    ¬ (generalizedPetersenGraph n k).IsLDistanceBalanced 2 := by
  have hmul_q : ((k * (k + 2) : ℕ) : ℚ) < (n : ℚ) := by
    have hle : ((k * (k + 2) : ℕ) : ℚ) ≤ (5 : ℚ) / 4 * (k : ℚ) ^ 2 + 2 * (k : ℚ) := by
      push_cast
      nlinarith
    exact hle.trans_lt hn
  have hmul : k * (k + 2) < n := by exact_mod_cast hmul_q
  exact not_isLDistanceBalanced_two_gp_of_even_of_mul_add_two_lt (by omega) heven hmul

/-- For odd `k ≥ 5` and `(7 : ℚ) / 4 * (k : ℚ) ^ 2 + (3 : ℚ) / 4 * (k : ℚ) < (n : ℚ)`, the
generalized Petersen graph `GP(n, k)` is not $2$-distance-balanced. -/
theorem not_isLDistanceBalanced_two_gp_of_odd {n k : ℕ} (hk : 5 ≤ k) (hodd : Odd k)
    (hn : (7 : ℚ) / 4 * (k : ℚ) ^ 2 + (3 : ℚ) / 4 * (k : ℚ) < (n : ℚ)) :
    ¬ (generalizedPetersenGraph n k).IsLDistanceBalanced 2 := by
  have hmul_q : ((k * (k + 1) : ℕ) : ℚ) < (n : ℚ) := by
    have hle : ((k * (k + 1) : ℕ) : ℚ) ≤ (7 : ℚ) / 4 * (k : ℚ) ^ 2 + (3 : ℚ) / 4 * (k : ℚ) := by
      have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 1 ≤ k)
      push_cast
      nlinarith
    exact hle.trans_lt hn
  have hmul : k * (k + 1) < n := by exact_mod_cast hmul_q
  exact not_isLDistanceBalanced_two_gp_of_odd_of_mul_add_one_lt (by omega) hodd hmul

/-- For every `n > 10`, the generalized Petersen graph `GP(n, 2)` is not
$2$-distance-balanced. -/
theorem not_isLDistanceBalanced_two_gp_two_of_ten_lt {n : ℕ} (hn : 10 < n) :
    ¬ (generalizedPetersenGraph n 2).IsLDistanceBalanced 2 := by
  rcases eq_or_ne n 11 with rfl | hn11
  · exact not_isLDistanceBalanced_two_gp_eleven_two
  · rcases eq_or_ne n 12 with rfl | hn12
    · exact not_isLDistanceBalanced_two_gp_twelve_two
    · have hn13 : 13 ≤ n := by omega
      have : NeZero n := ⟨by omega⟩
      have hub := bound_b_uMinus_two (n := n) hn13
      have h2m : 8 ≤ 2 * (if 2 * 2 ∣ n then n / (2 * 2) else n / (2 * 2) + 1) := by
        split_ifs with hdvd
        · obtain ⟨c, hc⟩ := hdvd
          rw [hc, Nat.mul_div_cancel_left c (by decide)]
          have hc4 : 4 ≤ c := by omega
          omega
        · have hdiv : 3 ≤ n / (2 * 2) := by
            calc 3 = 13 / (2 * 2) := by decide
              _ ≤ n / (2 * 2) := Nat.div_le_div_right hn13
          omega
      exact not_isLDistanceBalanced_two_gp_of_dihedralSwap (by decide) hn13 (by omega) (by omega)
        (Or.inl ⟨rfl, hn13⟩) (by omega)

/-- For every `n > 10`, the generalized Petersen graph `GP(n, 3)` is not
$2$-distance-balanced. -/
theorem not_isLDistanceBalanced_two_gp_three_of_ten_lt {n : ℕ} (hn : 10 < n) :
    ¬ (generalizedPetersenGraph n 3).IsLDistanceBalanced 2 := by
  rcases eq_or_ne n 11 with rfl | hn11
  · exact not_isLDistanceBalanced_two_gp_eleven_three
  · rcases eq_or_ne n 12 with rfl | hn12
    · exact not_isLDistanceBalanced_two_gp_twelve_three
    · exact not_isLDistanceBalanced_two_gp_of_odd_of_mul_add_one_lt (by decide) (by decide)
        (by omega)

/-- For every `n > 21`, the generalized Petersen graph `GP(n, 4)` is not
$2$-distance-balanced. -/
theorem not_isLDistanceBalanced_two_gp_four_of_twentyOne_lt {n : ℕ} (hn : 21 < n) :
    ¬ (generalizedPetersenGraph n 4).IsLDistanceBalanced 2 := by
  rcases eq_or_ne n 22 with rfl | hn22
  · exact not_isLDistanceBalanced_two_gp_twentyTwo_four
  · rcases eq_or_ne n 23 with rfl | hn23
    · exact not_isLDistanceBalanced_two_gp_twentyThree_four
    · rcases eq_or_ne n 24 with rfl | hn24
      · exact not_isLDistanceBalanced_two_gp_twentyFour_four
      · exact not_isLDistanceBalanced_two_gp_of_even_of_mul_add_two_lt (by decide) (by decide)
          (by omega)

/-- Combined small-parameter non-$2$-distance-balancedness for `GP(n, k)` when `k = 2` and
`n > 10`, `k = 3` and `n > 10`, or `k = 4` and `n > 21`. -/
theorem not_isLDistanceBalanced_two_gp_of_small_k {n k : ℕ}
    (h : (k = 2 ∧ 10 < n) ∨ (k = 3 ∧ 10 < n) ∨ (k = 4 ∧ 21 < n)) :
    ¬ (generalizedPetersenGraph n k).IsLDistanceBalanced 2 := by
  rcases h with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · exact not_isLDistanceBalanced_two_gp_two_of_ten_lt hn
  · exact not_isLDistanceBalanced_two_gp_three_of_ten_lt hn
  · exact not_isLDistanceBalanced_two_gp_four_of_twentyOne_lt hn

/-- Unconditional confirmation of the `ℓ = 2` case of the Miklavič–Šparl conjecture for every
`k ≥ 2`: whenever `miklavicSparlThreshold k < n`, `GP(n, k)` is not $2$-distance-balanced. -/
theorem not_isLDistanceBalanced_two_gp_of_miklavicSparlThreshold_lt {n k : ℕ} (hk : 2 ≤ k)
    (hn : miklavicSparlThreshold k < n) :
    ¬ (generalizedPetersenGraph n k).IsLDistanceBalanced 2 := by
  by_cases hk2 : k = 2
  · subst hk2
    rw [miklavicSparlThreshold_two] at hn
    exact not_isLDistanceBalanced_two_gp_two_of_ten_lt (by omega)
  · have hk3 : 3 ≤ k := by omega
    rcases Nat.even_or_odd k with heven | hodd
    · rw [miklavicSparlThreshold_of_even hk3 heven] at hn
      have hk4 : 4 ≤ k := by
        obtain ⟨t, rfl⟩ := heven
        omega
      exact not_isLDistanceBalanced_two_gp_of_even_of_mul_add_two_lt hk4 heven hn
    · rw [miklavicSparlThreshold_of_odd hodd] at hn
      have hmul : k * (k + 1) < n := by nlinarith
      exact not_isLDistanceBalanced_two_gp_of_odd_of_mul_add_one_lt hk3 hodd hmul

/-- Non-vacuity witness for the even-shift theorem: `GP(58, 6)` is not $2$-distance-balanced. -/
theorem not_isLDistanceBalanced_two_gp_fiftyEight_six :
    ¬ (generalizedPetersenGraph 58 6).IsLDistanceBalanced 2 :=
  not_isLDistanceBalanced_two_gp_of_even (by decide) (by decide) (by norm_num)

/-- Non-vacuity witness for the odd-shift theorem: `GP(48, 5)` is not $2$-distance-balanced. -/
theorem not_isLDistanceBalanced_two_gp_fortyEight_five :
    ¬ (generalizedPetersenGraph 48 5).IsLDistanceBalanced 2 :=
  not_isLDistanceBalanced_two_gp_of_odd (by decide) (by decide) (by norm_num)

end MainTheorems

end Papers.arxiv_2407_02635
