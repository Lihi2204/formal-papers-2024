module

/- Source paper attribution (adapted work):
   Adapted from: Hongnan Chen, Fenglin Huang, Sihui Zhang, "On the length of an
   arithmetic progression of the form 3^x+2^y", arXiv:2401.14125v1 (2024-01-25),
   https://arxiv.org/abs/2401.14125v1. Copyright (c) 2024 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2401_14125.Basic

import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2401_14125.Divisibility
import Papers.arxiv_2401_14125.TermTypes

/-!
# Elimination of Length-7 Progressions with `Nat.log 3 (a + 6 * d) ≤ 8`

Exhaustive verification eliminating all strictly increasing length-`7` arithmetic progressions
`a, a + d, ..., a + 6 * d` of the form `3 ^ x + 2 ^ y` with `Nat.log 3 (a + 6 * d) ≤ 8`
(equivalently `a + 6 * d < 19683`), establishing `9 ≤ Nat.log 3 (a + 6 * d)` in Lean with
standard axioms, together with a concrete length-`6` sharpness witness below `19683`.

## Main declarations

* `Papers.arxiv_2401_14125.not_existsThreePowAddTwoPowAP_seven_of_lt_19683`: no strictly increasing
  length-`7` arithmetic progression of the form `3 ^ x + 2 ^ y` satisfies `a + 6 * d < 19683`.
* `Papers.arxiv_2401_14125.nine_le_log_three_of_ap7`: any strictly increasing length-`7` arithmetic
  progression of the form `3 ^ x + 2 ^ y` satisfies `9 ≤ Nat.log 3 (a + 6 * d)`.
* `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_six_lt_19683`: concrete sharpness check
  (`a = 3`, `d = 2`, `a + 5 * d = 13 < 19683`, `Nat.log 3 13 = 2 ≤ 8`) showing length `6` occurs
  below `19683` while length `7` does not.

## Source correspondence

* `On-the-length-of-an-arithmetic-progression.tex`
  (`arXiv:2401.14125v1`), Section 2 (line 97) and Appendix A (Figure 1):
  `Papers.arxiv_2401_14125.not_existsThreePowAddTwoPowAP_seven_of_lt_19683`,
  `Papers.arxiv_2401_14125.nine_le_log_three_of_ap7`, and
  `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_six_lt_19683`.
-/

public section

namespace Papers.arxiv_2401_14125

/-! ### Bounded representation checker and pair validator -/

private def pow3Small : List ℕ := [1, 3, 9, 27, 81, 243, 729, 2187, 6561]

private def pow2PosSmall : List ℕ :=
  [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384]

private def isOddThreePowAddTwoPowSmall (k : ℕ) : Bool :=
  pow3Small.any fun p3 ↦ p3 < k && (k - p3) ∈ pow2PosSmall

private lemma three_pow_mem_pow3Small {x : ℕ} (hx : x ≤ 8) : 3 ^ x ∈ pow3Small := by
  interval_cases x <;> decide

private lemma two_pow_mem_pow2PosSmall {y : ℕ} (hy1 : 1 ≤ y) (hy14 : y ≤ 14) :
    2 ^ y ∈ pow2PosSmall := by
  interval_cases y <;> decide

private lemma isOddThreePowAddTwoPowSmall_of_lt {k : ℕ} (hk_lt : k < 19683)
    (hk : IsThreePowAddTwoPow k) (hodd : Odd k) :
    isOddThreePowAddTwoPowSmall k = true := by
  rcases isThreePowAddTwoPow_iff.mp hk with ⟨x, y, hxy⟩
  have hy_pos : 0 < y := odd_three_pow_add_two_pow_iff.mp (hxy ▸ hodd)
  have h3pos : 1 ≤ 3 ^ x := Nat.one_le_pow x 3 (by decide)
  have h2pos : 1 ≤ 2 ^ y := Nat.one_le_pow y 2 (by decide)
  have hx_le : x ≤ 8 := by
    by_contra hx9
    have h9 : 9 ≤ x := Nat.lt_of_not_le hx9
    have hpow : 19683 ≤ 3 ^ x :=
      le_trans (by decide : 19683 ≤ 3 ^ 9) (Nat.pow_le_pow_right (by decide : 0 < 3) h9)
    omega
  have hy_le : y ≤ 14 := by
    by_contra hy15
    have h15 : 15 ≤ y := Nat.lt_of_not_le hy15
    have hpow : 19683 ≤ 2 ^ y :=
      le_trans (by decide : 19683 ≤ 2 ^ 15) (Nat.pow_le_pow_right (by decide : 0 < 2) h15)
    omega
  have hmem3 : 3 ^ x ∈ pow3Small := three_pow_mem_pow3Small hx_le
  have hmem2 : 2 ^ y ∈ pow2PosSmall := two_pow_mem_pow2PosSmall hy_pos hy_le
  have hlt3 : 3 ^ x < k := by omega
  have hsub : k - 3 ^ x = 2 ^ y := by omega
  refine List.any_eq_true.mpr ⟨3 ^ x, hmem3, ?_⟩
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨hlt3, hsub ▸ hmem2⟩

private def validAP7Pair (m n a₁ a₂ : ℕ) : Bool :=
  3 ^ m ≤ a₁ && a₁ < 3 ^ (m + 1) && 2 ^ n ≤ a₁ && a₁ < 2 ^ (n + 1) &&
    a₂ < a₁ && (a₁ - a₂) % 6 == 0 && 6 * (a₁ - a₂) + 3 ≤ a₁ &&
    isOddThreePowAddTwoPowSmall (a₁ - 2 * (a₁ - a₂)) &&
    isOddThreePowAddTwoPowSmall (a₁ - 3 * (a₁ - a₂)) &&
    isOddThreePowAddTwoPowSmall (a₁ - 4 * (a₁ - a₂)) &&
    isOddThreePowAddTwoPowSmall (a₁ - 5 * (a₁ - a₂)) &&
    isOddThreePowAddTwoPowSmall (a₁ - 6 * (a₁ - a₂))

private lemma validAP7Pair_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d))
    (hlt : a + 6 * d < 19683) :
    validAP7Pair (Nat.log 3 (a + 6 * d)) (Nat.log 2 (a + 6 * d))
      (a + 6 * d) (a + 5 * d) = true := by
  have ha1_ge : 39 ≤ a + 6 * d := thirtyNine_le_a1_of_ap7 hd hap
  have ha1_2 : 2 ≤ a + 6 * d := le_trans (by decide : 2 ≤ 39) ha1_ge
  have h3le : 3 ^ Nat.log 3 (a + 6 * d) ≤ a + 6 * d := three_pow_log_le_of_two_le ha1_2
  have h3lt : a + 6 * d < 3 ^ (Nat.log 3 (a + 6 * d) + 1) := lt_three_pow_succ_log_of_two_le ha1_2
  have h2le : 2 ^ Nat.log 2 (a + 6 * d) ≤ a + 6 * d := two_pow_log_le_of_two_le ha1_2
  have h2lt : a + 6 * d < 2 ^ (Nat.log 2 (a + 6 * d) + 1) := lt_two_pow_succ_log_of_two_le ha1_2
  have hlt21 : a + 5 * d < a + 6 * d := by omega
  have hsub21 : a + 6 * d - (a + 5 * d) = d := by omega
  have hdvd6 : 6 ∣ d := six_dvd_of_ap7 hd hap
  have hmod6 : d % 6 = 0 := Nat.mod_eq_zero_of_dvd hdvd6
  have ha_mem : IsThreePowAddTwoPow a := by
    simpa only [zero_mul, add_zero] using hap 0 (by decide)
  have ha_odd : Odd a := by
    simpa only [zero_mul, add_zero] using odd_of_ap7 hd hap (by decide : 0 < 7)
  have ha3 : 3 ≤ a := three_le_of_isThreePowAddTwoPow_of_odd ha_mem ha_odd
  have hspan : 6 * d + 3 ≤ a + 6 * d := by omega
  have hterm : ∀ j : ℕ, j < 7 → isOddThreePowAddTwoPowSmall (a + j * d) = true := by
    intro j hj
    have hj_le : a + j * d < 19683 := by
      have hmul : j * d ≤ 6 * d := Nat.mul_le_mul_right d (by omega)
      omega
    exact isOddThreePowAddTwoPowSmall_of_lt hj_le (hap j hj) (odd_of_ap7 hd hap hj)
  have ht4 : isOddThreePowAddTwoPowSmall (a + 6 * d - 2 * d) = true := by
    rw [show a + 6 * d - 2 * d = a + 4 * d from by omega]
    exact hterm 4 (by decide)
  have ht3 : isOddThreePowAddTwoPowSmall (a + 6 * d - 3 * d) = true := by
    rw [show a + 6 * d - 3 * d = a + 3 * d from by omega]
    exact hterm 3 (by decide)
  have ht2 : isOddThreePowAddTwoPowSmall (a + 6 * d - 4 * d) = true := by
    rw [show a + 6 * d - 4 * d = a + 2 * d from by omega]
    exact hterm 2 (by decide)
  have ht1 : isOddThreePowAddTwoPowSmall (a + 6 * d - 5 * d) = true := by
    rw [show a + 6 * d - 5 * d = a + 1 * d from by omega]
    exact hterm 1 (by decide)
  have ht0 : isOddThreePowAddTwoPowSmall (a + 6 * d - 6 * d) = true := by
    rw [show a + 6 * d - 6 * d = a + 0 * d from by omega]
    exact hterm 0 (by decide)
  dsimp only [validAP7Pair]
  simp only [hsub21, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h3le, h3lt⟩, h2le⟩, h2lt⟩, hlt21⟩, hmod6⟩, hspan⟩, ht4⟩, ht3⟩, ht2⟩, ht1⟩,
    ht0⟩

/-! ### Finite-domain reduction for `(m, n)` pairs -/

private lemma fin14_of_threeDominated {a d m i : ℕ} (hd : 0 < d)
    (hap : ∀ j : ℕ, j < 7 → IsThreePowAddTwoPow (a + j * d))
    (hlt : a + 6 * d < 19683) (hi : i < 7) (hdom : IsThreeDominated m (a + i * d)) :
    ∃ y : Fin 14, a + i * d = 3 ^ m + 2 ^ (y.1 + 1) := by
  obtain ⟨y, hy⟩ := isThreeDominated_iff.mp hdom
  have hy1 : 1 ≤ y := one_le_two_exp_of_ap7 hd hap hi hy
  have hy_lt : y < 15 := by
    by_contra hy15
    have h15 : 15 ≤ y := Nat.le_of_not_lt hy15
    have hpow : 19683 ≤ 2 ^ y :=
      le_trans (by decide : 19683 ≤ 2 ^ 15) (Nat.pow_le_pow_right (by decide : 0 < 2) h15)
    have h3pos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    have hle : a + i * d ≤ a + 6 * d :=
      Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a
    omega
  refine ⟨⟨y - 1, by omega⟩, ?_⟩
  simpa only [Nat.sub_add_cancel hy1] using hy

private lemma fin9_of_twoDominated {a d n i : ℕ}
    (hlt : a + 6 * d < 19683) (hi : i < 7) (hdom : IsTwoDominated n (a + i * d)) :
    ∃ x : Fin 9, a + i * d = 3 ^ x.1 + 2 ^ n := by
  obtain ⟨x, hx⟩ := isTwoDominated_iff.mp hdom
  have hx_lt : x < 9 := by
    by_contra hx9
    have h9 : 9 ≤ x := Nat.le_of_not_lt hx9
    have hpow : 19683 ≤ 3 ^ x :=
      le_trans (by decide : 19683 ≤ 3 ^ 9) (Nat.pow_le_pow_right (by decide : 0 < 3) h9)
    have h2pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hle : a + i * d ≤ a + 6 * d :=
      Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a
    omega
  exact ⟨⟨x, hx_lt⟩, hx⟩

private lemma false_of_mn {a d m n : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d))
    (hlt : a + 6 * d < 19683)
    (hm : Nat.log 3 (a + 6 * d) = m) (hn : Nat.log 2 (a + 6 * d) = n)
    (hvalid : validAP7Pair m n (a + 6 * d) (a + 5 * d) = true)
    (h33 : ∀ y₁ y₂ : Fin 14,
      validAP7Pair m n (3 ^ m + 2 ^ (y₁.1 + 1)) (3 ^ m + 2 ^ (y₂.1 + 1)) = false)
    (h32 : ∀ y₁ : Fin 14, ∀ x₂ : Fin 9,
      validAP7Pair m n (3 ^ m + 2 ^ (y₁.1 + 1)) (3 ^ x₂.1 + 2 ^ n) = false)
    (h23 : ∀ x₁ : Fin 9, ∀ y₂ : Fin 14,
      validAP7Pair m n (3 ^ x₁.1 + 2 ^ n) (3 ^ m + 2 ^ (y₂.1 + 1)) = false)
    (h22 : ∀ x₁ x₂ : Fin 9,
      validAP7Pair m n (3 ^ x₁.1 + 2 ^ n) (3 ^ x₂.1 + 2 ^ n) = false) : False := by
  obtain ⟨h1, h2⟩ := prop2_2_of_ap7 hap
  rw [hm, hn] at h1 h2
  rcases h1 with h1_3 | h1_2 <;> rcases h2 with h2_3 | h2_2
  · obtain ⟨y₁, hy₁⟩ := fin14_of_threeDominated hd hap hlt (by decide) h1_3
    obtain ⟨y₂, hy₂⟩ := fin14_of_threeDominated hd hap hlt (by decide) h2_3
    have hfalse := h33 y₁ y₂
    rw [← hy₁, ← hy₂, hvalid] at hfalse
    exact Bool.false_ne_true hfalse.symm
  · obtain ⟨y₁, hy₁⟩ := fin14_of_threeDominated hd hap hlt (by decide) h1_3
    obtain ⟨x₂, hx₂⟩ := fin9_of_twoDominated hlt (by decide) h2_2
    have hfalse := h32 y₁ x₂
    rw [← hy₁, ← hx₂, hvalid] at hfalse
    exact Bool.false_ne_true hfalse.symm
  · obtain ⟨x₁, hx₁⟩ := fin9_of_twoDominated hlt (by decide) h1_2
    obtain ⟨y₂, hy₂⟩ := fin14_of_threeDominated hd hap hlt (by decide) h2_3
    have hfalse := h23 x₁ y₂
    rw [← hx₁, ← hy₂, hvalid] at hfalse
    exact Bool.false_ne_true hfalse.symm
  · obtain ⟨x₁, hx₁⟩ := fin9_of_twoDominated hlt (by decide) h1_2
    obtain ⟨x₂, hx₂⟩ := fin9_of_twoDominated hlt (by decide) h2_2
    have hfalse := h22 x₁ x₂
    rw [← hx₁, ← hx₂, hvalid] at hfalse
    exact Bool.false_ne_true hfalse.symm

private lemma le_log_two_of_pow_le {k N : ℕ} (hk : 2 ^ k ≤ 3 ^ Nat.log 3 N)
    (hN : 2 ≤ N) : k ≤ Nat.log 2 N := by
  have hlt : 2 ^ k < 2 ^ (Nat.log 2 N + 1) :=
    lt_of_le_of_lt (le_trans hk (three_pow_log_le_of_two_le hN))
      (lt_two_pow_succ_log_of_two_le hN)
  have hkl : k < Nat.log 2 N + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  omega

private lemma log_two_le_of_pow_le {k N : ℕ} (hk : 3 ^ (Nat.log 3 N + 1) ≤ 2 ^ (k + 1))
    (hN : 2 ≤ N) : Nat.log 2 N ≤ k := by
  have hlt : 2 ^ Nat.log 2 N < 2 ^ (k + 1) :=
    lt_of_lt_of_le (lt_of_le_of_lt (two_pow_log_le_of_two_le hN)
      (lt_three_pow_succ_log_of_two_le hN)) hk
  have hlk : Nat.log 2 N < k + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  omega

/-! ### Main small-case elimination theorems and sharpness witness -/

/-- No strictly increasing arithmetic progression of length `7` whose terms all have the form
`3 ^ x + 2 ^ y` satisfies `a + 6 * d < 19683`. -/
theorem not_existsThreePowAddTwoPowAP_seven_of_lt_19683 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d))
    (hlt : a + 6 * d < 19683) : False := by
  have hvalid := validAP7Pair_of_ap7 hd hap hlt
  have ha1_ge : 39 ≤ a + 6 * d := thirtyNine_le_a1_of_ap7 hd hap
  have ha1_2 : 2 ≤ a + 6 * d := le_trans (by decide : 2 ≤ 39) ha1_ge
  have hm_ge : 3 ≤ Nat.log 3 (a + 6 * d) := three_le_log_three_of_ap7 hd hap
  have hm_le : Nat.log 3 (a + 6 * d) ≤ 8 := by
    by_contra hm9
    have h19683 : 19683 ≤ a + 6 * d :=
      nineteen_thousand_le_of_nine_le_log_three (Nat.lt_of_not_le hm9)
    omega
  set m := Nat.log 3 (a + 6 * d) with hm_def
  set n := Nat.log 2 (a + 6 * d) with hn_def
  interval_cases hm_val : m
  · have hn_ge : 5 ≤ n := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
    have hn_le : n ≤ 6 := log_two_le_of_pow_le (by rw [← hm_def]; decide) ha1_2
    interval_cases hn_val : n
    · exact false_of_mn hd hap hlt hm_def.symm hn_def.symm hvalid
        (by decide) (by decide) (by decide) (by decide)
    · exact false_of_mn hd hap hlt hm_def.symm hn_def.symm hvalid
        (by decide) (by decide) (by decide) (by decide)
  · have hn_ge : 6 ≤ n := le_log_two_of_pow_le (by rw [← hm_def]; decide) ha1_2
    have hn_le : n ≤ 7 := log_two_le_of_pow_le (by rw [← hm_def]; decide) ha1_2
    interval_cases hn_val : n
    · exact false_of_mn hd hap hlt hm_def.symm hn_def.symm hvalid
        (by decide) (by decide) (by decide) (by decide)
    · exact false_of_mn hd hap hlt hm_def.symm hn_def.symm hvalid
        (by decide) (by decide) (by decide) (by decide)
  · have hn_ge : 7 ≤ n := le_log_two_of_pow_le (by rw [← hm_def]; decide) ha1_2
    have hn_le : n ≤ 9 := log_two_le_of_pow_le (by rw [← hm_def]; decide) ha1_2
    interval_cases hn_val : n
    · exact false_of_mn hd hap hlt hm_def.symm hn_def.symm hvalid
        (by decide) (by decide) (by decide) (by decide)
    · exact false_of_mn hd hap hlt hm_def.symm hn_def.symm hvalid
        (by decide) (by decide) (by decide) (by decide)
    · exact false_of_mn hd hap hlt hm_def.symm hn_def.symm hvalid
        (by decide) (by decide) (by decide) (by decide)
  · have hn_ge : 9 ≤ n := le_log_two_of_pow_le (by rw [← hm_def]; decide) ha1_2
    have hn_le : n ≤ 11 := log_two_le_of_pow_le (by rw [← hm_def]; decide) ha1_2
    interval_cases hn_val : n
    · exact false_of_mn hd hap hlt hm_def.symm hn_def.symm hvalid
        (by decide) (by decide) (by decide) (by decide)
    · exact false_of_mn hd hap hlt hm_def.symm hn_def.symm hvalid
        (by decide) (by decide) (by decide) (by decide)
    · exact false_of_mn hd hap hlt hm_def.symm hn_def.symm hvalid
        (by decide) (by decide) (by decide) (by decide)
  · have hn_ge : 11 ≤ n := le_log_two_of_pow_le (by rw [← hm_def]; decide) ha1_2
    have hn_le : n ≤ 12 := log_two_le_of_pow_le (by rw [← hm_def]; decide) ha1_2
    interval_cases hn_val : n
    · exact false_of_mn hd hap hlt hm_def.symm hn_def.symm hvalid
        (by decide) (by decide) (by decide) (by decide)
    · exact false_of_mn hd hap hlt hm_def.symm hn_def.symm hvalid
        (by decide) (by decide) (by decide) (by decide)
  · have hn_ge : 12 ≤ n := le_log_two_of_pow_le (by rw [← hm_def]; decide) ha1_2
    have hn_le : n ≤ 14 := log_two_le_of_pow_le (by rw [← hm_def]; decide) ha1_2
    interval_cases hn_val : n
    · exact false_of_mn hd hap hlt hm_def.symm hn_def.symm hvalid
        (by decide) (by decide) (by decide) (by decide)
    · exact false_of_mn hd hap hlt hm_def.symm hn_def.symm hvalid
        (by decide) (by decide) (by decide) (by decide)
    · exact false_of_mn hd hap hlt hm_def.symm hn_def.symm hvalid
        (by decide) (by decide) (by decide) (by decide)

/-- Every strictly increasing arithmetic progression of length `7` whose terms all have the form
`3 ^ x + 2 ^ y` satisfies `9 ≤ Nat.log 3 (a + 6 * d)`. -/
theorem nine_le_log_three_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d)) :
    9 ≤ Nat.log 3 (a + 6 * d) := by
  by_contra hlt9
  have hm_le : Nat.log 3 (a + 6 * d) ≤ 8 := Nat.lt_succ_iff.mp (Nat.lt_of_not_le hlt9)
  have ha1_ge : 39 ≤ a + 6 * d := thirtyNine_le_a1_of_ap7 hd hap
  have ha1_2 : 2 ≤ a + 6 * d := le_trans (by decide : 2 ≤ 39) ha1_ge
  have ha1_lt : a + 6 * d < 3 ^ (Nat.log 3 (a + 6 * d) + 1) :=
    lt_three_pow_succ_log_of_two_le ha1_2
  have hpow_le : 3 ^ (Nat.log 3 (a + 6 * d) + 1) ≤ 3 ^ 9 :=
    Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
  have h19683 : a + 6 * d < 19683 :=
    lt_of_lt_of_le ha1_lt (le_trans hpow_le (by decide : 3 ^ 9 ≤ 19683))
  exact not_existsThreePowAddTwoPowAP_seven_of_lt_19683 hd hap h19683

/-- Concrete length-`6` sharpness check (`a = 3`, `d = 2`, `a + 5 * d = 13 < 19683`,
`Nat.log 3 13 = 2 ≤ 8`), showing that a strictly increasing length-`6` arithmetic progression
of the form `3 ^ x + 2 ^ y` occurs below `19683` while no length-`7` progression does. -/
theorem existsThreePowAddTwoPowAP_six_lt_19683 :
    (0 : ℕ) < 2 ∧ (∀ i : ℕ, i < 6 → IsThreePowAddTwoPow (3 + i * 2)) ∧
      3 + 5 * 2 = 13 ∧ 13 < 19683 ∧
      Nat.log 3 (3 + 5 * 2) = 2 ∧ Nat.log 3 13 ≤ 8 ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ (∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d)) ∧
        a + 6 * d < 19683 := by
  refine ⟨by decide, fun i hi ↦ ?_, by decide, by decide, ?_, ?_, ?_⟩
  · interval_cases i
    · exact isThreePowAddTwoPow_iff.mpr ⟨0, 1, by decide⟩
    · exact isThreePowAddTwoPow_iff.mpr ⟨0, 2, by decide⟩
    · exact isThreePowAddTwoPow_iff.mpr ⟨1, 2, by decide⟩
    · exact isThreePowAddTwoPow_iff.mpr ⟨0, 3, by decide⟩
    · exact isThreePowAddTwoPow_iff.mpr ⟨2, 1, by decide⟩
    · exact isThreePowAddTwoPow_iff.mpr ⟨2, 2, by decide⟩
  · rw [show (3 + 5 * 2 : ℕ) = 13 from rfl]
    exact (Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)).mpr ⟨by decide, by decide⟩
  · have hlog : Nat.log 3 13 = 2 :=
      (Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)).mpr ⟨by decide, by decide⟩
    omega
  · rintro ⟨a, d, hd, hap, hlt⟩
    exact not_existsThreePowAddTwoPowAP_seven_of_lt_19683 hd hap hlt

/-! ### Non-vacuity and concrete sanity checks -/

-- Positive and negative checks for `isOddThreePowAddTwoPowSmall` and `validAP7Pair`.
example : isOddThreePowAddTwoPowSmall 13 = true := by decide
example : isOddThreePowAddTwoPowSmall 21 = false := by decide
example : isOddThreePowAddTwoPowSmall 31 = true := by decide
example : isOddThreePowAddTwoPowSmall 37 = false := by decide
example : validAP7Pair 3 5 49 43 = false := by decide

-- Sharpness summary: length 6 occurs with `a + 5 * d = 13 < 19683` (`Nat.log 3 13 = 2`),
-- whereas no length-7 progression occurs below `19683`.
example : ExistsThreePowAddTwoPowAP 6 ∧
    (¬ ∃ a d : ℕ, 0 < d ∧ (∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d)) ∧
      a + 6 * d < 19683) :=
  ⟨existsThreePowAddTwoPowAP_iff.mpr
      ⟨3, 2, existsThreePowAddTwoPowAP_six_lt_19683.1,
        existsThreePowAddTwoPowAP_six_lt_19683.2.1⟩,
    existsThreePowAddTwoPowAP_six_lt_19683.2.2.2.2.2.2⟩

end Papers.arxiv_2401_14125
