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

public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2401_14125.Basic

import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2401_14125.DominanceExclusion
import Papers.arxiv_2401_14125.SmallCases
import Papers.arxiv_2401_14125.WeakDominance

/-!
# Maximum Length of an Arithmetic Progression of the Form `3^x + 2^y`

Main theorem of Hongnan Chen, Fenglin Huang, and Sihui Zhang (*On the length of an arithmetic
progression of the form $3^x+2^y$*, `arXiv:2401.14125v1`): no arithmetic progression of integers of
the form `3 ^ x + 2 ^ y` (`x, y : ℕ`) has length `7` or greater, and the maximum achievable length
is `6` (realized by `3, 5, 7, 9, 11, 13`).

## Main declarations

* `Papers.arxiv_2401_14125.not_existsThreePowAddTwoPowAP_seven`: no strictly increasing arithmetic
  progression of length `7` has all terms of the form `3 ^ x + 2 ^ y`.
* `Papers.arxiv_2401_14125.length_le_six_of_existsThreePowAddTwoPowAP`: every strictly increasing
  arithmetic progression of the form `3 ^ x + 2 ^ y` has length at most `6`.
* `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_iff_le_six`: a length `L : ℕ` admits a
  strictly increasing arithmetic progression in `3 ^ x + 2 ^ y` if and only if `L ≤ 6`.
* `Papers.arxiv_2401_14125.isGreatest_threePowAddTwoPowAP_length`: `6` is the greatest length of a
  strictly increasing arithmetic progression in `3 ^ x + 2 ^ y`.
* `Papers.arxiv_2401_14125.length_le_six_of_int_ap`: any non-constant integer arithmetic
  progression (with arbitrary nonzero integer step `d ≠ 0`) whose terms all have the form
  `3 ^ x + 2 ^ y` has length at most `6`.

## Source correspondence

* `On-the-length-of-an-arithmetic-progression.tex`
  (`arXiv:2401.14125v1`), Section 1 (Theorem 1.2) and Section 2 (line 471):
  `Papers.arxiv_2401_14125.not_existsThreePowAddTwoPowAP_seven`,
  `Papers.arxiv_2401_14125.length_le_six_of_existsThreePowAddTwoPowAP`,
  `Papers.arxiv_2401_14125.existsThreePowAddTwoPowAP_iff_le_six`,
  `Papers.arxiv_2401_14125.isGreatest_threePowAddTwoPowAP_length`, and
  `Papers.arxiv_2401_14125.length_le_six_of_int_ap`.
-/

public section

namespace Papers.arxiv_2401_14125

/-- No strictly increasing arithmetic progression of length `7` has all terms of the form
`3 ^ x + 2 ^ y` (`x, y : ℕ`). -/
theorem not_existsThreePowAddTwoPowAP_seven : ¬ ExistsThreePowAddTwoPowAP 7 := by
  intro h7
  obtain ⟨a, d, hd, hap⟩ := existsThreePowAddTwoPowAP_iff.mp h7
  have hm : 9 ≤ Nat.log 3 (a + 6 * d) := nine_le_log_three_of_ap7 hd hap
  rcases (prop2_7_fourth_weak_dominated_of_ap7 hd hap hm).2.2 with h3w | h2w
  · exact prop2_9_of_ap7 hd hap hm h3w
  · exact prop2_8_of_ap7 hd hap hm h2w

/-- Every strictly increasing arithmetic progression whose terms all have the form `3 ^ x + 2 ^ y`
(`x, y : ℕ`) has length at most `6`. -/
theorem length_le_six_of_existsThreePowAddTwoPowAP {L : ℕ}
    (hL : ExistsThreePowAddTwoPowAP L) : L ≤ 6 := by
  by_contra h7
  have hle : 7 ≤ L := Nat.lt_of_not_le h7
  exact not_existsThreePowAddTwoPowAP_seven (existsThreePowAddTwoPowAP_mono hle hL)

/-- There exists a strictly increasing arithmetic progression of length `L` in `3 ^ x + 2 ^ y`
if and only if `L ≤ 6`. -/
theorem existsThreePowAddTwoPowAP_iff_le_six {L : ℕ} :
    ExistsThreePowAddTwoPowAP L ↔ L ≤ 6 :=
  ⟨length_le_six_of_existsThreePowAddTwoPowAP,
    fun hL ↦ existsThreePowAddTwoPowAP_mono hL existsThreePowAddTwoPowAP_six⟩

/-- The greatest length of a strictly increasing arithmetic progression of integers of the form
`3 ^ x + 2 ^ y` (`x, y : ℕ`) is `6`. -/
theorem isGreatest_threePowAddTwoPowAP_length :
    IsGreatest {L : ℕ | ExistsThreePowAddTwoPowAP L} 6 :=
  ⟨existsThreePowAddTwoPowAP_six, fun _ hL ↦ length_le_six_of_existsThreePowAddTwoPowAP hL⟩

/-- Any non-constant integer arithmetic progression (with nonzero step `d : ℤ`, increasing or
decreasing) whose terms all have the form `3 ^ x + 2 ^ y` (`x, y : ℕ`) has length at most `6`. -/
theorem length_le_six_of_int_ap {L : ℕ} {a d : ℤ} (hd : d ≠ 0)
    (h : ∀ i : Fin L, ∃ x y : ℕ, a + (i : ℤ) * d = 3 ^ x + 2 ^ y) : L ≤ 6 :=
  length_le_six_of_existsThreePowAddTwoPowAP (existsThreePowAddTwoPowAP_of_int_ap hd h)

/-! ### Non-vacuity and sharpness checks -/

-- All lengths `L ≤ 6` are realized by subprogressions of `3, 5, 7, 9, 11, 13`.
example : ∀ L : ℕ, L ≤ 6 → ExistsThreePowAddTwoPowAP L :=
  fun _ hL ↦ existsThreePowAddTwoPowAP_iff_le_six.mpr hL

-- Descending length-6 integer progression `13, 11, 9, 7, 5, 3` (`a = 13, d = -2`), and proof
-- that `3, 5, 7, 9, 11, 13` cannot be extended to `1` or `15`.
example : ExistsThreePowAddTwoPowAP 6 ∧ ¬ IsThreePowAddTwoPow 1 ∧ ¬ IsThreePowAddTwoPow 15 := by
  refine ⟨existsThreePowAddTwoPowAP_of_int_ap (a := 13) (d := -2) (by decide) ?_, ?_, ?_⟩
  · rintro ⟨i, hi⟩
    interval_cases i
    · exact ⟨2, 2, by norm_num⟩
    · exact ⟨2, 1, by norm_num⟩
    · exact ⟨0, 3, by norm_num⟩
    · exact ⟨1, 2, by norm_num⟩
    · exact ⟨0, 2, by norm_num⟩
    · exact ⟨0, 1, by norm_num⟩
  · intro h
    have h2 := two_le_of_isThreePowAddTwoPow h
    omega
  · intro h15
    obtain ⟨x, y, hxy⟩ := isThreePowAddTwoPow_iff.mp h15
    have hodd : Odd (3 ^ x + 2 ^ y) := by
      rw [← hxy]
      decide
    have hy0 : 0 < y := odd_three_pow_add_two_pow_iff.mp hodd
    have h1y : 1 ≤ 2 ^ y := Nat.one_le_two_pow
    have h1x : 1 ≤ 3 ^ x := Nat.one_le_pow x 3 (by decide)
    have hx_lt : x < 3 := by
      by_contra hx3
      have h27 : 3 ^ 3 ≤ 3 ^ x := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
      have h27v : (3 ^ 3 : ℕ) = 27 := by decide
      omega
    have hy_lt : y < 4 := by
      by_contra hy4
      have h16 : 2 ^ 4 ≤ 2 ^ y := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h16v : (2 ^ 4 : ℕ) = 16 := by decide
      omega
    interval_cases x <;> interval_cases y <;> contradiction

end Papers.arxiv_2401_14125
