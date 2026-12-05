module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisheng Song, "Positive definiteness of a
   class of cyclic symmetric tensors", arXiv:2409.01747, https://arxiv.org/abs/2409.01747.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ternary Quartic Sum-of-Squares Certificates

Exact rational `LDLᵀ` Gram-matrix sum-of-squares certificates for the parameterized ternary
quartic family appearing in Section 4 (`thm:43`–`cor:48` and `rem:41`–`rem:42`) of
`arXiv:2409.01747`: `(x₁ + x₂ + x₃)^4 - 8(x₁³x₂ + x₁x₃³ + x₂³x₃) - x₁x₂x₃(a x₁ + b x₂ + c x₃)`.

## Main declarations

* `ternaryQuartic`, `ternaryQuarticRefl`: the parameterized ternary quartic form and its
  coordinate-reflected twin (`main.tex:302, 328, 365, 398, 469-507`).
* `ternaryQuartic_cyclic`, `ternaryQuarticRefl_eq`, `ternaryQuartic_diag`: algebraic cyclic,
  reflection, and diagonal evaluation identities.
* `ternaryQuartic_19_19_19_nonneg`, `ternaryQuartic_19_19_19_eq_zero_iff`: rank-5 SOS
  decomposition at `(19, 19, 19)` (`thm:43`, `cor:47` (i)).
* `ternaryQuartic_41d3_pos`, `ternaryQuartic_14_pos`, `ternaryQuartic_15_pos`,
  `ternaryQuartic_46d3_pos`, `ternaryQuartic_diag_pos_of_mem_Ico`: strict positivity for the
  symmetric parameter cases (`thm:44`, `cor:45`, `rem:41`, `rem:42`, `cor:47`).
* `ternaryQuartic_15_14_14_pos`, `ternaryQuartic_19_15_15_pos`, `ternaryQuartic_46d3_14_14_pos`,
  `ternaryQuartic_19_46d3_46d3_pos`, and asymmetric `cor:48` certificates: strict positivity
  under non-cyclic parameters (`thm:46`, `rem:41`, `cor:48`).

## Source correspondence

* `main.tex` (`arXiv:2409.01747`), Section 4:
  - `thm:43` (`main.tex:328-334`), `thm:44` (`main.tex:363-366`), `thm:46` (`main.tex:432-463`),
    `rem:41` (`main.tex:469-476`), `rem:42` (`main.tex:478-480`), `cor:47` (`main.tex:486-497`),
    `cor:48` (`main.tex:498-507`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_01747

/-! ### Parameterized Ternary Quartic Family -/

/-- The parameterized ternary quartic homogeneous polynomial
`(x₁ + x₂ + x₃)^4 - 8(x₁³ x₂ + x₁ x₃³ + x₂³ x₃) - x₁ x₂ x₃ (a x₁ + b x₂ + c x₃)`. -/
@[expose] def ternaryQuartic (a b c x₁ x₂ x₃ : ℝ) : ℝ :=
  (x₁ + x₂ + x₃) ^ 4 - 8 * (x₁ ^ 3 * x₂ + x₁ * x₃ ^ 3 + x₂ ^ 3 * x₃) -
    x₁ * x₂ * x₃ * (a * x₁ + b * x₂ + c * x₃)

theorem ternaryQuartic_def (a b c x₁ x₂ x₃ : ℝ) :
    ternaryQuartic a b c x₁ x₂ x₃ =
      (x₁ + x₂ + x₃) ^ 4 - 8 * (x₁ ^ 3 * x₂ + x₁ * x₃ ^ 3 + x₂ ^ 3 * x₃) -
        x₁ * x₂ * x₃ * (a * x₁ + b * x₂ + c * x₃) := rfl

/-- Reflected ternary quartic exchanging `x₁³ x₂ ↔ x₁ x₂³`, `x₁³ x₃ ↔ x₁ x₃³`, and
`x₂ x₃³ ↔ x₂³ x₃` (`cor:47`, `cor:48`, `main.tex:496, 506`). -/
@[expose] def ternaryQuarticRefl (a b c x₁ x₂ x₃ : ℝ) : ℝ :=
  (x₁ + x₂ + x₃) ^ 4 - 8 * (x₁ * x₂ ^ 3 + x₁ ^ 3 * x₃ + x₂ * x₃ ^ 3) -
    x₁ * x₂ * x₃ * (a * x₁ + b * x₂ + c * x₃)

theorem ternaryQuarticRefl_def (a b c x₁ x₂ x₃ : ℝ) :
    ternaryQuarticRefl a b c x₁ x₂ x₃ =
      (x₁ + x₂ + x₃) ^ 4 - 8 * (x₁ * x₂ ^ 3 + x₁ ^ 3 * x₃ + x₂ * x₃ ^ 3) -
        x₁ * x₂ * x₃ * (a * x₁ + b * x₂ + c * x₃) := rfl

/-- Cyclic coordinate rotation shifts `(a, b, c)` to `(b, c, a)`. -/
theorem ternaryQuartic_cyclic (a b c x₁ x₂ x₃ : ℝ) :
    ternaryQuartic a b c x₁ x₂ x₃ = ternaryQuartic b c a x₂ x₃ x₁ := by
  simp only [ternaryQuartic_def]; ring

/-- Swapping `x₂` and `x₃` converts `ternaryQuarticRefl a b c` to `ternaryQuartic a c b`. -/
theorem ternaryQuarticRefl_eq (a b c x₁ x₂ x₃ : ℝ) :
    ternaryQuarticRefl a b c x₁ x₂ x₃ = ternaryQuartic a c b x₁ x₃ x₂ := by
  simp only [ternaryQuarticRefl_def, ternaryQuartic_def]; ring

/-- Evaluation of `ternaryQuartic` on the diagonal `(t, t, t)`. -/
theorem ternaryQuartic_diag (a b c t : ℝ) :
    ternaryQuartic a b c t t t = (57 - a - b - c) * t ^ 4 := by
  simp only [ternaryQuartic_def]; ring

/-! ### Reusable Upper-Triangular LDLᵀ SOS Certificate -/

private lemma sos6_pos (a b c d₀ d₁ d₂ d₃ d₄ d₅
    l₀₁ l₀₂ l₀₃ l₀₄ l₀₅ l₁₂ l₁₃ l₁₄ l₁₅ l₂₃ l₂₄ l₂₅ l₃₄ l₃₅ l₄₅ : ℝ)
    (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₃ : 0 < d₃) (hd₄ : 0 < d₄) (hd₅ : 0 < d₅)
    (hid : ∀ x₁ x₂ x₃ : ℝ, ternaryQuartic a b c x₁ x₂ x₃ =
      d₀ * (x₁ ^ 2 + l₀₁ * x₂ ^ 2 + l₀₂ * x₃ ^ 2 + l₀₃ * (x₁ * x₂) +
        l₀₄ * (x₁ * x₃) + l₀₅ * (x₂ * x₃)) ^ 2 +
      d₁ * (x₂ ^ 2 + l₁₂ * x₃ ^ 2 + l₁₃ * (x₁ * x₂) + l₁₄ * (x₁ * x₃) +
        l₁₅ * (x₂ * x₃)) ^ 2 +
      d₂ * (x₃ ^ 2 + l₂₃ * (x₁ * x₂) + l₂₄ * (x₁ * x₃) + l₂₅ * (x₂ * x₃)) ^ 2 +
      d₃ * (x₁ * x₂ + l₃₄ * (x₁ * x₃) + l₃₅ * (x₂ * x₃)) ^ 2 +
      d₄ * (x₁ * x₃ + l₄₅ * (x₂ * x₃)) ^ 2 +
      d₅ * (x₂ * x₃) ^ 2)
    {x₁ x₂ x₃ : ℝ} (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < ternaryQuartic a b c x₁ x₂ x₃ := by
  rw [hid]
  set q₀ := x₁ ^ 2 + l₀₁ * x₂ ^ 2 + l₀₂ * x₃ ^ 2 + l₀₃ * (x₁ * x₂) +
    l₀₄ * (x₁ * x₃) + l₀₅ * (x₂ * x₃)
  set q₁ := x₂ ^ 2 + l₁₂ * x₃ ^ 2 + l₁₃ * (x₁ * x₂) + l₁₄ * (x₁ * x₃) + l₁₅ * (x₂ * x₃)
  set q₂ := x₃ ^ 2 + l₂₃ * (x₁ * x₂) + l₂₄ * (x₁ * x₃) + l₂₅ * (x₂ * x₃)
  set q₃ := x₁ * x₂ + l₃₄ * (x₁ * x₃) + l₃₅ * (x₂ * x₃)
  set q₄ := x₁ * x₃ + l₄₅ * (x₂ * x₃)
  set q₅ := x₂ * x₃
  have t₀ : 0 ≤ d₀ * q₀ ^ 2 := mul_nonneg hd₀.le (sq_nonneg q₀)
  have t₁ : 0 ≤ d₁ * q₁ ^ 2 := mul_nonneg hd₁.le (sq_nonneg q₁)
  have t₂ : 0 ≤ d₂ * q₂ ^ 2 := mul_nonneg hd₂.le (sq_nonneg q₂)
  have t₃ : 0 ≤ d₃ * q₃ ^ 2 := mul_nonneg hd₃.le (sq_nonneg q₃)
  have t₄ : 0 ≤ d₄ * q₄ ^ 2 := mul_nonneg hd₄.le (sq_nonneg q₄)
  have t₅ : 0 ≤ d₅ * q₅ ^ 2 := mul_nonneg hd₅.le (sq_nonneg q₅)
  refine lt_of_le_of_ne (by linarith) fun heq ↦ ?_
  have ht0 : d₀ * q₀ ^ 2 = 0 := by linarith
  have ht1 : d₁ * q₁ ^ 2 = 0 := by linarith
  have ht2 : d₂ * q₂ ^ 2 = 0 := by linarith
  have ht3 : d₃ * q₃ ^ 2 = 0 := by linarith
  have ht4 : d₄ * q₄ ^ 2 = 0 := by linarith
  have ht5 : d₅ * q₅ ^ 2 = 0 := by linarith
  have hq5 : q₅ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht5).resolve_left hd₅.ne')
  have hq4 : q₄ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht4).resolve_left hd₄.ne')
  have hq3 : q₃ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht3).resolve_left hd₃.ne')
  have hq2 : q₂ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht2).resolve_left hd₂.ne')
  have hq1 : q₁ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht1).resolve_left hd₁.ne')
  have hq0 : q₀ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht0).resolve_left hd₀.ne')
  have h13 : x₁ * x₃ = 0 := by linear_combination hq4 - l₄₅ * hq5
  have h12 : x₁ * x₂ = 0 := by linear_combination hq3 - l₃₄ * h13 - l₃₅ * hq5
  have hx3 : x₃ = 0 := sq_eq_zero_iff.mp
    (by linear_combination hq2 - l₂₃ * h12 - l₂₄ * h13 - l₂₅ * hq5)
  have hx2 : x₂ = 0 := sq_eq_zero_iff.mp (by
    have hz3 : x₃ ^ 2 = 0 := by rw [hx3]; norm_num
    linear_combination hq1 - l₁₂ * hz3 - l₁₃ * h12 - l₁₄ * h13 - l₁₅ * hq5)
  have hx1 : x₁ = 0 := sq_eq_zero_iff.mp (by
    have hz2 : x₂ ^ 2 = 0 := by rw [hx2]; norm_num
    have hz3 : x₃ ^ 2 = 0 := by rw [hx3]; norm_num
    linear_combination hq0 - l₀₁ * hz2 - l₀₂ * hz3 - l₀₃ * h12 - l₀₄ * h13 - l₀₅ * hq5)
  rcases hx with h | h | h
  · exact h hx1
  · exact h hx2
  · exact h hx3

/-! ### Rank-5 Sharp Certificate at `(19, 19, 19)` -/

private lemma ternaryQuartic_19_19_19_sos (x₁ x₂ x₃ : ℝ) :
    ternaryQuartic 19 19 19 x₁ x₂ x₃ =
      (x₁ ^ 2 - (2 / 5) * x₂ ^ 2 - (2 / 5) * x₃ ^ 2 - 2 * (x₁ * x₂) +
        2 * (x₁ * x₃) - (1 / 5) * (x₂ * x₃)) ^ 2 +
      (21 / 25) * (x₂ ^ 2 - (2 / 3) * x₃ ^ 2 + (10 / 7) * (x₁ * x₂) +
        (5 / 7) * (x₁ * x₃) - (52 / 21) * (x₂ * x₃)) ^ 2 +
      (7 / 15) * (x₃ ^ 2 - (3 / 7) * (x₁ * x₂) - (12 / 7) * (x₁ * x₃) +
        (8 / 7) * (x₂ * x₃)) ^ 2 +
      (x₁ * x₂ - (1 / 2) * (x₁ * x₃) - (1 / 2) * (x₂ * x₃)) ^ 2 +
      (3 / 4) * (x₁ * x₃ - x₂ * x₃) ^ 2 := by
  simp only [ternaryQuartic_def]; ring

/-- Nonnegativity of `ternaryQuartic 19 19 19` on all of `ℝ³` (`thm:43`, `cor:47` (i)). -/
theorem ternaryQuartic_19_19_19_nonneg (x₁ x₂ x₃ : ℝ) :
    0 ≤ ternaryQuartic 19 19 19 x₁ x₂ x₃ := by
  rw [ternaryQuartic_19_19_19_sos]; positivity

/-- Sharp equality characterization for `ternaryQuartic 19 19 19` (`cor:47` (i),
`main.tex:488-489`). -/
theorem ternaryQuartic_19_19_19_eq_zero_iff (x₁ x₂ x₃ : ℝ) :
    ternaryQuartic 19 19 19 x₁ x₂ x₃ = 0 ↔ x₁ = x₂ ∧ x₂ = x₃ := by
  constructor
  · intro h
    rw [ternaryQuartic_19_19_19_sos] at h
    set q₀ := x₁ ^ 2 - (2 / 5) * x₂ ^ 2 - (2 / 5) * x₃ ^ 2 - 2 * (x₁ * x₂) +
      2 * (x₁ * x₃) - (1 / 5) * (x₂ * x₃)
    set q₁ := x₂ ^ 2 - (2 / 3) * x₃ ^ 2 + (10 / 7) * (x₁ * x₂) +
      (5 / 7) * (x₁ * x₃) - (52 / 21) * (x₂ * x₃)
    set q₂ := x₃ ^ 2 - (3 / 7) * (x₁ * x₂) - (12 / 7) * (x₁ * x₃) + (8 / 7) * (x₂ * x₃)
    set q₃ := x₁ * x₂ - (1 / 2) * (x₁ * x₃) - (1 / 2) * (x₂ * x₃)
    set q₄ := x₁ * x₃ - x₂ * x₃
    have t₀ : 0 ≤ q₀ ^ 2 := sq_nonneg q₀
    have t₁ : 0 ≤ (21 / 25 : ℝ) * q₁ ^ 2 := by positivity
    have t₂ : 0 ≤ (7 / 15 : ℝ) * q₂ ^ 2 := by positivity
    have t₃ : 0 ≤ q₃ ^ 2 := sq_nonneg q₃
    have t₄ : 0 ≤ (3 / 4 : ℝ) * q₄ ^ 2 := by positivity
    have hq4 : q₄ = 0 := sq_eq_zero_iff.mp (by linarith)
    have hq3 : q₃ = 0 := sq_eq_zero_iff.mp (by linarith)
    have hq2 : q₂ = 0 := sq_eq_zero_iff.mp (by linarith)
    have hq1 : q₁ = 0 := sq_eq_zero_iff.mp (by linarith)
    have hq0 : q₀ = 0 := sq_eq_zero_iff.mp (by linarith)
    have hfac : x₃ * (x₁ - x₂) = 0 := by linear_combination hq4
    rcases mul_eq_zero.mp hfac with rfl | h12
    · have h12m : x₁ * x₂ = 0 := by simpa [q₃] using hq3
      have hx2 : x₂ = 0 := sq_eq_zero_iff.mp (by
        have h1 : x₂ ^ 2 + (10 / 7) * (x₁ * x₂) = 0 := by simpa [q₁] using hq1
        linear_combination h1 - (10 / 7) * h12m)
      subst hx2
      have hx1 : x₁ = 0 := sq_eq_zero_iff.mp (by simpa [q₀] using hq0)
      exact ⟨hx1, rfl⟩
    · have h12eq : x₁ = x₂ := sub_eq_zero.mp h12
      subst h12eq
      have hfac2 : x₁ * (x₁ - x₃) = 0 := by
        have : x₁ * x₁ - x₁ * x₃ = 0 := by linear_combination hq3
        linear_combination this
      rcases mul_eq_zero.mp hfac2 with rfl | h13
      · have hx3 : x₃ = 0 := sq_eq_zero_iff.mp (by simpa [q₂] using hq2)
        exact ⟨rfl, hx3.symm⟩
      · exact ⟨rfl, sub_eq_zero.mp h13⟩
  · rintro ⟨rfl, rfl⟩
    rw [ternaryQuartic_diag]; norm_num

/-- Strict positivity of `ternaryQuartic 19 19 19` off the diagonal line `x₁ = x₂ = x₃`. -/
theorem ternaryQuartic_19_19_19_pos_of_ne {x₁ x₂ x₃ : ℝ} (h : ¬ (x₁ = x₂ ∧ x₂ = x₃)) :
    0 < ternaryQuartic 19 19 19 x₁ x₂ x₃ :=
  lt_of_le_of_ne (ternaryQuartic_19_19_19_nonneg x₁ x₂ x₃)
    (fun heq ↦ h ((ternaryQuartic_19_19_19_eq_zero_iff x₁ x₂ x₃).mp heq.symm))

/-! ### Strict Positive-Definite Rational LDLᵀ Certificates -/

/-- Strict positivity of `ternaryQuartic (41 / 3) (41 / 3) (41 / 3)` (`rem:42`). -/
theorem ternaryQuartic_41d3_pos {x₁ x₂ x₃ : ℝ} (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < ternaryQuartic (41 / 3) (41 / 3) (41 / 3) x₁ x₂ x₃ :=
  sos6_pos (41 / 3) (41 / 3) (41 / 3)
    1 (7599 / 10000) (149 / 2550) (449 / 23840) (25043 / 6021090) (395 / 121728)
    (-49 / 100) (-49 / 100) (-2) 2 (61 / 200)
    (-49 / 51) (200 / 149) (12850 / 7599) (-12337 / 5066)
    (3111 / 596) (2189 / 596) (3789 / 596)
    (1189 / 1347) (1189 / 1347) (1189 / 2536)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a b c ↦ by simp only [ternaryQuartic_def]; ring) hx

/-- Strict positivity of `ternaryQuartic 14 14 14` (`thm:44` Case 3, `cor:47` (ii)). -/
theorem ternaryQuartic_14_pos {x₁ x₂ x₃ : ℝ} (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < ternaryQuartic 14 14 14 x₁ x₂ x₃ :=
  sos6_pos 14 14 14
    1 (481 / 625) (37 / 325) (127 / 100) (253 / 12700) (379 / 25300)
    (-12 / 25) (-12 / 25) (-2) 2 (9 / 50)
    (-12 / 13) (50 / 37) (1425 / 962) (-92 / 37)
    (117 / 74) (4 / 37) (104 / 37)
    (126 / 127) (126 / 127) (126 / 253)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a b c ↦ by simp only [ternaryQuartic_def]; ring) hx

/-- Strict positivity of `ternaryQuartic 15 15 15` (`thm:46` (ii), `cor:47` (iii)). -/
theorem ternaryQuartic_15_pos {x₁ x₂ x₃ : ℝ} (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < ternaryQuartic 15 15 15 x₁ x₂ x₃ :=
  sos6_pos 15 15 15
    1 (21 / 25) (7 / 15) (26 / 35) (103 / 3640) (11 / 515)
    (-2 / 5) (-2 / 5) (-2) 2 (2 / 5)
    (-2 / 3) (10 / 7) (10 / 7) (-46 / 21)
    (6 / 7) (-6 / 7) 2
    (51 / 52) (51 / 52) (51 / 103)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a b c ↦ by simp only [ternaryQuartic_def]; ring) hx

/-- Strict positivity of `ternaryQuartic (46 / 3) (46 / 3) (46 / 3)` (`rem:41`). -/
theorem ternaryQuartic_46d3_pos {x₁ x₂ x₃ : ℝ} (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < ternaryQuartic (46 / 3) (46 / 3) (46 / 3) x₁ x₂ x₃ :=
  sos6_pos (46 / 3) (46 / 3) (46 / 3)
    1 (21 / 25) (7 / 15) 1 (29 / 225) (43 / 435)
    (-2 / 5) (-2 / 5) (-2) 2 (1 / 5)
    (-2 / 3) (10 / 7) (25 / 21) (-16 / 7)
    (3 / 7) (-8 / 7) (12 / 7)
    (14 / 15) (14 / 15) (14 / 29)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a b c ↦ by simp only [ternaryQuartic_def]; ring) hx

/-- Strict positivity of `ternaryQuartic a a a` for every `a ∈ Set.Ico (41 / 3) 19`, bridging
between `41 / 3` and `19` by sign of `x₁ x₂ x₃ (x₁ + x₂ + x₃)`. -/
theorem ternaryQuartic_diag_pos_of_mem_Ico {a x₁ x₂ x₃ : ℝ} (ha : a ∈ Set.Ico (41 / 3) 19)
    (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) : 0 < ternaryQuartic a a a x₁ x₂ x₃ := by
  by_cases hsign : 0 ≤ x₁ * x₂ * x₃ * (x₁ + x₂ + x₃)
  · have hge : ternaryQuartic 19 19 19 x₁ x₂ x₃ ≤ ternaryQuartic a a a x₁ x₂ x₃ := by
      have hd : ternaryQuartic a a a x₁ x₂ x₃ - ternaryQuartic 19 19 19 x₁ x₂ x₃ =
          (19 - a) * (x₁ * x₂ * x₃ * (x₁ + x₂ + x₃)) := by
        simp only [ternaryQuartic_def]; ring
      linarith [mul_nonneg (sub_pos.mpr ha.2).le hsign]
    by_cases hdiag : x₁ = x₂ ∧ x₂ = x₃
    · rcases hdiag with ⟨rfl, rfl⟩
      rw [ternaryQuartic_diag]
      have hx1 : x₁ ≠ 0 := by
        rcases hx with h | h | h <;> exact h
      exact mul_pos (by linarith [ha.2]) (pow_pos (sq_pos_of_ne_zero hx1) 2 |>.trans_eq (by ring))
    · exact lt_of_lt_of_le (ternaryQuartic_19_19_19_pos_of_ne hdiag) hge
  · push Not at hsign
    have hge : ternaryQuartic (41 / 3) (41 / 3) (41 / 3) x₁ x₂ x₃ ≤
        ternaryQuartic a a a x₁ x₂ x₃ := by
      have hd : ternaryQuartic a a a x₁ x₂ x₃ -
          ternaryQuartic (41 / 3) (41 / 3) (41 / 3) x₁ x₂ x₃ =
          (a - 41 / 3) * (-(x₁ * x₂ * x₃ * (x₁ + x₂ + x₃))) := by
        simp only [ternaryQuartic_def]; ring
      linarith [mul_nonneg (sub_nonneg.mpr ha.1) (neg_pos.mpr hsign).le]
    exact lt_of_lt_of_le (ternaryQuartic_41d3_pos hx) hge

/-- Strict positivity of `ternaryQuartic 15 14 14` (`thm:46` (ii), `rem:41`, `cor:48` (iv)). -/
theorem ternaryQuartic_15_14_14_pos {x₁ x₂ x₃ : ℝ} (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < ternaryQuartic 15 14 14 x₁ x₂ x₃ :=
  sos6_pos 15 14 14
    1 (119 / 144) (43 / 408) (2927 / 4128) (160843 / 327824) (531415 / 10293952)
    (-5 / 12) (-13 / 24) (-2) 2 0
    (-29 / 34) (24 / 17) (159 / 119) (-288 / 119)
    (183 / 86) (41 / 172) (120 / 43)
    (7329 / 5854) (3826 / 2927) (84767 / 321686)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a b c ↦ by simp only [ternaryQuartic_def]; ring) hx

/-- Strict positivity of `ternaryQuartic 19 15 15` (`thm:46` (i)). -/
theorem ternaryQuartic_19_15_15_pos {x₁ x₂ x₃ : ℝ} (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < ternaryQuartic 19 15 15 x₁ x₂ x₃ :=
  sos6_pos 19 15 15
    1 (119 / 144) (33 / 119) (29 / 44) (275 / 174) (48563 / 178200)
    (-5 / 12) (-1 / 2) (-2) 2 (-1 / 6)
    (-90 / 119) (24 / 17) (108 / 119) (-298 / 119)
    (91 / 66) (-103 / 66) (251 / 198)
    (9 / 29) (272 / 261) (571 / 1650)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a b c ↦ by simp only [ternaryQuartic_def]; ring) hx

/-- Strict positivity of `ternaryQuartic (46 / 3) 14 14` (`rem:41`). -/
theorem ternaryQuartic_46d3_14_14_pos {x₁ x₂ x₃ : ℝ} (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < ternaryQuartic (46 / 3) 14 14 x₁ x₂ x₃ :=
  sos6_pos (46 / 3) 14 14
    1 (204631 / 250000) (2465859 / 25578875) (252668621 / 410976500)
    (68635378691 / 113700879450) (6954344853 / 3431768934550)
    (-213 / 500) (-267 / 500) (-2) 2 (-1 / 125)
    (-177871 / 204631) (1000 / 713) (271000 / 204631) (-500852 / 204631)
    (4192783 / 1643906) (23819 / 224169) (2168318 / 821953)
    (980020514 / 758005863) (375308708 / 252668621) (16540775583 / 68635378691)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a b c ↦ by simp only [ternaryQuartic_def]; ring) hx

/-- Strict positivity of `ternaryQuartic 19 (46 / 3) (46 / 3)` (`rem:41`). -/
theorem ternaryQuartic_19_46d3_46d3_pos {x₁ x₂ x₃ : ℝ} (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < ternaryQuartic 19 (46 / 3) (46 / 3) x₁ x₂ x₃ :=
  sos6_pos 19 (46 / 3) (46 / 3)
    1 (55 / 64) (21 / 55) (2 / 3) (1403 / 896) (132151 / 808128)
    (-3 / 8) (-1 / 2) (-2) 2 (-1 / 8)
    (-36 / 55) (16 / 11) (8 / 11) (-131 / 55)
    (5 / 6) (-65 / 42) (263 / 168)
    (5 / 16) (33 / 32) (1517 / 8418)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a b c ↦ by simp only [ternaryQuartic_def]; ring) hx

/-- Strict positivity of `ternaryQuartic 19 17 15` (`cor:48` (i)). -/
theorem ternaryQuartic_19_17_15_pos {x₁ x₂ x₃ : ℝ} (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < ternaryQuartic 19 17 15 x₁ x₂ x₃ :=
  sos6_pos 19 17 15
    1 (8 / 9) (15 / 32) (88 / 135) (71 / 44) (167 / 1278)
    (-1 / 3) (-1 / 2) (-2) 2 (-1 / 6)
    (-9 / 16) (3 / 2) (9 / 16) (-37 / 16)
    (8 / 45) (-23 / 15) (73 / 45)
    (3 / 44) (19 / 44) (106 / 213)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a b c ↦ by simp only [ternaryQuartic_def]; ring) hx

/-- Strict positivity of `ternaryQuartic 19 15 17` (`cor:48` (i), reflected form). -/
theorem ternaryQuartic_19_15_17_pos {x₁ x₂ x₃ : ℝ} (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < ternaryQuartic 19 15 17 x₁ x₂ x₃ :=
  sos6_pos 19 15 17
    1 (55 / 64) (11 / 20) (119 / 176) (345 / 374) (1751 / 19320)
    (-3 / 8) (-3 / 8) (-2) 2 (-1 / 8)
    (-3 / 5) (16 / 11) (48 / 55) (-131 / 55)
    (15 / 22) (-16 / 11) (29 / 22)
    (2 / 17) (129 / 119) (97 / 690)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a b c ↦ by simp only [ternaryQuartic_def]; ring) hx

/-- Strict positivity of `ternaryQuartic 19 16 15` (`cor:48` (iii)). -/
theorem ternaryQuartic_19_16_15_pos {x₁ x₂ x₃ : ℝ} (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < ternaryQuartic 19 16 15 x₁ x₂ x₃ :=
  sos6_pos 19 16 15
    1 (55 / 64) (21 / 55) (1121 / 1344) (1828 / 1121) (22095 / 116992)
    (-3 / 8) (-1 / 2) (-2) 2 (-1 / 8)
    (-36 / 55) (16 / 11) (8 / 11) (-131 / 55)
    (85 / 168) (-65 / 42) (263 / 168)
    (20 / 1121) (739 / 1121) (6985 / 14624)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a b c ↦ by simp only [ternaryQuartic_def]; ring) hx

/-- Strict positivity of `ternaryQuartic 19 15 16` (`cor:48` (iii), reflected form). -/
theorem ternaryQuartic_19_15_16_pos {x₁ x₂ x₃ : ℝ} (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < ternaryQuartic 19 15 16 x₁ x₂ x₃ :=
  sos6_pos 19 15 16
    1 (119 / 144) (17 / 42) (103 / 136) (17794 / 15759) (76715 / 213528)
    (-5 / 12) (-5 / 12) (-2) 2 (-1 / 12)
    (-5 / 7) (24 / 17) (108 / 119) (-293 / 119)
    (35 / 34) (-53 / 34) (43 / 34)
    (71 / 309) (311 / 309) (6917 / 35588)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a b c ↦ by simp only [ternaryQuartic_def]; ring) hx

/-- Strict positivity of `ternaryQuartic 15 16 14` (`cor:48` (v)). -/
theorem ternaryQuartic_15_16_14_pos {x₁ x₂ x₃ : ℝ} (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < ternaryQuartic 15 16 14 x₁ x₂ x₃ :=
  sos6_pos 15 16 14
    1 (3 / 4) (17 / 108) (105 / 68) (129 / 140) (29 / 2064)
    (-1 / 2) (-1 / 2) (-2) 2 (1 / 4)
    (-8 / 9) (4 / 3) (4 / 3) (-5 / 2)
    (15 / 17) (-12 / 17) (99 / 34)
    (23 / 35) (27 / 70) (191 / 258)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a b c ↦ by simp only [ternaryQuartic_def]; ring) hx

/-- Strict positivity of `ternaryQuartic 15 14 16` (`cor:48` (v), reflected form). -/
theorem ternaryQuartic_15_14_16_pos {x₁ x₂ x₃ : ℝ} (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < ternaryQuartic 15 14 16 x₁ x₂ x₃ :=
  sos6_pos 15 14 16
    1 (455 / 576) (401 / 2730) (16891 / 12832) (78560 / 152019) (73435 / 188544)
    (-11 / 24) (-5 / 12) (-2) 2 (1 / 8)
    (-422 / 455) (48 / 35) (144 / 91) (-1119 / 455)
    (1417 / 1604) (-20 / 401) (2733 / 1604)
    (25684 / 50673) (52349 / 50673) (11497 / 31424)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a b c ↦ by simp only [ternaryQuartic_def]; ring) hx

/-- Strict positivity of `ternaryQuartic 17 15 18` (`cor:48` (vi)). -/
theorem ternaryQuartic_17_15_18_pos {x₁ x₂ x₃ : ℝ} (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < ternaryQuartic 17 15 18 x₁ x₂ x₃ :=
  sos6_pos 17 15 18
    1 (55 / 64) (21 / 55) (71 / 84) (935 / 1136) (189 / 340)
    (-3 / 8) (-3 / 8) (-2) 2 0
    (-41 / 55) (16 / 11) (64 / 55) (-128 / 55)
    (10 / 21) (-37 / 28) (4 / 3)
    (24 / 71) (77 / 71) (-32 / 85)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a b c ↦ by simp only [ternaryQuartic_def]; ring) hx

/-- Strict positivity of `ternaryQuartic 17 18 15` (`cor:48` (vi), reflected form). -/
theorem ternaryQuartic_17_18_15_pos {x₁ x₂ x₃ : ℝ} (hx : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < ternaryQuartic 17 18 15 x₁ x₂ x₃ :=
  sos6_pos 17 18 15
    1 (119 / 144) (17 / 42) (159 / 136) (26296 / 24327) (146171 / 315552)
    (-5 / 12) (-5 / 12) (-2) 2 (1 / 4)
    (-5 / 7) (24 / 17) (108 / 119) (-39 / 17)
    (7 / 34) (-53 / 34) (63 / 34)
    (131 / 477) (43 / 477) (37825 / 52592)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a b c ↦ by simp only [ternaryQuartic_def]; ring) hx

end Papers.arxiv_2409_01747
