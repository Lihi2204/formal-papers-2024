module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiying Dong, "Fibonacci and Lucas
   Sequences in Aperiodic Monotile Supertiles", arXiv:2404.19621,
   https://arxiv.org/abs/2404.19621. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19621.Defs
public import Papers.arxiv_2404_19621.GeneralTile

/-!
# Source Statement Discrepancy and Counterexamples

Formal disproofs of the unspecialized incremental rotation step formula in Proposition 4 of
Shiying Dong, *Fibonacci and Lucas Sequences in Aperiodic Monotile Supertiles*
(`arXiv:2404.19621`, Section *General Aperiodic Monotiles*).

## Main declarations

* `isAperiodicPair_one_two`: verification that `(a, b) = (1, 2)` satisfies `IsAperiodicPair 1 2`
  (`a > 0`, `b > 0`, `a ≠ b`).
* `step_angle_one_two_at_two_eq`: exact evaluation of `θ₂ - θ₁` for `Tile(1, 2)` as
  `arctan ((4 + 3√3) / (93 + 36√3))`.
* `counterexample_step_angle_one_two_at_two`: explicit counterexample showing that for
  `Tile(1, 2)` at generation `n = 2`, the clockwise step angle `θ₂ - θ₁` differs from
  `arctan (s / (G₂ t)) = arctan (tan β / G₂)`.
* `general_step_angle_formula_false_of_ne_hat_ratio`: general characterization showing that for
  every aperiodic pair `(a, b)` with `b ≠ √3 * a` (and `a ≠ √3 * b`) and every generation
  `n ≥ 2`, `θₙ - θ_{n-1} ≠ arctan (s / (Gₙ t))`.

## Source correspondence

* `rotatinghat.tex`: Section *General Aperiodic Monotiles*,
  Proposition 4 (`\theta_n - \theta_{n-1} = \arctan(s / (G_n t)) = \arctan(\tan\beta / G_n)`).
-/

namespace Papers.arxiv_2404_19621

public section

/-- The parameter pair `(a, b) = (1, 2)` satisfies all admissibility hypotheses
`0 < a`, `0 < b`, and `a ≠ b` for `Tile(a, b)`. -/
theorem isAperiodicPair_one_two : IsAperiodicPair 1 2 := by
  rw [isAperiodicPair_iff]
  norm_num

/-- Exact evaluation of the generation-`2` incremental rotation step for `Tile(1, 2)`:
`θ₂ - θ₁ = arctan ((4 + 3√3) / (93 + 36√3))`. -/
theorem step_angle_one_two_at_two_eq :
    superAngle 1 2 2 - superAngle 1 2 1 =
      Real.arctan ((4 + 3 * Real.sqrt 3) / (93 + 36 * Real.sqrt 3)) := by
  rw [superAngle_sub_prev (a := 1) (b := 2) (by norm_num) (by norm_num) (n := 2) (by omega)]
  congr 1
  have hL3 : Nat.lucas 3 = 4 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
  have hL4 : Nat.lucas 4 = 7 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, Nat.lucas_add_two, Nat.lucas_two, hL3]
  have hL5 : Nat.lucas 5 = 11 := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, Nat.lucas_add_two, hL3, hL4]
  have hL6 : Nat.lucas 6 = 18 := by
    rw [show (6 : ℕ) = 4 + 2 by rfl, Nat.lucas_add_two, hL4, hL5]
  have hL : (Nat.lucas (4 * 2 - 2) : ℝ) = 18 := by
    rw [show 4 * 2 - 2 = 6 by rfl]
    exact_mod_cast hL6
  rw [hL, tileS_def, tileT_def]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnum :
      10 * ((Real.sqrt 3 * 2 - 1) / 2) * ((Real.sqrt 3 * 1 + 2) / 2) =
        (20 + 15 * Real.sqrt 3) / 2 := by
    have hpoly :
        10 * ((Real.sqrt 3 * 2 - 1) / 2) * ((Real.sqrt 3 * 1 + 2) / 2) =
          5 * Real.sqrt 3 ^ 2 + 15 / 2 * Real.sqrt 3 - 5 := by
      ring
    rw [hpoly, h3]
    ring
  have hden :
      (5 * ((Real.sqrt 3 * 1 + 2) / 2) ^ 2 + ((Real.sqrt 3 * 2 - 1) / 2) ^ 2) * 18 +
        3 * (5 * ((Real.sqrt 3 * 1 + 2) / 2) ^ 2 - ((Real.sqrt 3 * 2 - 1) / 2) ^ 2) =
        (465 + 180 * Real.sqrt 3) / 2 := by
    have hpoly :
        (5 * ((Real.sqrt 3 * 1 + 2) / 2) ^ 2 + ((Real.sqrt 3 * 2 - 1) / 2) ^ 2) * 18 +
          3 * (5 * ((Real.sqrt 3 * 1 + 2) / 2) ^ 2 - ((Real.sqrt 3 * 2 - 1) / 2) ^ 2) =
          165 / 4 * Real.sqrt 3 ^ 2 + 90 * Real.sqrt 3 + 435 / 4 := by
      ring
    rw [hpoly, h3]
    ring
  rw [hnum, hden]
  have h465_pos : (0 : ℝ) < (465 + 180 * Real.sqrt 3) / 2 := by positivity
  have h93_pos : (0 : ℝ) < 93 + 36 * Real.sqrt 3 := by positivity
  rw [div_eq_div_iff h465_pos.ne' h93_pos.ne']
  calc
    (20 + 15 * Real.sqrt 3) / 2 * (93 + 36 * Real.sqrt 3)
      = 270 * Real.sqrt 3 ^ 2 + 2115 / 2 * Real.sqrt 3 + 930 := by ring
    _ = (4 + 3 * Real.sqrt 3) * ((465 + 180 * Real.sqrt 3) / 2) := by ring

/-- Explicit counterexample at `(a, b) = (1, 2)` and generation `n = 2`:
`superAngle 1 2 2 - superAngle 1 2 1 ≠ Real.arctan (tileS 1 2 / (hiddenSeq 2 * tileT 1 2))`. -/
theorem counterexample_step_angle_one_two_at_two :
    superAngle 1 2 2 - superAngle 1 2 1 ≠
      Real.arctan (tileS 1 2 / (hiddenSeq 2 * tileT 1 2)) := by
  intro h
  have hiff := superAngle_sub_prev_eq_paper_iff (a := 1) (b := 2) (by norm_num) (by norm_num)
    (n := 2) (by omega)
  rcases hiff.mp h with h1 | hs0 | hsq
  · omega
  · rw [tileS_def] at hs0
    have hsqrt : Real.sqrt 3 = 1 / 2 := by linarith
    have h3 : (3 : ℝ) = (1 / 2) ^ 2 := by
      calc
        (3 : ℝ) = Real.sqrt 3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
        _ = (1 / 2) ^ 2 := by rw [hsqrt]
    norm_num at h3
  · rw [tileS_def, tileT_def] at hsq
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hlin : 3 * (2 * Real.sqrt 3 - 1) ^ 2 = (Real.sqrt 3 + 2) ^ 2 := by linarith
    have hsqrt : 16 * Real.sqrt 3 = 32 := by nlinarith [h3]
    have h3' : (3 : ℝ) = 2 ^ 2 := by
      calc
        (3 : ℝ) = Real.sqrt 3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
        _ = 2 ^ 2 := by
          have : Real.sqrt 3 = 2 := by linarith
          rw [this]
    norm_num at h3'

/-- General failure of the unspecialized incremental rotation formula for non-hat edge ratios:
for any aperiodic `Tile(a, b)` with `b ≠ √3 * a` and `a ≠ √3 * b`, and every `n ≥ 2`,
`θₙ - θ_{n-1} ≠ arctan (s / (Gₙ t))`. -/
theorem general_step_angle_formula_false_of_ne_hat_ratio {a b : ℝ} (hab : IsAperiodicPair a b)
    (h_not_hat : b ≠ Real.sqrt 3 * a) (h_not_parallel : a ≠ Real.sqrt 3 * b)
    {n : ℕ} (hn : 2 ≤ n) :
    superAngle a b n - superAngle a b (n - 1) ≠
      Real.arctan (tileS a b / (hiddenSeq n * tileT a b)) := by
  rcases isAperiodicPair_iff.mp hab with ⟨ha, hb, _⟩
  intro h
  have hiff := superAngle_sub_prev_eq_paper_iff ha hb (by omega : 1 ≤ n)
  rcases hiff.mp h with h1 | hs0 | hsq
  · omega
  · exact h_not_parallel ((tileS_eq_zero_iff a b).mp hs0)
  · rw [tileS_def, tileT_def] at hsq
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hdiff :
        3 * ((Real.sqrt 3 * b - a) / 2) ^ 2 - ((Real.sqrt 3 * a + b) / 2) ^ 2 = 0 := by
      linarith
    have hexp :
        3 * ((Real.sqrt 3 * b - a) / 2) ^ 2 - ((Real.sqrt 3 * a + b) / 2) ^ 2 =
          (3 * b ^ 2 - a ^ 2) * Real.sqrt 3 ^ 2 / 4 -
            2 * Real.sqrt 3 * a * b + (3 * a ^ 2 - b ^ 2) / 4 := by
      ring
    rw [hexp, h3] at hdiff
    have hprod : 2 * b * (b - Real.sqrt 3 * a) = 0 := by
      have hfac :
          2 * b * (b - Real.sqrt 3 * a) =
            (3 * b ^ 2 - a ^ 2) * 3 / 4 -
              2 * Real.sqrt 3 * a * b + (3 * a ^ 2 - b ^ 2) / 4 := by
        ring
      linarith
    rcases mul_eq_zero.mp hprod with h2b | hsub
    · linarith
    · exact h_not_hat (sub_eq_zero.mp hsub)

end

end Papers.arxiv_2404_19621
