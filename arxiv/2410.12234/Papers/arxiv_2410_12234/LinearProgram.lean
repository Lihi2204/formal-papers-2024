module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bernert, Tim Browning, Jared
   Duker Lichtman, Joni Teräväinen, "Bounds on the exceptional set in the $abc$ conjecture",
   arXiv:2410.12234, https://arxiv.org/abs/2410.12234. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Mixed-Integer Linear Program Bound ($D \le 3/5$)

This module formalizes Proposition 6.1 in Section 6
(`\section{A stronger result for $\lambda<1$}`) of Bernert, Browning, Lichtman, and Teräväinen
(`arXiv:2410.12234`).

Given nonnegative real numbers $a, a_1, \dots, a_6, b, b_1, \dots, b_6, c, c_1, \dots, c_6, D
\ge 0$, write $p_i = a_i + b_i + c_i$ and $L = a + b + c$. Proposition 6.1 asserts that if the
$22$ inequalities `(6.1)`–`(6.10)` (`\label{eq:1}`–`\label{eq:10}`) hold, then $D \le 3/5$.

Rather than relying on external MIP solver output (`Appendix A`), `linear_program_bound` proves
$D \le 3/5$ directly in Lean by branch-and-bound case-splitting on the $\min(\cdot, \cdot) \le
L - D$ constraints `(6.5)`–`(6.9)` and closing each of the $37$ rational LP leaves via `linarith`.

## Main declarations

- `Papers.arxiv_2410_12234.LinearProgramNonneg`: nonnegativity of the $22$ real variables
  $a, a_1, \dots, a_6, b, b_1, \dots, b_6, c, c_1, \dots, c_6, D \ge 0$.
- `Papers.arxiv_2410_12234.LinearProgramConstraints`: the $22$ inequalities `(6.1)`–`(6.10)` of
  Proposition 6.1.
- `Papers.arxiv_2410_12234.linear_program_bound`: Proposition 6.1, proving $D \le 3/5$.
- `Papers.arxiv_2410_12234.linear_program_bound_sharp`: sharpness witness showing that $D = 3/5$
  is attained on a feasible point of `LinearProgramNonneg` and `LinearProgramConstraints`.
-/

@[expose] public section

namespace Papers.arxiv_2410_12234

/-- Nonnegativity of the $22$ real variables
$a, a_1, \dots, a_6, b, b_1, \dots, b_6, c, c_1, \dots, c_6, D \in \mathbb{R}_{\ge 0}$ in
Proposition 6.1. -/
def LinearProgramNonneg
    (a a1 a2 a3 a4 a5 a6 b b1 b2 b3 b4 b5 b6 c c1 c2 c3 c4 c5 c6 D : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ a3 ∧ 0 ≤ a4 ∧ 0 ≤ a5 ∧ 0 ≤ a6 ∧
  0 ≤ b ∧ 0 ≤ b1 ∧ 0 ≤ b2 ∧ 0 ≤ b3 ∧ 0 ≤ b4 ∧ 0 ≤ b5 ∧ 0 ≤ b6 ∧
  0 ≤ c ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ 0 ≤ c4 ∧ 0 ≤ c5 ∧ 0 ≤ c6 ∧ 0 ≤ D

/-- Definitional unfolding of `LinearProgramNonneg`. -/
theorem linearProgramNonneg_def
    (a a1 a2 a3 a4 a5 a6 b b1 b2 b3 b4 b5 b6 c c1 c2 c3 c4 c5 c6 D : ℝ) :
    LinearProgramNonneg a a1 a2 a3 a4 a5 a6 b b1 b2 b3 b4 b5 b6 c c1 c2 c3 c4 c5 c6 D ↔
      (0 ≤ a ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ a3 ∧ 0 ≤ a4 ∧ 0 ≤ a5 ∧ 0 ≤ a6 ∧
       0 ≤ b ∧ 0 ≤ b1 ∧ 0 ≤ b2 ∧ 0 ≤ b3 ∧ 0 ≤ b4 ∧ 0 ≤ b5 ∧ 0 ≤ b6 ∧
       0 ≤ c ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ 0 ≤ c4 ∧ 0 ≤ c5 ∧ 0 ≤ c6 ∧ 0 ≤ D) :=
  Iff.rfl

/-- The $22$ inequalities `(6.1)`–`(6.10)` (`\label{eq:1}`–`\label{eq:10}`) of Proposition 6.1,
with $p_i = a_i + b_i + c_i$ and $L = a + b + c$. -/
def LinearProgramConstraints
    (a a1 a2 a3 a4 a5 a6 b b1 b2 b3 b4 b5 b6 c c1 c2 c3 c4 c5 c6 D : ℝ) : Prop :=
  let p1 := a1 + b1 + c1
  let p2 := a2 + b2 + c2
  let p4 := a4 + b4 + c4
  let L := a + b + c
  L ≤ 1 ∧
  a1 + a2 + a3 + a4 + a5 + a6 ≤ a ∧
  b1 + b2 + b3 + b4 + b5 + b6 ≤ b ∧
  c1 + c2 + c3 + c4 + c5 + c6 ≤ c ∧
  7 * a - 1 ≤ 6 * a1 + 5 * a2 + 4 * a3 + 3 * a4 + 2 * a5 + a6 ∧
  7 * b - 1 ≤ 6 * b1 + 5 * b2 + 4 * b3 + 3 * b4 + 2 * b5 + b6 ∧
  7 * c - 1 ≤ 6 * c1 + 5 * c2 + 4 * c3 + 3 * c4 + 2 * c5 + c6 ∧
  D ≤ min (min (a + b) (a + c)) (b + c) ∧
  min (p1 + p2 + p4) (1 - p2 - 3 * p4) ≤ L - D ∧
  min (p1 + p2 + a3) (1 - p2 - 2 * a3) ≤ L - D ∧
  min (p1 + p2 + b3) (1 - p2 - 2 * b3) ≤ L - D ∧
  min (p1 + p2 + c3) (1 - p2 - 2 * c3) ≤ L - D ∧
  min (p1 + p2 + a3 + b3) (1 - p2 - 2 * a3 - 2 * b3) ≤ L - D ∧
  min (p1 + p2 + b3 + c3) (1 - p2 - 2 * b3 - 2 * c3) ≤ L - D ∧
  min (p1 + p2 + c3 + a3) (1 - p2 - 2 * c3 - 2 * a3) ≤ L - D ∧
  min (p1 + a3 + b2 + c2) (1 - 2 * a3 - b2 - c2) ≤ L - D ∧
  min (p1 + a2 + b3 + c2) (1 - a2 - 2 * b3 - c2) ≤ L - D ∧
  min (p1 + a2 + b2 + c3) (1 - a2 - b2 - 2 * c3) ≤ L - D ∧
  min (p1 + a2 + b3 + c3) (1 - a2 - 2 * b3 - 2 * c3) ≤ L - D ∧
  min (p1 + a3 + b2 + c3) (1 - 2 * a3 - b2 - 2 * c3) ≤ L - D ∧
  min (p1 + a3 + b3 + c2) (1 - 2 * a3 - 2 * b3 - c2) ≤ L - D ∧
  max (max (a2 + a4 + a6) (a3 + a6)) a5 +
    max (max (b2 + b4 + b6) (b3 + b6)) b5 +
    max (max (c2 + c4 + c6) (c3 + c6)) c5 ≤ 4 * L - 6 * D

/-- Definitional unfolding of `LinearProgramConstraints`. -/
theorem linearProgramConstraints_def
    (a a1 a2 a3 a4 a5 a6 b b1 b2 b3 b4 b5 b6 c c1 c2 c3 c4 c5 c6 D : ℝ) :
    LinearProgramConstraints a a1 a2 a3 a4 a5 a6 b b1 b2 b3 b4 b5 b6 c c1 c2 c3 c4 c5 c6 D =
      (let p1 := a1 + b1 + c1
       let p2 := a2 + b2 + c2
       let p4 := a4 + b4 + c4
       let L := a + b + c
       L ≤ 1 ∧
       a1 + a2 + a3 + a4 + a5 + a6 ≤ a ∧
       b1 + b2 + b3 + b4 + b5 + b6 ≤ b ∧
       c1 + c2 + c3 + c4 + c5 + c6 ≤ c ∧
       7 * a - 1 ≤ 6 * a1 + 5 * a2 + 4 * a3 + 3 * a4 + 2 * a5 + a6 ∧
       7 * b - 1 ≤ 6 * b1 + 5 * b2 + 4 * b3 + 3 * b4 + 2 * b5 + b6 ∧
       7 * c - 1 ≤ 6 * c1 + 5 * c2 + 4 * c3 + 3 * c4 + 2 * c5 + c6 ∧
       D ≤ min (min (a + b) (a + c)) (b + c) ∧
       min (p1 + p2 + p4) (1 - p2 - 3 * p4) ≤ L - D ∧
       min (p1 + p2 + a3) (1 - p2 - 2 * a3) ≤ L - D ∧
       min (p1 + p2 + b3) (1 - p2 - 2 * b3) ≤ L - D ∧
       min (p1 + p2 + c3) (1 - p2 - 2 * c3) ≤ L - D ∧
       min (p1 + p2 + a3 + b3) (1 - p2 - 2 * a3 - 2 * b3) ≤ L - D ∧
       min (p1 + p2 + b3 + c3) (1 - p2 - 2 * b3 - 2 * c3) ≤ L - D ∧
       min (p1 + p2 + c3 + a3) (1 - p2 - 2 * c3 - 2 * a3) ≤ L - D ∧
       min (p1 + a3 + b2 + c2) (1 - 2 * a3 - b2 - c2) ≤ L - D ∧
       min (p1 + a2 + b3 + c2) (1 - a2 - 2 * b3 - c2) ≤ L - D ∧
       min (p1 + a2 + b2 + c3) (1 - a2 - b2 - 2 * c3) ≤ L - D ∧
       min (p1 + a2 + b3 + c3) (1 - a2 - 2 * b3 - 2 * c3) ≤ L - D ∧
       min (p1 + a3 + b2 + c3) (1 - 2 * a3 - b2 - 2 * c3) ≤ L - D ∧
       min (p1 + a3 + b3 + c2) (1 - 2 * a3 - 2 * b3 - c2) ≤ L - D ∧
       max (max (a2 + a4 + a6) (a3 + a6)) a5 +
         max (max (b2 + b4 + b6) (b3 + b6)) b5 +
         max (max (c2 + c4 + c6) (c3 + c6)) c5 ≤ 4 * L - 6 * D) :=
  rfl

/-- **Proposition 6.1**: For any
$a, a_1, \dots, a_6, b, b_1, \dots, b_6, c, c_1, \dots, c_6, D \in \mathbb{R}_{\ge 0}$
satisfying the $22$ inequalities `(6.1)`–`(6.10)`, one has $D \le 3/5$. -/
theorem linear_program_bound
    {a a1 a2 a3 a4 a5 a6 b b1 b2 b3 b4 b5 b6 c c1 c2 c3 c4 c5 c6 D : ℝ}
    (hnn : LinearProgramNonneg a a1 a2 a3 a4 a5 a6 b b1 b2 b3 b4 b5 b6 c c1 c2 c3 c4 c5 c6 D)
    (hlp : LinearProgramConstraints
      a a1 a2 a3 a4 a5 a6 b b1 b2 b3 b4 b5 b6 c c1 c2 c3 c4 c5 c6 D) :
    D ≤ 3 / 5 := by
  rcases hnn with ⟨_ha_nn, ha1_nn, ha2_nn,
    ha3_nn, ha4_nn, ha5_nn, ha6_nn,
    _hb_nn, hb1_nn, hb2_nn, _hb3_nn,
    hb4_nn, hb5_nn, hb6_nn,
    _hc_nn, hc1_nn, hc2_nn, _hc3_nn,
    hc4_nn, hc5_nn, hc6_nn, _hD_nn⟩
  rcases hlp with ⟨h1, h2a, h2b, h2c, h3a, h3b, h3c, h4, h5,
    h6a, h6b, h6c, h7ab, h7bc, h7ca, h8a, h8b, h8c, h9a, h9b, _h9c, h10⟩
  have h4ab : D ≤ a + b := h4.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h4ac : D ≤ a + c := h4.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h4bc : D ≤ b + c := h4.trans (min_le_right _ _)
  have hA0 : a2 + a4 + a6 ≤ max (max (a2 + a4 + a6) (a3 + a6)) a5 :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hA1 : a3 + a6 ≤ max (max (a2 + a4 + a6) (a3 + a6)) a5 :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hA2 : a5 ≤ max (max (a2 + a4 + a6) (a3 + a6)) a5 := le_max_right _ _
  have hB0 : b2 + b4 + b6 ≤ max (max (b2 + b4 + b6) (b3 + b6)) b5 :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hB1 : b3 + b6 ≤ max (max (b2 + b4 + b6) (b3 + b6)) b5 :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hB2 : b5 ≤ max (max (b2 + b4 + b6) (b3 + b6)) b5 := le_max_right _ _
  have hC0 : c2 + c4 + c6 ≤ max (max (c2 + c4 + c6) (c3 + c6)) c5 :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hC1 : c3 + c6 ≤ max (max (c2 + c4 + c6) (c3 + c6)) c5 :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hC2 : c5 ≤ max (max (c2 + c4 + c6) (c3 + c6)) c5 := le_max_right _ _
  have h10_000 : (a2 + a4 + a6) + (b2 + b4 + b6) + (c2 + c4 + c6) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA0, hB0, hC0]
  have h10_001 : (a2 + a4 + a6) + (b2 + b4 + b6) + (c3 + c6) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA0, hB0, hC1]
  have h10_010 : (a2 + a4 + a6) + (b3 + b6) + (c2 + c4 + c6) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA0, hB1, hC0]
  have h10_011 : (a2 + a4 + a6) + (b3 + b6) + (c3 + c6) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA0, hB1, hC1]
  have h10_012 : (a2 + a4 + a6) + (b3 + b6) + (c5) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA0, hB1, hC2]
  have h10_020 : (a2 + a4 + a6) + (b5) + (c2 + c4 + c6) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA0, hB2, hC0]
  have h10_021 : (a2 + a4 + a6) + (b5) + (c3 + c6) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA0, hB2, hC1]
  have h10_100 : (a3 + a6) + (b2 + b4 + b6) + (c2 + c4 + c6) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA1, hB0, hC0]
  have h10_101 : (a3 + a6) + (b2 + b4 + b6) + (c3 + c6) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA1, hB0, hC1]
  have h10_110 : (a3 + a6) + (b3 + b6) + (c2 + c4 + c6) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA1, hB1, hC0]
  have h10_111 : (a3 + a6) + (b3 + b6) + (c3 + c6) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA1, hB1, hC1]
  have h10_112 : (a3 + a6) + (b3 + b6) + (c5) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA1, hB1, hC2]
  have h10_120 : (a3 + a6) + (b5) + (c2 + c4 + c6) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA1, hB2, hC0]
  have h10_121 : (a3 + a6) + (b5) + (c3 + c6) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA1, hB2, hC1]
  have h10_122 : (a3 + a6) + (b5) + (c5) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA1, hB2, hC2]
  have h10_200 : (a5) + (b2 + b4 + b6) + (c2 + c4 + c6) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA2, hB0, hC0]
  have h10_201 : (a5) + (b2 + b4 + b6) + (c3 + c6) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA2, hB0, hC1]
  have h10_210 : (a5) + (b3 + b6) + (c2 + c4 + c6) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA2, hB1, hC0]
  have h10_211 : (a5) + (b3 + b6) + (c3 + c6) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA2, hB1, hC1]
  have h10_212 : (a5) + (b3 + b6) + (c5) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA2, hB1, hC2]
  have h10_221 : (a5) + (b5) + (c3 + c6) ≤ 4 * (a + b + c) - 6 * D := by
    linarith [h10, hA2, hB2, hC1]
  rcases min_le_iff.mp h5 with h5_L | h5_R
  · rcases min_le_iff.mp h7ca with h7ca_L | h7ca_R
    · linear_combination (23 / 50 : ℝ) * h1 + (3 / 25 : ℝ) * h2b + (1 / 25 : ℝ) * h3a +
          (3 / 50 : ℝ) * h3b + (1 / 25 : ℝ) * h3c + (1 / 50 : ℝ) * h4ab + (1 / 50 : ℝ) * h4bc +
          (1 / 25 : ℝ) * h10_112 + (1 / 25 : ℝ) * h10_211 + (1 / 25 : ℝ) * h10_212 +
          (3 / 25 : ℝ) * h5_L + (3 / 25 : ℝ) * h7ca_L + (1 / 25 : ℝ) * ha2_nn +
          (3 / 50 : ℝ) * hb2_nn + (3 / 50 : ℝ) * hb4_nn + (9 / 50 : ℝ) * hb6_nn +
          (1 / 25 : ℝ) * hc2_nn
    · rcases min_le_iff.mp h6c with h6c_L | h6c_R
      · rcases min_le_iff.mp h6a with h6a_L | h6a_R
        · linear_combination (157 / 310 : ℝ) * h1 + (3 / 31 : ℝ) * h2a + (12 / 155 : ℝ) * h2b +
              (3 / 31 : ℝ) * h2c + (3 / 62 : ℝ) * h3a + (7 / 155 : ℝ) * h3b + (3 / 62 : ℝ) * h3c +
              (1 / 310 : ℝ) * h4ac + (3 / 310 : ℝ) * h10_001 + (16 / 155 : ℝ) * h10_111 +
              (2 / 155 : ℝ) * h10_121 + (3 / 62 : ℝ) * h5_L + (3 / 62 : ℝ) * h7ca_R +
              (21 / 310 : ℝ) * h6c_L + (12 / 155 : ℝ) * h6a_L + (3 / 310 : ℝ) * ha2_nn +
              (3 / 310 : ℝ) * ha4_nn + (27 / 155 : ℝ) * ha6_nn + (1 / 155 : ℝ) * hb2_nn +
              (9 / 62 : ℝ) * hb6_nn + (27 / 155 : ℝ) * hc6_nn
        · rcases min_le_iff.mp h6b with h6b_L | h6b_R
          · rcases min_le_iff.mp h7bc with h7bc_L | h7bc_R
            · linear_combination (12 / 25 : ℝ) * h1 + (7 / 25 : ℝ) * h2a + (2 / 25 : ℝ) * h3a +
                  (1 / 25 : ℝ) * h3b + (1 / 25 : ℝ) * h3c + (1 / 25 : ℝ) * h10_112 +
                  (1 / 25 : ℝ) * h10_121 + (1 / 25 : ℝ) * h10_122 + (3 / 25 : ℝ) * h5_L +
                  (1 / 25 : ℝ) * h6a_R + (3 / 25 : ℝ) * h7bc_L + (1 / 25 : ℝ) * ha1_nn +
                  (2 / 25 : ℝ) * ha2_nn + (4 / 25 : ℝ) * ha4_nn + (3 / 25 : ℝ) * ha5_nn +
                  (8 / 25 : ℝ) * ha6_nn
            · linear_combination (18 / 37 : ℝ) * h1 + (4 / 37 : ℝ) * h2a + (4 / 37 : ℝ) * h2b +
                  (4 / 37 : ℝ) * h2c + (2 / 37 : ℝ) * h3a + (2 / 37 : ℝ) * h3b +
                  (2 / 37 : ℝ) * h3c + (9 / 74 : ℝ) * h10_111 + (2 / 37 : ℝ) * h5_L +
                  (3 / 37 : ℝ) * h6c_L + (1 / 148 : ℝ) * h6a_R + (3 / 37 : ℝ) * h6b_L +
                  (7 / 148 : ℝ) * h7bc_R + (13 / 74 : ℝ) * ha6_nn + (13 / 74 : ℝ) * hb6_nn +
                  (13 / 74 : ℝ) * hc6_nn
          · linear_combination (37 / 70 : ℝ) * h1 + (3 / 35 : ℝ) * h2a + (3 / 35 : ℝ) * h2b +
                (3 / 70 : ℝ) * h3a + (3 / 70 : ℝ) * h3b + (1 / 35 : ℝ) * h3c +
                (1 / 70 : ℝ) * h4ab + (1 / 70 : ℝ) * h10_110 + (2 / 35 : ℝ) * h10_111 +
                (2 / 35 : ℝ) * h10_112 + (1 / 14 : ℝ) * h5_L + (3 / 140 : ℝ) * h7ca_R +
                (1 / 10 : ℝ) * h6c_L + (3 / 140 : ℝ) * h6b_R + (1 / 35 : ℝ) * ha4_nn +
                (6 / 35 : ℝ) * ha6_nn + (1 / 35 : ℝ) * hb4_nn + (6 / 35 : ℝ) * hb6_nn +
                (3 / 70 : ℝ) * hc6_nn
      · rcases min_le_iff.mp h6b with h6b_L | h6b_R
        · rcases min_le_iff.mp h6a with h6a_L | h6a_R
          · rcases min_le_iff.mp h7ab with h7ab_L | h7ab_R
            · linear_combination (111 / 241 : ℝ) * h1 + (28 / 241 : ℝ) * h2c +
                  (10 / 241 : ℝ) * h3a + (10 / 241 : ℝ) * h3b + (14 / 241 : ℝ) * h3c +
                  (10 / 241 : ℝ) * h10_121 + (10 / 241 : ℝ) * h10_211 + (10 / 241 : ℝ) * h10_221 +
                  (30 / 241 : ℝ) * h5_L + (1 / 241 : ℝ) * h6c_R + (30 / 241 : ℝ) * h7ab_L +
                  (9 / 241 : ℝ) * ha2_nn + (9 / 241 : ℝ) * hb2_nn + (4 / 241 : ℝ) * hc1_nn +
                  (17 / 241 : ℝ) * hc2_nn + (16 / 241 : ℝ) * hc4_nn + (44 / 241 : ℝ) * hc6_nn
            · linear_combination (18 / 37 : ℝ) * h1 + (4 / 37 : ℝ) * h2a + (4 / 37 : ℝ) * h2b +
                  (4 / 37 : ℝ) * h2c + (2 / 37 : ℝ) * h3a + (2 / 37 : ℝ) * h3b +
                  (2 / 37 : ℝ) * h3c + (9 / 74 : ℝ) * h10_111 + (2 / 37 : ℝ) * h5_L +
                  (1 / 148 : ℝ) * h6c_R + (3 / 37 : ℝ) * h6b_L + (3 / 37 : ℝ) * h6a_L +
                  (7 / 148 : ℝ) * h7ab_R + (13 / 74 : ℝ) * ha6_nn + (13 / 74 : ℝ) * hb6_nn +
                  (13 / 74 : ℝ) * hc6_nn
          · linear_combination (37 / 70 : ℝ) * h1 + (3 / 35 : ℝ) * h2a + (3 / 35 : ℝ) * h2c +
                (3 / 70 : ℝ) * h3a + (1 / 35 : ℝ) * h3b + (3 / 70 : ℝ) * h3c +
                (1 / 70 : ℝ) * h4ac + (1 / 70 : ℝ) * h10_101 + (2 / 35 : ℝ) * h10_111 +
                (2 / 35 : ℝ) * h10_121 + (4 / 35 : ℝ) * h5_L + (3 / 140 : ℝ) * h6c_R +
                (2 / 35 : ℝ) * h6b_L + (3 / 140 : ℝ) * h6a_R + (1 / 14 : ℝ) * ha4_nn +
                (6 / 35 : ℝ) * ha6_nn + (3 / 70 : ℝ) * hb4_nn + (3 / 70 : ℝ) * hb6_nn +
                (1 / 14 : ℝ) * hc4_nn + (6 / 35 : ℝ) * hc6_nn
        · rcases min_le_iff.mp h6a with h6a_L | h6a_R
          · linear_combination (37 / 70 : ℝ) * h1 + (3 / 35 : ℝ) * h2b + (3 / 35 : ℝ) * h2c +
                (1 / 35 : ℝ) * h3a + (3 / 70 : ℝ) * h3b + (3 / 70 : ℝ) * h3c +
                (1 / 70 : ℝ) * h4bc + (1 / 70 : ℝ) * h10_011 + (2 / 35 : ℝ) * h10_111 +
                (2 / 35 : ℝ) * h10_211 + (4 / 35 : ℝ) * h5_L + (3 / 140 : ℝ) * h6c_R +
                (3 / 140 : ℝ) * h6b_R + (2 / 35 : ℝ) * h6a_L + (3 / 70 : ℝ) * ha4_nn +
                (3 / 70 : ℝ) * ha6_nn + (1 / 14 : ℝ) * hb4_nn + (6 / 35 : ℝ) * hb6_nn +
                (1 / 14 : ℝ) * hc4_nn + (6 / 35 : ℝ) * hc6_nn
          · rcases min_le_iff.mp h8a with h8a_L | h8a_R
            · rcases min_le_iff.mp h8b with h8b_L | h8b_R
              · rcases min_le_iff.mp h8c with h8c_L | h8c_R
                · linear_combination (3 / 10 : ℝ) * h1 + (1 / 5 : ℝ) * h2a + (1 / 5 : ℝ) * h2b +
                      (1 / 5 : ℝ) * h2c + (1 / 10 : ℝ) * h3a + (1 / 10 : ℝ) * h3b +
                      (1 / 10 : ℝ) * h3c + (1 / 10 : ℝ) * h10_111 + (1 / 10 : ℝ) * h5_L +
                      (1 / 10 : ℝ) * h8a_L + (1 / 10 : ℝ) * h8b_L + (1 / 10 : ℝ) * h8c_L +
                      (1 / 5 : ℝ) * ha6_nn + (1 / 5 : ℝ) * hb6_nn + (1 / 5 : ℝ) * hc6_nn
                · linear_combination (17 / 30 : ℝ) * h1 + (1 / 15 : ℝ) * h2a +
                      (1 / 15 : ℝ) * h2b + (1 / 15 : ℝ) * h2c + (1 / 30 : ℝ) * h3a +
                      (1 / 30 : ℝ) * h3b + (1 / 30 : ℝ) * h3c + (1 / 30 : ℝ) * h10_001 +
                      (1 / 10 : ℝ) * h10_111 + (2 / 15 : ℝ) * h5_L + (1 / 60 : ℝ) * h6b_R +
                      (1 / 60 : ℝ) * h6a_R + (1 / 30 : ℝ) * h8c_R + (2 / 15 : ℝ) * ha4_nn +
                      (1 / 6 : ℝ) * ha6_nn + (2 / 15 : ℝ) * hb4_nn + (1 / 6 : ℝ) * hb6_nn +
                      (1 / 10 : ℝ) * hc4_nn + (1 / 6 : ℝ) * hc6_nn
              · linear_combination (17 / 30 : ℝ) * h1 + (1 / 15 : ℝ) * h2a + (1 / 15 : ℝ) * h2b +
                    (1 / 15 : ℝ) * h2c + (1 / 30 : ℝ) * h3a + (1 / 30 : ℝ) * h3b +
                    (1 / 30 : ℝ) * h3c + (1 / 30 : ℝ) * h10_010 + (1 / 10 : ℝ) * h10_111 +
                    (2 / 15 : ℝ) * h5_L + (1 / 60 : ℝ) * h6c_R + (1 / 60 : ℝ) * h6a_R +
                    (1 / 30 : ℝ) * h8b_R + (2 / 15 : ℝ) * ha4_nn + (1 / 6 : ℝ) * ha6_nn +
                    (1 / 10 : ℝ) * hb4_nn + (1 / 6 : ℝ) * hb6_nn + (2 / 15 : ℝ) * hc4_nn +
                    (1 / 6 : ℝ) * hc6_nn
            · linear_combination (17 / 30 : ℝ) * h1 + (1 / 15 : ℝ) * h2a + (1 / 15 : ℝ) * h2b +
                  (1 / 15 : ℝ) * h2c + (1 / 30 : ℝ) * h3a + (1 / 30 : ℝ) * h3b +
                  (1 / 30 : ℝ) * h3c + (1 / 30 : ℝ) * h10_100 + (1 / 10 : ℝ) * h10_111 +
                  (2 / 15 : ℝ) * h5_L + (1 / 60 : ℝ) * h6c_R + (1 / 60 : ℝ) * h6b_R +
                  (1 / 30 : ℝ) * h8a_R + (1 / 10 : ℝ) * ha4_nn + (1 / 6 : ℝ) * ha6_nn +
                  (2 / 15 : ℝ) * hb4_nn + (1 / 6 : ℝ) * hb6_nn + (2 / 15 : ℝ) * hc4_nn +
                  (1 / 6 : ℝ) * hc6_nn
  · rcases min_le_iff.mp h6a with h6a_L | h6a_R
    · rcases min_le_iff.mp h7bc with h7bc_L | h7bc_R
      · linear_combination (3 / 10 : ℝ) * h1 + (1 / 5 : ℝ) * h2a + (1 / 5 : ℝ) * h2b +
            (1 / 5 : ℝ) * h2c + (1 / 10 : ℝ) * h3a + (1 / 10 : ℝ) * h3b + (1 / 10 : ℝ) * h3c +
            (1 / 10 : ℝ) * h10_000 + (1 / 5 : ℝ) * h6a_L + (1 / 5 : ℝ) * h7bc_L +
            (1 / 5 : ℝ) * ha2_nn + (1 / 5 : ℝ) * ha6_nn + (1 / 5 : ℝ) * hb2_nn +
            (1 / 5 : ℝ) * hb6_nn + (1 / 5 : ℝ) * hc2_nn + (1 / 5 : ℝ) * hc6_nn
      · rcases min_le_iff.mp h6c with h6c_L | h6c_R
        · rcases min_le_iff.mp h6b with h6b_L | h6b_R
          · rcases min_le_iff.mp h7ab with h7ab_L | h7ab_R
            · linear_combination (19 / 40 : ℝ) * h1 + (3 / 40 : ℝ) * h2a + (9 / 40 : ℝ) * h2b +
                  (9 / 40 : ℝ) * h2c + (1 / 20 : ℝ) * h3a + (3 / 40 : ℝ) * h3b +
                  (3 / 40 : ℝ) * h3c + (1 / 40 : ℝ) * h4bc + (3 / 40 : ℝ) * h10_011 +
                  (1 / 80 : ℝ) * h10_111 + (1 / 40 : ℝ) * h10_211 + (3 / 40 : ℝ) * h7bc_R +
                  (9 / 80 : ℝ) * h6c_L + (9 / 80 : ℝ) * h7ab_L + (1 / 20 : ℝ) * ha2_nn +
                  (9 / 80 : ℝ) * ha6_nn + (3 / 40 : ℝ) * hb5_nn + (21 / 80 : ℝ) * hb6_nn +
                  (3 / 40 : ℝ) * hc5_nn + (21 / 80 : ℝ) * hc6_nn
            · rcases min_le_iff.mp h9b with h9b_L | h9b_R
              · linear_combination (3 / 10 : ℝ) * h1 + (1 / 5 : ℝ) * h2a + (1 / 5 : ℝ) * h2b +
                    (1 / 5 : ℝ) * h2c + (1 / 10 : ℝ) * h3a + (1 / 10 : ℝ) * h3b +
                    (1 / 10 : ℝ) * h3c + (1 / 10 : ℝ) * h10_000 + (1 / 5 : ℝ) * h6b_L +
                    (1 / 5 : ℝ) * h9b_L + (1 / 5 : ℝ) * ha6_nn + (1 / 5 : ℝ) * hb2_nn +
                    (1 / 5 : ℝ) * hb6_nn + (1 / 5 : ℝ) * hc6_nn
              · rcases min_le_iff.mp h9a with h9a_L | h9a_R
                · linear_combination (3 / 10 : ℝ) * h1 + (1 / 5 : ℝ) * h2a + (1 / 5 : ℝ) * h2b +
                      (1 / 5 : ℝ) * h2c + (1 / 10 : ℝ) * h3a + (1 / 10 : ℝ) * h3b +
                      (1 / 10 : ℝ) * h3c + (1 / 10 : ℝ) * h10_000 + (1 / 5 : ℝ) * h6a_L +
                      (1 / 5 : ℝ) * h9a_L + (1 / 5 : ℝ) * ha2_nn + (1 / 5 : ℝ) * ha6_nn +
                      (1 / 5 : ℝ) * hb6_nn + (1 / 5 : ℝ) * hc6_nn
                · linear_combination (31 / 50 : ℝ) * h1 + (1 / 25 : ℝ) * h2a +
                      (1 / 25 : ℝ) * h2b + (1 / 25 : ℝ) * h2c + (1 / 50 : ℝ) * h3a +
                      (1 / 50 : ℝ) * h3b + (1 / 50 : ℝ) * h3c + (1 / 50 : ℝ) * h10_000 +
                      (3 / 25 : ℝ) * h10_111 + (2 / 25 : ℝ) * h6c_L + (1 / 25 : ℝ) * h9b_R +
                      (1 / 25 : ℝ) * h9a_R + (4 / 25 : ℝ) * ha6_nn + (4 / 25 : ℝ) * hb6_nn +
                      (1 / 25 : ℝ) * hc2_nn + (4 / 25 : ℝ) * hc6_nn
          · rcases min_le_iff.mp h7ca with h7ca_L | h7ca_R
            · rcases min_le_iff.mp h8b with h8b_L | h8b_R
              · linear_combination (28 / 45 : ℝ) * h1 + (1 / 9 : ℝ) * h2b + (1 / 45 : ℝ) * h3a +
                    (1 / 45 : ℝ) * h3b + (1 / 45 : ℝ) * h3c + (1 / 9 : ℝ) * h4ac +
                    (1 / 45 : ℝ) * h10_010 + (2 / 45 : ℝ) * h10_012 + (2 / 45 : ℝ) * h10_210 +
                    (4 / 45 : ℝ) * h6b_R + (4 / 45 : ℝ) * h7ca_L + (2 / 45 : ℝ) * h8b_L +
                    (2 / 45 : ℝ) * ha6_nn + (1 / 9 : ℝ) * hb1_nn + (2 / 45 : ℝ) * hb4_nn +
                    (1 / 15 : ℝ) * hb5_nn + (1 / 5 : ℝ) * hb6_nn + (2 / 45 : ℝ) * hc6_nn
              · linear_combination (224 / 337 : ℝ) * h1 + (6 / 337 : ℝ) * h2a +
                    (90 / 337 : ℝ) * h2b + (6 / 337 : ℝ) * h2c + (3 / 337 : ℝ) * h3a +
                    (17 / 337 : ℝ) * h3b + (3 / 337 : ℝ) * h3c + (14 / 337 : ℝ) * h4ab +
                    (14 / 337 : ℝ) * h4bc + (42 / 337 : ℝ) * h10_010 + (13 / 337 : ℝ) * h5_R +
                    (6 / 337 : ℝ) * h6a_L + (6 / 337 : ℝ) * h6c_L + (4 / 337 : ℝ) * h6b_R +
                    (28 / 337 : ℝ) * h8b_R + (45 / 337 : ℝ) * ha6_nn + (56 / 337 : ℝ) * hb5_nn +
                    (115 / 337 : ℝ) * hb6_nn + (45 / 337 : ℝ) * hc6_nn
            · linear_combination (17 / 30 : ℝ) * h1 + (1 / 15 : ℝ) * h2a + (1 / 15 : ℝ) * h2b +
                  (1 / 15 : ℝ) * h2c + (1 / 30 : ℝ) * h3a + (1 / 30 : ℝ) * h3b +
                  (1 / 30 : ℝ) * h3c + (1 / 30 : ℝ) * h10_011 + (1 / 30 : ℝ) * h10_101 +
                  (1 / 30 : ℝ) * h10_110 + (1 / 30 : ℝ) * h10_111 + (1 / 15 : ℝ) * h6a_L +
                  (1 / 15 : ℝ) * h6c_L + (1 / 60 : ℝ) * h6b_R + (1 / 20 : ℝ) * h7ca_R +
                  (1 / 6 : ℝ) * ha6_nn + (1 / 6 : ℝ) * hb6_nn + (1 / 6 : ℝ) * hc6_nn
        · rcases min_le_iff.mp h6b with h6b_L | h6b_R
          · rcases min_le_iff.mp h7ab with h7ab_L | h7ab_R
            · rcases min_le_iff.mp h8c with h8c_L | h8c_R
              · linear_combination (3 / 10 : ℝ) * h1 + (1 / 5 : ℝ) * h2a + (1 / 5 : ℝ) * h2b +
                    (1 / 5 : ℝ) * h2c + (1 / 10 : ℝ) * h3a + (1 / 10 : ℝ) * h3b +
                    (1 / 10 : ℝ) * h3c + (1 / 10 : ℝ) * h10_000 + (1 / 5 : ℝ) * h7ab_L +
                    (1 / 5 : ℝ) * h8c_L + (1 / 5 : ℝ) * ha2_nn + (1 / 5 : ℝ) * ha6_nn +
                    (1 / 5 : ℝ) * hb2_nn + (1 / 5 : ℝ) * hb6_nn + (1 / 5 : ℝ) * hc6_nn
              · linear_combination (7 / 10 : ℝ) * h1 + (1 / 5 : ℝ) * h2c + (1 / 30 : ℝ) * h3c +
                    (1 / 30 : ℝ) * h4ac + (1 / 30 : ℝ) * h4bc + (2 / 15 : ℝ) * h10_001 +
                    (1 / 30 : ℝ) * h5_R + (1 / 10 : ℝ) * h8c_R + (1 / 30 : ℝ) * ha4_nn +
                    (2 / 15 : ℝ) * ha6_nn + (1 / 30 : ℝ) * hb4_nn + (2 / 15 : ℝ) * hb6_nn +
                    (2 / 15 : ℝ) * hc5_nn + (3 / 10 : ℝ) * hc6_nn
            · linear_combination (17 / 30 : ℝ) * h1 + (1 / 15 : ℝ) * h2a + (1 / 15 : ℝ) * h2b +
                  (1 / 15 : ℝ) * h2c + (1 / 30 : ℝ) * h3a + (1 / 30 : ℝ) * h3b +
                  (1 / 30 : ℝ) * h3c + (1 / 30 : ℝ) * h10_011 + (1 / 30 : ℝ) * h10_101 +
                  (1 / 30 : ℝ) * h10_110 + (1 / 30 : ℝ) * h10_111 + (1 / 15 : ℝ) * h6a_L +
                  (1 / 60 : ℝ) * h6c_R + (1 / 15 : ℝ) * h6b_L + (1 / 20 : ℝ) * h7ab_R +
                  (1 / 6 : ℝ) * ha6_nn + (1 / 6 : ℝ) * hb6_nn + (1 / 6 : ℝ) * hc6_nn
          · rcases min_le_iff.mp h8b with h8b_L | h8b_R
            · rcases min_le_iff.mp h8c with h8c_L | h8c_R
              · rcases min_le_iff.mp h9b with h9b_L | h9b_R
                · linear_combination (3 / 10 : ℝ) * h1 + (1 / 5 : ℝ) * h2a + (1 / 5 : ℝ) * h2b +
                      (1 / 5 : ℝ) * h2c + (1 / 10 : ℝ) * h3a + (1 / 10 : ℝ) * h3b +
                      (1 / 10 : ℝ) * h3c + (1 / 10 : ℝ) * h10_000 + (1 / 5 : ℝ) * h8b_L +
                      (1 / 5 : ℝ) * h9b_L + (1 / 5 : ℝ) * ha6_nn + (1 / 5 : ℝ) * hb6_nn +
                      (1 / 5 : ℝ) * hc6_nn
                · linear_combination (1025 / 1744 : ℝ) * h1 + (49 / 872 : ℝ) * h2b +
                      (49 / 872 : ℝ) * h2c + (35 / 1744 : ℝ) * h3a + (49 / 1744 : ℝ) * h3b +
                      (49 / 1744 : ℝ) * h3c + (105 / 1744 : ℝ) * h10_011 +
                      (31 / 872 : ℝ) * h10_111 + (7 / 436 : ℝ) * h10_200 +
                      (21 / 1744 : ℝ) * h10_201 + (21 / 1744 : ℝ) * h10_210 +
                      (83 / 872 : ℝ) * h6a_L + (23 / 1744 : ℝ) * h6c_R + (45 / 1744 : ℝ) * h6b_R +
                      (11 / 436 : ℝ) * h8c_L + (11 / 436 : ℝ) * h9b_R + (9 / 218 : ℝ) * ha2_nn +
                      (33 / 436 : ℝ) * ha6_nn + (7 / 872 : ℝ) * hb1_nn +
                      (143 / 872 : ℝ) * hb6_nn + (7 / 872 : ℝ) * hc1_nn +
                      (143 / 872 : ℝ) * hc6_nn
              · linear_combination (141 / 199 : ℝ) * h1 + (21 / 199 : ℝ) * h2c +
                    (3 / 199 : ℝ) * h3c + (25 / 199 : ℝ) * h10_001 + (4 / 199 : ℝ) * h10_111 +
                    (4 / 199 : ℝ) * h5_R + (2 / 199 : ℝ) * h6b_R + (19 / 199 : ℝ) * h8c_R +
                    (4 / 199 : ℝ) * ha3_nn + (13 / 199 : ℝ) * ha4_nn + (29 / 199 : ℝ) * ha6_nn +
                    (13 / 199 : ℝ) * hb4_nn + (29 / 199 : ℝ) * hb6_nn + (3 / 199 : ℝ) * hc1_nn +
                    (15 / 199 : ℝ) * hc5_nn + (47 / 199 : ℝ) * hc6_nn
            · linear_combination (505 / 794 : ℝ) * h1 + (78 / 397 : ℝ) * h2b +
                  (15 / 397 : ℝ) * h2c + (5 / 397 : ℝ) * h3a + (33 / 794 : ℝ) * h3b +
                  (15 / 794 : ℝ) * h3c + (5 / 794 : ℝ) * h4bc + (26 / 397 : ℝ) * h10_010 +
                  (35 / 794 : ℝ) * h10_011 + (10 / 397 : ℝ) * h10_210 + (19 / 794 : ℝ) * h5_R +
                  (30 / 397 : ℝ) * h6a_L + (5 / 1588 : ℝ) * h6c_R + (59 / 1588 : ℝ) * h6b_R +
                  (18 / 397 : ℝ) * h8b_R + (5 / 397 : ℝ) * ha2_nn + (10 / 397 : ℝ) * ha3_nn +
                  (77 / 794 : ℝ) * ha6_nn + (9 / 397 : ℝ) * hb1_nn + (45 / 397 : ℝ) * hb5_nn +
                  (115 / 397 : ℝ) * hb6_nn + (61 / 397 : ℝ) * hc6_nn
    · rcases min_le_iff.mp h8a with h8a_L | h8a_R
      · rcases min_le_iff.mp h9a with h9a_L | h9a_R
        · linear_combination (3 / 10 : ℝ) * h1 + (1 / 5 : ℝ) * h2a + (1 / 5 : ℝ) * h2b +
              (1 / 5 : ℝ) * h2c + (1 / 10 : ℝ) * h3a + (1 / 10 : ℝ) * h3b + (1 / 10 : ℝ) * h3c +
              (1 / 10 : ℝ) * h10_000 + (1 / 5 : ℝ) * h8a_L + (1 / 5 : ℝ) * h9a_L +
              (1 / 5 : ℝ) * ha6_nn + (1 / 5 : ℝ) * hb6_nn + (1 / 5 : ℝ) * hc6_nn
        · rcases min_le_iff.mp h8b with h8b_L | h8b_R
          · rcases min_le_iff.mp h6b with h6b_L | h6b_R
            · rcases min_le_iff.mp h8c with h8c_L | h8c_R
              · rcases min_le_iff.mp h6c with h6c_L | h6c_R
                · linear_combination (17 / 30 : ℝ) * h1 + (1 / 15 : ℝ) * h2a +
                      (1 / 15 : ℝ) * h2b + (1 / 15 : ℝ) * h2c + (1 / 30 : ℝ) * h3a +
                      (1 / 30 : ℝ) * h3b + (1 / 30 : ℝ) * h3c + (1 / 30 : ℝ) * h10_000 +
                      (1 / 10 : ℝ) * h10_111 + (1 / 60 : ℝ) * h6a_R + (1 / 20 : ℝ) * h9a_R +
                      (1 / 20 : ℝ) * h8b_L + (1 / 60 : ℝ) * h6b_L + (1 / 20 : ℝ) * h8c_L +
                      (1 / 60 : ℝ) * h6c_L + (1 / 6 : ℝ) * ha6_nn + (1 / 6 : ℝ) * hb6_nn +
                      (1 / 6 : ℝ) * hc6_nn
                · linear_combination (1025 / 1744 : ℝ) * h1 + (49 / 872 : ℝ) * h2a +
                      (49 / 872 : ℝ) * h2c + (49 / 1744 : ℝ) * h3a + (35 / 1744 : ℝ) * h3b +
                      (49 / 1744 : ℝ) * h3c + (7 / 436 : ℝ) * h10_020 +
                      (21 / 1744 : ℝ) * h10_021 + (105 / 1744 : ℝ) * h10_101 +
                      (31 / 872 : ℝ) * h10_111 + (21 / 1744 : ℝ) * h10_120 +
                      (45 / 1744 : ℝ) * h6a_R + (11 / 436 : ℝ) * h9a_R + (9 / 218 : ℝ) * h8b_L +
                      (47 / 872 : ℝ) * h6b_L + (11 / 436 : ℝ) * h8c_L + (23 / 1744 : ℝ) * h6c_R +
                      (7 / 872 : ℝ) * ha1_nn + (143 / 872 : ℝ) * ha6_nn +
                      (33 / 436 : ℝ) * hb6_nn + (7 / 872 : ℝ) * hc1_nn +
                      (143 / 872 : ℝ) * hc6_nn
              · linear_combination (7 / 10 : ℝ) * h1 + (1 / 5 : ℝ) * h2c + (1 / 30 : ℝ) * h3c +
                    (1 / 30 : ℝ) * h4ac + (1 / 30 : ℝ) * h4bc + (2 / 15 : ℝ) * h10_001 +
                    (1 / 30 : ℝ) * h5_R + (1 / 10 : ℝ) * h8c_R + (1 / 30 : ℝ) * ha4_nn +
                    (2 / 15 : ℝ) * ha6_nn + (1 / 30 : ℝ) * hb4_nn + (2 / 15 : ℝ) * hb6_nn +
                    (2 / 15 : ℝ) * hc5_nn + (3 / 10 : ℝ) * hc6_nn
            · rcases min_le_iff.mp h9b with h9b_L | h9b_R
              · linear_combination (3 / 10 : ℝ) * h1 + (1 / 5 : ℝ) * h2a + (1 / 5 : ℝ) * h2b +
                    (1 / 5 : ℝ) * h2c + (1 / 10 : ℝ) * h3a + (1 / 10 : ℝ) * h3b +
                    (1 / 10 : ℝ) * h3c + (1 / 10 : ℝ) * h10_000 + (1 / 5 : ℝ) * h8b_L +
                    (1 / 5 : ℝ) * h9b_L + (1 / 5 : ℝ) * ha6_nn + (1 / 5 : ℝ) * hb6_nn +
                    (1 / 5 : ℝ) * hc6_nn
              · rcases min_le_iff.mp h6c with h6c_L | h6c_R
                · linear_combination (31 / 50 : ℝ) * h1 + (1 / 25 : ℝ) * h2a +
                      (1 / 25 : ℝ) * h2b + (1 / 25 : ℝ) * h2c + (1 / 50 : ℝ) * h3a +
                      (1 / 50 : ℝ) * h3b + (1 / 50 : ℝ) * h3c + (1 / 50 : ℝ) * h10_011 +
                      (1 / 50 : ℝ) * h10_101 + (1 / 50 : ℝ) * h10_110 + (2 / 25 : ℝ) * h10_111 +
                      (1 / 25 : ℝ) * h9a_R + (1 / 25 : ℝ) * h9b_R + (2 / 25 : ℝ) * h6c_L +
                      (4 / 25 : ℝ) * ha6_nn + (4 / 25 : ℝ) * hb6_nn + (1 / 25 : ℝ) * hc2_nn +
                      (4 / 25 : ℝ) * hc6_nn
                · linear_combination (61 / 87 : ℝ) * h1 + (5 / 87 : ℝ) * h10_000 +
                      (4 / 87 : ℝ) * h10_010 + (4 / 87 : ℝ) * h10_101 + (1 / 29 : ℝ) * h5_R +
                      (2 / 87 : ℝ) * h6a_R + (2 / 87 : ℝ) * h6b_R + (2 / 87 : ℝ) * h6c_R +
                      (13 / 87 : ℝ) * ha6_nn + (13 / 87 : ℝ) * hb6_nn + (13 / 87 : ℝ) * hc6_nn
          · linear_combination (5 / 7 : ℝ) * h1 + (4 / 21 : ℝ) * h2b + (4 / 147 : ℝ) * h3b +
                (5 / 147 : ℝ) * h10_000 + (16 / 147 : ℝ) * h10_010 + (1 / 21 : ℝ) * h5_R +
                (2 / 21 : ℝ) * h8b_R + (1 / 7 : ℝ) * ha6_nn + (4 / 147 : ℝ) * hb1_nn +
                (2 / 49 : ℝ) * hb2_nn + (20 / 147 : ℝ) * hb5_nn + (15 / 49 : ℝ) * hb6_nn +
                (1 / 7 : ℝ) * hc6_nn
      · linear_combination (5 / 7 : ℝ) * h1 + (4 / 21 : ℝ) * h2a + (4 / 147 : ℝ) * h3a +
            (5 / 147 : ℝ) * h10_000 + (16 / 147 : ℝ) * h10_100 + (1 / 21 : ℝ) * h5_R +
            (2 / 49 : ℝ) * h6a_R + (8 / 147 : ℝ) * h8a_R + (4 / 147 : ℝ) * ha1_nn +
            (20 / 147 : ℝ) * ha5_nn + (15 / 49 : ℝ) * ha6_nn + (1 / 7 : ℝ) * hb6_nn +
            (1 / 7 : ℝ) * hc6_nn

/-- Sharpness witness for Proposition 6.1: the upper bound
$D \le 3/5$ is attained with equality at $a = 2/5$, $a_2 = a_3 = 1/5$, $b = c = 3/10$,
$b_2 = b_3 = b_5 = c_2 = c_3 = c_5 = 1/10$, and all remaining coordinates $0$. -/
theorem linear_program_bound_sharp :
    LinearProgramNonneg
      (2 / 5) 0 (1 / 5) (1 / 5) 0 0 0
      (3 / 10) 0 (1 / 10) (1 / 10) 0 (1 / 10) 0
      (3 / 10) 0 (1 / 10) (1 / 10) 0 (1 / 10) 0 (3 / 5) ∧
    LinearProgramConstraints
      (2 / 5) 0 (1 / 5) (1 / 5) 0 0 0
      (3 / 10) 0 (1 / 10) (1 / 10) 0 (1 / 10) 0
      (3 / 10) 0 (1 / 10) (1 / 10) 0 (1 / 10) 0 (3 / 5) := by
  unfold LinearProgramNonneg LinearProgramConstraints
  norm_num

end Papers.arxiv_2410_12234
