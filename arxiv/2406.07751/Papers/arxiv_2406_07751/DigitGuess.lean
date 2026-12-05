module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Romano, "A square root algorithm
   faster than Newton's method for multiprecision numbers, using floating-point arithmetic",
   arXiv:2406.07751 (v1), https://arxiv.org/abs/2406.07751v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07751.Bombelli

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Real and Rationalized Digit-Guessing Formulas

This module formalizes Section 4 of Fabio Romano, *"A square root algorithm faster than Newton's
method for multiprecision numbers, using floating-point arithmetic"* (`arXiv:2406.07751v1`), built
on `Papers.arxiv_2406_07751.Bombelli`:

1. **The basic digit-guessing formula** (`bombelli_ineq_iff_shifted_sq_le`,
   `add_sq_eq_sq_add_iff_eq_sqrt_sub`, `add_sq_le_sq_add_iff_le_sqrt_sub`, `exactDigitDiff`,
   `bombelliDigit_eq_nat_sqrt_sub`, `bombelliDigit_eq_floor_exactDigitDiff`,
   `intCast_bombelliDigit_eq_intFloor_exactDigitDiff`): reformulation of the Bombelli digit
   inequality $2 b Y_{i+1} \beta + \beta^2 \le (R_{i+1} x_{2i+1} x_{2i})_b$ as
   $(b Y_{i+1} + \beta)^2 \le (b Y_{i+1})^2 + (R_{i+1} x_{2i+1} x_{2i})_b$, solution of the
   associated quadratic equation for $\beta$, and derivation of Equation (8):
   $y_i = \lfloor \sqrt{(b Y_{i+1})^2 + (R_{i+1} x_{2i+1} x_{2i})_b} - b Y_{i+1} \rfloor$.
2. **Conjugate rationalization for floating-point evaluation** (`exactDigitQuot`,
   `exactDigitDen_pos`, `exactDigitDen_pos_of_pos_rad`, `exactDigitDen_pos_of_iter`,
   `exactDigitDiff_eq_exactDigitQuot`, `bombelliDigit_eq_floor_exactDigitQuot`,
   `intCast_bombelliDigit_eq_intFloor_exactDigitQuot`, `exactDigitQuot_lt_base`,
   `exactDigitQuot_lt_base_step`): elimination of catastrophic cancellation via conjugate
   multiplication to obtain Equation (9):
   $y_i = \lfloor (R_{i+1} x_{2i+1} x_{2i})_b /
   (\sqrt{(b Y_{i+1})^2 + (R_{i+1} x_{2i+1} x_{2i})_b} + b Y_{i+1}) \rfloor$,
   together with denominator positivity and the sharp upper bound $q_i < b$ on the unfloored
   quotient under the Bombelli loop invariant.

## Main declarations

- `Papers.arxiv_2406_07751.bombelli_ineq_iff_shifted_sq_le`,
  `Papers.arxiv_2406_07751.add_sq_eq_sq_add_iff_eq_sqrt_sub`,
  `Papers.arxiv_2406_07751.add_sq_le_sq_add_iff_le_sqrt_sub`
- `Papers.arxiv_2406_07751.exactDigitDiff`,
  `Papers.arxiv_2406_07751.bombelliDigit_eq_nat_sqrt_sub`,
  `Papers.arxiv_2406_07751.bombelliDigit_eq_floor_exactDigitDiff`,
  `Papers.arxiv_2406_07751.intCast_bombelliDigit_eq_intFloor_exactDigitDiff`
- `Papers.arxiv_2406_07751.exactDigitQuot`,
  `Papers.arxiv_2406_07751.exactDigitDen_pos`,
  `Papers.arxiv_2406_07751.exactDigitDen_pos_of_pos_rad`,
  `Papers.arxiv_2406_07751.exactDigitDen_pos_of_iter`,
  `Papers.arxiv_2406_07751.exactDigitDiff_eq_exactDigitQuot`,
  `Papers.arxiv_2406_07751.bombelliDigit_eq_floor_exactDigitQuot`,
  `Papers.arxiv_2406_07751.intCast_bombelliDigit_eq_intFloor_exactDigitQuot`,
  `Papers.arxiv_2406_07751.exactDigitQuot_lt_base`,
  `Papers.arxiv_2406_07751.exactDigitQuot_lt_base_step`

## Source correspondence

- `square_root_algorithm.tex`:
  - Section 4.1, Equation (8) (`\label{eq:guess_formula}`, lines 292–325):
    `bombelli_ineq_iff_shifted_sq_le`, `add_sq_eq_sq_add_iff_eq_sqrt_sub`,
    `add_sq_le_sq_add_iff_le_sqrt_sub`, `exactDigitDiff`, `bombelliDigit_eq_nat_sqrt_sub`,
    `bombelliDigit_eq_floor_exactDigitDiff`, `intCast_bombelliDigit_eq_intFloor_exactDigitDiff`.
  - Section 4.2, Equation (9) (`\label{eq:guess_fromula_final}`, lines 326–348):
    `exactDigitQuot`, `exactDigitDen_pos`, `exactDigitDen_pos_of_pos_rad`,
    `exactDigitDen_pos_of_iter`, `exactDigitDiff_eq_exactDigitQuot`,
    `bombelliDigit_eq_floor_exactDigitQuot`, `intCast_bombelliDigit_eq_intFloor_exactDigitQuot`,
    `exactDigitQuot_lt_base`, `exactDigitQuot_lt_base_step`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_07751

/-! ### Section 4.1: The basic digit-guessing formula -/

section BasicGuessFormula

/-- Algebraic reformulation of the Bombelli digit condition:
`2 * b * Y * β + β ^ 2 ≤ (R d1 d0)_b ↔ (b * Y + β) ^ 2 ≤ (b * Y) ^ 2 + (R d1 d0)_b`. -/
theorem bombelli_ineq_iff_shifted_sq_le (b Y R d1 d0 β : ℕ) :
    2 * b * Y * β + β ^ 2 ≤ appendPair b R d1 d0 ↔
      (b * Y + β) ^ 2 ≤ (b * Y) ^ 2 + appendPair b R d1 d0 := by
  have hexp : (b * Y + β) ^ 2 = (b * Y) ^ 2 + (2 * b * Y * β + β ^ 2) := by ring
  rw [hexp, Nat.add_le_add_iff_left]

/-- Exact real solution of the quadratic equation `(B + β) ^ 2 = B ^ 2 + W` for `W ≥ 0` and
`B + β ≥ 0`: `(B + β) ^ 2 = B ^ 2 + W ↔ β = √(B ^ 2 + W) - B`. -/
theorem add_sq_eq_sq_add_iff_eq_sqrt_sub {B W β : ℝ} (hW : 0 ≤ W) (hBβ : 0 ≤ B + β) :
    (B + β) ^ 2 = B ^ 2 + W ↔ β = Real.sqrt (B ^ 2 + W) - B := by
  have hBW : 0 ≤ B ^ 2 + W := by positivity
  constructor
  · intro h
    have hsqrt : Real.sqrt ((B + β) ^ 2) = Real.sqrt (B ^ 2 + W) := congrArg Real.sqrt h
    rw [Real.sqrt_sq hBβ] at hsqrt
    linarith
  · intro h
    have hsum : B + β = Real.sqrt (B ^ 2 + W) := by linarith
    rw [hsum, Real.sq_sqrt hBW]

/-- Real inequality form of the quadratic digit condition: for `W ≥ 0` and `B + β ≥ 0`,
`(B + β) ^ 2 ≤ B ^ 2 + W ↔ β ≤ √(B ^ 2 + W) - B`. -/
theorem add_sq_le_sq_add_iff_le_sqrt_sub {B W β : ℝ} (hW : 0 ≤ W) (hBβ : 0 ≤ B + β) :
    (B + β) ^ 2 ≤ B ^ 2 + W ↔ β ≤ Real.sqrt (B ^ 2 + W) - B := by
  have hBW : 0 ≤ B ^ 2 + W := by positivity
  constructor
  · intro h
    have hsqrt : Real.sqrt ((B + β) ^ 2) ≤ Real.sqrt (B ^ 2 + W) := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq hBβ] at hsqrt
    linarith
  · intro h
    have hsum : B + β ≤ Real.sqrt (B ^ 2 + W) := by linarith
    calc (B + β) ^ 2 ≤ (Real.sqrt (B ^ 2 + W)) ^ 2 := by
          rw [sq_le_sq, abs_of_nonneg hBβ, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact hsum
      _ = B ^ 2 + W := Real.sq_sqrt hBW

/-- Unrationalized real digit expression `√((b * Y)^2 + W) - b * Y` before taking the floor. -/
noncomputable def exactDigitDiff (b Y W : ℕ) : ℝ :=
  Real.sqrt (((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) - ((b * Y : ℕ) : ℝ)

theorem exactDigitDiff_def (b Y W : ℕ) :
    exactDigitDiff b Y W =
      Real.sqrt (((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) - ((b * Y : ℕ) : ℝ) := by rfl

/-- `exactDigitDiff b Y W` is always nonnegative. -/
theorem exactDigitDiff_nonneg (b Y W : ℕ) : 0 ≤ exactDigitDiff b Y W := by
  rw [exactDigitDiff_def, sub_nonneg]
  calc ((b * Y : ℕ) : ℝ)
      = Real.sqrt (((b * Y : ℕ) : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
    _ ≤ Real.sqrt (((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (Nat.cast_nonneg W))

/-- For any `β : ℕ`, `β ≤ bombelliDigit b Y R d1 d0` if and only if
`(β : ℝ) ≤ exactDigitDiff b Y (appendPair b R d1 d0)`. -/
theorem le_bombelliDigit_iff_le_exactDigitDiff (b Y R d1 d0 β : ℕ) :
    β ≤ bombelliDigit b Y R d1 d0 ↔
      (β : ℝ) ≤ exactDigitDiff b Y (appendPair b R d1 d0) := by
  rw [le_bombelliDigit_iff, bombelli_ineq_iff_shifted_sq_le]
  have hcast :
      (b * Y + β) ^ 2 ≤ (b * Y) ^ 2 + appendPair b R d1 d0 ↔
        (((b * Y : ℕ) : ℝ) + (β : ℝ)) ^ 2 ≤
          ((b * Y : ℕ) : ℝ) ^ 2 + (appendPair b R d1 d0 : ℝ) := by
    exact_mod_cast Iff.rfl
  rw [hcast, exactDigitDiff_def]
  exact add_sq_le_sq_add_iff_le_sqrt_sub (Nat.cast_nonneg _) (by positivity)

/-- Integer square-root formula for the Bombelli digit:
`bombelliDigit b Y R d1 d0 = Nat.sqrt ((b * Y) ^ 2 + appendPair b R d1 d0) - b * Y`. -/
theorem bombelliDigit_eq_nat_sqrt_sub (b Y R d1 d0 : ℕ) :
    bombelliDigit b Y R d1 d0 =
      Nat.sqrt ((b * Y) ^ 2 + appendPair b R d1 d0) - b * Y := by
  symm
  rw [eq_bombelliDigit_iff, bombelli_ineq_iff_shifted_sq_le,
    ← not_le, bombelli_ineq_iff_shifted_sq_le, not_le]
  set W := appendPair b R d1 d0
  set s := Nat.sqrt ((b * Y) ^ 2 + W)
  have hle : b * Y ≤ s := Nat.le_sqrt'.mpr (Nat.le_add_right _ _)
  have hadd : b * Y + (s - b * Y) = s := Nat.add_sub_of_le hle
  have hsucc : b * Y + (s - b * Y + 1) = s + 1 := by omega
  refine ⟨?_, ?_⟩
  · rw [hadd]
    exact Nat.sqrt_le' _
  · rw [hsucc]
    exact Nat.lt_succ_sqrt' _

/-- Basic real-floor digit formula:
`y_i = ⌊√((b Y_{i+1})^2 + (R_{i+1} x_{2i+1} x_{2i})_b) - b Y_{i+1}⌋₊`. -/
theorem bombelliDigit_eq_floor_exactDigitDiff (b Y R d1 d0 : ℕ) :
    bombelliDigit b Y R d1 d0 =
      ⌊exactDigitDiff b Y (appendPair b R d1 d0)⌋₊ := by
  symm
  rw [Nat.floor_eq_iff (exactDigitDiff_nonneg b Y (appendPair b R d1 d0))]
  set y := bombelliDigit b Y R d1 d0
  have hle : (y : ℝ) ≤ exactDigitDiff b Y (appendPair b R d1 d0) :=
    (le_bombelliDigit_iff_le_exactDigitDiff b Y R d1 d0 y).mp le_rfl
  have hlt : exactDigitDiff b Y (appendPair b R d1 d0) < (y : ℝ) + 1 := by
    by_contra hge
    push Not at hge
    have hcast : ((y + 1 : ℕ) : ℝ) ≤ exactDigitDiff b Y (appendPair b R d1 d0) := by
      push_cast; exact hge
    have hle' := (le_bombelliDigit_iff_le_exactDigitDiff b Y R d1 d0 (y + 1)).mpr hcast
    omega
  exact ⟨hle, hlt⟩

/-- Signed integer-floor version of the basic digit formula:
`(bombelliDigit b Y R d1 d0 : ℤ) = ⌊exactDigitDiff b Y (appendPair b R d1 d0)⌋`. -/
theorem intCast_bombelliDigit_eq_intFloor_exactDigitDiff (b Y R d1 d0 : ℕ) :
    (bombelliDigit b Y R d1 d0 : ℤ) =
      ⌊exactDigitDiff b Y (appendPair b R d1 d0)⌋ := by
  rw [bombelliDigit_eq_floor_exactDigitDiff,
    Int.natCast_floor_eq_floor (exactDigitDiff_nonneg b Y (appendPair b R d1 d0))]

end BasicGuessFormula

/-! ### Section 4.2: Conjugate rationalization for floating-point evaluation -/

section RationalizedGuessFormula

/-- Rationalized real digit quotient `W / (√((b * Y)^2 + W) + b * Y)`. -/
noncomputable def exactDigitQuot (b Y W : ℕ) : ℝ :=
  (W : ℝ) / (Real.sqrt (((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) + ((b * Y : ℕ) : ℝ))

theorem exactDigitQuot_def (b Y W : ℕ) :
    exactDigitQuot b Y W =
      (W : ℝ) / (Real.sqrt (((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) + ((b * Y : ℕ) : ℝ)) := by rfl

/-- The denominator `√((b * Y)^2 + W) + b * Y` is strictly positive whenever `0 < b` and `0 < Y`. -/
theorem exactDigitDen_pos {b Y : ℕ} (hb : 0 < b) (hY : 0 < Y) (W : ℕ) :
    0 < Real.sqrt (((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) + ((b * Y : ℕ) : ℝ) := by
  have h1 : 0 < ((b * Y : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hb hY
  have h2 : 0 ≤ Real.sqrt (((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) := Real.sqrt_nonneg _
  linarith

/-- The denominator `√((b * Y)^2 + W) + b * Y` is strictly positive whenever `0 < W`. -/
theorem exactDigitDen_pos_of_pos_rad (b Y : ℕ) {W : ℕ} (hW : 0 < W) :
    0 < Real.sqrt (((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) + ((b * Y : ℕ) : ℝ) := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hrad_pos : 0 < ((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) :=
    Real.sqrt_pos.mpr hrad_pos
  linarith [Nat.cast_nonneg (α := ℝ) (b * Y)]

/-- Step-level denominator positivity (Section 4.2): when `0 < b`, `i + 1 < n`, and the top
two-digit block `radixPair b x (n - 1)` is positive, the denominator of Equation (9) at
iteration `i` is strictly positive. -/
theorem exactDigitDen_pos_of_iter {b n : ℕ} {x : ℕ → ℕ} (hb : 0 < b)
    (hx : ∀ j < 2 * n, x j < b) (htop : 0 < radixPair b x (n - 1)) {i : ℕ}
    (hi : i + 1 < n) :
    0 < Real.sqrt (((b * (bombelliIter b n x (i + 1)).1 : ℕ) : ℝ) ^ 2 +
        (appendPair b (bombelliIter b n x (i + 1)).2 (x (2 * i + 1)) (x (2 * i)) : ℝ)) +
      ((b * (bombelliIter b n x (i + 1)).1 : ℕ) : ℝ) :=
  exactDigitDen_pos hb (bombelliIter_partialRoot_pos hb hx htop hi) _

/-- Conjugate rationalization identity: for all `b Y W : ℕ`,
`√((b * Y)^2 + W) - b * Y = W / (√((b * Y)^2 + W) + b * Y)`. -/
theorem exactDigitDiff_eq_exactDigitQuot (b Y W : ℕ) :
    exactDigitDiff b Y W = exactDigitQuot b Y W := by
  rw [exactDigitDiff_def, exactDigitQuot_def]
  set B : ℝ := ((b * Y : ℕ) : ℝ)
  set w : ℝ := (W : ℝ)
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hw : 0 ≤ w := Nat.cast_nonneg _
  have hBw : 0 ≤ B ^ 2 + w := by positivity
  by_cases hden : Real.sqrt (B ^ 2 + w) + B = 0
  · have hsqrt0 : Real.sqrt (B ^ 2 + w) = 0 := by
      linarith [Real.sqrt_nonneg (B ^ 2 + w)]
    have hB0 : B = 0 := by linarith
    have hw0 : w = 0 := by
      have hsq : B ^ 2 + w = 0 := by
        rw [← Real.sq_sqrt hBw, hsqrt0]
        ring
      nlinarith
    simp [hB0, hw0]
  · rw [eq_div_iff hden]
    calc (Real.sqrt (B ^ 2 + w) - B) * (Real.sqrt (B ^ 2 + w) + B)
        = (Real.sqrt (B ^ 2 + w)) ^ 2 - B ^ 2 := by ring
      _ = (B ^ 2 + w) - B ^ 2 := by rw [Real.sq_sqrt hBw]
      _ = w := by ring

/-- `exactDigitQuot b Y W` is always nonnegative. -/
theorem exactDigitQuot_nonneg (b Y W : ℕ) : 0 ≤ exactDigitQuot b Y W := by
  rw [← exactDigitDiff_eq_exactDigitQuot]
  exact exactDigitDiff_nonneg b Y W

/-- Final rationalized digit-guessing formula:
`y_i = ⌊(R_{i+1} x_{2i+1} x_{2i})_b /
  (√((b Y_{i+1})^2 + (R_{i+1} x_{2i+1} x_{2i})_b) + b Y_{i+1})⌋₊`. -/
theorem bombelliDigit_eq_floor_exactDigitQuot (b Y R d1 d0 : ℕ) :
    bombelliDigit b Y R d1 d0 =
      ⌊exactDigitQuot b Y (appendPair b R d1 d0)⌋₊ := by
  rw [bombelliDigit_eq_floor_exactDigitDiff, exactDigitDiff_eq_exactDigitQuot]

/-- Signed integer-floor version of the rationalized digit-guessing formula:
`(bombelliDigit b Y R d1 d0 : ℤ) = ⌊exactDigitQuot b Y (appendPair b R d1 d0)⌋`. -/
theorem intCast_bombelliDigit_eq_intFloor_exactDigitQuot (b Y R d1 d0 : ℕ) :
    (bombelliDigit b Y R d1 d0 : ℤ) =
      ⌊exactDigitQuot b Y (appendPair b R d1 d0)⌋ := by
  rw [intCast_bombelliDigit_eq_intFloor_exactDigitDiff, exactDigitDiff_eq_exactDigitQuot]

/-- Under the Bombelli loop invariant `Y_next ^ 2 ≤ P_next < (Y_next + 1) ^ 2` with
`R_next = P_next - Y_next ^ 2` and valid base-`b` digits `d1 < b`, `d0 < b`, the exact real
fraction `exactDigitQuot b Y_next (appendPair b R_next d1 d0)` is strictly less than `b`. -/
theorem exactDigitQuot_lt_base {b Y_next R_next P_next d1 d0 : ℕ}
    (hd1 : d1 < b) (hd0 : d0 < b)
    (hinv1 : Y_next ^ 2 ≤ P_next ∧ P_next < (Y_next + 1) ^ 2)
    (hinv2 : R_next = P_next - Y_next ^ 2) :
    exactDigitQuot b Y_next (appendPair b R_next d1 d0) < (b : ℝ) := by
  rw [← exactDigitDiff_eq_exactDigitQuot, exactDigitDiff_def]
  have hP : Y_next ^ 2 + R_next = P_next := by omega
  have hY1 : (Y_next + 1) ^ 2 = (Y_next ^ 2 + 2 * Y_next) + 1 := by ring
  have hR_le : R_next ≤ 2 * Y_next := by omega
  have hpair : b * d1 + d0 ≤ b ^ 2 - 1 := pair_le_sq_sub_one hd1 hd0
  have hbpos : 0 < b ^ 2 := by
    have : 0 < b := lt_of_le_of_lt (Nat.zero_le d0) hd0
    positivity
  have hsum_lt : (b * Y_next) ^ 2 + appendPair b R_next d1 d0 < (b * Y_next + b) ^ 2 := by
    have h1 : appendPair b R_next d1 d0 ≤ b ^ 2 * (2 * Y_next) + (b ^ 2 - 1) := by
      rw [appendPair_def]
      exact Nat.add_le_add (Nat.mul_le_mul_left (b ^ 2) hR_le) hpair
    have h2 : (b * Y_next + b) ^ 2 = (b * Y_next) ^ 2 + b ^ 2 * (2 * Y_next) + b ^ 2 := by ring
    omega
  have hcast : (((b * Y_next : ℕ) : ℝ) ^ 2 + (appendPair b R_next d1 d0 : ℝ)) <
      (((b * Y_next : ℕ) : ℝ) + (b : ℝ)) ^ 2 := by
    exact_mod_cast hsum_lt
  have hpos : 0 ≤ ((b * Y_next : ℕ) : ℝ) + (b : ℝ) := by positivity
  have hsqrt : Real.sqrt (((b * Y_next : ℕ) : ℝ) ^ 2 + (appendPair b R_next d1 d0 : ℝ)) <
      ((b * Y_next : ℕ) : ℝ) + (b : ℝ) := by
    rw [← Real.sqrt_sq hpos]
    exact Real.sqrt_lt_sqrt (by positivity) hcast
  linarith

/-- Step-level quotient bound: at every iteration `i < n` of Bombelli's algorithm on valid
base-`b` digits `x`, the exact real digit quotient is strictly less than `b`. -/
theorem exactDigitQuot_lt_base_step {b n : ℕ} {x : ℕ → ℕ}
    (hx : ∀ j < 2 * n, x j < b) {i : ℕ} (hi : i < n) :
    exactDigitQuot b (bombelliIter b n x (i + 1)).1
      (appendPair b (bombelliIter b n x (i + 1)).2 (x (2 * i + 1)) (x (2 * i))) <
      (b : ℝ) := by
  have hinv := bombelli_invariant_at hx (i + 1)
  exact exactDigitQuot_lt_base (hx (2 * i + 1) (by omega)) (hx (2 * i) (by omega))
    hinv.1 hinv.2

end RationalizedGuessFormula

end Papers.arxiv_2406_07751
