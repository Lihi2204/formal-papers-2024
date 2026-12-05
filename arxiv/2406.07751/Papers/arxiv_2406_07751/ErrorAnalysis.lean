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

public import Papers.arxiv_2406_07751.FloatingPointModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed-Rounding Floating-Point Digit Guess and the $23\mathbf{u}$ Error Bound

This module formalizes Section 5.3 (Equations (10)–(12), lines 503–562) and the first-iteration
floating-point digit guess of Section 6 (lines 646–648) of Fabio Romano, *"A square root
algorithm faster than Newton's method for multiprecision numbers, using floating-point
arithmetic"* (`arXiv:2406.07751v1`), built on `Papers.arxiv_2406_07751.FloatingPointModel`:

1. **Directed-rounding floating-point digit guess** (`fpYShifted`, `fpYShifted_two_pow`,
   `fpYShiftedSqr`, `fpRad`, `fpSqrtRad`, `fpDen`, `fpNum`, `fpDigitQuot`, `fpGuessDigit`,
   `exactDigitQuot_le_fpDigitQuot`, `bombelliDigit_le_fpGuessDigit`,
   `bombelliDigit_le_fpGuessDigit_two_pow`, `fpFirstDigitQuot`, `fpFirstGuessDigit`,
   `fpFirstDigitQuot_two_pow_eq`, `real_sqrt_le_fpFirstDigitQuot`,
   `bombelliFirstDigit_le_fpFirstGuessDigit`): formalization of Equation (10)
   $\widetilde{y_i} = \lfloor \mathrm{nextUp}(num \oslash den) \rfloor$ and the first-iteration
   digit guess $\widetilde{y_{n-1}} = \lfloor \mathrm{nextUp}(\mathrm{RN}(\sqrt{\mathrm{nextUp}(
   \mathrm{RN}(W))})) \rfloor$, with unconditional proofs of $y_i \le \widetilde{y_i}$.
2. **The $23\mathbf{u}$ relative error bound (first-order and non-asymptotic)**
   (`errBudgetYShifted`, `errBudgetYShiftedSqr`, `errBudgetRad`, `errBudgetSqrt`, `errBudgetDen`,
   `errBudgetNum`, `errBudgetDigitGuess`, `errBudget_chain_identities`,
   `relError_digitGuess_le_twenty_three_mul`, `fpDigitQuot_le_exactDigitQuot_mul`,
   `fpDigitQuot_sub_exactDigitQuot_le`, `unsignedRelError_fpDigitQuot_le`,
   `fpFirstDigitQuot_le_sqrt_mul`, `fpFirstDigitQuot_sub_sqrt_le`): both the step-by-step
   linearized relative-error propagation of Section 5.3 and genuine non-asymptotic bounds
   $\mathrm{fpDigitQuot} \le (1 + 23\mathbf{u}) q_i$ directly on Equation (10) for all
   power-of-two radices $b = 2^k$.
3. **Logarithmic precision threshold, IEEE-754 binary64 instantiation, and at-most-one-unit
   digit error** (`precision_bound_iff_logb`, `javaRadix`, `javaDigitAbsErrorBound`,
   `javaDigitAbsErrorBound_eq`, `javaDigitAbsErrorBound_bounds`,
   `isBinaryFloat_natCast_le_javaRadix`, `java_parameters_satisfy_precision_bound`,
   `fpGuessDigit_eq_or_eq_succ`, `fpGuessDigit_eq_or_eq_succ_of_logb`,
   `java_fpGuessDigit_eq_or_eq_succ`, `fpFirstGuessDigit_eq_or_eq_succ`,
   `java_fpFirstGuessDigit_eq_or_eq_succ`): proof that for $23\mathbf{u} \cdot 2^k < 1$ (and
   in particular for $p = 53$, $b = 2^{32}$), the directed-rounding digit guess always satisfies
   $\widetilde{y_i} \in \{y_i, y_i + 1\}$.

## Main declarations

- `Papers.arxiv_2406_07751.fpYShifted`, `Papers.arxiv_2406_07751.fpYShifted_two_pow`,
  `Papers.arxiv_2406_07751.fpYShiftedSqr`, `Papers.arxiv_2406_07751.fpRad`,
  `Papers.arxiv_2406_07751.fpSqrtRad`, `Papers.arxiv_2406_07751.fpDen`,
  `Papers.arxiv_2406_07751.fpNum`, `Papers.arxiv_2406_07751.fpDigitQuot`,
  `Papers.arxiv_2406_07751.fpGuessDigit`,
  `Papers.arxiv_2406_07751.fpFirstDigitQuot`, `Papers.arxiv_2406_07751.fpFirstGuessDigit`
- `Papers.arxiv_2406_07751.exactDigitQuot_le_fpDigitQuot`,
  `Papers.arxiv_2406_07751.bombelliDigit_le_fpGuessDigit`,
  `Papers.arxiv_2406_07751.bombelliDigit_le_fpGuessDigit_two_pow`,
  `Papers.arxiv_2406_07751.real_sqrt_le_fpFirstDigitQuot`,
  `Papers.arxiv_2406_07751.bombelliFirstDigit_le_fpFirstGuessDigit`
- `Papers.arxiv_2406_07751.errBudgetDigitGuess`,
  `Papers.arxiv_2406_07751.errBudget_chain_identities`,
  `Papers.arxiv_2406_07751.relError_digitGuess_le_twenty_three_mul`,
  `Papers.arxiv_2406_07751.fpDigitQuot_le_exactDigitQuot_mul`,
  `Papers.arxiv_2406_07751.fpDigitQuot_sub_exactDigitQuot_le`,
  `Papers.arxiv_2406_07751.unsignedRelError_fpDigitQuot_le`,
  `Papers.arxiv_2406_07751.fpFirstDigitQuot_le_sqrt_mul`,
  `Papers.arxiv_2406_07751.fpFirstDigitQuot_sub_sqrt_le`
- `Papers.arxiv_2406_07751.precision_bound_iff_logb`, `Papers.arxiv_2406_07751.javaRadix`,
  `Papers.arxiv_2406_07751.javaDigitAbsErrorBound`,
  `Papers.arxiv_2406_07751.javaDigitAbsErrorBound_eq`,
  `Papers.arxiv_2406_07751.javaDigitAbsErrorBound_bounds`,
  `Papers.arxiv_2406_07751.isBinaryFloat_natCast_le_javaRadix`,
  `Papers.arxiv_2406_07751.java_parameters_satisfy_precision_bound`,
  `Papers.arxiv_2406_07751.fpGuessDigit_eq_or_eq_succ`,
  `Papers.arxiv_2406_07751.fpGuessDigit_eq_or_eq_succ_of_logb`,
  `Papers.arxiv_2406_07751.java_fpGuessDigit_eq_or_eq_succ`,
  `Papers.arxiv_2406_07751.fpFirstGuessDigit_eq_or_eq_succ`,
  `Papers.arxiv_2406_07751.java_fpFirstGuessDigit_eq_or_eq_succ`

## Source correspondence

- `square_root_algorithm.tex`:
  - Section 5.3, Equation (10) (`\label{eq:guess_formula_float}`, lines 505–532):
    `fpYShifted`, `fpYShifted_two_pow`, `fpYShiftedSqr`, `fpRad`, `fpSqrtRad`, `fpDen`, `fpNum`,
    `fpDigitQuot`, `fpGuessDigit`, `exactDigitQuot_le_fpDigitQuot`,
    `bombelliDigit_le_fpGuessDigit`, `bombelliDigit_le_fpGuessDigit_two_pow`.
  - Section 5.3, $23\mathbf{u}$ relative error derivation (lines 533–548):
    `errBudgetYShifted`, `errBudgetYShiftedSqr`, `errBudgetRad`, `errBudgetSqrt`, `errBudgetDen`,
    `errBudgetNum`, `errBudgetDigitGuess`, `errBudget_chain_identities`,
    `relError_digitGuess_le_twenty_three_mul`, `fpDigitQuot_le_exactDigitQuot_mul`,
    `fpDigitQuot_sub_exactDigitQuot_le`, `unsignedRelError_fpDigitQuot_le`.
  - Section 5.3, Precision condition and Java binary64 parameters (lines 550–562):
    `precision_bound_iff_logb`, `javaRadix`, `javaDigitAbsErrorBound`,
    `javaDigitAbsErrorBound_eq`, `javaDigitAbsErrorBound_bounds`,
    `isBinaryFloat_natCast_le_javaRadix`, `java_parameters_satisfy_precision_bound`,
    `fpGuessDigit_eq_or_eq_succ`, `fpGuessDigit_eq_or_eq_succ_of_logb`,
    `java_fpGuessDigit_eq_or_eq_succ`.
  - Section 6, First iteration even-length digit guess (`BigInt.sqrtAndRemainder`, lines
    646–648): `fpFirstDigitQuot`, `fpFirstGuessDigit`, `fpFirstDigitQuot_two_pow_eq`,
    `real_sqrt_le_fpFirstDigitQuot`, `bombelliFirstDigit_le_fpFirstGuessDigit`,
    `fpFirstDigitQuot_le_sqrt_mul`, `fpFirstDigitQuot_sub_sqrt_le`,
    `fpFirstGuessDigit_eq_or_eq_succ`, `java_fpFirstGuessDigit_eq_or_eq_succ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_07751

open FloatingPoint

private lemma rnBinade_nonneg {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ rnBinade p x := by
  simpa using rnBinade_mono hp hx

private lemma unitRoundoff_le_of_le {p q : ℕ} (hpq : q ≤ p) :
    unitRoundoff p ≤ unitRoundoff q := by
  rw [unitRoundoff_def, unitRoundoff_def]
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

/-! ### Section 5.3.1: Directed-rounding floating-point digit guess formula -/

section DirectedRoundingGuess

/-- Sub-expression `yShifted := b ⊙ nextDown(RN(Y_{i+1}))` of the floating-point digit guess. -/
noncomputable def fpYShifted (p b Y : ℕ) : ℝ :=
  rnMul p (b : ℝ) (nextDownBinade p (rnBinade p (Y : ℝ)))

theorem fpYShifted_def (p b Y : ℕ) :
    fpYShifted p b Y = rnMul p (b : ℝ) (nextDownBinade p (rnBinade p (Y : ℝ))) := by rfl

/-- When the radix `b = 2 ^ k` is a power of two and `1 ≤ p`, the floating-point product
`b ⊙ nextDown(RN(Y))` is exact:
`fpYShifted p (2 ^ k) Y = (2 : ℝ) ^ k * nextDownBinade p (rnBinade p (Y : ℝ))`. -/
theorem fpYShifted_two_pow {p : ℕ} (hp : 1 ≤ p) (k Y : ℕ) :
    fpYShifted p (2 ^ k) Y =
      (2 : ℝ) ^ k * nextDownBinade p (rnBinade p (Y : ℝ)) := by
  rcases eq_zero_or_pos Y with rfl | hYpos
  · simp [fpYShifted_def]
  · have hYr : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hYpos
    have hrn_pos : 0 < rnBinade p (Y : ℝ) :=
      lt_of_lt_of_le (by positivity) (rnBinade_mem_closed_binade hp hYr).1
    have hflt : IsBinaryFloat p (nextDownBinade p (rnBinade p (Y : ℝ))) :=
      isBinaryFloat_nextDownBinade_pos hp hrn_pos (isBinaryFloat_rnBinade hp (Y : ℝ))
    rw [fpYShifted_def, rnMul_def, Nat.cast_pow, Nat.cast_ofNat,
      mul_comm ((2 : ℝ) ^ k), ← zpow_natCast (2 : ℝ) k, rnBinade_mul_zpow_two,
      rnBinade_eq_self_of_isBinaryFloat hp hflt, zpow_natCast, mul_comm]

/-- For `1 ≤ p`, `k : ℕ`, and any `Y : ℕ`, `fpYShifted p (2 ^ k) Y ≤ ((2 ^ k * Y : ℕ) : ℝ)`. -/
theorem fpYShifted_two_pow_le {p : ℕ} (hp : 1 ≤ p) (k Y : ℕ) :
    fpYShifted p (2 ^ k) Y ≤ ((2 ^ k * Y : ℕ) : ℝ) := by
  rw [fpYShifted_two_pow hp k Y]
  push_cast
  exact mul_le_mul_of_nonneg_left
    (nextDownBinade_rnBinade_le hp (Nat.cast_nonneg Y)) (by positivity)

/-- For `1 ≤ p`, `0 ≤ fpYShifted p b Y`. -/
theorem fpYShifted_nonneg {p b Y : ℕ} (hp : 1 ≤ p) : 0 ≤ fpYShifted p b Y := by
  rw [fpYShifted_def, rnMul_def]
  have h1 : 0 ≤ nextDownBinade p (rnBinade p (Y : ℝ)) :=
    nextDownBinade_nonneg hp (rnBinade_nonneg hp (Nat.cast_nonneg Y))
  exact rnBinade_nonneg hp (mul_nonneg (Nat.cast_nonneg b) h1)

/-- For `1 ≤ p`, `0 < b`, and `0 < Y`, `0 < fpYShifted p b Y`. -/
theorem fpYShifted_pos {p b Y : ℕ} (hp : 1 ≤ p) (hb : 0 < b) (hY : 0 < Y) :
    0 < fpYShifted p b Y := by
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hYr : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hrn_pos : 0 < rnBinade p (Y : ℝ) :=
    lt_of_lt_of_le (by positivity) (rnBinade_mem_closed_binade hp hYr).1
  have hnd_pos : 0 < nextDownBinade p (rnBinade p (Y : ℝ)) :=
    nextDownBinade_pos hp hrn_pos
  have hprod_pos : 0 < (b : ℝ) * nextDownBinade p (rnBinade p (Y : ℝ)) :=
    mul_pos hbr hnd_pos
  rw [fpYShifted_def, rnMul_def]
  exact lt_of_lt_of_le (by positivity) (rnBinade_mem_closed_binade hp hprod_pos).1

/-- Sub-expression `yShiftedSqr := nextDown(yShifted ⊙ yShifted)`. -/
noncomputable def fpYShiftedSqr (p b Y : ℕ) : ℝ :=
  nextDownBinade p (rnMul p (fpYShifted p b Y) (fpYShifted p b Y))

theorem fpYShiftedSqr_def (p b Y : ℕ) :
    fpYShiftedSqr p b Y =
      nextDownBinade p (rnMul p (fpYShifted p b Y) (fpYShifted p b Y)) := by rfl

/-- Sub-expression `rad := nextDown(yShiftedSqr ⊕ RD(W))`. -/
noncomputable def fpRad (p b Y W : ℕ) : ℝ :=
  nextDownBinade p (rnAdd p (fpYShiftedSqr p b Y) (rdBinade p (W : ℝ)))

theorem fpRad_def (p b Y W : ℕ) :
    fpRad p b Y W =
      nextDownBinade p (rnAdd p (fpYShiftedSqr p b Y) (rdBinade p (W : ℝ))) := by rfl

/-- Sub-expression `sqrt := nextDown(RN(√rad))`. -/
noncomputable def fpSqrtRad (p b Y W : ℕ) : ℝ :=
  nextDownBinade p (rnSqrt p (fpRad p b Y W))

theorem fpSqrtRad_def (p b Y W : ℕ) :
    fpSqrtRad p b Y W = nextDownBinade p (rnSqrt p (fpRad p b Y W)) := by rfl

/-- Sub-expression `den := nextDown(sqrt ⊕ yShifted)`. -/
noncomputable def fpDen (p b Y W : ℕ) : ℝ :=
  nextDownBinade p (rnAdd p (fpSqrtRad p b Y W) (fpYShifted p b Y))

theorem fpDen_def (p b Y W : ℕ) :
    fpDen p b Y W =
      nextDownBinade p (rnAdd p (fpSqrtRad p b Y W) (fpYShifted p b Y)) := by rfl

/-- Sub-expression `num := nextUp(RD(W))`. -/
noncomputable def fpNum (p W : ℕ) : ℝ :=
  nextUpBinade p (rdBinade p (W : ℝ))

theorem fpNum_def (p W : ℕ) :
    fpNum p W = nextUpBinade p (rdBinade p (W : ℝ)) := by rfl

/-- Unfloored floating-point quotient `nextUp(num ⊘ den)`. -/
noncomputable def fpDigitQuot (p b Y W : ℕ) : ℝ :=
  nextUpBinade p (rnDiv p (fpNum p W) (fpDen p b Y W))

theorem fpDigitQuot_def (p b Y W : ℕ) :
    fpDigitQuot p b Y W =
      nextUpBinade p (rnDiv p (fpNum p W) (fpDen p b Y W)) := by rfl

/-- Floating-point digit guess `yTilde_i = ⌊nextUp(num ⊘ den)⌋₊`. -/
noncomputable def fpGuessDigit (p b Y R d1 d0 : ℕ) : ℕ :=
  ⌊fpDigitQuot p b Y (appendPair b R d1 d0)⌋₊

theorem fpGuessDigit_def (p b Y R d1 d0 : ℕ) :
    fpGuessDigit p b Y R d1 d0 =
      ⌊fpDigitQuot p b Y (appendPair b R d1 d0)⌋₊ := by rfl

/-- First-iteration floating-point quotient `nextUp(RN(√(nextUp(RN(W)))))` matching
`BigInt.sqrtAndRemainder` on even-length inputs (`Y = 0, R = 0`). -/
noncomputable def fpFirstDigitQuot (p W : ℕ) : ℝ :=
  nextUpBinade p (rnSqrt p (nextUpBinade p (rnBinade p (W : ℝ))))

theorem fpFirstDigitQuot_def (p W : ℕ) :
    fpFirstDigitQuot p W =
      nextUpBinade p (rnSqrt p (nextUpBinade p (rnBinade p (W : ℝ)))) := by rfl

/-- First-iteration floating-point digit guess `⌊fpFirstDigitQuot p (b * d1 + d0)⌋₊`. -/
noncomputable def fpFirstGuessDigit (p b d1 d0 : ℕ) : ℕ :=
  ⌊fpFirstDigitQuot p (b * d1 + d0)⌋₊

theorem fpFirstGuessDigit_def (p b d1 d0 : ℕ) :
    fpFirstGuessDigit p b d1 d0 = ⌊fpFirstDigitQuot p (b * d1 + d0)⌋₊ := by rfl

/-- When `b = 2 ^ k` and `d1 ≤ 2 ^ p`, the Java first-iteration floating-point evaluation
`(d1 ⊙ b) ⊕ d0` equals `RN(2 ^ k * d1 + d0)`. -/
theorem fpFirstDigitQuot_two_pow_eq {p : ℕ} (hp : 1 ≤ p) (k : ℕ) {d1 : ℕ}
    (hd1 : d1 ≤ 2 ^ p) (d0 : ℕ) :
    nextUpBinade p (rnSqrt p (nextUpBinade p
        (rnAdd p (rnMul p (d1 : ℝ) ((2 ^ k : ℕ) : ℝ)) (d0 : ℝ)))) =
      fpFirstDigitQuot p (2 ^ k * d1 + d0) := by
  have hd1_flt : IsBinaryFloat p (d1 : ℝ) := isBinaryFloat_natCast_of_le_two_pow hp hd1
  have hmul : rnMul p (d1 : ℝ) ((2 ^ k : ℕ) : ℝ) = (d1 : ℝ) * (2 : ℝ) ^ k := by
    rw [rnMul_def, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) k,
      rnBinade_mul_zpow_two, rnBinade_eq_self_of_isBinaryFloat hp hd1_flt, zpow_natCast]
  rw [hmul, rnAdd_def, fpFirstDigitQuot_def]
  push_cast
  rw [mul_comm (d1 : ℝ) ((2 : ℝ) ^ k)]

/-- Every step of `fpFirstDigitQuot` bounds `√W` from above when `1 ≤ p`. -/
theorem real_sqrt_le_fpFirstDigitQuot {p : ℕ} (hp : 1 ≤ p) (W : ℕ) :
    Real.sqrt (W : ℝ) ≤ fpFirstDigitQuot p W := by
  have hW : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
  have h1 : (W : ℝ) ≤ nextUpBinade p (rnBinade p (W : ℝ)) :=
    le_nextUpBinade_rnBinade hp hW
  have h2 : Real.sqrt (W : ℝ) ≤ Real.sqrt (nextUpBinade p (rnBinade p (W : ℝ))) :=
    Real.sqrt_le_sqrt h1
  have h3 : Real.sqrt (nextUpBinade p (rnBinade p (W : ℝ))) ≤ fpFirstDigitQuot p W := by
    rw [fpFirstDigitQuot_def, rnSqrt_def]
    exact le_nextUpBinade_rnBinade hp (Real.sqrt_nonneg _)
  exact le_trans h2 h3

/-- For `1 ≤ p`, the first-iteration floating-point digit guess is always at least the exact
first Bombelli digit: `bombelliFirstDigit b d1 d0 ≤ fpFirstGuessDigit p b d1 d0`. -/
theorem bombelliFirstDigit_le_fpFirstGuessDigit {p : ℕ} (hp : 1 ≤ p) (b d1 d0 : ℕ) :
    bombelliFirstDigit b d1 d0 ≤ fpFirstGuessDigit p b d1 d0 := by
  rw [bombelliFirstDigit_eq_sqrt, nat_sqrt_eq_floor_real_sqrt, fpFirstGuessDigit_def]
  exact Nat.floor_mono (real_sqrt_le_fpFirstDigitQuot hp (b * d1 + d0))

/-- Stepwise directed-rounding bounds for the denominator components of the floating-point digit
guess: when `1 ≤ p`, `0 < b`, `0 < Y ∨ 0 < W`, and `fpYShifted p b Y ≤ b * Y`, each denominator
sub-expression (`fpYShiftedSqr`, `fpRad`, `fpSqrtRad`, `fpDen`) is bounded above by its exact
mathematical counterpart and `fpRad`, `fpSqrtRad`, `fpDen` are strictly positive, while
`(W : ℝ) ≤ fpNum p W`. -/
theorem fpDen_and_fpNum_bounds {p b Y : ℕ} (hp : 1 ≤ p) (hb : 0 < b)
    (hYShifted : fpYShifted p b Y ≤ ((b * Y : ℕ) : ℝ)) {W : ℕ} (hYW : 0 < Y ∨ 0 < W) :
    0 ≤ fpYShiftedSqr p b Y ∧
      fpYShiftedSqr p b Y ≤ ((b * Y : ℕ) : ℝ) ^ 2 ∧
      0 < fpRad p b Y W ∧
      fpRad p b Y W ≤ ((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ) ∧
      0 < fpSqrtRad p b Y W ∧
      fpSqrtRad p b Y W ≤ Real.sqrt (((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) ∧
      0 < fpDen p b Y W ∧
      fpDen p b Y W ≤
        Real.sqrt (((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) + ((b * Y : ℕ) : ℝ) ∧
      (W : ℝ) ≤ fpNum p W := by
  have hys_nn : 0 ≤ fpYShifted p b Y := fpYShifted_nonneg hp
  have hyssqr_nn : 0 ≤ fpYShiftedSqr p b Y := by
    rw [fpYShiftedSqr_def, rnMul_def]
    exact nextDownBinade_nonneg hp (rnBinade_nonneg hp (mul_nonneg hys_nn hys_nn))
  have hyssqr_le : fpYShiftedSqr p b Y ≤ ((b * Y : ℕ) : ℝ) ^ 2 := by
    rw [fpYShiftedSqr_def, rnMul_def]
    calc nextDownBinade p (rnBinade p (fpYShifted p b Y * fpYShifted p b Y))
        ≤ fpYShifted p b Y * fpYShifted p b Y :=
          nextDownBinade_rnBinade_le hp (mul_nonneg hys_nn hys_nn)
      _ ≤ ((b * Y : ℕ) : ℝ) * ((b * Y : ℕ) : ℝ) :=
          mul_self_le_mul_self hys_nn hYShifted
      _ = ((b * Y : ℕ) : ℝ) ^ 2 := (sq _).symm
  have hrd_nn : 0 ≤ rdBinade p (W : ℝ) := rdBinade_nonneg hp (Nat.cast_nonneg W)
  have hrd_le : rdBinade p (W : ℝ) ≤ (W : ℝ) := rdBinade_le_self p (W : ℝ)
  have hsum1_pos : 0 < fpYShiftedSqr p b Y + rdBinade p (W : ℝ) := by
    rcases hYW with hY | hW
    · have hys_pos : 0 < fpYShifted p b Y := fpYShifted_pos hp hb hY
      have hyssqr_pos : 0 < fpYShiftedSqr p b Y := by
        rw [fpYShiftedSqr_def, rnMul_def]
        exact nextDownBinade_pos hp
          (lt_of_lt_of_le (by positivity)
            (rnBinade_mem_closed_binade hp (mul_pos hys_pos hys_pos)).1)
      linarith
    · have hWr : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
      have hrd_pos : 0 < rdBinade p (W : ℝ) := rdBinade_pos hp hWr
      linarith
  have hrad_pos : 0 < fpRad p b Y W := by
    rw [fpRad_def, rnAdd_def]
    exact nextDownBinade_pos hp
      (lt_of_lt_of_le (by positivity) (rnBinade_mem_closed_binade hp hsum1_pos).1)
  have hrad_le : fpRad p b Y W ≤ ((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ) := by
    rw [fpRad_def, rnAdd_def]
    calc nextDownBinade p (rnBinade p (fpYShiftedSqr p b Y + rdBinade p (W : ℝ)))
        ≤ fpYShiftedSqr p b Y + rdBinade p (W : ℝ) :=
          nextDownBinade_rnBinade_le hp hsum1_pos.le
      _ ≤ ((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ) := add_le_add hyssqr_le hrd_le
  have hsqrad_pos : 0 < Real.sqrt (fpRad p b Y W) := Real.sqrt_pos.mpr hrad_pos
  have hfpsqrt_pos : 0 < fpSqrtRad p b Y W := by
    rw [fpSqrtRad_def, rnSqrt_def]
    exact nextDownBinade_pos hp
      (lt_of_lt_of_le (by positivity) (rnBinade_mem_closed_binade hp hsqrad_pos).1)
  have hfpsqrt_le : fpSqrtRad p b Y W ≤ Real.sqrt (((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) := by
    rw [fpSqrtRad_def, rnSqrt_def]
    calc nextDownBinade p (rnBinade p (Real.sqrt (fpRad p b Y W)))
        ≤ Real.sqrt (fpRad p b Y W) := nextDownBinade_rnBinade_le hp hsqrad_pos.le
      _ ≤ Real.sqrt (((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) := Real.sqrt_le_sqrt hrad_le
  have hsum2_pos : 0 < fpSqrtRad p b Y W + fpYShifted p b Y := by linarith
  have hden_pos : 0 < fpDen p b Y W := by
    rw [fpDen_def, rnAdd_def]
    exact nextDownBinade_pos hp
      (lt_of_lt_of_le (by positivity) (rnBinade_mem_closed_binade hp hsum2_pos).1)
  have hden_le : fpDen p b Y W ≤
      Real.sqrt (((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) + ((b * Y : ℕ) : ℝ) := by
    rw [fpDen_def, rnAdd_def]
    calc nextDownBinade p (rnBinade p (fpSqrtRad p b Y W + fpYShifted p b Y))
        ≤ fpSqrtRad p b Y W + fpYShifted p b Y := nextDownBinade_rnBinade_le hp hsum2_pos.le
      _ ≤ Real.sqrt (((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) + ((b * Y : ℕ) : ℝ) :=
          add_le_add hfpsqrt_le hYShifted
  have hnum_ge : (W : ℝ) ≤ fpNum p W := by
    rw [fpNum_def]
    exact le_nextUpBinade_rdBinade hp (Nat.cast_nonneg W)
  exact ⟨hyssqr_nn, hyssqr_le, hrad_pos, hrad_le, hfpsqrt_pos, hfpsqrt_le,
    hden_pos, hden_le, hnum_ge⟩

/-- **Directed-Rounding Quotient Guarantee**:
For `1 ≤ p`, `0 < b`, and `fpYShifted p b Y ≤ b * Y`, the floating-point quotient
`fpDigitQuot p b Y W` rounds the exact digit quotient `exactDigitQuot b Y W` upward for every
`Y, W : ℕ`: `exactDigitQuot b Y W ≤ fpDigitQuot p b Y W`. -/
theorem exactDigitQuot_le_fpDigitQuot {p b Y : ℕ} (hp : 1 ≤ p) (hb : 0 < b)
    (hYShifted : fpYShifted p b Y ≤ ((b * Y : ℕ) : ℝ)) (W : ℕ) :
    exactDigitQuot b Y W ≤ fpDigitQuot p b Y W := by
  rcases eq_zero_or_pos W with rfl | hWpos
  · simp [exactDigitQuot_def, fpDigitQuot_def, fpNum_def]
  · obtain ⟨_, _, _, _, _, _, hden_pos, hden_le, hnum_ge⟩ :=
      fpDen_and_fpNum_bounds hp hb hYShifted (Or.inr hWpos)
    have hW_nn : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
    have hnum_nn : 0 ≤ fpNum p W := le_trans hW_nn hnum_ge
    have hdiv_nn : 0 ≤ fpNum p W / fpDen p b Y W := div_nonneg hnum_nn hden_pos.le
    rw [exactDigitQuot_def, fpDigitQuot_def, rnDiv_def]
    calc (W : ℝ) / (Real.sqrt (((b * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) + ((b * Y : ℕ) : ℝ))
        ≤ (W : ℝ) / fpDen p b Y W :=
          div_le_div_of_nonneg_left hW_nn hden_pos hden_le
      _ ≤ fpNum p W / fpDen p b Y W :=
          div_le_div_of_nonneg_right hnum_ge hden_pos.le
      _ ≤ nextUpBinade p (rnBinade p (fpNum p W / fpDen p b Y W)) :=
          le_nextUpBinade_rnBinade hp hdiv_nn

/-- **Directed-Rounding Digit Guess Guarantee**:
For `1 ≤ p`, `0 < b`, and `fpYShifted p b Y ≤ b * Y`, the floating-point digit guess
`fpGuessDigit p b Y R d1 d0` is always at least the true Bombelli digit
`bombelliDigit b Y R d1 d0` (`y_i ≤ yTilde_i`). -/
theorem bombelliDigit_le_fpGuessDigit {p b Y : ℕ} (hp : 1 ≤ p) (hb : 0 < b)
    (hYShifted : fpYShifted p b Y ≤ ((b * Y : ℕ) : ℝ)) (R d1 d0 : ℕ) :
    bombelliDigit b Y R d1 d0 ≤ fpGuessDigit p b Y R d1 d0 := by
  rw [bombelliDigit_eq_floor_exactDigitQuot, fpGuessDigit_def]
  exact Nat.floor_mono (exactDigitQuot_le_fpDigitQuot hp hb hYShifted (appendPair b R d1 d0))

/-- Specialization of `bombelliDigit_le_fpGuessDigit` to any power-of-two radix `b = 2 ^ k`
(`1 ≤ p`): the directed-rounding floating-point guess unconditionally satisfies
`bombelliDigit (2 ^ k) Y R d1 d0 ≤ fpGuessDigit p (2 ^ k) Y R d1 d0` for every `Y : ℕ`. -/
theorem bombelliDigit_le_fpGuessDigit_two_pow {p : ℕ} (hp : 1 ≤ p) (k Y R d1 d0 : ℕ) :
    bombelliDigit (2 ^ k) Y R d1 d0 ≤ fpGuessDigit p (2 ^ k) Y R d1 d0 :=
  bombelliDigit_le_fpGuessDigit hp (by positivity) (fpYShifted_two_pow_le hp k Y) R d1 d0

end DirectedRoundingGuess

/-! ### Section 5.3.2: First-order and non-asymptotic `23u` relative error bounds -/

section ErrorBudgetAndPrecision

/-- Linear relative-error budget for `yShifted := b ⊙ nextDown(RN(Y_{i+1}))`:
`|ε_b| + (u + 2u) + u`. -/
def errBudgetYShifted (u εb : ℝ) : ℝ := εb + (u + 2 * u) + u

/-- Linear relative-error budget for `yShiftedSqr := nextDown(yShifted ⊙ yShifted)`:
`2 * errBudgetYShifted u εb + u + 2u`. -/
def errBudgetYShiftedSqr (u εb : ℝ) : ℝ := 2 * errBudgetYShifted u εb + u + 2 * u

/-- Linear relative-error budget for `rad := nextDown(yShiftedSqr ⊕ RD(W))`:
`errBudgetYShiftedSqr u εb + 2u + u + 2u`. -/
def errBudgetRad (u εb : ℝ) : ℝ := errBudgetYShiftedSqr u εb + 2 * u + u + 2 * u

/-- Linear relative-error budget for `sqrt := nextDown(RN(√rad))`:
`errBudgetRad u εb / 2 + u + 2u`. -/
noncomputable def errBudgetSqrt (u εb : ℝ) : ℝ := errBudgetRad u εb / 2 + u + 2 * u

/-- Linear relative-error budget for `den := nextDown(sqrt ⊕ yShifted)`:
`errBudgetSqrt u εb + errBudgetYShifted u εb + u + 2u`. -/
noncomputable def errBudgetDen (u εb : ℝ) : ℝ :=
  errBudgetSqrt u εb + errBudgetYShifted u εb + u + 2 * u

/-- Linear relative-error budget for `num := nextUp(RD(W))`: `2u`. -/
def errBudgetNum (u : ℝ) : ℝ := 2 * u

/-- Total linear relative-error budget for `nextUp(num ⊘ den)`:
`(errBudgetNum u + errBudgetDen u εb + u) + 2u`. -/
noncomputable def errBudgetDigitGuess (u εb : ℝ) : ℝ :=
  (errBudgetNum u + errBudgetDen u εb + u) + 2 * u

theorem errBudgetYShifted_def (u εb : ℝ) :
    errBudgetYShifted u εb = εb + (u + 2 * u) + u := by rfl
theorem errBudgetYShiftedSqr_def (u εb : ℝ) :
    errBudgetYShiftedSqr u εb = 2 * errBudgetYShifted u εb + u + 2 * u := by rfl
theorem errBudgetRad_def (u εb : ℝ) :
    errBudgetRad u εb = errBudgetYShiftedSqr u εb + 2 * u + u + 2 * u := by rfl
theorem errBudgetSqrt_def (u εb : ℝ) :
    errBudgetSqrt u εb = errBudgetRad u εb / 2 + u + 2 * u := by rfl
theorem errBudgetDen_def (u εb : ℝ) :
    errBudgetDen u εb = errBudgetSqrt u εb + errBudgetYShifted u εb + u + 2 * u := by rfl
theorem errBudgetNum_def (u : ℝ) : errBudgetNum u = 2 * u := by rfl
theorem errBudgetDigitGuess_def (u εb : ℝ) :
    errBudgetDigitGuess u εb = (errBudgetNum u + errBudgetDen u εb + u) + 2 * u := by rfl

/-- Exact step-by-step evaluation of the component error budgets when `εb = 0` (`b` is exact),
reproducing every line of the display derivation in Section 5.3 and concluding with
`errBudgetDigitGuess u 0 = 23 * u`. -/
theorem errBudget_chain_identities (u : ℝ) :
    errBudgetYShifted u 0 = 4 * u ∧
      errBudgetYShiftedSqr u 0 = 11 * u ∧
      errBudgetRad u 0 = 16 * u ∧
      errBudgetSqrt u 0 = 11 * u ∧
      errBudgetDen u 0 = 18 * u ∧
      errBudgetNum u = 2 * u ∧
      errBudgetDigitGuess u 0 = 23 * u := by
  dsimp [errBudgetDigitGuess, errBudgetNum, errBudgetDen, errBudgetSqrt,
    errBudgetRad, errBudgetYShiftedSqr, errBudgetYShifted]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

@[simp, grind =] theorem errBudgetDigitGuess_zero_right (u : ℝ) :
    errBudgetDigitGuess u 0 = 23 * u :=
  (errBudget_chain_identities u).2.2.2.2.2.2

/-- **First-Order Derivation of the `23u` Relative Error Bound**:
If the intermediate relative errors `ε_b, ε_yShifted, ε_yShiftedSqr, ε_rad, ε_sqrt, ε_den, ε_num,
ε_yi` satisfy the step-by-step first-order propagation inequalities of Section 5.3 with exact radix
(`|ε_b| = 0`), then `|ε_yi| ≤ 23 * u`. -/
theorem relError_digitGuess_le_twenty_three_mul
    {u εb εYShifted εYShiftedSqr εRad εSqrt εDen εNum εYi : ℝ}
    (hb : |εb| = 0)
    (hYShifted : |εYShifted| ≤ |εb| + (u + 2 * u) + u)
    (hYShiftedSqr : |εYShiftedSqr| ≤ 2 * |εYShifted| + u + 2 * u)
    (hRad : |εRad| ≤ |εYShiftedSqr| + 2 * u + u + 2 * u)
    (hSqrt : |εSqrt| ≤ |εRad| / 2 + u + 2 * u)
    (hDen : |εDen| ≤ |εSqrt| + |εYShifted| + u + 2 * u)
    (hNum : |εNum| ≤ 2 * u)
    (hYi : |εYi| ≤ (|εNum| + |εDen| + u) + 2 * u) :
    |εYi| ≤ 23 * u := by
  linarith

/-- Non-asymptotic multiplicative lower bound on `fpYShifted` for `b = 2 ^ k` and `1 ≤ p`:
`((2 ^ k * Y : ℕ) : ℝ) * (1 - 3 * unitRoundoff p) ≤ fpYShifted p (2 ^ k) Y`. -/
theorem fpYShifted_two_pow_ge {p : ℕ} (hp : 1 ≤ p) (k Y : ℕ) :
    ((2 ^ k * Y : ℕ) : ℝ) * (1 - 3 * unitRoundoff p) ≤ fpYShifted p (2 ^ k) Y := by
  rw [fpYShifted_two_pow hp k Y]
  push_cast
  have h1 := self_mul_one_sub_three_unitRoundoff_le_nextDownBinade_rnBinade hp
    (Nat.cast_nonneg Y)
  have hmul : (2 : ℝ) ^ k * ((Y : ℝ) * (1 - 3 * unitRoundoff p)) ≤
      (2 : ℝ) ^ k * nextDownBinade p (rnBinade p (Y : ℝ)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  simpa [mul_assoc] using hmul

/-- Non-asymptotic multiplicative lower bound on `fpYShiftedSqr` for `b = 2 ^ k` and `2 ≤ p`:
`((2 ^ k * Y : ℕ) : ℝ) ^ 2 * (1 - 9 * unitRoundoff p) ≤ fpYShiftedSqr p (2 ^ k) Y`. -/
theorem fpYShiftedSqr_two_pow_ge {p : ℕ} (hp : 2 ≤ p) (k Y : ℕ) :
    ((2 ^ k * Y : ℕ) : ℝ) ^ 2 * (1 - 9 * unitRoundoff p) ≤ fpYShiftedSqr p (2 ^ k) Y := by
  have hp1 : 1 ≤ p := by omega
  set B : ℝ := ((2 ^ k * Y : ℕ) : ℝ)
  set u : ℝ := unitRoundoff p
  have hu0 : 0 ≤ u := (unitRoundoff_pos p).le
  have hu_le : u ≤ 1 / 4 := by
    calc u ≤ unitRoundoff 2 := unitRoundoff_le_of_le hp
      _ = 1 / 4 := by rw [unitRoundoff_def]; norm_num
  have hc3 : 0 ≤ 1 - 3 * u := by linarith
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  have hys_lo : B * (1 - 3 * u) ≤ fpYShifted p (2 ^ k) Y := fpYShifted_two_pow_ge hp1 k Y
  have hys_sq : (B * (1 - 3 * u)) * (B * (1 - 3 * u)) ≤
      fpYShifted p (2 ^ k) Y * fpYShifted p (2 ^ k) Y :=
    mul_self_le_mul_self (mul_nonneg hB0 hc3) hys_lo
  have hstep : (fpYShifted p (2 ^ k) Y * fpYShifted p (2 ^ k) Y) * (1 - 3 * u) ≤
      fpYShiftedSqr p (2 ^ k) Y := by
    rw [fpYShiftedSqr_def, rnMul_def]
    exact self_mul_one_sub_three_unitRoundoff_le_nextDownBinade_rnBinade hp1
      (mul_nonneg (fpYShifted_nonneg hp1) (fpYShifted_nonneg hp1))
  have hid : B ^ 2 * (1 - 3 * u) ^ 3 - B ^ 2 * (1 - 9 * u) =
      27 * B ^ 2 * u ^ 2 * (1 - u) := by ring
  have hpoly : B ^ 2 * (1 - 9 * u) ≤ B ^ 2 * (1 - 3 * u) ^ 3 := by
    have hnn : 0 ≤ 27 * B ^ 2 * u ^ 2 * (1 - u) := by
      have : 0 ≤ 1 - u := by linarith
      positivity
    linarith
  calc B ^ 2 * (1 - 9 * u) ≤ B ^ 2 * (1 - 3 * u) ^ 3 := hpoly
    _ = ((B * (1 - 3 * u)) * (B * (1 - 3 * u))) * (1 - 3 * u) := by ring
    _ ≤ (fpYShifted p (2 ^ k) Y * fpYShifted p (2 ^ k) Y) * (1 - 3 * u) :=
        mul_le_mul_of_nonneg_right hys_sq hc3
    _ ≤ fpYShiftedSqr p (2 ^ k) Y := hstep

private lemma nextDown_rnAdd_lower {p : ℕ} (hp : 2 ≤ p) {a b X Y c : ℝ}
    (hc : 0 ≤ c) (hX : 0 ≤ X) (hY : 0 ≤ Y) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : X * (1 - c * unitRoundoff p) ≤ a) (hb : Y * (1 - c * unitRoundoff p) ≤ b) :
    (X + Y) * (1 - (c + 3) * unitRoundoff p) ≤ nextDownBinade p (rnAdd p a b) := by
  have hp1 : 1 ≤ p := by omega
  set u : ℝ := unitRoundoff p
  have hu_le : u ≤ 1 / 4 :=
    le_trans (unitRoundoff_le_of_le hp) (by rw [unitRoundoff_def]; norm_num)
  have hc3 : 0 ≤ 1 - 3 * u := by linarith
  have hsum_lo : (X + Y) * (1 - c * u) ≤ a + b := by linarith
  have hstep : (a + b) * (1 - 3 * u) ≤ nextDownBinade p (rnAdd p a b) := by
    rw [rnAdd_def]
    exact self_mul_one_sub_three_unitRoundoff_le_nextDownBinade_rnBinade hp1 (add_nonneg ha0 hb0)
  have hid : (X + Y) * (1 - c * u) * (1 - 3 * u) - (X + Y) * (1 - (c + 3) * u) =
      3 * c * (X + Y) * u ^ 2 := by ring
  have hnn : 0 ≤ 3 * c * (X + Y) * u ^ 2 := by positivity
  calc (X + Y) * (1 - (c + 3) * u)
      ≤ (X + Y) * (1 - c * u) * (1 - 3 * u) := by linarith
    _ ≤ (a + b) * (1 - 3 * u) := mul_le_mul_of_nonneg_right hsum_lo hc3
    _ ≤ nextDownBinade p (rnAdd p a b) := hstep

/-- Non-asymptotic multiplicative lower bound on `fpRad` for `b = 2 ^ k` and `2 ≤ p`:
`(((2 ^ k * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) * (1 - 12 * unitRoundoff p) ≤ fpRad p (2 ^ k) Y W`. -/
theorem fpRad_two_pow_ge {p : ℕ} (hp : 2 ≤ p) (k Y W : ℕ) :
    (((2 ^ k * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) * (1 - 12 * unitRoundoff p) ≤
      fpRad p (2 ^ k) Y W := by
  have hp1 : 1 ≤ p := by omega
  have hs_nn : 0 ≤ fpYShiftedSqr p (2 ^ k) Y := by
    rw [fpYShiftedSqr_def, rnMul_def]
    exact nextDownBinade_nonneg hp1
      (rnBinade_nonneg hp1 (mul_nonneg (fpYShifted_nonneg hp1) (fpYShifted_nonneg hp1)))
  have hrd_lo : (W : ℝ) * (1 - 9 * unitRoundoff p) ≤ rdBinade p (W : ℝ) := by
    have h1 := self_mul_one_sub_two_unitRoundoff_le_rdBinade p (Nat.cast_nonneg W)
    have hnn : 0 ≤ 7 * (W : ℝ) * unitRoundoff p := by positivity [unitRoundoff_pos p]
    linarith
  have h := nextDown_rnAdd_lower hp (by norm_num : (0 : ℝ) ≤ 9) (sq_nonneg _)
    (Nat.cast_nonneg W) hs_nn (rdBinade_nonneg hp1 (Nat.cast_nonneg W))
    (fpYShiftedSqr_two_pow_ge hp k Y) hrd_lo
  rw [show (9 + 3 : ℝ) = 12 by norm_num] at h
  exact h

/-- Non-asymptotic multiplicative lower bound on `fpSqrtRad` for `b = 2 ^ k` and `5 ≤ p`:
`√(((2 ^ k * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) * (1 - 10 * unitRoundoff p) ≤ fpSqrtRad p (2 ^ k) Y W`. -/
theorem fpSqrtRad_two_pow_ge {p : ℕ} (hp : 5 ≤ p) (k Y W : ℕ) :
    Real.sqrt (((2 ^ k * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) * (1 - 10 * unitRoundoff p) ≤
      fpSqrtRad p (2 ^ k) Y W := by
  set B : ℝ := ((2 ^ k * Y : ℕ) : ℝ)
  set w : ℝ := (W : ℝ)
  set u : ℝ := unitRoundoff p
  have hu_le : u ≤ 1 / 32 :=
    le_trans (unitRoundoff_le_of_le hp) (by rw [unitRoundoff_def]; norm_num)
  have hc7 : 0 ≤ 1 - 7 * u := by linarith
  have hc3 : 0 ≤ 1 - 3 * u := by linarith
  have hbw : 0 ≤ B ^ 2 + w := by positivity
  have hrad_lo : (B ^ 2 + w) * (1 - 12 * u) ≤ fpRad p (2 ^ k) Y W :=
    fpRad_two_pow_ge (by omega) k Y W
  have hsq_rad : (B ^ 2 + w) * (1 - 7 * u) ^ 2 ≤ fpRad p (2 ^ k) Y W := by
    have hu0 : 0 ≤ u := (unitRoundoff_pos p).le
    have hid : (1 - 12 * u) - (1 - 7 * u) ^ 2 = u * (2 - 49 * u) := by ring
    have h2 : 0 ≤ 2 - 49 * u := by linarith
    have hcmp : (1 - 7 * u) ^ 2 ≤ 1 - 12 * u := by nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left hcmp hbw) hrad_lo
  have hsqrt_lo : Real.sqrt (B ^ 2 + w) * (1 - 7 * u) ≤
      Real.sqrt (fpRad p (2 ^ k) Y W) := by
    calc Real.sqrt (B ^ 2 + w) * (1 - 7 * u)
        = Real.sqrt (B ^ 2 + w) * Real.sqrt ((1 - 7 * u) ^ 2) := by
          rw [Real.sqrt_sq hc7]
      _ = Real.sqrt ((B ^ 2 + w) * (1 - 7 * u) ^ 2) :=
          (Real.sqrt_mul hbw ((1 - 7 * u) ^ 2)).symm
      _ ≤ Real.sqrt (fpRad p (2 ^ k) Y W) := Real.sqrt_le_sqrt hsq_rad
  have hstep : Real.sqrt (fpRad p (2 ^ k) Y W) * (1 - 3 * u) ≤ fpSqrtRad p (2 ^ k) Y W := by
    rw [fpSqrtRad_def, rnSqrt_def]
    exact self_mul_one_sub_three_unitRoundoff_le_nextDownBinade_rnBinade (by omega)
      (Real.sqrt_nonneg _)
  have hpoly : Real.sqrt (B ^ 2 + w) * (1 - 10 * u) ≤
      Real.sqrt (B ^ 2 + w) * (1 - 7 * u) * (1 - 3 * u) := by
    have hnn : 0 ≤ 21 * Real.sqrt (B ^ 2 + w) * u ^ 2 := by positivity
    linarith [show Real.sqrt (B ^ 2 + w) * (1 - 7 * u) * (1 - 3 * u) -
      Real.sqrt (B ^ 2 + w) * (1 - 10 * u) = 21 * Real.sqrt (B ^ 2 + w) * u ^ 2 by ring]
  calc Real.sqrt (B ^ 2 + w) * (1 - 10 * u)
      ≤ Real.sqrt (B ^ 2 + w) * (1 - 7 * u) * (1 - 3 * u) := hpoly
    _ ≤ Real.sqrt (fpRad p (2 ^ k) Y W) * (1 - 3 * u) :=
        mul_le_mul_of_nonneg_right hsqrt_lo hc3
    _ ≤ fpSqrtRad p (2 ^ k) Y W := hstep

/-- Non-asymptotic multiplicative lower bound on `fpDen` for `b = 2 ^ k` and `5 ≤ p`:
`(√(((2 ^ k * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) + ((2 ^ k * Y : ℕ) : ℝ)) *
  (1 - 13 * unitRoundoff p) ≤ fpDen p (2 ^ k) Y W`. -/
theorem fpDen_two_pow_ge {p : ℕ} (hp : 5 ≤ p) (k Y W : ℕ) :
    (Real.sqrt (((2 ^ k * Y : ℕ) : ℝ) ^ 2 + (W : ℝ)) + ((2 ^ k * Y : ℕ) : ℝ)) *
        (1 - 13 * unitRoundoff p) ≤ fpDen p (2 ^ k) Y W := by
  have hp1 : 1 ≤ p := by omega
  have hsq_nn : 0 ≤ fpSqrtRad p (2 ^ k) Y W := by
    rw [fpSqrtRad_def, rnSqrt_def]
    exact nextDownBinade_nonneg hp1 (rnBinade_nonneg hp1 (Real.sqrt_nonneg _))
  have hys_lo : ((2 ^ k * Y : ℕ) : ℝ) * (1 - 10 * unitRoundoff p) ≤ fpYShifted p (2 ^ k) Y := by
    have h1 := fpYShifted_two_pow_ge hp1 k Y
    have hnn : 0 ≤ 7 * ((2 ^ k * Y : ℕ) : ℝ) * unitRoundoff p := by positivity [unitRoundoff_pos p]
    linarith
  have h := nextDown_rnAdd_lower (by omega) (by norm_num : (0 : ℝ) ≤ 10)
    (Real.sqrt_nonneg _) (Nat.cast_nonneg _) hsq_nn (fpYShifted_nonneg hp1)
    (fpSqrtRad_two_pow_ge hp k Y W) hys_lo
  rw [show (10 + 3 : ℝ) = 13 by norm_num] at h
  exact h

/-- **Non-Asymptotic `23u` Multiplicative Bound for Equation (10)**:
For every power-of-two radix `b = 2 ^ k`, precision `6 ≤ p`, and `Y, W : ℕ`,
`fpDigitQuot p (2 ^ k) Y W ≤ exactDigitQuot (2 ^ k) Y W * (1 + 23 * unitRoundoff p)`. -/
theorem fpDigitQuot_le_exactDigitQuot_mul {p : ℕ} (hp : 6 ≤ p) (k Y W : ℕ) :
    fpDigitQuot p (2 ^ k) Y W ≤
      exactDigitQuot (2 ^ k) Y W * (1 + 23 * unitRoundoff p) := by
  have hp5 : 5 ≤ p := by omega
  have hp1 : 1 ≤ p := by omega
  rcases eq_zero_or_pos W with rfl | hWpos
  · simp [fpDigitQuot_def, fpNum_def, exactDigitQuot_def]
  · set B : ℝ := ((2 ^ k * Y : ℕ) : ℝ)
    set w : ℝ := (W : ℝ)
    set u : ℝ := unitRoundoff p
    set D : ℝ := Real.sqrt (B ^ 2 + w) + B
    have hu0 : 0 ≤ u := (unitRoundoff_pos p).le
    have hu_le : u ≤ 1 / 64 := by
      calc u ≤ unitRoundoff 6 := unitRoundoff_le_of_le hp
        _ = 1 / 64 := by rw [unitRoundoff_def]; norm_num
    have hc13_pos : 0 < 1 - 13 * u := by linarith
    have hD_pos : 0 < D := exactDigitDen_pos_of_pos_rad (2 ^ k) Y hWpos
    have hden_ge : D * (1 - 13 * u) ≤ fpDen p (2 ^ k) Y W := fpDen_two_pow_ge hp5 k Y W
    have hden_pos : 0 < fpDen p (2 ^ k) Y W :=
      lt_of_lt_of_le (mul_pos hD_pos hc13_pos) hden_ge
    have hnum_le : fpNum p W ≤ w * (1 + 2 * u) := by
      rw [fpNum_def]
      exact nextUpBinade_rdBinade_le_self_mul_one_add_two_unitRoundoff hp1 (Nat.cast_nonneg W)
    have hnum_nn : 0 ≤ fpNum p W := by
      rw [fpNum_def]
      exact le_trans (Nat.cast_nonneg W) (le_nextUpBinade_rdBinade hp1 (Nat.cast_nonneg W))
    have hdiv_le : fpNum p W / fpDen p (2 ^ k) Y W ≤
        exactDigitQuot (2 ^ k) Y W * ((1 + 2 * u) / (1 - 13 * u)) := by
      calc fpNum p W / fpDen p (2 ^ k) Y W
          ≤ (w * (1 + 2 * u)) / (D * (1 - 13 * u)) :=
            div_le_div₀ (mul_nonneg (Nat.cast_nonneg W) (by positivity)) hnum_le
              (mul_pos hD_pos hc13_pos) hden_ge
        _ = (w / D) * ((1 + 2 * u) / (1 - 13 * u)) := by
            field_simp [hD_pos.ne', hc13_pos.ne']
        _ = exactDigitQuot (2 ^ k) Y W * ((1 + 2 * u) / (1 - 13 * u)) := by
            rw [exactDigitQuot_def]
    have hfp_le : fpDigitQuot p (2 ^ k) Y W ≤
        (fpNum p W / fpDen p (2 ^ k) Y W) * (1 + u) * (1 + 2 * u) := by
      rw [fpDigitQuot_def, rnDiv_def]
      exact nextUpBinade_rnBinade_le_self_mul hp1 (div_nonneg hnum_nn hden_pos.le)
    have hpoly : (1 + 2 * u) ^ 2 * (1 + u) ≤ (1 + 23 * u) * (1 - 13 * u) := by
      have hid : (1 + 23 * u) * (1 - 13 * u) - (1 + 2 * u) ^ 2 * (1 + u) =
          u * (5 - 307 * u - 4 * u ^ 2) := by ring
      have hu2 : u ^ 2 ≤ 1 / 4096 := by nlinarith
      have hfac : 0 ≤ 5 - 307 * u - 4 * u ^ 2 := by linarith
      have hnn : 0 ≤ u * (5 - 307 * u - 4 * u ^ 2) := mul_nonneg hu0 hfac
      linarith
    have hcoef : ((1 + 2 * u) / (1 - 13 * u)) * (1 + u) * (1 + 2 * u) ≤ 1 + 23 * u := by
      rw [show ((1 + 2 * u) / (1 - 13 * u)) * (1 + u) * (1 + 2 * u) =
          ((1 + 2 * u) ^ 2 * (1 + u)) / (1 - 13 * u) by ring, div_le_iff₀ hc13_pos]
      exact hpoly
    calc fpDigitQuot p (2 ^ k) Y W
        ≤ (fpNum p W / fpDen p (2 ^ k) Y W) * (1 + u) * (1 + 2 * u) := hfp_le
      _ ≤ (exactDigitQuot (2 ^ k) Y W * ((1 + 2 * u) / (1 - 13 * u))) *
            (1 + u) * (1 + 2 * u) := by
          gcongr
      _ = exactDigitQuot (2 ^ k) Y W *
            (((1 + 2 * u) / (1 - 13 * u)) * (1 + u) * (1 + 2 * u)) := by ring
      _ ≤ exactDigitQuot (2 ^ k) Y W * (1 + 23 * u) :=
          mul_le_mul_of_nonneg_left hcoef (exactDigitQuot_nonneg (2 ^ k) Y W)

/-- Non-asymptotic absolute error bound on `fpDigitQuot`: for `6 ≤ p`,
`fpDigitQuot p (2 ^ k) Y W - exactDigitQuot (2 ^ k) Y W ≤
  23 * unitRoundoff p * exactDigitQuot (2 ^ k) Y W`. -/
theorem fpDigitQuot_sub_exactDigitQuot_le {p : ℕ} (hp : 6 ≤ p) (k Y W : ℕ) :
    fpDigitQuot p (2 ^ k) Y W - exactDigitQuot (2 ^ k) Y W ≤
      23 * unitRoundoff p * exactDigitQuot (2 ^ k) Y W := by
  have h := fpDigitQuot_le_exactDigitQuot_mul hp k Y W
  linarith

/-- Non-asymptotic unsigned relative error bound directly on `fpDigitQuot` (Section 5.3):
for `6 ≤ p` and `k Y W : ℕ`,
`unsignedRelError (exactDigitQuot (2 ^ k) Y W) (fpDigitQuot p (2 ^ k) Y W)` is at most
`23 * unitRoundoff p`. -/
theorem unsignedRelError_fpDigitQuot_le {p : ℕ} (hp : 6 ≤ p) (k Y W : ℕ) :
    unsignedRelError (exactDigitQuot (2 ^ k) Y W) (fpDigitQuot p (2 ^ k) Y W) ≤
      23 * unitRoundoff p := by
  have hup := exactDigitQuot_le_fpDigitQuot (by omega : 1 ≤ p) (by positivity)
    (fpYShifted_two_pow_le (by omega) k Y) W
  have hsub := fpDigitQuot_sub_exactDigitQuot_le hp k Y W
  rcases eq_or_lt_of_le (exactDigitQuot_nonneg (2 ^ k) Y W) with h0 | hpos
  · have hq0 : fpDigitQuot p (2 ^ k) Y W = 0 := by
      rw [← h0, mul_zero] at hsub
      linarith
    rw [unsignedRelError_def, signedRelError_def, ← h0, hq0]
    simp only [sub_self, zero_div, abs_zero]
    positivity [unitRoundoff_pos p]
  · rw [unsignedRelError_eq_abs_sub_div_abs, abs_of_pos hpos, div_le_iff₀ hpos,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hup)]
    exact hsub

/-- Non-asymptotic multiplicative upper bound on the first-iteration floating-point quotient
`fpFirstDigitQuot p W` for `4 ≤ p`:
`fpFirstDigitQuot p W ≤ Real.sqrt (W : ℝ) * (1 + 6 * unitRoundoff p)`. -/
theorem fpFirstDigitQuot_le_sqrt_mul {p : ℕ} (hp : 4 ≤ p) (W : ℕ) :
    fpFirstDigitQuot p W ≤ Real.sqrt (W : ℝ) * (1 + 6 * unitRoundoff p) := by
  have hp1 : 1 ≤ p := by omega
  set u : ℝ := unitRoundoff p
  have hu0 : 0 ≤ u := (unitRoundoff_pos p).le
  have hu_le : u ≤ 1 / 16 := by
    calc u ≤ unitRoundoff 4 := unitRoundoff_le_of_le hp
      _ = 1 / 16 := by rw [unitRoundoff_def]; norm_num
  have h1 : nextUpBinade p (rnBinade p (W : ℝ)) ≤ (W : ℝ) * (1 + 2 * u) ^ 2 := by
    have ha := nextUpBinade_rnBinade_le_self_mul hp1 (Nat.cast_nonneg W)
    have hpoly : (1 + u) * (1 + 2 * u) ≤ (1 + 2 * u) ^ 2 := by nlinarith
    calc nextUpBinade p (rnBinade p (W : ℝ))
        ≤ (W : ℝ) * ((1 + u) * (1 + 2 * u)) := by linarith
      _ ≤ (W : ℝ) * (1 + 2 * u) ^ 2 :=
          mul_le_mul_of_nonneg_left hpoly (Nat.cast_nonneg W)
  have hsqrt : Real.sqrt (nextUpBinade p (rnBinade p (W : ℝ))) ≤
      Real.sqrt (W : ℝ) * (1 + 2 * u) := by
    calc Real.sqrt (nextUpBinade p (rnBinade p (W : ℝ)))
        ≤ Real.sqrt ((W : ℝ) * (1 + 2 * u) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (W : ℝ) * Real.sqrt ((1 + 2 * u) ^ 2) :=
          Real.sqrt_mul (Nat.cast_nonneg W) _
      _ = Real.sqrt (W : ℝ) * (1 + 2 * u) := by rw [Real.sqrt_sq (by positivity)]
  have h2 : fpFirstDigitQuot p W ≤
      Real.sqrt (nextUpBinade p (rnBinade p (W : ℝ))) * (1 + u) * (1 + 2 * u) := by
    rw [fpFirstDigitQuot_def, rnSqrt_def]
    exact nextUpBinade_rnBinade_le_self_mul hp1 (Real.sqrt_nonneg _)
  have hpoly : (1 + 2 * u) * (1 + u) * (1 + 2 * u) ≤ 1 + 6 * u := by
    have hid : (1 + 6 * u) - (1 + 2 * u) * (1 + u) * (1 + 2 * u) =
        u * (1 - 8 * u - 4 * u ^ 2) := by ring
    have hu2 : u ^ 2 ≤ 1 / 256 := by nlinarith
    have hfac : 0 ≤ 1 - 8 * u - 4 * u ^ 2 := by linarith
    have hnn : 0 ≤ u * (1 - 8 * u - 4 * u ^ 2) := mul_nonneg hu0 hfac
    linarith
  calc fpFirstDigitQuot p W
      ≤ Real.sqrt (nextUpBinade p (rnBinade p (W : ℝ))) * (1 + u) * (1 + 2 * u) := h2
    _ ≤ (Real.sqrt (W : ℝ) * (1 + 2 * u)) * (1 + u) * (1 + 2 * u) := by gcongr
    _ = Real.sqrt (W : ℝ) * ((1 + 2 * u) * (1 + u) * (1 + 2 * u)) := by ring
    _ ≤ Real.sqrt (W : ℝ) * (1 + 6 * u) :=
        mul_le_mul_of_nonneg_left hpoly (Real.sqrt_nonneg _)

/-- Absolute error bound for the first-iteration quotient (`4 ≤ p`):
`fpFirstDigitQuot p W - Real.sqrt (W : ℝ) ≤ 6 * unitRoundoff p * Real.sqrt (W : ℝ)`. -/
theorem fpFirstDigitQuot_sub_sqrt_le {p : ℕ} (hp : 4 ≤ p) (W : ℕ) :
    fpFirstDigitQuot p W - Real.sqrt (W : ℝ) ≤ 6 * unitRoundoff p * Real.sqrt (W : ℝ) := by
  linarith [fpFirstDigitQuot_le_sqrt_mul hp W]

end ErrorBudgetAndPrecision

/-! ### Section 5.3.3: Precision threshold, IEEE-754 binary64, and `y_i ≤ yTilde_i ≤ y_i + 1` -/

section PrecisionAndAtMostOneError

private lemma six_le_of_twenty_three_mul_unitRoundoff_lt {p b : ℕ} (hb : 2 ≤ b)
    (hprec : 23 * unitRoundoff p * (b : ℝ) < 1) : 6 ≤ p := by
  have hu_pos : 0 < unitRoundoff p := unitRoundoff_pos p
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h46 : 46 * unitRoundoff p < 1 := by nlinarith
  by_contra hp5
  push Not at hp5
  have h132 : (1 / 32 : ℝ) ≤ unitRoundoff p := by
    calc (1 / 32 : ℝ) = unitRoundoff 5 := by rw [unitRoundoff_def]; norm_num
      _ ≤ unitRoundoff p := unitRoundoff_le_of_le (by omega)
  linarith

private lemma floor_guess_eq_or_eq_succ {q qHat δ : ℝ} (hq : 0 ≤ q) (hle : q ≤ qHat)
    (herr : qHat - q ≤ δ) (hδ : δ < 1) :
    (⌊q⌋₊ ≤ ⌊qHat⌋₊ ∧ ⌊qHat⌋₊ ≤ ⌊q⌋₊ + 1) ∧
      (⌊qHat⌋₊ = ⌊q⌋₊ ∨ ⌊qHat⌋₊ = ⌊q⌋₊ + 1) := by
  have hlo : ⌊q⌋₊ ≤ ⌊qHat⌋₊ := Nat.floor_mono hle
  have hq_lt : q < (⌊q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one q
  have hqHat_lt : qHat < ((⌊q⌋₊ + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    linarith
  have hhi : ⌊qHat⌋₊ ≤ ⌊q⌋₊ + 1 := by
    by_contra hgt
    push Not at hgt
    have hge : ((⌊q⌋₊ + 2 : ℕ) : ℝ) ≤ qHat :=
      (Nat.le_floor_iff (le_trans hq hle)).mp (by omega)
    push_cast at hge hqHat_lt
    linarith
  exact ⟨⟨hlo, hhi⟩, by omega⟩

/-- Equivalence of the precision requirement in Section 5.3:
for `0 < b`, `0 < δ`, and `p : ℕ`,
`23 * unitRoundoff p * b ≤ δ ↔
  Real.logb 2 b + Real.logb 2 (δ⁻¹) + Real.logb 2 23 ≤ (p : ℝ)`. -/
theorem precision_bound_iff_logb {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (p : ℕ) :
    23 * unitRoundoff p * b ≤ δ ↔
      Real.logb 2 b + Real.logb 2 (δ⁻¹) + Real.logb 2 23 ≤ (p : ℝ) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h23 : (0 : ℝ) < 23 := by norm_num
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (p : ℝ) := by positivity
  have hu_inv : unitRoundoff p = ((2 : ℝ) ^ (p : ℝ))⁻¹ := by
    rw [unitRoundoff_def, ← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hprod_pos : 0 < b * δ⁻¹ * 23 := by positivity
  have hlog_add : Real.logb 2 (b * δ⁻¹ * 23) =
      Real.logb 2 b + Real.logb 2 (δ⁻¹) + Real.logb 2 23 := by
    rw [Real.logb_mul (mul_pos hb (inv_pos.mpr hδ)).ne' h23.ne',
      Real.logb_mul hb.ne' (inv_pos.mpr hδ).ne']
  rw [← hlog_add, Real.logb_le_iff_le_rpow h2 hprod_pos, hu_inv]
  have hiff1 : 23 * ((2 : ℝ) ^ (p : ℝ))⁻¹ * b ≤ δ ↔ 23 * b ≤ δ * (2 : ℝ) ^ (p : ℝ) := by
    rw [mul_comm 23 ((2 : ℝ) ^ (p : ℝ))⁻¹, mul_assoc, ← div_eq_inv_mul,
      div_le_iff₀ hpow_pos]
  have hiff2 : 23 * b ≤ δ * (2 : ℝ) ^ (p : ℝ) ↔ b * δ⁻¹ * 23 ≤ (2 : ℝ) ^ (p : ℝ) := by
    rw [show b * δ⁻¹ * 23 = (23 * b) / δ by ring, div_le_iff₀ hδ,
      mul_comm ((2 : ℝ) ^ (p : ℝ)) δ]
  exact hiff1.trans hiff2

/-- The 32-bit word radix `b = 2 ^ 32` used in the Java `BigInt` implementation. -/
def javaRadix : ℕ := 2 ^ 32

theorem javaRadix_def : javaRadix = 2 ^ 32 := by rfl

/-- Every integer `n ∈ [0, javaRadix]` (`0 ≤ n ≤ 2 ^ 32`) is exactly representable in IEEE-754
binary64 (`p = 53`). -/
theorem isBinaryFloat_natCast_le_javaRadix {n : ℕ} (hn : n ≤ javaRadix) :
    IsBinaryFloat binary64Precision (n : ℝ) ∧
      rnBinade binary64Precision (n : ℝ) = (n : ℝ) := by
  have hle : n ≤ 2 ^ binary64Precision := by
    rw [binary64Precision_def]
    rw [javaRadix_def] at hn
    exact le_trans hn (by norm_num)
  have hflt : IsBinaryFloat binary64Precision (n : ℝ) :=
    isBinaryFloat_natCast_of_le_two_pow (by rw [binary64Precision_def]; omega) hle
  exact ⟨hflt, rnBinade_eq_self_of_isBinaryFloat (by rw [binary64Precision_def]; omega) hflt⟩

/-- Maximum absolute error bound `δ = 23 * u * b` for the IEEE-754 binary64 (`p = 53`) and
`b = 2 ^ 32` instantiation. -/
noncomputable def javaDigitAbsErrorBound : ℝ :=
  23 * unitRoundoff binary64Precision * (javaRadix : ℝ)

theorem javaDigitAbsErrorBound_def :
    javaDigitAbsErrorBound = 23 * unitRoundoff binary64Precision * (javaRadix : ℝ) := by rfl

/-- Exact dyadic value `javaDigitAbsErrorBound = 23 * 2 ^ (-21)`. -/
theorem javaDigitAbsErrorBound_eq :
    javaDigitAbsErrorBound = 23 * (2 : ℝ) ^ (-21 : ℤ) := by
  rw [javaDigitAbsErrorBound_def, binary64Precision_def, unitRoundoff_def, javaRadix_def]
  norm_num

/-- Tight decimal enclosure
`1.09 * 10 ^ (-5) < javaDigitAbsErrorBound < 1.1 * 10 ^ (-5) < 1`. -/
theorem javaDigitAbsErrorBound_bounds :
    (1.09 : ℝ) * 10 ^ (-5 : ℤ) < javaDigitAbsErrorBound ∧
      javaDigitAbsErrorBound < (1.1 : ℝ) * 10 ^ (-5 : ℤ) ∧
      javaDigitAbsErrorBound < 1 := by
  rw [javaDigitAbsErrorBound_eq]
  norm_num

/-- The Java implementation parameters `p = 53` and `b = 2 ^ 32` satisfy the logarithmic precision
inequality `Real.logb 2 b + Real.logb 2 (δ⁻¹) + Real.logb 2 23 ≤ 53` for `δ = 1.1 * 10 ^ (-5)`. -/
theorem java_parameters_satisfy_precision_bound :
    Real.logb 2 (javaRadix : ℝ) + Real.logb 2 (((1.1 : ℝ) * 10 ^ (-5 : ℤ))⁻¹) +
      Real.logb 2 23 ≤ (binary64Precision : ℝ) := by
  have hb : (0 : ℝ) < (javaRadix : ℝ) := by rw [javaRadix_def]; positivity
  have hδ : (0 : ℝ) < (1.1 : ℝ) * 10 ^ (-5 : ℤ) := by positivity
  rw [← precision_bound_iff_logb hb hδ binary64Precision, ← javaDigitAbsErrorBound_def]
  exact javaDigitAbsErrorBound_bounds.2.1.le

/-- **At-Most-One-Unit Digit Guess Error for Equation (10)**:
For any power-of-two radix `2 ^ k` with `1 ≤ k`, if `exactDigitQuot (2 ^ k) Y W < 2 ^ k` and
`23 * unitRoundoff p * 2 ^ k < 1`, then the floating-point digit guess `fpGuessDigit` satisfies
`fpGuessDigit p (2 ^ k) Y R d1 d0 = bombelliDigit (2 ^ k) Y R d1 d0 ∨
  fpGuessDigit p (2 ^ k) Y R d1 d0 = bombelliDigit (2 ^ k) Y R d1 d0 + 1`. -/
theorem fpGuessDigit_eq_or_eq_succ {p k Y R d1 d0 : ℕ} (hk : 1 ≤ k)
    (hquot_lt : exactDigitQuot (2 ^ k) Y (appendPair (2 ^ k) R d1 d0) < ((2 ^ k : ℕ) : ℝ))
    (hprec : 23 * unitRoundoff p * ((2 ^ k : ℕ) : ℝ) < 1) :
    fpGuessDigit p (2 ^ k) Y R d1 d0 = bombelliDigit (2 ^ k) Y R d1 d0 ∨
      fpGuessDigit p (2 ^ k) Y R d1 d0 = bombelliDigit (2 ^ k) Y R d1 d0 + 1 := by
  have hb2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hp6 : 6 ≤ p := six_le_of_twenty_three_mul_unitRoundoff_lt hb2 hprec
  have hp1 : 1 ≤ p := by omega
  set W := appendPair (2 ^ k) R d1 d0
  have hq0 : 0 ≤ exactDigitQuot (2 ^ k) Y W := exactDigitQuot_nonneg (2 ^ k) Y W
  have hle : exactDigitQuot (2 ^ k) Y W ≤ fpDigitQuot p (2 ^ k) Y W :=
    exactDigitQuot_le_fpDigitQuot hp1 (by positivity) (fpYShifted_two_pow_le hp1 k Y) W
  have herr : fpDigitQuot p (2 ^ k) Y W - exactDigitQuot (2 ^ k) Y W ≤
      23 * unitRoundoff p * ((2 ^ k : ℕ) : ℝ) := by
    calc fpDigitQuot p (2 ^ k) Y W - exactDigitQuot (2 ^ k) Y W
        ≤ 23 * unitRoundoff p * exactDigitQuot (2 ^ k) Y W :=
          fpDigitQuot_sub_exactDigitQuot_le hp6 k Y W
      _ ≤ 23 * unitRoundoff p * ((2 ^ k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hquot_lt.le (by positivity [unitRoundoff_pos p])
  have hfl := (floor_guess_eq_or_eq_succ hq0 hle herr hprec).2
  simpa [fpGuessDigit_def, bombelliDigit_eq_floor_exactDigitQuot] using hfl

/-- Logarithmic-threshold form of `fpGuessDigit_eq_or_eq_succ` (Section 5.3). -/
theorem fpGuessDigit_eq_or_eq_succ_of_logb {p k Y R d1 d0 : ℕ} {δ : ℝ} (hk : 1 ≤ k)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hquot_lt : exactDigitQuot (2 ^ k) Y (appendPair (2 ^ k) R d1 d0) < ((2 ^ k : ℕ) : ℝ))
    (hlogb : Real.logb 2 ((2 ^ k : ℕ) : ℝ) + Real.logb 2 (δ⁻¹) + Real.logb 2 23 ≤ (p : ℝ)) :
    fpGuessDigit p (2 ^ k) Y R d1 d0 = bombelliDigit (2 ^ k) Y R d1 d0 ∨
      fpGuessDigit p (2 ^ k) Y R d1 d0 = bombelliDigit (2 ^ k) Y R d1 d0 + 1 := by
  have hb_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hprec : 23 * unitRoundoff p * ((2 ^ k : ℕ) : ℝ) ≤ δ :=
    (precision_bound_iff_logb hb_pos hδ0 p).mpr hlogb
  exact fpGuessDigit_eq_or_eq_succ hk hquot_lt (lt_of_le_of_lt hprec hδ1)

/-- Specialization to the Java binary64 (`p = 53`, `b = 2 ^ 32`) parameters: whenever
`exactDigitQuot javaRadix Y (appendPair javaRadix R d1 d0) < javaRadix`,
`fpGuessDigit binary64Precision javaRadix Y R d1 d0 ∈ {y_i, y_i + 1}`. -/
theorem java_fpGuessDigit_eq_or_eq_succ {Y R d1 d0 : ℕ}
    (hquot_lt :
      exactDigitQuot javaRadix Y (appendPair javaRadix R d1 d0) < (javaRadix : ℝ)) :
    fpGuessDigit binary64Precision javaRadix Y R d1 d0 =
        bombelliDigit javaRadix Y R d1 d0 ∨
      fpGuessDigit binary64Precision javaRadix Y R d1 d0 =
        bombelliDigit javaRadix Y R d1 d0 + 1 := by
  have hprec : 23 * unitRoundoff binary64Precision * (javaRadix : ℝ) < 1 := by
    rw [← javaDigitAbsErrorBound_def]
    exact javaDigitAbsErrorBound_bounds.2.2
  rw [javaRadix_def] at hquot_lt hprec ⊢
  exact fpGuessDigit_eq_or_eq_succ (by omega : 1 ≤ 32) hquot_lt hprec

/-- First-iteration (`even-length`) digit guess accuracy: for `4 ≤ p`, `d1 < b`, `d0 < b`, and
`6 * unitRoundoff p * b < 1`, `fpFirstGuessDigit p b d1 d0` is either
`bombelliFirstDigit b d1 d0` or `bombelliFirstDigit b d1 d0 + 1`. -/
theorem fpFirstGuessDigit_eq_or_eq_succ {p b d1 d0 : ℕ} (hp : 4 ≤ p)
    (hd1 : d1 < b) (hd0 : d0 < b) (hprec : 6 * unitRoundoff p * (b : ℝ) < 1) :
    fpFirstGuessDigit p b d1 d0 = bombelliFirstDigit b d1 d0 ∨
      fpFirstGuessDigit p b d1 d0 = bombelliFirstDigit b d1 d0 + 1 := by
  have hp1 : 1 ≤ p := by omega
  have hb_pos : 0 < b := lt_of_le_of_lt (Nat.zero_le d0) hd0
  set W : ℕ := b * d1 + d0
  have hW_lt : W < b ^ 2 := by
    have hle := pair_le_sq_sub_one hd1 hd0
    have hsq_pos : 0 < b ^ 2 := Nat.pow_pos hb_pos
    omega
  have hsqrt_lt : Real.sqrt (W : ℝ) < (b : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg b)]
    apply Real.sqrt_lt_sqrt (Nat.cast_nonneg W)
    exact_mod_cast hW_lt
  have hle : Real.sqrt (W : ℝ) ≤ fpFirstDigitQuot p W :=
    real_sqrt_le_fpFirstDigitQuot hp1 W
  have herr : fpFirstDigitQuot p W - Real.sqrt (W : ℝ) ≤ 6 * unitRoundoff p * (b : ℝ) := by
    calc fpFirstDigitQuot p W - Real.sqrt (W : ℝ)
        ≤ 6 * unitRoundoff p * Real.sqrt (W : ℝ) := fpFirstDigitQuot_sub_sqrt_le hp W
      _ ≤ 6 * unitRoundoff p * (b : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_lt.le (by positivity [unitRoundoff_pos p])
  have hfl := (floor_guess_eq_or_eq_succ (Real.sqrt_nonneg _) hle herr hprec).2
  rw [← nat_sqrt_eq_floor_real_sqrt, ← bombelliFirstDigit_eq_sqrt, ← fpFirstGuessDigit_def] at hfl
  exact hfl

/-- First-iteration (`even-length`) digit guess accuracy at the Java binary64 (`p = 53`,
`b = 2 ^ 32`) parameters. -/
theorem java_fpFirstGuessDigit_eq_or_eq_succ {d1 d0 : ℕ}
    (hd1 : d1 < javaRadix) (hd0 : d0 < javaRadix) :
    fpFirstGuessDigit binary64Precision javaRadix d1 d0 =
        bombelliFirstDigit javaRadix d1 d0 ∨
      fpFirstGuessDigit binary64Precision javaRadix d1 d0 =
        bombelliFirstDigit javaRadix d1 d0 + 1 := by
  have hp : 4 ≤ binary64Precision := by rw [binary64Precision_def]; omega
  have hprec : 6 * unitRoundoff binary64Precision * (javaRadix : ℝ) < 1 := by
    rw [binary64Precision_def, unitRoundoff_def, javaRadix_def]
    norm_num
  exact fpFirstGuessDigit_eq_or_eq_succ hp hd1 hd0 hprec

end PrecisionAndAtMostOneError

end Papers.arxiv_2406_07751
