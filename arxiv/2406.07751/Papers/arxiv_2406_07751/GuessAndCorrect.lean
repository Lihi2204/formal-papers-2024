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

public import Papers.arxiv_2406_07751.ErrorAnalysis

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Remainder Correction Identity and Guess-and-Correct Bombelli Algorithm

This module formalizes the remainder correction analysis of Section 5.3 (lines 563–574) and the
fast guess-and-correct Bombelli algorithm of Section 6 (lines 575–1065) of Fabio Romano,
*"A square root algorithm faster than Newton's method for multiprecision numbers, using
floating-point arithmetic"* (`arXiv:2406.07751v1`), built on
`Papers.arxiv_2406_07751.ErrorAnalysis`:

1. **Remainder correction identity and negative trial-remainder detection**
   (`bombelli_subtrahend_succ_sub`, `int_bombelli_subtrahend_succ_sub`,
   `first_iter_subtrahend_succ_sub`, `trialRemainder`, `trialRemainder_nonneg_iff`,
   `trialRemainder_lt_zero_iff`, `trialRemainder_sign_iff_of_le_succ`,
   `trialRemainder_succ_add_correction`, `trialRemainder_add_correction_eq_bombelliStep_rem`):
   derivation of the correction term
   $$[2 b Y_{i+1}(y_i + 1) + (y_i + 1)^2] - [2 b Y_{i+1} y_i + y_i^2] = 2 b Y_{i+1} + 2 y_i + 1$$
   and proof that when $\widetilde{y_i} \in \{y_i, y_i + 1\}$, the signed trial remainder is
   negative if and only if $\widetilde{y_i} = y_i + 1$, in which case decrementing
   $\widetilde{y_i}$ by $1$ and adding $2 b Y_{i+1} + 2 y_i + 1$ recovers the exact Bombelli
   remainder $R_i$.
2. **Guess-and-correct Bombelli step, clamping, and unconditional floating-point algorithm
   soundness** (`clampDigit`, `clampDigit_bounds`, `guessAndCorrectStep`,
   `guessAndCorrectStep_eq_bombelliStep`, `guessAndCorrectStep_of_eq`,
   `guessAndCorrectStep_of_eq_succ`, `fpFirstBombelliStep`, `fpFirstBombelliStep_eq_bombelliInit`,
   `fpBombelliStep`, `fpBombelliStep_eq_bombelliStep`, `fpBombelliIter`, `fpBombelliSqrt`,
   `fpBombelliIter_eq_bombelliIter`, `fpBombelliSqrt_sound`, `java_fpBombelliSqrt_sound`,
   `perturbedBombelliIter`, `perturbedBombelliSqrt`, `perturbedBombelliIter_eq_bombelliIter`,
   `perturbedBombelliSqrt_sound`, `exists_multiprecision_javaRadix_witness`,
   `exists_java_fpGuessDigit_overguess_witness`): unconditional step-level and full
   $n$-iteration soundness of the concrete floating-point Bombelli algorithm (`fpBombelliSqrt`)
   under the precision condition $23\mathbf{u} \cdot 2^k < 1$ (and for binary64 $p = 53$,
   $b = 2^{32}$), abstract robustness over arbitrary $+1$ perturbation patterns, and an explicit
   binary64 overguess witness triggering the negative-trial-remainder correction branch.

## Main declarations

- `Papers.arxiv_2406_07751.bombelli_subtrahend_succ_sub`,
  `Papers.arxiv_2406_07751.int_bombelli_subtrahend_succ_sub`,
  `Papers.arxiv_2406_07751.first_iter_subtrahend_succ_sub`
- `Papers.arxiv_2406_07751.trialRemainder`,
  `Papers.arxiv_2406_07751.trialRemainder_nonneg_iff`,
  `Papers.arxiv_2406_07751.trialRemainder_lt_zero_iff`,
  `Papers.arxiv_2406_07751.trialRemainder_sign_iff_of_le_succ`,
  `Papers.arxiv_2406_07751.trialRemainder_succ_add_correction`,
  `Papers.arxiv_2406_07751.trialRemainder_add_correction_eq_bombelliStep_rem`
- `Papers.arxiv_2406_07751.clampDigit`, `Papers.arxiv_2406_07751.clampDigit_bounds`,
  `Papers.arxiv_2406_07751.guessAndCorrectStep`,
  `Papers.arxiv_2406_07751.guessAndCorrectStep_eq_bombelliStep`,
  `Papers.arxiv_2406_07751.guessAndCorrectStep_of_eq`,
  `Papers.arxiv_2406_07751.guessAndCorrectStep_of_eq_succ`
- `Papers.arxiv_2406_07751.fpFirstBombelliStep`,
  `Papers.arxiv_2406_07751.fpFirstBombelliStep_eq_bombelliInit`,
  `Papers.arxiv_2406_07751.fpBombelliStep`,
  `Papers.arxiv_2406_07751.fpBombelliStep_eq_bombelliStep`,
  `Papers.arxiv_2406_07751.fpBombelliIter`, `Papers.arxiv_2406_07751.fpBombelliSqrt`,
  `Papers.arxiv_2406_07751.fpBombelliIter_eq_bombelliIter`,
  `Papers.arxiv_2406_07751.fpBombelliSqrt_sound`,
  `Papers.arxiv_2406_07751.java_fpBombelliSqrt_sound`
- `Papers.arxiv_2406_07751.perturbedBombelliIter`,
  `Papers.arxiv_2406_07751.perturbedBombelliSqrt`,
  `Papers.arxiv_2406_07751.perturbedBombelliIter_eq_bombelliIter`,
  `Papers.arxiv_2406_07751.perturbedBombelliSqrt_sound`,
  `Papers.arxiv_2406_07751.exists_multiprecision_javaRadix_witness`,
  `Papers.arxiv_2406_07751.exists_java_fpGuessDigit_overguess_witness`

## Source correspondence

- `square_root_algorithm.tex`:
  - Section 5.3, Remainder correction identity (lines 563–573):
    `bombelli_subtrahend_succ_sub`, `int_bombelli_subtrahend_succ_sub`, `trialRemainder`,
    `trialRemainder_lt_zero_iff`, `trialRemainder_sign_iff_of_le_succ`,
    `trialRemainder_succ_add_correction`, `trialRemainder_add_correction_eq_bombelliStep_rem`.
  - Section 6, `BigInt.sqrtAndRemainder` and `computeRemainder` (lines 634–786):
    `first_iter_subtrahend_succ_sub`, `clampDigit`, `clampDigit_bounds`, `guessAndCorrectStep`,
    `guessAndCorrectStep_eq_bombelliStep`, `fpFirstBombelliStep`,
    `fpFirstBombelliStep_eq_bombelliInit`, `fpBombelliStep`, `fpBombelliStep_eq_bombelliStep`,
    `fpBombelliIter`, `fpBombelliSqrt`, `fpBombelliSqrt_sound`, `java_fpBombelliSqrt_sound`,
    `perturbedBombelliSqrt_sound`, `exists_multiprecision_javaRadix_witness`,
    `exists_java_fpGuessDigit_overguess_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_07751

open FloatingPoint

private lemma four_le_of_twenty_three_prec {p b : ℕ} (hb : 2 ≤ b)
    (hprec : 23 * unitRoundoff p * (b : ℝ) < 1) : 4 ≤ p := by
  have hu_pos : 0 < unitRoundoff p := unitRoundoff_pos p
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h46 : 46 * unitRoundoff p < 1 := by nlinarith
  by_contra hp3
  push Not at hp3
  have h18 : (1 / 8 : ℝ) ≤ unitRoundoff p := by
    rw [unitRoundoff_def]
    calc (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) := by norm_num
      _ ≤ (2 : ℝ) ^ (-(p : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  linarith

/-! ### Section 5.3.3 & Section 6: Remainder correction identity and guess-and-correct algorithm -/

section RemainderCorrectionAndFastBombelli

/-- Remainder correction identity in `ℕ`:
`[2b Y (y + 1) + (y + 1)^2] - [2b Y y + y^2] = 2b Y + 2y + 1`. -/
theorem bombelli_subtrahend_succ_sub (b Y y : ℕ) :
    (2 * b * Y * (y + 1) + (y + 1) ^ 2) - (2 * b * Y * y + y ^ 2) =
      2 * b * Y + 2 * y + 1 := by
  have hring : 2 * b * Y * (y + 1) + (y + 1) ^ 2 =
      (2 * b * Y * y + y ^ 2) + (2 * b * Y + 2 * y + 1) := by ring
  rw [hring, Nat.add_sub_cancel_left]

/-- Remainder correction identity in `ℤ`:
`(2b Y (y + 1) + (y + 1)^2) - (2b Y y + y^2) = 2b Y + 2y + 1`. -/
theorem int_bombelli_subtrahend_succ_sub (b Y y : ℤ) :
    (2 * b * Y * (y + 1) + (y + 1) ^ 2) - (2 * b * Y * y + y ^ 2) =
      2 * b * Y + 2 * y + 1 := by ring

/-- First-iteration (`Y = 0`) remainder correction identity:
`(y + 1)^2 - y^2 = 2y + 1`. -/
theorem first_iter_subtrahend_succ_sub (y : ℕ) :
    (y + 1) ^ 2 - y ^ 2 = 2 * y + 1 := by
  simpa using bombelli_subtrahend_succ_sub 0 0 y

/-- Signed trial remainder `(R d1 d0)_b - (2b Y yTilde + yTilde^2) ∈ ℤ` computed from a candidate
digit guess `yTilde`. -/
def trialRemainder (b Y R d1 d0 yTilde : ℕ) : ℤ :=
  (appendPair b R d1 d0 : ℤ) - (2 * (b : ℤ) * (Y : ℤ) * (yTilde : ℤ) + (yTilde : ℤ) ^ 2)

theorem trialRemainder_def (b Y R d1 d0 yTilde : ℕ) :
    trialRemainder b Y R d1 d0 yTilde =
      (appendPair b R d1 d0 : ℤ) -
        (2 * (b : ℤ) * (Y : ℤ) * (yTilde : ℤ) + (yTilde : ℤ) ^ 2) := by rfl

/-- The signed trial remainder is nonnegative if and only if
`yTilde ≤ bombelliDigit b Y R d1 d0`. -/
theorem trialRemainder_nonneg_iff (b Y R d1 d0 yTilde : ℕ) :
    0 ≤ trialRemainder b Y R d1 d0 yTilde ↔ yTilde ≤ bombelliDigit b Y R d1 d0 := by
  rw [trialRemainder_def, sub_nonneg, le_bombelliDigit_iff]
  exact_mod_cast Iff.rfl

/-- The signed trial remainder is strictly negative if and only if the digit guess `yTilde` exceeds
the true Bombelli digit `bombelliDigit b Y R d1 d0`. -/
theorem trialRemainder_lt_zero_iff (b Y R d1 d0 yTilde : ℕ) :
    trialRemainder b Y R d1 d0 yTilde < 0 ↔ bombelliDigit b Y R d1 d0 < yTilde := by
  rw [← not_le, trialRemainder_nonneg_iff, not_le]

/-- When the digit guess satisfies `y_i ≤ yTilde ≤ y_i + 1`, the trial remainder is negative if
and only if `yTilde = y_i + 1`, and nonnegative if and only if `yTilde = y_i`. -/
theorem trialRemainder_sign_iff_of_le_succ {b Y R d1 d0 yTilde : ℕ}
    (hlo : bombelliDigit b Y R d1 d0 ≤ yTilde)
    (hhi : yTilde ≤ bombelliDigit b Y R d1 d0 + 1) :
    (trialRemainder b Y R d1 d0 yTilde < 0 ↔ yTilde = bombelliDigit b Y R d1 d0 + 1) ∧
      (0 ≤ trialRemainder b Y R d1 d0 yTilde ↔ yTilde = bombelliDigit b Y R d1 d0) := by
  rw [trialRemainder_lt_zero_iff, trialRemainder_nonneg_iff]
  omega

/-- Adding the correction `2b Y + 2y + 1` to the negative trial remainder at `yTilde = y + 1`
recovers the trial remainder at `y`:
`trialRemainder b Y R d1 d0 (y + 1) + (2b Y + 2y + 1) = trialRemainder b Y R d1 d0 y`. -/
theorem trialRemainder_succ_add_correction (b Y R d1 d0 y : ℕ) :
    trialRemainder b Y R d1 d0 (y + 1) + (2 * (b : ℤ) * (Y : ℤ) + 2 * (y : ℤ) + 1) =
      trialRemainder b Y R d1 d0 y := by
  rw [trialRemainder_def, trialRemainder_def]
  push_cast
  ring

/-- When `yTilde = bombelliDigit b Y R d1 d0 + 1`, adding `2b Y + 2(yTilde - 1) + 1` to the
negative trial remainder yields the exact Bombelli remainder `(bombelliStep b Y R d1 d0).2`. -/
theorem trialRemainder_add_correction_eq_bombelliStep_rem {b Y R d1 d0 yTilde : ℕ}
    (hyT : yTilde = bombelliDigit b Y R d1 d0 + 1) :
    trialRemainder b Y R d1 d0 yTilde +
        (2 * (b : ℤ) * (Y : ℤ) + 2 * ((yTilde - 1 : ℕ) : ℤ) + 1) =
      ((bombelliStep b Y R d1 d0).2 : ℤ) := by
  have hsub : yTilde - 1 = bombelliDigit b Y R d1 d0 := by omega
  rw [hsub, hyT, trialRemainder_succ_add_correction, trialRemainder_def, bombelliStep_def]
  dsimp only
  rw [Int.ofNat_sub (bombelliDigit_spec_le b Y R d1 d0)]
  push_cast
  ring

/-- Overflow clamp `if (digit == b) digit--` from `BigInt.sqrtAndRemainder`:
clamps any digit guess `yTilde ≥ b` down to `b - 1`. -/
def clampDigit (b yTilde : ℕ) : ℕ :=
  min yTilde (b - 1)

theorem clampDigit_def (b yTilde : ℕ) : clampDigit b yTilde = min yTilde (b - 1) := by rfl

/-- If the true digit satisfies `y < b` and `y ≤ yTilde ≤ y + 1`, then `clampDigit b yTilde` still
satisfies `y ≤ clampDigit b yTilde ≤ y + 1` and `clampDigit b yTilde < b`. -/
theorem clampDigit_bounds {b y yTilde : ℕ} (hy : y < b) (hlo : y ≤ yTilde) (hhi : yTilde ≤ y + 1) :
    y ≤ clampDigit b yTilde ∧ clampDigit b yTilde ≤ y + 1 ∧ clampDigit b yTilde < b := by
  rw [clampDigit_def]
  omega

/-- Single iteration of the fast guess-and-correct Bombelli algorithm: given `(Y_{i+1}, R_{i+1})`,
the next two digits `(d1, d0)`, and an initial digit guess `yTilde`, evaluates the trial remainder
and, if it is negative, decrements the digit by `1` and adds `2b Y_{i+1} + 2(yTilde - 1) + 1`. -/
def guessAndCorrectStep (b Y R d1 d0 yTilde : ℕ) : ℕ × ℕ :=
  let tr := trialRemainder b Y R d1 d0 yTilde
  if tr < 0 then
    let y := yTilde - 1
    let r := (tr + (2 * (b : ℤ) * (Y : ℤ) + 2 * (y : ℤ) + 1)).toNat
    (b * Y + y, r)
  else
    (b * Y + yTilde, tr.toNat)

theorem guessAndCorrectStep_def (b Y R d1 d0 yTilde : ℕ) :
    guessAndCorrectStep b Y R d1 d0 yTilde =
      let tr := trialRemainder b Y R d1 d0 yTilde
      if tr < 0 then
        let y := yTilde - 1
        let r := (tr + (2 * (b : ℤ) * (Y : ℤ) + 2 * (y : ℤ) + 1)).toNat
        (b * Y + y, r)
      else
        (b * Y + yTilde, tr.toNat) := by rfl

/-- **Exact Equivalence of Guess-and-Correct Step and Bombelli Step**:
Whenever the digit guess `yTilde` satisfies `y_i ≤ yTilde ≤ y_i + 1` (where
`y_i = bombelliDigit b Y R d1 d0`), `guessAndCorrectStep b Y R d1 d0 yTilde` produces the exact
same `(Y_i, R_i)` as `bombelliStep b Y R d1 d0`. -/
theorem guessAndCorrectStep_eq_bombelliStep {b Y R d1 d0 yTilde : ℕ}
    (hlo : bombelliDigit b Y R d1 d0 ≤ yTilde)
    (hhi : yTilde ≤ bombelliDigit b Y R d1 d0 + 1) :
    guessAndCorrectStep b Y R d1 d0 yTilde = bombelliStep b Y R d1 d0 := by
  have hsign := trialRemainder_sign_iff_of_le_succ hlo hhi
  rw [guessAndCorrectStep_def]
  dsimp only
  split_ifs with hneg
  · have hyT : yTilde = bombelliDigit b Y R d1 d0 + 1 := hsign.1.mp hneg
    have hrem := trialRemainder_add_correction_eq_bombelliStep_rem hyT
    have hy : yTilde - 1 = bombelliDigit b Y R d1 d0 := by omega
    rw [hrem, Int.toNat_natCast, bombelliStep_def, hy]
  · push Not at hneg
    have hyT : yTilde = bombelliDigit b Y R d1 d0 := hsign.2.mp hneg
    subst hyT
    set y := bombelliDigit b Y R d1 d0
    have hle : 2 * b * Y * y + y ^ 2 ≤ appendPair b R d1 d0 :=
      bombelliDigit_spec_le b Y R d1 d0
    have htr : trialRemainder b Y R d1 d0 y =
        ((appendPair b R d1 d0 - (2 * b * Y * y + y ^ 2) : ℕ) : ℤ) := by
      rw [trialRemainder_def]
      push_cast [hle]
      ring
    rw [htr, Int.toNat_natCast, bombelliStep_def]

/-- When the digit guess is exact (`yTilde = bombelliDigit b Y R d1 d0`), `guessAndCorrectStep`
takes the nonnegative branch and returns `bombelliStep b Y R d1 d0`. -/
@[simp, grind =] theorem guessAndCorrectStep_of_eq (b Y R d1 d0 : ℕ) :
    guessAndCorrectStep b Y R d1 d0 (bombelliDigit b Y R d1 d0) =
      bombelliStep b Y R d1 d0 :=
  guessAndCorrectStep_eq_bombelliStep le_rfl (Nat.le_succ _)

/-- When the digit guess is over-estimated by `1` (`yTilde = bombelliDigit b Y R d1 d0 + 1`),
`guessAndCorrectStep` takes the negative trial-remainder correction branch and returns
`bombelliStep b Y R d1 d0`. -/
@[simp, grind =] theorem guessAndCorrectStep_of_eq_succ (b Y R d1 d0 : ℕ) :
    guessAndCorrectStep b Y R d1 d0 (bombelliDigit b Y R d1 d0 + 1) =
      bombelliStep b Y R d1 d0 :=
  guessAndCorrectStep_eq_bombelliStep (Nat.le_succ _) le_rfl

/-- Concrete floating-point first-iteration step (`BigInt.sqrtAndRemainder`, lines 646–668)
using `fpFirstGuessDigit p b d1 d0` clamped to `b - 1`. -/
noncomputable def fpFirstBombelliStep (p b d1 d0 : ℕ) : ℕ × ℕ :=
  guessAndCorrectStep b 0 0 d1 d0 (clampDigit b (fpFirstGuessDigit p b d1 d0))

theorem fpFirstBombelliStep_def (p b d1 d0 : ℕ) :
    fpFirstBombelliStep p b d1 d0 =
      guessAndCorrectStep b 0 0 d1 d0 (clampDigit b (fpFirstGuessDigit p b d1 d0)) := by rfl

/-- Unconditional equivalence of `fpFirstBombelliStep p b d1 d0` and `bombelliInit b d1 d0`
whenever `4 ≤ p`, `d1 < b`, `d0 < b`, and `6 * unitRoundoff p * b < 1`. -/
theorem fpFirstBombelliStep_eq_bombelliInit {p b d1 d0 : ℕ} (hp : 4 ≤ p)
    (hd1 : d1 < b) (hd0 : d0 < b) (hprec : 6 * unitRoundoff p * (b : ℝ) < 1) :
    fpFirstBombelliStep p b d1 d0 = bombelliInit b d1 d0 := by
  have hy_lt : bombelliDigit b 0 0 d1 d0 < b := by
    have hinit := bombelli_init_invariant hd1 hd0
    simpa [bombelliInit_def, bombelliFirstDigit_eq_bombelliDigit] using hinit.2.2.1
  have hdisc := fpFirstGuessDigit_eq_or_eq_succ hp hd1 hd0 hprec
  rw [bombelliFirstDigit_eq_bombelliDigit] at hdisc
  have hlo : bombelliDigit b 0 0 d1 d0 ≤ fpFirstGuessDigit p b d1 d0 := by
    rcases hdisc with heq | hsucc <;> omega
  have hhi : fpFirstGuessDigit p b d1 d0 ≤ bombelliDigit b 0 0 d1 d0 + 1 := by
    rcases hdisc with heq | hsucc <;> omega
  obtain ⟨hcl_lo, hcl_hi, _⟩ := clampDigit_bounds hy_lt hlo hhi
  rw [fpFirstBombelliStep_def, guessAndCorrectStep_eq_bombelliStep hcl_lo hcl_hi,
    ← bombelliInit_eq_bombelliStep]

/-- Concrete floating-point guess-and-correct step using `fpGuessDigit p b Y R d1 d0` clamped to
`b - 1` (as in `BigInt.sqrtAndRemainder`). -/
noncomputable def fpBombelliStep (p b Y R d1 d0 : ℕ) : ℕ × ℕ :=
  guessAndCorrectStep b Y R d1 d0 (clampDigit b (fpGuessDigit p b Y R d1 d0))

theorem fpBombelliStep_def (p b Y R d1 d0 : ℕ) :
    fpBombelliStep p b Y R d1 d0 =
      guessAndCorrectStep b Y R d1 d0 (clampDigit b (fpGuessDigit p b Y R d1 d0)) := by rfl

/-- **Unconditional Single-Step Floating-Point Guess-and-Correct Equivalence**:
For any power-of-two radix `2 ^ k` (`1 ≤ k`), valid digits `d1, d0 < 2 ^ k`, loop invariants
`Y ^ 2 ≤ P < (Y + 1) ^ 2` and `R = P - Y ^ 2`, and precision bound
`23 * unitRoundoff p * 2 ^ k < 1`, `fpBombelliStep p (2 ^ k) Y R d1 d0` coincides unconditionally
with `bombelliStep (2 ^ k) Y R d1 d0`. -/
theorem fpBombelliStep_eq_bombelliStep {p k Y R P d1 d0 : ℕ} (hk : 1 ≤ k)
    (hd1 : d1 < 2 ^ k) (hd0 : d0 < 2 ^ k)
    (hinv1 : Y ^ 2 ≤ P ∧ P < (Y + 1) ^ 2) (hinv2 : R = P - Y ^ 2)
    (hprec : 23 * unitRoundoff p * ((2 ^ k : ℕ) : ℝ) < 1) :
    fpBombelliStep p (2 ^ k) Y R d1 d0 = bombelliStep (2 ^ k) Y R d1 d0 := by
  have hquot_lt : exactDigitQuot (2 ^ k) Y (appendPair (2 ^ k) R d1 d0) < ((2 ^ k : ℕ) : ℝ) :=
    exactDigitQuot_lt_base hd1 hd0 hinv1 hinv2
  have hdisc := fpGuessDigit_eq_or_eq_succ hk hquot_lt hprec
  have hlo : bombelliDigit (2 ^ k) Y R d1 d0 ≤ fpGuessDigit p (2 ^ k) Y R d1 d0 := by
    rcases hdisc with heq | hsucc <;> omega
  have hhi : fpGuessDigit p (2 ^ k) Y R d1 d0 ≤ bombelliDigit (2 ^ k) Y R d1 d0 + 1 := by
    rcases hdisc with heq | hsucc <;> omega
  have hy_lt : bombelliDigit (2 ^ k) Y R d1 d0 < 2 ^ k :=
    (bombelli_step_invariant hd1 hd0 hinv1 hinv2 rfl).2.1
  obtain ⟨hcl_lo, hcl_hi, _⟩ := clampDigit_bounds hy_lt hlo hhi
  rw [fpBombelliStep_def]
  exact guessAndCorrectStep_eq_bombelliStep hcl_lo hcl_hi

/-- Full `n`-step floating-point guess-and-correct loop (`BigInt.sqrtAndRemainder` combined with
Equation (10)): runs `fpFirstBombelliStep` at the most significant block `i = n - 1` and
`fpBombelliStep` at every subsequent iteration `i < n - 1`. -/
noncomputable def fpBombelliIter (p b n : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ × ℕ :=
  if n ≤ i then (0, 0)
  else if i + 1 = n then
    fpFirstBombelliStep p b (x (2 * i + 1)) (x (2 * i))
  else
    let prev := fpBombelliIter p b n x (i + 1)
    fpBombelliStep p b prev.1 prev.2 (x (2 * i + 1)) (x (2 * i))
termination_by n - i
decreasing_by omega

theorem fpBombelliIter_of_le (p b : ℕ) {n i : ℕ} (x : ℕ → ℕ) (h : n ≤ i) :
    fpBombelliIter p b n x i = (0, 0) := by
  rw [fpBombelliIter, ite_eq_left h]

theorem fpBombelliIter_pred (p b : ℕ) {n : ℕ} (x : ℕ → ℕ) (hn : 1 ≤ n) :
    fpBombelliIter p b n x (n - 1) =
      fpFirstBombelliStep p b (x (2 * n - 1)) (x (2 * n - 2)) := by
  rw [fpBombelliIter, ite_eq_right (by omega : ¬ n ≤ n - 1),
    ite_eq_left (by omega : n - 1 + 1 = n),
    show 2 * (n - 1) + 1 = 2 * n - 1 by omega,
    show 2 * (n - 1) = 2 * n - 2 by omega]

theorem fpBombelliIter_of_lt_pred (p b : ℕ) {n i : ℕ} (x : ℕ → ℕ) (hi : i + 1 < n) :
    fpBombelliIter p b n x i =
      fpBombelliStep p b (fpBombelliIter p b n x (i + 1)).1
        (fpBombelliIter p b n x (i + 1)).2 (x (2 * i + 1)) (x (2 * i)) := by
  rw [fpBombelliIter, ite_eq_right (by omega : ¬ n ≤ i),
    ite_eq_right (by omega : ¬ i + 1 = n)]

/-- Complete concrete floating-point guess-and-correct square-root algorithm (`fpBombelliSqrt`). -/
noncomputable def fpBombelliSqrt (p b n : ℕ) (x : ℕ → ℕ) : ℕ × ℕ :=
  if radixPrefix b n x 0 = 0 then (0, 0)
  else fpBombelliIter p b n x 0

theorem fpBombelliSqrt_def (p b n : ℕ) (x : ℕ → ℕ) :
    fpBombelliSqrt p b n x =
      if radixPrefix b n x 0 = 0 then (0, 0) else fpBombelliIter p b n x 0 := by rfl

/-- At every iteration `i`, the genuine floating-point loop `fpBombelliIter p (2 ^ k) n x i`
produces the exact same state `(Y_i, R_i)` as `bombelliIter (2 ^ k) n x i` whenever `1 ≤ k`,
`∀ j < 2 * n, x j < 2 ^ k`, and `23 * unitRoundoff p * 2 ^ k < 1`. -/
theorem fpBombelliIter_eq_bombelliIter {p k n : ℕ} {x : ℕ → ℕ} (hk : 1 ≤ k)
    (hx : ∀ j < 2 * n, x j < 2 ^ k)
    (hprec : 23 * unitRoundoff p * ((2 ^ k : ℕ) : ℝ) < 1) (i : ℕ) :
    fpBombelliIter p (2 ^ k) n x i = bombelliIter (2 ^ k) n x i := by
  have hb2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  by_cases hge : n ≤ i
  · rw [fpBombelliIter_of_le p (2 ^ k) x hge, bombelliIter_of_le (2 ^ k) x hge]
  · by_cases htop : i + 1 = n
    · have hn : 1 ≤ n := by omega
      have hieq : i = n - 1 := by omega
      subst hieq
      have hp4 : 4 ≤ p := four_le_of_twenty_three_prec hb2 hprec
      have hprec6 : 6 * unitRoundoff p * ((2 ^ k : ℕ) : ℝ) < 1 := by
        have hnn : 0 ≤ unitRoundoff p * ((2 ^ k : ℕ) : ℝ) := by positivity [unitRoundoff_pos p]
        linarith
      rw [fpBombelliIter_pred p (2 ^ k) x hn, bombelliIter_pred (2 ^ k) x hn]
      exact fpFirstBombelliStep_eq_bombelliInit hp4
        (hx (2 * n - 1) (by omega)) (hx (2 * n - 2) (by omega)) hprec6
    · have hi_lt : i + 1 < n := by omega
      have ih := fpBombelliIter_eq_bombelliIter hk hx hprec (i + 1)
      have hinv := bombelli_invariant_at hx (i + 1)
      rw [fpBombelliIter_of_lt_pred p (2 ^ k) x hi_lt,
        bombelliIter_of_lt (2 ^ k) x (by omega : i < n), ih]
      exact fpBombelliStep_eq_bombelliStep hk (hx (2 * i + 1) (by omega))
        (hx (2 * i) (by omega)) hinv.1 hinv.2 hprec
termination_by n - i
decreasing_by omega

/-- **End-to-End Soundness of the Floating-Point Guess-and-Correct Algorithm**:
For any power-of-two radix `b = 2 ^ k` (`1 ≤ k`), any `2n`-place base-`b` integer
`X = (x_{2n-1} ... x_0)_b` with `x j < b`, and any floating-point precision `p` satisfying
`23 * unitRoundoff p * b < 1`, `fpBombelliSqrt p b n x` returns `(⌊√X⌋, X - ⌊√X⌋ ^ 2)` and matches
`bombelliSqrt b n x` identically. -/
theorem fpBombelliSqrt_sound {p k n : ℕ} {x : ℕ → ℕ} (hk : 1 ≤ k)
    (hx : ∀ j < 2 * n, x j < 2 ^ k)
    (hprec : 23 * unitRoundoff p * ((2 ^ k : ℕ) : ℝ) < 1) :
    let b := 2 ^ k
    let X := radixPrefix b n x 0
    let YR := fpBombelliSqrt p b n x
    YR = bombelliSqrt b n x ∧
      (YR.1 ^ 2 ≤ X ∧ X < (YR.1 + 1) ^ 2) ∧
      YR.1 = Nat.sqrt X ∧
      YR.2 = X - YR.1 ^ 2 ∧
      YR.2 = sqrtRemainder X ∧
      YR.2 < b ^ (n + 1) ∧
      YR.2 ≤ 2 * YR.1 ∧
      (Nat.digits b YR.2).length ≤ n + 1 := by
  have hb2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have heq : fpBombelliSqrt p (2 ^ k) n x = bombelliSqrt (2 ^ k) n x := by
    rw [fpBombelliSqrt_def, bombelliSqrt_def,
      fpBombelliIter_eq_bombelliIter hk hx hprec 0]
  have hsound := bombelliSqrt_sound hb2 hx
  dsimp only at hsound ⊢
  rw [heq]
  exact ⟨rfl, hsound.1, hsound.2.1, hsound.2.2.1, hsound.2.2.2.1,
    hsound.2.2.2.2.2.2.1, hsound.2.2.2.2.2.2.2.1, hsound.2.2.2.2.2.2.2.2⟩

/-- **Unconditional Java Binary64 Soundness Theorem**:
With `p = binary64Precision = 53` and `b = javaRadix = 2 ^ 32`, `fpBombelliSqrt` computes the
exact integer square root and remainder `(Nat.sqrt X, sqrtRemainder X)` for every valid `2n`-word
input `x`. -/
theorem java_fpBombelliSqrt_sound {n : ℕ} {x : ℕ → ℕ}
    (hx : ∀ j < 2 * n, x j < javaRadix) :
    let X := radixPrefix javaRadix n x 0
    let YR := fpBombelliSqrt binary64Precision javaRadix n x
    YR = bombelliSqrt javaRadix n x ∧
      (YR.1 ^ 2 ≤ X ∧ X < (YR.1 + 1) ^ 2) ∧
      YR.1 = Nat.sqrt X ∧
      YR.2 = X - YR.1 ^ 2 ∧
      YR.2 = sqrtRemainder X ∧
      YR.2 < javaRadix ^ (n + 1) ∧
      YR.2 ≤ 2 * YR.1 ∧
      (Nat.digits javaRadix YR.2).length ≤ n + 1 := by
  have hprec : 23 * unitRoundoff binary64Precision * (javaRadix : ℝ) < 1 := by
    rw [← javaDigitAbsErrorBound_def]
    exact javaDigitAbsErrorBound_bounds.2.2
  rw [javaRadix_def] at hx hprec ⊢
  exact fpBombelliSqrt_sound (by omega : 1 ≤ 32) hx hprec

/-- Abstract `n`-step guess-and-correct loop under an arbitrary per-step rounding-up pattern
`over : ℕ → Bool` (where at iteration `i`, the candidate digit guess is `y_i + 1` if
`over i = true` and `y_i` if `over i = false`, clamped at `b - 1`). -/
noncomputable def perturbedBombelliIter (b n : ℕ) (x : ℕ → ℕ)
    (over : ℕ → Bool) (i : ℕ) : ℕ × ℕ :=
  if n ≤ i then (0, 0)
  else
    let prev := perturbedBombelliIter b n x over (i + 1)
    let d1 := x (2 * i + 1)
    let d0 := x (2 * i)
    let yExact := bombelliDigit b prev.1 prev.2 d1 d0
    let yGuess := if over i then yExact + 1 else yExact
    guessAndCorrectStep b prev.1 prev.2 d1 d0 (clampDigit b yGuess)
termination_by n - i
decreasing_by omega

theorem perturbedBombelliIter_of_le (b : ℕ) {n i : ℕ} (x : ℕ → ℕ)
    (over : ℕ → Bool) (h : n ≤ i) :
    perturbedBombelliIter b n x over i = (0, 0) := by
  rw [perturbedBombelliIter, ite_eq_left h]

theorem perturbedBombelliIter_of_lt (b : ℕ) {n i : ℕ} (x : ℕ → ℕ)
    (over : ℕ → Bool) (hi : i < n) :
    perturbedBombelliIter b n x over i =
      let prev := perturbedBombelliIter b n x over (i + 1)
      let d1 := x (2 * i + 1)
      let d0 := x (2 * i)
      let yExact := bombelliDigit b prev.1 prev.2 d1 d0
      let yGuess := if over i then yExact + 1 else yExact
      guessAndCorrectStep b prev.1 prev.2 d1 d0 (clampDigit b yGuess) := by
  rw [perturbedBombelliIter, ite_eq_right (by omega)]

/-- Complete abstract guess-and-correct square-root algorithm under an arbitrary per-step `+1`
rounding pattern `over : ℕ → Bool`. -/
noncomputable def perturbedBombelliSqrt (b n : ℕ) (x : ℕ → ℕ)
    (over : ℕ → Bool) : ℕ × ℕ :=
  if radixPrefix b n x 0 = 0 then (0, 0)
  else perturbedBombelliIter b n x over 0

theorem perturbedBombelliSqrt_def (b n : ℕ) (x : ℕ → ℕ) (over : ℕ → Bool) :
    perturbedBombelliSqrt b n x over =
      if radixPrefix b n x 0 = 0 then (0, 0)
      else perturbedBombelliIter b n x over 0 := by rfl

/-- At every iteration `i`, `perturbedBombelliIter b n x over i` agrees with the exact
`bombelliIter b n x i` regardless of which iterations experience a `+1` rounding error. -/
theorem perturbedBombelliIter_eq_bombelliIter {b n : ℕ} {x : ℕ → ℕ}
    (hx : ∀ j < 2 * n, x j < b) (over : ℕ → Bool) (i : ℕ) :
    perturbedBombelliIter b n x over i = bombelliIter b n x i := by
  by_cases hge : n ≤ i
  · rw [perturbedBombelliIter_of_le b x over hge, bombelliIter_of_le b x hge]
  · push Not at hge
    have ih := perturbedBombelliIter_eq_bombelliIter hx over (i + 1)
    rw [perturbedBombelliIter_of_lt b x over hge, bombelliIter_of_lt b x hge, ih]
    dsimp only
    set yExact := bombelliDigit b (bombelliIter b n x (i + 1)).1
      (bombelliIter b n x (i + 1)).2 (x (2 * i + 1)) (x (2 * i))
    have hy_lt : yExact < b := by
      simpa [yExact, bombelliRootDigit_def] using bombelliRootDigit_lt_base hx hge
    have hlo : yExact ≤ if over i then yExact + 1 else yExact := by
      cases over i <;> simp
    have hhi : (if over i then yExact + 1 else yExact) ≤ yExact + 1 := by
      cases over i <;> simp
    obtain ⟨hcl_lo, hcl_hi, _⟩ := clampDigit_bounds hy_lt hlo hhi
    exact guessAndCorrectStep_eq_bombelliStep hcl_lo hcl_hi
termination_by n - i
decreasing_by omega

/-- **Unconditional Robustness of the Guess-and-Correct Pattern**:
For any radix `b ≥ 2`, any `2n`-place base-`b` integer `X = (x_{2n-1} ... x_0)_b`, and any
pattern `over : ℕ → Bool` of per-digit `+1` over-guesses, `perturbedBombelliSqrt b n x over`
coincides with `bombelliSqrt b n x` and returns `(⌊√X⌋, X - ⌊√X⌋ ^ 2)`. -/
theorem perturbedBombelliSqrt_sound {b n : ℕ} {x : ℕ → ℕ} (hb : 2 ≤ b)
    (hx : ∀ j < 2 * n, x j < b) (over : ℕ → Bool) :
    let X := radixPrefix b n x 0
    let YR := perturbedBombelliSqrt b n x over
    YR = bombelliSqrt b n x ∧
      (YR.1 ^ 2 ≤ X ∧ X < (YR.1 + 1) ^ 2) ∧
      YR.1 = Nat.sqrt X ∧
      YR.2 = X - YR.1 ^ 2 ∧
      YR.2 = sqrtRemainder X ∧
      YR.2 < b ^ (n + 1) ∧
      YR.2 ≤ 2 * YR.1 ∧
      (Nat.digits b YR.2).length ≤ n + 1 := by
  have heq : perturbedBombelliSqrt b n x over = bombelliSqrt b n x := by
    rw [perturbedBombelliSqrt_def, bombelliSqrt_def,
      perturbedBombelliIter_eq_bombelliIter hx over 0]
  have hsound := bombelliSqrt_sound hb hx
  dsimp only at hsound ⊢
  rw [heq]
  exact ⟨rfl, hsound.1, hsound.2.1, hsound.2.2.1, hsound.2.2.2.1,
    hsound.2.2.2.2.2.2.1, hsound.2.2.2.2.2.2.2.1, hsound.2.2.2.2.2.2.2.2⟩

/-- Concrete multi-word intended-domain witness at the Java implementation parameters
`b = javaRadix = 2 ^ 32` and `p = binary64Precision = 53` with `n = 2` (a 4-word / 128-bit
multiprecision integer `X > 0`): `fpBombelliSqrt` agrees with `bombelliSqrt`, satisfies all
output invariants, and `bombelliDigit ≤ fpGuessDigit` holds. -/
theorem exists_multiprecision_javaRadix_witness :
    ∃ (x : ℕ → ℕ),
      (∀ j < 2 * 2, x j < javaRadix) ∧
      0 < radixPrefix javaRadix 2 x 0 ∧
      fpBombelliSqrt binary64Precision javaRadix 2 x = bombelliSqrt javaRadix 2 x ∧
      (fpBombelliSqrt binary64Precision javaRadix 2 x).1 =
        Nat.sqrt (radixPrefix javaRadix 2 x 0) ∧
      (fpBombelliSqrt binary64Precision javaRadix 2 x).2 =
        sqrtRemainder (radixPrefix javaRadix 2 x 0) ∧
      bombelliDigit javaRadix 1 0 (x 1) (x 0) ≤
        fpGuessDigit binary64Precision javaRadix 1 0 (x 1) (x 0) := by
  refine ⟨fun _ ↦ 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j _
    rw [javaRadix_def]
    norm_num
  · rw [radixPrefix_def, javaRadix_def]
    simp only [Nat.sub_zero, Nat.mul_zero, List.range_succ, List.range_zero, List.map_nil,
      List.map_cons, List.nil_append, List.cons_append, Nat.ofDigits_cons, Nat.ofDigits_nil]
    norm_num
  · exact (java_fpBombelliSqrt_sound (fun _ _ ↦ by rw [javaRadix_def]; norm_num)).1
  · exact (java_fpBombelliSqrt_sound (fun _ _ ↦ by rw [javaRadix_def]; norm_num)).2.2.1
  · exact (java_fpBombelliSqrt_sound (fun _ _ ↦ by rw [javaRadix_def]; norm_num)).2.2.2.2.1
  · rw [javaRadix_def]
    exact bombelliDigit_le_fpGuessDigit_two_pow
      (by rw [binary64Precision_def]; omega) 32 1 0 1 1

private lemma java_overguess_witness_vals :
    bombelliDigit javaRadix (2 ^ 25) 0 (2 ^ 26) 0 = 0 ∧
      fpGuessDigit binary64Precision javaRadix (2 ^ 25) 0 (2 ^ 26) 0 = 1 := by
  have hp1 : 1 ≤ binary64Precision := by rw [binary64Precision_def]; omega
  have hb_pos : 0 < javaRadix := by rw [javaRadix_def]; positivity
  set W : ℕ := appendPair javaRadix 0 (2 ^ 26) 0
  have hW : W = 2 ^ 58 := by
    rw [show W = appendPair javaRadix 0 (2 ^ 26) 0 from rfl, appendPair_def, javaRadix_def]
    norm_num
  have hdig0 : bombelliDigit javaRadix (2 ^ 25) 0 (2 ^ 26) 0 = 0 := by
    symm
    rw [eq_bombelliDigit_iff, appendPair_def, javaRadix_def]
    norm_num
  have hys_le : fpYShifted binary64Precision javaRadix (2 ^ 25) ≤
      ((javaRadix * 2 ^ 25 : ℕ) : ℝ) := by
    rw [javaRadix_def]
    exact fpYShifted_two_pow_le hp1 32 (2 ^ 25)
  obtain ⟨hyssqr_nn, _, hrad_pos, _, hfpsqrt_pos, _, hden_pos, _, _⟩ :=
    fpDen_and_fpNum_bounds hp1 hb_pos hys_le (Or.inl (by positivity : 0 < 2 ^ 25)) (W := W)
  have hys : fpYShifted binary64Precision javaRadix (2 ^ 25) = (2 : ℝ) ^ 57 - 16 := by
    have h25 : ((2 ^ 25 : ℕ) : ℝ) = (2 : ℝ) ^ (25 : ℤ) := by norm_num
    rw [javaRadix_def, fpYShifted_two_pow hp1 32 (2 ^ 25), h25, rnBinade_zpow_two hp1 25]
    have hpos25 : (0 : ℝ) < (2 : ℝ) ^ (25 : ℤ) := by positivity
    rw [nextDownBinade_of_pos binary64Precision hpos25, binadeExponent_zpow_two, ite_eq_left rfl,
      binadeUlp_of_ne_zero binary64Precision hpos25.ne', binadeExponent_zpow_two,
      binary64Precision_def]
    norm_num
  have hyssqr : fpYShiftedSqr binary64Precision javaRadix (2 ^ 25) ≤
      ((2 : ℝ) ^ 57 - 16) ^ 2 := by
    rw [fpYShiftedSqr_def, rnMul_def, hys, ← sq]
    exact nextDownBinade_rnBinade_le hp1 (sq_nonneg _)
  have hrad : fpRad binary64Precision javaRadix (2 ^ 25) W < (2 : ℝ) ^ 114 := by
    rw [fpRad_def, rnAdd_def]
    have hsum_nn : 0 ≤ fpYShiftedSqr binary64Precision javaRadix (2 ^ 25) +
        rdBinade binary64Precision (W : ℝ) :=
      add_nonneg hyssqr_nn (rdBinade_nonneg hp1 (Nat.cast_nonneg W))
    have h1 := nextDownBinade_rnBinade_le hp1 hsum_nn
    have hrd_le : rdBinade binary64Precision (W : ℝ) ≤ (W : ℝ) :=
      rdBinade_le_self binary64Precision (W : ℝ)
    have hWr : (W : ℝ) = (2 : ℝ) ^ 58 := by exact_mod_cast hW
    have hcmp : ((2 : ℝ) ^ 57 - 16) ^ 2 + (2 : ℝ) ^ 58 < (2 : ℝ) ^ 114 := by norm_num
    linarith
  have hfpsqrt : fpSqrtRad binary64Precision javaRadix (2 ^ 25) W < (2 : ℝ) ^ 57 := by
    rw [fpSqrtRad_def, rnSqrt_def]
    have h1 := nextDownBinade_rnBinade_le hp1
      (Real.sqrt_nonneg (fpRad binary64Precision javaRadix (2 ^ 25) W))
    have h2 : Real.sqrt (fpRad binary64Precision javaRadix (2 ^ 25) W) <
        Real.sqrt ((2 : ℝ) ^ 114) := Real.sqrt_lt_sqrt hrad_pos.le hrad
    have hsq : Real.sqrt ((2 : ℝ) ^ 114) = (2 : ℝ) ^ 57 := by
      rw [show (2 : ℝ) ^ (114 : ℕ) = ((2 : ℝ) ^ 57) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    linarith
  have hden_lt : fpDen binary64Precision javaRadix (2 ^ 25) W < (2 : ℝ) ^ 58 := by
    rw [fpDen_def, rnAdd_def]
    have h1 := nextDownBinade_rnBinade_le hp1
      (add_nonneg hfpsqrt_pos.le (fpYShifted_nonneg (b := javaRadix) (Y := 2 ^ 25) hp1))
    linarith
  have hnum_ge : (2 : ℝ) ^ 58 ≤ fpNum binary64Precision W := by
    have h1 := le_nextUpBinade_rdBinade hp1 (Nat.cast_nonneg W)
    have hWr : (W : ℝ) = (2 : ℝ) ^ 58 := by exact_mod_cast hW
    rw [fpNum_def]; linarith
  have hdiv_gt : 1 < fpNum binary64Precision W /
      fpDen binary64Precision javaRadix (2 ^ 25) W := by
    rw [one_lt_div hden_pos]; linarith
  have hquot_gt : 1 < fpDigitQuot binary64Precision javaRadix (2 ^ 25) W := by
    rw [fpDigitQuot_def, rnDiv_def]
    exact lt_of_lt_of_le hdiv_gt
      (le_nextUpBinade_rnBinade hp1 (div_nonneg (by linarith) hden_pos.le))
  have hguess_ge1 : 1 ≤ fpGuessDigit binary64Precision javaRadix (2 ^ 25) 0 (2 ^ 26) 0 := by
    rw [fpGuessDigit_def]
    exact Nat.le_floor (by exact_mod_cast hquot_gt.le)
  have hquot_lt : exactDigitQuot javaRadix (2 ^ 25) W < (javaRadix : ℝ) :=
    exactDigitQuot_lt_base (by rw [javaRadix_def]; norm_num : 2 ^ 26 < javaRadix)
      (by rw [javaRadix_def]; positivity : 0 < javaRadix)
      (by norm_num : (2 ^ 25) ^ 2 ≤ (2 ^ 25) ^ 2 ∧ (2 ^ 25) ^ 2 < (2 ^ 25 + 1) ^ 2)
      (by norm_num : 0 = (2 ^ 25) ^ 2 - (2 ^ 25) ^ 2)
  have hdisc := java_fpGuessDigit_eq_or_eq_succ hquot_lt
  rw [hdig0] at hdisc
  exact ⟨hdig0, by omega⟩

/-- **Non-Vacuity Witness Exercising the Binary64 `+1` Overguess & Remainder Correction Branch**:
At the Java binary64 parameters (`p = binary64Precision = 53`, `b = javaRadix = 2 ^ 32`) with
partial root `Y = 2 ^ 25`, partial remainder `R = 0`, and digit pair `(d1, d0) = (2 ^ 26, 0)`:
the exact Bombelli digit is `0`, whereas the Equation (10) floating-point guess strictly
overestimates it to `fpGuessDigit = 1 = bombelliDigit + 1`, producing negative trial remainder
`trialRemainder = -1 < 0` which `fpBombelliStep` corrects back to `bombelliStep`. -/
theorem exists_java_fpGuessDigit_overguess_witness :
    ∃ (Y R d1 d0 : ℕ),
      d1 < javaRadix ∧ d0 < javaRadix ∧ 0 < Y ∧
      bombelliDigit javaRadix Y R d1 d0 = 0 ∧
      fpGuessDigit binary64Precision javaRadix Y R d1 d0 =
        bombelliDigit javaRadix Y R d1 d0 + 1 ∧
      trialRemainder javaRadix Y R d1 d0
        (fpGuessDigit binary64Precision javaRadix Y R d1 d0) < 0 ∧
      fpBombelliStep binary64Precision javaRadix Y R d1 d0 =
        bombelliStep javaRadix Y R d1 d0 := by
  obtain ⟨hdig0, hguess1⟩ := java_overguess_witness_vals
  have hprec : 23 * unitRoundoff binary64Precision * (javaRadix : ℝ) < 1 := by
    rw [← javaDigitAbsErrorBound_def]
    exact javaDigitAbsErrorBound_bounds.2.2
  refine ⟨2 ^ 25, 0, 2 ^ 26, 0, ?_, ?_, by positivity, hdig0, ?_, ?_, ?_⟩
  · rw [javaRadix_def]; norm_num
  · rw [javaRadix_def]; norm_num
  · omega
  · rw [trialRemainder_lt_zero_iff]; omega
  · rw [javaRadix_def] at hprec ⊢
    exact fpBombelliStep_eq_bombelliStep (by omega : 1 ≤ 32) (by norm_num : 2 ^ 26 < 2 ^ 32)
      (by positivity : 0 < 2 ^ 32)
      (by norm_num : (2 ^ 25) ^ 2 ≤ (2 ^ 25) ^ 2 ∧ (2 ^ 25) ^ 2 < (2 ^ 25 + 1) ^ 2)
      (by norm_num : 0 = (2 ^ 25) ^ 2 - (2 ^ 25) ^ 2) hprec

end RemainderCorrectionAndFastBombelli

end Papers.arxiv_2406_07751
