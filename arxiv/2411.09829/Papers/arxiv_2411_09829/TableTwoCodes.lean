module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nabil Bennenni and André Leroy,
"Scalar products and Left LCD codes", arXiv:2411.09829 (v1),
https://arxiv.org/abs/2411.09829. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2411_09829.CodeTables

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Left `*-LCD` and Minimum-Distance Theorems for Table 2 Rows 1–3 over `GF(9)`

This module formalizes Table 2 Rows 1–3 in `main.tex`
(`arXiv:2411.09829v1`, Section 3.1, lines 711–741) inside `namespace Papers.«arxiv-2411.09829»`,
proving the left `*-LCD` properties and minimum Hamming distance bounds for the three generator
matrices over `GF(9)` in Table 2:

* **Table 2 Row 1 (`line 717–723`, `[19, 5, 12]_9` over `GF(9)`)**:
  `Matrix.isLeftStarLCD_starRowSpan_nonary19512` proves that
  `starRowSpan (frobeniusEquiv F 3) (nonary19512GenMatrix w)` is left `θ`-`*`-LCD over any
  characteristic-`3` perfect field `F` with `w² + w + 2 = 0`, while
  `Matrix.hammingMinDist_starRowSpan_nonary19512_le_eleven` exhibits the nonzero codeword
  `vecStarMul (frobeniusEquiv F 3) ![0, 0, 0, 1, 2] (nonary19512GenMatrix w)` of Hamming weight
  `11` (`< 12`).
* **Table 2 Row 2 (`line 726–731`, `[19, 3, 13]_9` over `GF(9)`)**:
  `Matrix.isLeftStarLCD_starRowSpan_nonary19313` proves that
  `starRowSpan (frobeniusEquiv F 3) (nonary19313GenMatrix w)` is left `θ`-`*`-LCD over `GF(9)`
  (`w² + w + 2 = 0`), while `Matrix.hammingMinDist_starRowSpan_nonary19313_le_eleven` exhibits the
  nonzero codeword `vecStarMul (frobeniusEquiv F 3) ![0, w, 2] (nonary19313GenMatrix w)` of Hamming
  weight `11` (`< 13`), and `Matrix.hammingMinDist_starRowSpan_nonary19313_le_twelve` exhibits the
  third-row codeword of weight `12`.
* **Table 2 Row 3 (`line 734–741`, `[19, 5]_9` over `GF(9)`)**:
  `Matrix.isLeftStarLCD_starRowSpan_nonary195_zero` proves that repairing the printed `w^w` entry
  at `(4, 11)` (`0`-indexed `(3, 10)`) with `c310 = 0` yields a left `θ`-`*`-LCD code over `GF(9)`
  (`w² + w + 2 = 0`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2411.09829»`:

* `Matrix.isLeftStarLCD_starRowSpan_nonary19512`,
  `Matrix.hammingMinDist_starRowSpan_nonary19512_le_eleven`,
  `Matrix.isLeftStarLCD_starRowSpan_nonary19313`,
  `Matrix.hammingMinDist_starRowSpan_nonary19313_le_eleven`,
  `Matrix.hammingMinDist_starRowSpan_nonary19313_le_twelve`,
  `Matrix.isLeftStarLCD_starRowSpan_nonary195_zero`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2411.09829v1`, Section 3.1,
lines 717–741):
* Table 2 Row 1 (`lines 717–723`): `Matrix.isLeftStarLCD_starRowSpan_nonary19512`,
  `Matrix.hammingMinDist_starRowSpan_nonary19512_le_eleven`.
* Table 2 Row 2 (`lines 726–731`): `Matrix.isLeftStarLCD_starRowSpan_nonary19313`,
  `Matrix.hammingMinDist_starRowSpan_nonary19313_le_eleven`,
  `Matrix.hammingMinDist_starRowSpan_nonary19313_le_twelve`.
* Table 2 Row 3 (`lines 734–741`): `Matrix.isLeftStarLCD_starRowSpan_nonary195_zero`.

-/

public section

namespace Papers.arxiv_2411_09829

namespace Matrix

open _root_.Matrix

/-! ### Table 2 Rows 1–3 over `GF(9)` -/

section NonaryTableCodes

variable {F : Type*} [Field F] [CharP F 3] [PerfectRing F 3]

private theorem frobeniusEquiv_three_symm_of_quad {w : F} (hw : w ^ 2 + w + 2 = 0) :
    (frobeniusEquiv F 3).symm w = w ^ 3 ∧
      (frobeniusEquiv F 3).symm ((frobeniusEquiv F 3).symm w) = w ∧
      w ^ 2 = 2 * w + 1 ∧ w ^ 3 = 2 * w + 2 ∧ w ^ 8 = 1 := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have hw2 : w ^ 2 = 2 * w + 1 := by linear_combination hw - (w + 1) * h3
  have hw3 : w ^ 3 = 2 * w + 2 := by
    calc
      w ^ 3 = w * w ^ 2 := by ring
      _ = w * (2 * w + 1) := by rw [hw2]
      _ = 2 * w ^ 2 + w := by ring
      _ = 2 * (2 * w + 1) + w := by rw [hw2]
      _ = 2 * w + 2 := by linear_combination w * h3
  have hw4 : w ^ 4 = 2 := by
    calc
      w ^ 4 = w * w ^ 3 := by ring
      _ = w * (2 * w + 2) := by rw [hw3]
      _ = 2 * w ^ 2 + 2 * w := by ring
      _ = 2 * (2 * w + 1) + 2 * w := by rw [hw2]
      _ = 2 := by linear_combination (2 * w) * h3
  have hw8 : w ^ 8 = 1 := by
    calc
      w ^ 8 = (w ^ 4) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [hw4]
      _ = 1 := by linear_combination h3
  have hw9 : w ^ 9 = w := by
    calc
      w ^ 9 = w ^ 8 * w := by ring
      _ = 1 * w := by rw [hw8]
      _ = w := by ring
  have hinv1 : (frobeniusEquiv F 3).symm w = w ^ 3 := by
    apply (frobeniusEquiv F 3 : F ≃+* F).injective
    rw [RingEquiv.apply_symm_apply, frobeniusEquiv_def]
    calc
      w = w ^ 9 := hw9.symm
      _ = (w ^ 3) ^ 3 := by ring
  have hinv2 : (frobeniusEquiv F 3).symm ((frobeniusEquiv F 3).symm w) = w := by
    rw [hinv1]
    apply (frobeniusEquiv F 3 : F ≃+* F).injective
    rw [RingEquiv.apply_symm_apply, frobeniusEquiv_def]
  exact ⟨hinv1, hinv2, hw2, hw3, hw8⟩

private theorem frobeniusEquiv_three_zpow_neg_powers {w : F} (hw : w ^ 2 + w + 2 = 0) :
    ((frobeniusEquiv F 3) ^ (0 : ℤ)) w = w ∧
    ((frobeniusEquiv F 3) ^ (-1 : ℤ)) w = w ^ 3 ∧
    ((frobeniusEquiv F 3) ^ (-2 : ℤ)) w = w ∧
    ((frobeniusEquiv F 3) ^ (-3 : ℤ)) w = w ^ 3 ∧
    ((frobeniusEquiv F 3) ^ (-4 : ℤ)) w = w ∧
    ((frobeniusEquiv F 3) ^ (-5 : ℤ)) w = w ^ 3 ∧
    ((frobeniusEquiv F 3) ^ (-6 : ℤ)) w = w ∧
    ((frobeniusEquiv F 3) ^ (-7 : ℤ)) w = w ^ 3 ∧
    ((frobeniusEquiv F 3) ^ (-8 : ℤ)) w = w ∧
    ((frobeniusEquiv F 3) ^ (-9 : ℤ)) w = w ^ 3 ∧
    ((frobeniusEquiv F 3) ^ (-10 : ℤ)) w = w ∧
    ((frobeniusEquiv F 3) ^ (-11 : ℤ)) w = w ^ 3 ∧
    ((frobeniusEquiv F 3) ^ (-12 : ℤ)) w = w ∧
    ((frobeniusEquiv F 3) ^ (-13 : ℤ)) w = w ^ 3 ∧
    ((frobeniusEquiv F 3) ^ (-14 : ℤ)) w = w ∧
    ((frobeniusEquiv F 3) ^ (-15 : ℤ)) w = w ^ 3 ∧
    ((frobeniusEquiv F 3) ^ (-16 : ℤ)) w = w ∧
    ((frobeniusEquiv F 3) ^ (-17 : ℤ)) w = w ^ 3 ∧
    ((frobeniusEquiv F 3) ^ (-18 : ℤ)) w = w := by
  obtain ⟨hinv1, hinv2, _, _, _⟩ := frobeniusEquiv_three_symm_of_quad hw
  rw [hinv1] at hinv2
  have step (k : ℕ) :
      ((frobeniusEquiv F 3) ^ (k + 1)).symm w =
        (frobeniusEquiv F 3).symm (((frobeniusEquiv F 3) ^ k).symm w) := by
    rw [pow_succ]
    apply ((frobeniusEquiv F 3) ^ k * frobeniusEquiv F 3).injective
    change ((frobeniusEquiv F 3) ^ k * frobeniusEquiv F 3)
      (((frobeniusEquiv F 3) ^ k * frobeniusEquiv F 3).symm w) =
      ((frobeniusEquiv F 3) ^ k)
        ((frobeniusEquiv F 3) ((frobeniusEquiv F 3).symm (((frobeniusEquiv F 3) ^ k).symm w)))
    simp
  have s1 : ((frobeniusEquiv F 3) ^ 1).symm w = w ^ 3 := by simp [hinv1]
  have s2 : ((frobeniusEquiv F 3) ^ 2).symm w = w := by rw [step 1, s1, hinv2]
  have s3 : ((frobeniusEquiv F 3) ^ 3).symm w = w ^ 3 := by rw [step 2, s2, hinv1]
  have s4 : ((frobeniusEquiv F 3) ^ 4).symm w = w := by rw [step 3, s3, hinv2]
  have s5 : ((frobeniusEquiv F 3) ^ 5).symm w = w ^ 3 := by rw [step 4, s4, hinv1]
  have s6 : ((frobeniusEquiv F 3) ^ 6).symm w = w := by rw [step 5, s5, hinv2]
  have s7 : ((frobeniusEquiv F 3) ^ 7).symm w = w ^ 3 := by rw [step 6, s6, hinv1]
  have s8 : ((frobeniusEquiv F 3) ^ 8).symm w = w := by rw [step 7, s7, hinv2]
  have s9 : ((frobeniusEquiv F 3) ^ 9).symm w = w ^ 3 := by rw [step 8, s8, hinv1]
  have s10 : ((frobeniusEquiv F 3) ^ 10).symm w = w := by rw [step 9, s9, hinv2]
  have s11 : ((frobeniusEquiv F 3) ^ 11).symm w = w ^ 3 := by rw [step 10, s10, hinv1]
  have s12 : ((frobeniusEquiv F 3) ^ 12).symm w = w := by rw [step 11, s11, hinv2]
  have s13 : ((frobeniusEquiv F 3) ^ 13).symm w = w ^ 3 := by rw [step 12, s12, hinv1]
  have s14 : ((frobeniusEquiv F 3) ^ 14).symm w = w := by rw [step 13, s13, hinv2]
  have s15 : ((frobeniusEquiv F 3) ^ 15).symm w = w ^ 3 := by rw [step 14, s14, hinv1]
  have s16 : ((frobeniusEquiv F 3) ^ 16).symm w = w := by rw [step 15, s15, hinv2]
  have s17 : ((frobeniusEquiv F 3) ^ 17).symm w = w ^ 3 := by rw [step 16, s16, hinv1]
  have s18 : ((frobeniusEquiv F 3) ^ 18).symm w = w := by rw [step 17, s17, hinv2]
  exact ⟨rfl, by simpa [zpow_negSucc] using s1, by simpa [zpow_negSucc] using s2,
    by simpa [zpow_negSucc] using s3, by simpa [zpow_negSucc] using s4,
    by simpa [zpow_negSucc] using s5, by simpa [zpow_negSucc] using s6,
    by simpa [zpow_negSucc] using s7, by simpa [zpow_negSucc] using s8,
    by simpa [zpow_negSucc] using s9, by simpa [zpow_negSucc] using s10,
    by simpa [zpow_negSucc] using s11, by simpa [zpow_negSucc] using s12,
    by simpa [zpow_negSucc] using s13, by simpa [zpow_negSucc] using s14,
    by simpa [zpow_negSucc] using s15, by simpa [zpow_negSucc] using s16,
    by simpa [zpow_negSucc] using s17, by simpa [zpow_negSucc] using s18⟩
private theorem nonary_pows {w : F} (hw : w ^ 2 + w + 2 = 0) :
    (w ^ 2 = 2 * w + 1) ∧
    (w ^ 3 = 2 * w + 2) ∧
    (w ^ 4 = 2) ∧
    (w ^ 5 = 2 * w) ∧
    (w ^ 6 = w + 2) ∧
    (w ^ 7 = w + 1) ∧
    (w ^ 8 = 1) ∧
    (w ^ 9 = w) ∧
    (w ^ 10 = 2 * w + 1) ∧
    (w ^ 11 = 2 * w + 2) ∧
    (w ^ 12 = 2) ∧
    (w ^ 13 = 2 * w) ∧
    (w ^ 14 = w + 2) ∧
    (w ^ 15 = w + 1) ∧
    (w ^ 16 = 1) ∧
    (w ^ 17 = w) ∧
    (w ^ 18 = 2 * w + 1) ∧
    (w ^ 19 = 2 * w + 2) ∧
    (w ^ 20 = 2) ∧
    (w ^ 21 = 2 * w) ∧
    (w ^ 22 = w + 2) ∧
    (w ^ 23 = w + 1) ∧
    (w ^ 24 = 1) ∧
    (w ^ 25 = w) ∧
    (w ^ 26 = 2 * w + 1) ∧
    (w ^ 27 = 2 * w + 2) ∧
    (w ^ 28 = 2) ∧
    (w ^ 30 = w + 2) ∧
    (w ^ 32 = 1) ∧
    (w ^ 33 = w) ∧
    (w ^ 36 = 2) ∧
    (w ^ 42 = 2 * w + 1) ∧
    (w ^ 54 = w + 2) ∧
    (w ^ 57 = w) ∧
    (w ^ 63 = w + 1) ∧
    (w ^ 64 = 1) ∧
    (w ^ 65 = w) ∧
    (w ^ 66 = 2 * w + 1) ∧
    (w ^ 72 = 1) ∧
    (w ^ 84 = 2) := by
  have hchar3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  obtain ⟨_, _, p2, p3, hw8⟩ := frobeniusEquiv_three_symm_of_quad hw
  have p4 : w ^ 4 = 2 := by
    calc w ^ 4 = w * w ^ 3 := by ring
      _ = w * (2 * w + 2) := by rw [p3]
      _ = 2 * w ^ 2 + 2 * w := by ring
      _ = 2 * (2 * w + 1) + 2 * w := by rw [p2]
      _ = 2 := by linear_combination (2 * w) * hchar3
  have p5 : w ^ 5 = 2 * w := by
    calc w ^ 5 = w * w ^ 4 := by ring
      _ = w * 2 := by rw [p4]
      _ = 2 * w := by ring
  have p6 : w ^ 6 = w + 2 := by
    calc w ^ 6 = w * w ^ 5 := by ring
      _ = w * (2 * w) := by rw [p5]
      _ = 2 * w ^ 2 := by ring
      _ = 2 * (2 * w + 1) := by rw [p2]
      _ = w + 2 := by linear_combination w * hchar3
  have p7 : w ^ 7 = w + 1 := by
    calc w ^ 7 = w * w ^ 6 := by ring
      _ = w * (w + 2) := by rw [p6]
      _ = w ^ 2 + 2 * w := by ring
      _ = (2 * w + 1) + 2 * w := by rw [p2]
      _ = w + 1 := by linear_combination w * hchar3
  have p8 : w ^ 8 = 1 := hw8
  exact ⟨
    p2,
    p3,
    p4,
    p5,
    p6,
    p7,
    p8,
    by rw [show (9 : ℕ) = 8 * 1 + 1 by decide, pow_add, pow_mul, hw8]; ring,
    by rw [show (10 : ℕ) = 8 * 1 + 2 by decide, pow_add, pow_mul, hw8, p2]; ring,
    by rw [show (11 : ℕ) = 8 * 1 + 3 by decide, pow_add, pow_mul, hw8, p3]; ring,
    by rw [show (12 : ℕ) = 8 * 1 + 4 by decide, pow_add, pow_mul, hw8, p4]; ring,
    by rw [show (13 : ℕ) = 8 * 1 + 5 by decide, pow_add, pow_mul, hw8, p5]; ring,
    by rw [show (14 : ℕ) = 8 * 1 + 6 by decide, pow_add, pow_mul, hw8, p6]; ring,
    by rw [show (15 : ℕ) = 8 * 1 + 7 by decide, pow_add, pow_mul, hw8, p7]; ring,
    by rw [show (16 : ℕ) = 8 * 2 + 0 by decide, pow_add, pow_mul, hw8]; ring,
    by rw [show (17 : ℕ) = 8 * 2 + 1 by decide, pow_add, pow_mul, hw8]; ring,
    by rw [show (18 : ℕ) = 8 * 2 + 2 by decide, pow_add, pow_mul, hw8, p2]; ring,
    by rw [show (19 : ℕ) = 8 * 2 + 3 by decide, pow_add, pow_mul, hw8, p3]; ring,
    by rw [show (20 : ℕ) = 8 * 2 + 4 by decide, pow_add, pow_mul, hw8, p4]; ring,
    by rw [show (21 : ℕ) = 8 * 2 + 5 by decide, pow_add, pow_mul, hw8, p5]; ring,
    by rw [show (22 : ℕ) = 8 * 2 + 6 by decide, pow_add, pow_mul, hw8, p6]; ring,
    by rw [show (23 : ℕ) = 8 * 2 + 7 by decide, pow_add, pow_mul, hw8, p7]; ring,
    by rw [show (24 : ℕ) = 8 * 3 + 0 by decide, pow_add, pow_mul, hw8]; ring,
    by rw [show (25 : ℕ) = 8 * 3 + 1 by decide, pow_add, pow_mul, hw8]; ring,
    by rw [show (26 : ℕ) = 8 * 3 + 2 by decide, pow_add, pow_mul, hw8, p2]; ring,
    by rw [show (27 : ℕ) = 8 * 3 + 3 by decide, pow_add, pow_mul, hw8, p3]; ring,
    by rw [show (28 : ℕ) = 8 * 3 + 4 by decide, pow_add, pow_mul, hw8, p4]; ring,
    by rw [show (30 : ℕ) = 8 * 3 + 6 by decide, pow_add, pow_mul, hw8, p6]; ring,
    by rw [show (32 : ℕ) = 8 * 4 + 0 by decide, pow_add, pow_mul, hw8]; ring,
    by rw [show (33 : ℕ) = 8 * 4 + 1 by decide, pow_add, pow_mul, hw8]; ring,
    by rw [show (36 : ℕ) = 8 * 4 + 4 by decide, pow_add, pow_mul, hw8, p4]; ring,
    by rw [show (42 : ℕ) = 8 * 5 + 2 by decide, pow_add, pow_mul, hw8, p2]; ring,
    by rw [show (54 : ℕ) = 8 * 6 + 6 by decide, pow_add, pow_mul, hw8, p6]; ring,
    by rw [show (57 : ℕ) = 8 * 7 + 1 by decide, pow_add, pow_mul, hw8]; ring,
    by rw [show (63 : ℕ) = 8 * 7 + 7 by decide, pow_add, pow_mul, hw8, p7]; ring,
    by rw [show (64 : ℕ) = 8 * 8 + 0 by decide, pow_add, pow_mul, hw8]; ring,
    by rw [show (65 : ℕ) = 8 * 8 + 1 by decide, pow_add, pow_mul, hw8]; ring,
    by rw [show (66 : ℕ) = 8 * 8 + 2 by decide, pow_add, pow_mul, hw8, p2]; ring,
    by rw [show (72 : ℕ) = 8 * 9 + 0 by decide, pow_add, pow_mul, hw8]; ring,
    by rw [show (84 : ℕ) = 8 * 10 + 4 by decide, pow_add, pow_mul, hw8, p4]; ring⟩

private theorem nonary19512_rows_eq {w : F} (hw : w ^ 2 + w + 2 = 0) (u : Fin 5 → F)
    (h0 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary19512GenMatrix w))
      (vecStarMul (frobeniusEquiv F 3) ![1, 0, 0, 0, 0] (nonary19512GenMatrix w)) = 0)
    (h1 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary19512GenMatrix w))
      (vecStarMul (frobeniusEquiv F 3) ![0, 1, 0, 0, 0] (nonary19512GenMatrix w)) = 0)
    (h2 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary19512GenMatrix w))
      (vecStarMul (frobeniusEquiv F 3) ![0, 0, 1, 0, 0] (nonary19512GenMatrix w)) = 0)
    (h3 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary19512GenMatrix w))
      (vecStarMul (frobeniusEquiv F 3) ![0, 0, 0, 1, 0] (nonary19512GenMatrix w)) = 0)
    (h4 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary19512GenMatrix w))
      (vecStarMul (frobeniusEquiv F 3) ![0, 0, 0, 0, 1] (nonary19512GenMatrix w)) = 0)
    :
    (w * u 0 + 2 * w * u 1 + w * u 2 + w * u 3 + w * u 4 + u 0 + u 1 + 2 * u 2 + u 3 = 0) ∧
    (w * u 0 + 2 * w * u 1 + 2 * w * u 2 + 2 * u 0 + 2 * u 3 + 2 * u 4 = 0) ∧
    (w * u 0 + 2 * w * u 1 + w * u 2 + 2 * w * u 3 + 2 * u 0 + u 2 + u 4 = 0) ∧
    (2 * w * u 1 + 2 * w * u 2 + 2 * w * u 3 + 2 * w * u 4 + 2 * u 0 + 2 * u 3 + u 4 = 0) ∧
    (2 * w * u 0 + w * u 1 + 2 * w * u 3 + 2 * w * u 4 + 2 * u 0 + u 1 + u 2 + u 3 = 0) := by
  have hchar3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  obtain ⟨t0, t1, t2, t3, t4, _, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18⟩ :=
    frobeniusEquiv_three_zpow_neg_powers hw
  have hp := nonary_pows hw
  simp only [autStarDot_eq_sum] at h0 h1 h2 h3 h4
  repeat rw [Fin.sum_univ_succ] at h0 h1 h2 h3 h4
  rw [Fin.sum_univ_zero] at h0 h1 h2 h3 h4
  simp only [vecStarMul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, nonary19512GenMatrix_def,
    of_apply, cons_val_zero, cons_val_succ, map_pow, map_zero, map_one,
    map_ofNat, Fin.val_zero, Fin.val_succ,
    Nat.cast_zero, Nat.cast_one, Nat.cast_add, neg_zero, zero_mul, mul_zero,
    one_mul, mul_one, zero_add, add_zero] at h0 h1 h2 h3 h4
  norm_num only [Int.reduceNeg] at h0 h1 h2 h3 h4
  simp only [t0, t1, t2, t3, t4, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17,
    t18, map_pow, ← pow_mul] at h0 h1 h2 h3 h4
  norm_num only at h0 h1 h2 h3 h4
  simp only [hp] at h0 h1 h2 h3 h4
  have hu1 : u (Fin.succ 0) = u 1 := rfl
  have hu2 : u (Fin.succ 0).succ = u 2 := rfl
  have hu3 : u (Fin.succ 0).succ.succ = u 3 := rfl
  have hu4 : u (Fin.succ 0).succ.succ.succ = u 4 := rfl
  rw [hu1, hu2, hu3, hu4] at h0 h1 h2 h3 h4
  have e0 : w * u 0 + 2 * w * u 1 + w * u 2 + w * u 3 + w * u 4 + u 0 + u 1 + 2 * u 2 + u 3 = 0 :=
    by
    linear_combination h0 -
      (23 * u 0 + 14 * u 1 + 14 * u 2 + 14 * u 3 + 13 * u 4) * hw -
      (2 * w * u 0 + 4 * w * u 1 + 7 * w * u 2 + 3 * w * u 3 + 2 * w * u 4 - 10 * u 0 - 7 * u 1 -
        5 * u 2 - 7 * u 3 - 5 * u 4) * hchar3
  have e1 : w * u 0 + 2 * w * u 1 + 2 * w * u 2 + 2 * u 0 + 2 * u 3 + 2 * u 4 = 0 := by
    linear_combination h1 -
      (20 * u 0 + 21 * u 1 + 14 * u 2 + 14 * u 3 + 12 * u 4) * hw -
      (6 * w * u 0 + 4 * w * u 1 + 8 * w * u 2 + 8 * w * u 3 + 7 * w * u 4 - 8 * u 0 - 6 * u 1 -
        2 * u 2 - 4 * u 3 - 4 * u 4) * hchar3
  have e2 : w * u 0 + 2 * w * u 1 + w * u 2 + 2 * w * u 3 + 2 * u 0 + u 2 + u 4 = 0 := by
    linear_combination h2 -
      (14 * u 0 + 11 * u 1 + 21 * u 2 + 12 * u 3 + 12 * u 4) * hw -
      (7 * w * u 0 + 4 * w * u 1 + 3 * w * u 2 + 3 * w * u 3 + 5 * w * u 4 - 4 * u 0 - 2 * u 1 -
        6 * u 2 - 5 * u 3 - 5 * u 4) * hchar3
  have e3 : 2 * w * u 1 + 2 * w * u 2 + 2 * w * u 3 + 2 * w * u 4 + 2 * u 0 + 2 * u 3 + u 4 = 0 :=
    by
    linear_combination h3 -
      (26 * u 0 + 14 * u 1 + 21 * u 2 + 26 * u 3 + 25 * u 4) * hw -
      (5 * w * u 0 + 6 * w * u 1 + 3 * w * u 2 + w * u 3 + w * u 4 - 12 * u 0 - 5 * u 1 - 10 * u 2 -
        12 * u 3 - 12 * u 4) * hchar3
  have e4 : 2 * w * u 0 + w * u 1 + 2 * w * u 3 + 2 * w * u 4 + 2 * u 0 + u 1 + u 2 + u 3 = 0 := by
    linear_combination h4 -
      (19 * u 0 + 12 * u 1 + 15 * u 2 + 19 * u 3 + 22 * u 4) * hw -
      (5 * w * u 0 + 5 * w * u 1 + 4 * w * u 2 + w * u 3 - w * u 4 - 10 * u 0 - 5 * u 1 - 6 * u 2 -
        9 * u 3 - 11 * u 4) * hchar3
  exact ⟨e0, e1, e2, e3, e4⟩

private theorem nonary19512_starDot_sys {w : F} (hw : w ^ 2 + w + 2 = 0) (u : Fin 5 → F)
    (h0 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary19512GenMatrix w))
      (vecStarMul (frobeniusEquiv F 3) ![1, 0, 0, 0, 0] (nonary19512GenMatrix w)) = 0)
    (h1 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary19512GenMatrix w))
      (vecStarMul (frobeniusEquiv F 3) ![0, 1, 0, 0, 0] (nonary19512GenMatrix w)) = 0)
    (h2 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary19512GenMatrix w))
      (vecStarMul (frobeniusEquiv F 3) ![0, 0, 1, 0, 0] (nonary19512GenMatrix w)) = 0)
    (h3 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary19512GenMatrix w))
      (vecStarMul (frobeniusEquiv F 3) ![0, 0, 0, 1, 0] (nonary19512GenMatrix w)) = 0)
    (h4 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary19512GenMatrix w))
      (vecStarMul (frobeniusEquiv F 3) ![0, 0, 0, 0, 1] (nonary19512GenMatrix w)) = 0)
    : u = 0 := by
  have hchar3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  obtain ⟨e0, e1, e2, e3, e4⟩ := nonary19512_rows_eq hw u h0 h1 h2 h3 h4
  have hu0 : u 0 = 0 := by
    linear_combination
      (w + 1) * e0 + (w) * e2 + e3 + (2 * w + 2) * e4 -
      (6 * u 0 + 6 * u 1 + 2 * u 2 + 7 * u 3 + 5 * u 4) * hw -
      (2 * w * u 0 + w * u 1 + 2 * w * u 2 + w * u 3 + w * u 4 - 2 * u 0 - 3 * u 1 - 3 * u 3 - 3 *
        u 4) * hchar3
  have hu1 : u 1 = 0 := by
    linear_combination
      (2) * e0 + (w + 2) * e1 + (2) * e2 + (2) * e3 + (2 * w + 1) * e4 -
      (5 * u 0 + 4 * u 1 + 2 * u 2 + 4 * u 3 + 4 * u 4) * hw -
      (3 * w * u 0 + 5 * w * u 1 + 4 * w * u 2 + 4 * w * u 3 + 2 * w * u 4 + 2 * u 0 - 2 * u 1 + u
        2 + u 3) * hchar3
  have hu2 : u 2 = 0 := by
    linear_combination
      (w) * e0 + (2 * w + 2) * e1 + (w) * e3 + (w) * e4 -
      (5 * u 0 + 9 * u 1 + 7 * u 2 + 5 * u 3 + 5 * u 4) * hw -
      (2 * w * u 0 - w * u 1 + w * u 3 - 2 * u 0 - 6 * u 1 - 5 * u 2 - 2 * u 3 - 2 * u 4) * hchar3
  have hu3 : u 3 = 0 := by
    linear_combination
      (2 * w + 1) * e0 + (2 * w) * e1 + e2 + (2 * w + 2) * e3 + (2) * e4 -
      (4 * u 0 + 12 * u 1 + 10 * u 2 + 6 * u 3 + 6 * u 4) * hw -
      (4 * w * u 0 + 5 * w * u 3 + 3 * w * u 4 + u 0 - 7 * u 1 - 5 * u 2 - 2 * u 3 - 3 * u 4) *
        hchar3
  have hu4 : u 4 = 0 := by
    linear_combination
      (2 * w + 1) * e0 + (2) * e1 + (2 * w) * e2 + (w + 2) * e3 + e4 -
      (4 * u 0 + 10 * u 1 + 6 * u 2 + 8 * u 3 + 4 * u 4) * hw -
      (3 * w * u 0 + w * u 1 + 3 * w * u 2 + w * u 3 + 2 * w * u 4 + u 0 - 6 * u 1 - 3 * u 2 - 2 *
        u 3 - u 4) * hchar3
  ext i
  fin_cases i <;> assumption

private theorem nonary195_zero_rows_eq {w : F} (hw : w ^ 2 + w + 2 = 0) (u : Fin 5 → F)
    (h0 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary195GenMatrix w 0))
      (vecStarMul (frobeniusEquiv F 3) ![1, 0, 0, 0, 0] (nonary195GenMatrix w 0)) = 0)
    (h1 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary195GenMatrix w 0))
      (vecStarMul (frobeniusEquiv F 3) ![0, 1, 0, 0, 0] (nonary195GenMatrix w 0)) = 0)
    (h2 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary195GenMatrix w 0))
      (vecStarMul (frobeniusEquiv F 3) ![0, 0, 1, 0, 0] (nonary195GenMatrix w 0)) = 0)
    (h3 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary195GenMatrix w 0))
      (vecStarMul (frobeniusEquiv F 3) ![0, 0, 0, 1, 0] (nonary195GenMatrix w 0)) = 0)
    (h4 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary195GenMatrix w 0))
      (vecStarMul (frobeniusEquiv F 3) ![0, 0, 0, 0, 1] (nonary195GenMatrix w 0)) = 0)
    :
    (2 * w * u 0 + 2 * w * u 1 + 2 * w * u 2 + u 0 + 2 * u 1 + 2 * u 4 = 0) ∧
    (w * u 0 + w * u 1 + 2 * w * u 4 + u 1 + u 3 + u 4 = 0) ∧
    (2 * w * u 0 + w * u 2 + 2 * w * u 4 + u 2 + 2 * u 3 + u 4 = 0) ∧
    (2 * w * u 2 + 2 * w * u 3 + 2 * w * u 4 + u 1 + 2 * u 3 + u 4 = 0) ∧
    (2 * w * u 0 + 2 * w * u 1 + 2 * w * u 3 + w * u 4 + u 1 + u 3 + 2 * u 4 = 0) := by
  have hchar3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  obtain ⟨t0, t1, t2, t3, t4, _, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18⟩ :=
    frobeniusEquiv_three_zpow_neg_powers hw
  have hp := nonary_pows hw
  simp only [autStarDot_eq_sum] at h0 h1 h2 h3 h4
  repeat rw [Fin.sum_univ_succ] at h0 h1 h2 h3 h4
  rw [Fin.sum_univ_zero] at h0 h1 h2 h3 h4
  simp only [vecStarMul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
    nonary195GenMatrix_def, of_apply, cons_val_zero, cons_val_succ, map_pow, map_zero, map_one,
    map_ofNat, Fin.val_zero, Fin.val_succ,
    Nat.cast_zero, Nat.cast_one, Nat.cast_add, neg_zero, zero_mul, mul_zero,
    one_mul, mul_one, zero_add, add_zero] at h0 h1 h2 h3 h4
  norm_num only [Int.reduceNeg] at h0 h1 h2 h3 h4
  simp only [t0, t1, t2, t3, t4, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17,
    t18, map_pow, ← pow_mul] at h0 h1 h2 h3 h4
  norm_num only at h0 h1 h2 h3 h4
  simp only [hp] at h0 h1 h2 h3 h4
  have hu1 : u (Fin.succ 0) = u 1 := rfl
  have hu2 : u (Fin.succ 0).succ = u 2 := rfl
  have hu3 : u (Fin.succ 0).succ.succ = u 3 := rfl
  have hu4 : u (Fin.succ 0).succ.succ.succ = u 4 := rfl
  rw [hu1, hu2, hu3, hu4] at h0 h1 h2 h3 h4
  have e0 : 2 * w * u 0 + 2 * w * u 1 + 2 * w * u 2 + u 0 + 2 * u 1 + 2 * u 4 = 0 := by
    linear_combination h0 -
      (22 * u 0 + 19 * u 1 + 18 * u 2 + 13 * u 3 + 23 * u 4) * hw -
      (-w * u 0 + 5 * w * u 1 + 2 * w * u 2 + 4 * w * u 3 + 4 * w * u 4 - 11 * u 0 - 10 * u 1 -
        7 * u 2 - 5 * u 3 - 12 * u 4) * hchar3
  have e1 : w * u 0 + w * u 1 + 2 * w * u 4 + u 1 + u 3 + u 4 = 0 := by
    linear_combination h1 -
      (13 * u 0 + 23 * u 1 + 14 * u 2 + 8 * u 3 + 19 * u 4) * hw -
      (2 * w * u 0 + 2 * w * u 1 + 3 * w * u 2 + 6 * w * u 3 + w * u 4 - 5 * u 0 - 10 * u 1 -
        6 * u 2 - 2 * u 3 - 9 * u 4) * hchar3
  have e2 : 2 * w * u 0 + w * u 2 + 2 * w * u 4 + u 2 + 2 * u 3 + u 4 = 0 := by
    linear_combination h2 -
      (12 * u 0 + 14 * u 1 + 24 * u 2 + 4 * u 3 + 19 * u 4) * hw -
      (2 * w * u 0 + 4 * w * u 1 + 6 * w * u 3 + 3 * w * u 4 - 6 * u 0 - 4 * u 1 - 11 * u 2 -
        2 * u 3 - 9 * u 4) * hchar3
  have e3 : 2 * w * u 2 + 2 * w * u 3 + 2 * w * u 4 + u 1 + 2 * u 3 + u 4 = 0 := by
    linear_combination h3 -
      (10 * u 0 + 8 * u 1 + 7 * u 2 + 14 * u 3 + 11 * u 4) * hw -
      (5 * w * u 0 + 6 * w * u 1 + 5 * w * u 2 + w * u 3 + 7 * w * u 4 - 4 * u 0 - u 1 - 2 * u 2 -
        3 * u 3 - 2 * u 4) * hchar3
  have e4 : 2 * w * u 0 + 2 * w * u 1 + 2 * w * u 3 + w * u 4 + u 1 + u 3 + 2 * u 4 = 0 := by
    linear_combination h4 -
      (17 * u 0 + 19 * u 1 + 19 * u 2 + 11 * u 3 + 29 * u 4) * hw -
      (2 * w * u 0 + 4 * w * u 1 + 5 * w * u 2 + 5 * w * u 3 + 3 * w * u 4 - 7 * u 0 - 8 * u 1 -
        7 * u 2 - u 3 - 13 * u 4) * hchar3
  exact ⟨e0, e1, e2, e3, e4⟩

private theorem nonary195_zero_starDot_sys {w : F} (hw : w ^ 2 + w + 2 = 0) (u : Fin 5 → F)
    (h0 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary195GenMatrix w 0))
      (vecStarMul (frobeniusEquiv F 3) ![1, 0, 0, 0, 0] (nonary195GenMatrix w 0)) = 0)
    (h1 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary195GenMatrix w 0))
      (vecStarMul (frobeniusEquiv F 3) ![0, 1, 0, 0, 0] (nonary195GenMatrix w 0)) = 0)
    (h2 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary195GenMatrix w 0))
      (vecStarMul (frobeniusEquiv F 3) ![0, 0, 1, 0, 0] (nonary195GenMatrix w 0)) = 0)
    (h3 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary195GenMatrix w 0))
      (vecStarMul (frobeniusEquiv F 3) ![0, 0, 0, 1, 0] (nonary195GenMatrix w 0)) = 0)
    (h4 : autStarDot (frobeniusEquiv F 3)
      (vecStarMul (frobeniusEquiv F 3) u (nonary195GenMatrix w 0))
      (vecStarMul (frobeniusEquiv F 3) ![0, 0, 0, 0, 1] (nonary195GenMatrix w 0)) = 0)
    : u = 0 := by
  have hchar3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  obtain ⟨e0, e1, e2, e3, e4⟩ := nonary195_zero_rows_eq hw u h0 h1 h2 h3 h4
  have hu0 : u 0 = 0 := by
    linear_combination
      (2 * w + 1) * e0 + (w + 2) * e1 + (w + 2) * e3 + (2 * w) * e4 -
      (9 * u 0 + 9 * u 1 + 6 * u 2 + 6 * u 3 + 6 * u 4) * hw -
      (-w * u 0 + w * u 1 + w * u 3 + 4 * w * u 4 - 6 * u 0 - 4 * u 1 - 4 * u 2 - 2 * u 3 - 2 * u
        4) * hchar3
  have hu1 : u 1 = 0 := by
    linear_combination
      e0 + (w) * e1 + (w + 2) * e2 + e3 + (w + 1) * e4 -
      (5 * u 0 + 3 * u 1 + u 2 + 2 * u 3 + 5 * u 4) * hw -
      (w * u 0 + w * u 1 + 2 * w * u 2 + 2 * w * u 3 + 2 * w * u 4 - 3 * u 0 - u 1 + u 3 - u 4) *
        hchar3
  have hu2 : u 2 = 0 := by
    linear_combination
      (2 * w) * e0 + (w + 2) * e1 + (2 * w) * e2 + (2 * w + 1) * e3 + e4 -
      (9 * u 0 + 5 * u 1 + 10 * u 2 + 4 * u 3 + 10 * u 4) * hw -
      (-w * u 0 + 2 * w * u 1 - 2 * w * u 2 + 3 * w * u 3 + 2 * w * u 4 - 6 * u 0 - 2 * u 1 - 7 *
        u 2 - u 3 - 5 * u 4) * hchar3
  have hu3 : u 3 = 0 := by
    linear_combination
      (2 * w) * e0 + (2) * e1 + (2 * w + 2) * e2 + (2 * w) * e3 + (2 * w + 2) * e4 -
      (12 * u 0 + 8 * u 1 + 10 * u 2 + 8 * u 3 + 10 * u 4) * hw -
      (2 * w * u 1 - 2 * w * u 2 + 2 * w * u 3 + 4 * w * u 4 - 8 * u 0 - 4 * u 1 - 6 * u 2 - 3 * u
        3 - 4 * u 4) * hchar3
  have hu4 : u 4 = 0 := by
    linear_combination
      (w + 1) * e0 + (2 * w + 2) * e1 + e2 + e3 + (2 * w + 2) * e4 -
      (8 * u 0 + 8 * u 1 + 2 * u 2 + 4 * u 3 + 6 * u 4) * hw -
      (w * u 0 + 2 * w * u 1 + w * u 2 + 2 * w * u 3 + 4 * w * u 4 - 5 * u 0 - 3 * u 1 - u 2 - u
        4) * hchar3
  ext i
  fin_cases i <;> assumption

/-- Table 2 Row 1 (`main.tex` lines 717–723): over a characteristic-`3` perfect field `F` with
`w² + w + 2 = 0`, `starRowSpan (frobeniusEquiv F 3) (nonary19512GenMatrix w)` is left
`(frobeniusEquiv F 3)`-`*`-LCD. -/
theorem isLeftStarLCD_starRowSpan_nonary19512 {w : F} (hw : w ^ 2 + w + 2 = 0) :
    Submodule.IsLeftStarLCD (frobeniusEquiv F 3)
      (starRowSpan (frobeniusEquiv F 3) (nonary19512GenMatrix w)) := by
  rw [Submodule.isLeftStarLCD_iff_forall]
  intro x hx horth
  obtain ⟨u, rfl⟩ := mem_starRowSpan.mp hx
  have hu := nonary19512_starDot_sys hw u
    (horth _ (mem_starRowSpan.mpr ⟨![1, 0, 0, 0, 0], rfl⟩))
    (horth _ (mem_starRowSpan.mpr ⟨![0, 1, 0, 0, 0], rfl⟩))
    (horth _ (mem_starRowSpan.mpr ⟨![0, 0, 1, 0, 0], rfl⟩))
    (horth _ (mem_starRowSpan.mpr ⟨![0, 0, 0, 1, 0], rfl⟩))
    (horth _ (mem_starRowSpan.mpr ⟨![0, 0, 0, 0, 1], rfl⟩))
  rw [hu, zero_vecStarMul]

/-- Table 2 Row 1 (`main.tex` lines 717–723): over a characteristic-`3` perfect field `F` with
`w² + w + 2 = 0`, `starRowSpan (frobeniusEquiv F 3) (nonary19512GenMatrix w)` contains a nonzero
codeword of Hamming weight `11` (`u = ![0, 0, 0, 1, 2]`, versus `[19, 5, 12]_9` printed). -/
theorem hammingMinDist_starRowSpan_nonary19512_le_eleven [DecidableEq F] {w : F}
    (hw : w ^ 2 + w + 2 = 0) :
    (starRowSpan (frobeniusEquiv F 3) (nonary19512GenMatrix w) :
      Set (Fin 19 → F)).hammingMinDist ≤ 11 := by
  have hchar3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  obtain ⟨_, _, _, t3, t4, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    frobeniusEquiv_three_zpow_neg_powers hw
  have t3' : (frobeniusEquiv F 3 ^ 3).symm w = w ^ 3 := by simpa [zpow_neg] using t3
  have t4' : (frobeniusEquiv F 3 ^ 4).symm w = w := by simpa [zpow_neg] using t4
  have hp := nonary_pows hw
  have e10 : (1 : F) + 2 = 0 := by linear_combination hchar3
  have e12 : (w ^ 3) ^ 7 + 2 * w ^ 5 = 0 := by
    rw [← pow_mul]
    norm_num only
    simp only [hp]
    linear_combination (2 * w) * hchar3
  have e14 : (w ^ 3) ^ 3 + 2 * w = 0 := by
    rw [← pow_mul]
    norm_num only
    simp only [hp]
    linear_combination w * hchar3
  have e16 : (w ^ 3) ^ 5 + 2 * w ^ 7 = 0 := by
    rw [← pow_mul]
    norm_num only
    simp only [hp]
    linear_combination (w + 1) * hchar3
  let c : Fin 19 → F :=
    vecStarMul (frobeniusEquiv F 3) ![0, 0, 0, 1, 2] (nonary19512GenMatrix w)
  have hc_mem : c ∈ starRowSpan (frobeniusEquiv F 3) (nonary19512GenMatrix w) :=
    mem_starRowSpan.mpr ⟨![0, 0, 0, 1, 2], rfl⟩
  have hc3 : c 3 = 1 := by
    simp [c, vecStarMul_apply, Fin.sum_univ_succ, nonary19512GenMatrix_def]
  have hc_ne : c ≠ 0 := fun h0 ↦ one_ne_zero (α := F) (hc3 ▸ congrFun h0 3)
  have hwt : hammingNorm c ≤ 11 := by
    rw [hammingNorm]
    refine le_trans (Finset.card_le_card (t := {3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 18}) ?_)
      (by decide)
    intro j hj
    rw [Finset.mem_filter] at hj
    dsimp only [c] at hj
    rw [vecStarMul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one] at hj
    fin_cases j <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, or_true, true_or] at ⊢ <;>
      simp [nonary19512GenMatrix_def, t3', t4', e10, e12, e14, e16] at hj
  exact hwt.trans' (Set.hammingMinDist_le_hammingNorm
    (starRowSpan (frobeniusEquiv F 3) (nonary19512GenMatrix w)).zero_mem hc_mem hc_ne)

/-- Table 2 Row 2 (`main.tex` lines 726–731): over a characteristic-`3` perfect field `F` with
`w² + w + 2 = 0`, `starRowSpan (frobeniusEquiv F 3) (nonary19313GenMatrix w)` is left
`(frobeniusEquiv F 3)`-`*`-LCD. -/
theorem isLeftStarLCD_starRowSpan_nonary19313 {w : F} (hw : w ^ 2 + w + 2 = 0) :
    Submodule.IsLeftStarLCD (frobeniusEquiv F 3)
      (starRowSpan (frobeniusEquiv F 3) (nonary19313GenMatrix w)) := by
  have hchar3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  obtain ⟨t0, t1, t2, _, t4, _, t6, t7, t8, _, t10, t11, t12, t13, t14, t15, t16, t17, t18⟩ :=
    frobeniusEquiv_three_zpow_neg_powers hw
  have hp := nonary_pows hw
  rw [Submodule.isLeftStarLCD_iff_forall]
  intro x hx horth
  obtain ⟨u, rfl⟩ := mem_starRowSpan.mp hx
  have h0 := horth (vecStarMul (frobeniusEquiv F 3) ![1, 0, 0] (nonary19313GenMatrix w))
    (mem_starRowSpan.mpr ⟨![1, 0, 0], rfl⟩)
  have h1 := horth (vecStarMul (frobeniusEquiv F 3) ![0, 1, 0] (nonary19313GenMatrix w))
    (mem_starRowSpan.mpr ⟨![0, 1, 0], rfl⟩)
  have h2 := horth (vecStarMul (frobeniusEquiv F 3) ![0, 0, 1] (nonary19313GenMatrix w))
    (mem_starRowSpan.mpr ⟨![0, 0, 1], rfl⟩)
  clear hx horth
  simp only [autStarDot_eq_sum] at h0 h1 h2
  repeat rw [Fin.sum_univ_succ] at h0 h1 h2
  rw [Fin.sum_univ_zero] at h0 h1 h2
  simp only [vecStarMul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, nonary19313GenMatrix_def,
    of_apply, cons_val_zero, cons_val_succ, map_pow, map_zero, map_one,
    map_ofNat, Fin.val_zero, Fin.val_succ,
    Nat.cast_zero, Nat.cast_one, Nat.cast_add, neg_zero, zero_mul, mul_zero,
    one_mul, mul_one, zero_add, add_zero] at h0 h1 h2
  norm_num only [Int.reduceNeg] at h0 h1 h2
  simp only [t0, t1, t2, t4, t6, t7, t8, t10, t11, t12, t13, t14, t15, t16, t17, t18,
    map_pow, ← pow_mul] at h0 h1 h2
  norm_num only at h0 h1 h2
  simp only [hp] at h0 h1 h2
  have hu1 : u (Fin.succ 0) = u 1 := rfl
  have hu2 : u (Fin.succ 0).succ = u 2 := rfl
  rw [hu1, hu2] at h0 h1 h2
  have e0 : w * u 0 + w * u 1 + 2 * w * u 2 + u 0 + 2 * u 2 = 0 := by
    linear_combination h0 - (23 * u 0 + 13 * u 1 + 14 * u 2) * hw -
      (2 * w * u 0 + 3 * w * u 1 + w * u 2 - 10 * u 0 - 5 * u 1 - 8 * u 2) * hchar3
  have e1 : w * u 0 + w * u 1 + w * u 2 + u 1 + u 2 = 0 := by
    linear_combination h1 - (13 * u 0 + 21 * u 1 + 8 * u 2) * hw -
      (4 * w * u 0 + w * u 1 + 7 * w * u 2 - 3 * u 0 - 8 * u 1 - 3 * u 2) * hchar3
  have e2 : 2 * w * u 0 + 2 * w * u 2 + 2 * u 0 + 2 * u 1 + 2 * u 2 = 0 := by
    linear_combination h2 - (14 * u 0 + 8 * u 1 + 19 * u 2) * hw -
      (3 * w * u 0 + 6 * w * u 1 - w * u 2 - 8 * u 0 - 2 * u 1 - 7 * u 2) * hchar3
  have hu0 : u 0 = 0 := by
    linear_combination
      e0 + (2 * w + 1) * e1 + (2 * w) * e2 -
      (6 * u 0 + 2 * u 1 + 6 * u 2) * hw -
      (2 * w * u 1 + w * u 2 - 4 * u 0 - u 1 - 3 * u 2) * hchar3
  have hu1 : u 1 = 0 := by
    linear_combination
      (w + 1) * e0 + (2 * w + 1) * e1 + (w) * e2 -
      (5 * u 0 + 3 * u 1 + 6 * u 2) * hw -
      (w * u 1 + w * u 2 - 3 * u 0 - 2 * u 1 - 3 * u 2) * hchar3
  have hu2 : u 2 = 0 := by
    linear_combination
      e0 + (2 * w) * e1 + (w + 2) * e2 -
      (4 * u 0 + 2 * u 1 + 4 * u 2) * hw -
      (w * u 0 + w * u 1 + 2 * w * u 2 - u 0 - u 2) * hchar3
  have hu : u = 0 := by
    ext i
    fin_cases i <;> assumption
  rw [hu, zero_vecStarMul]

/-- Table 2 Row 2 (`main.tex` lines 726–731): over a characteristic-`3` perfect field `F` with
`w² + w + 2 = 0`, `starRowSpan (frobeniusEquiv F 3) (nonary19313GenMatrix w)` contains a nonzero
codeword of Hamming weight `11` (`u = ![0, w, 2]`, versus `[19, 3, 13]_9` printed). -/
theorem hammingMinDist_starRowSpan_nonary19313_le_eleven [DecidableEq F] {w : F}
    (hw : w ^ 2 + w + 2 = 0) :
    (starRowSpan (frobeniusEquiv F 3) (nonary19313GenMatrix w) :
      Set (Fin 19 → F)).hammingMinDist ≤ 11 := by
  have hchar3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  obtain ⟨_, t1, t2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    frobeniusEquiv_three_zpow_neg_powers hw
  have t1' : (frobeniusEquiv F 3).symm w = w ^ 3 := by simpa [zpow_neg_one] using t1
  have t2' : (frobeniusEquiv F 3 ^ 2).symm w = w := by simpa [zpow_neg] using t2
  have hp := nonary_pows hw
  have e7 : w * w ^ 3 + 2 * 2 = 0 := by
    simp only [hp]
    linear_combination 2 * hw
  have e8 : w * (w ^ 3) ^ 6 + 2 * w ^ 3 = 0 := by
    rw [← pow_mul]
    norm_num only
    simp only [hp]
    linear_combination 2 * hw + w * hchar3
  have e17 : w * 2 + 2 * w ^ 5 = 0 := by
    simp only [hp]
    linear_combination (2 * w) * hchar3
  let c : Fin 19 → F :=
    vecStarMul (frobeniusEquiv F 3) ![0, w, 2] (nonary19313GenMatrix w)
  have hc_mem : c ∈ starRowSpan (frobeniusEquiv F 3) (nonary19313GenMatrix w) :=
    mem_starRowSpan.mpr ⟨![0, w, 2], rfl⟩
  have hc2 : c 2 = 2 := by
    simp [c, vecStarMul_apply, Fin.sum_univ_three, nonary19313GenMatrix_def]
  have hc_ne : c ≠ 0 := by
    intro h0
    have h20 : (2 : F) = 0 := hc2 ▸ congrFun h0 2
    exact one_ne_zero (α := F) (by linear_combination hchar3 - h20)
  have hwt : hammingNorm c ≤ 11 := by
    rw [hammingNorm]
    refine le_trans (Finset.card_le_card (t := {1, 2, 4, 5, 6, 10, 12, 13, 14, 16, 18}) ?_)
      (by decide)
    intro j hj
    rw [Finset.mem_filter] at hj
    dsimp only [c] at hj
    rw [vecStarMul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at hj
    fin_cases j <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, or_true, true_or] at ⊢ <;>
      simp [nonary19313GenMatrix_def, t1', t2', map_ofNat, e7, e8, e17] at hj
  exact hwt.trans' (Set.hammingMinDist_le_hammingNorm
    (starRowSpan (frobeniusEquiv F 3) (nonary19313GenMatrix w)).zero_mem hc_mem hc_ne)

/-- Table 2 Row 2 (`main.tex` lines 726–731): over a characteristic-`3` perfect field `F`,
`starRowSpan (frobeniusEquiv F 3) (nonary19313GenMatrix w)` contains a nonzero codeword of
Hamming weight `12` (`u = ![0, 0, 1]`, versus `[19, 3, 13]_9` printed). -/
theorem hammingMinDist_starRowSpan_nonary19313_le_twelve [DecidableEq F] (w : F) :
    (starRowSpan (frobeniusEquiv F 3) (nonary19313GenMatrix w) :
      Set (Fin 19 → F)).hammingMinDist ≤ 12 := by
  let c : Fin 19 → F :=
    vecStarMul (frobeniusEquiv F 3) ![0, 0, 1] (nonary19313GenMatrix w)
  have hc_mem : c ∈ starRowSpan (frobeniusEquiv F 3) (nonary19313GenMatrix w) :=
    mem_starRowSpan.mpr ⟨![0, 0, 1], rfl⟩
  have hc2 : c 2 = 1 := by
    simp [c, vecStarMul_apply, Fin.sum_univ_three, nonary19313GenMatrix_def]
  have hc_ne : c ≠ 0 := fun h0 ↦ one_ne_zero (α := F) (hc2 ▸ congrFun h0 2)
  have hwt : hammingNorm c ≤ 12 := by
    rw [hammingNorm]
    refine le_trans (Finset.card_le_card (t := {2, 5, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18}) ?_)
      (by decide)
    intro j hj
    rw [Finset.mem_filter] at hj
    dsimp only [c] at hj
    rw [vecStarMul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at hj
    fin_cases j <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, or_true, true_or] at ⊢
    all_goals
      simp [nonary19313GenMatrix_def] at hj
  exact hwt.trans' (Set.hammingMinDist_le_hammingNorm
    (starRowSpan (frobeniusEquiv F 3) (nonary19313GenMatrix w)).zero_mem hc_mem hc_ne)

/-- Table 2 Row 3 (`main.tex` lines 734–741): over a characteristic-`3` perfect field `F` with
`w² + w + 2 = 0`, repairing the printed `w^w` entry at `(4, 11)` via `c310 = 0` yields a left
`(frobeniusEquiv F 3)`-`*`-LCD code `starRowSpan (frobeniusEquiv F 3) (nonary195GenMatrix w 0)`. -/
theorem isLeftStarLCD_starRowSpan_nonary195_zero {w : F} (hw : w ^ 2 + w + 2 = 0) :
    Submodule.IsLeftStarLCD (frobeniusEquiv F 3)
      (starRowSpan (frobeniusEquiv F 3) (nonary195GenMatrix w 0)) := by
  rw [Submodule.isLeftStarLCD_iff_forall]
  intro x hx horth
  obtain ⟨u, rfl⟩ := mem_starRowSpan.mp hx
  have hu := nonary195_zero_starDot_sys hw u
    (horth _ (mem_starRowSpan.mpr ⟨![1, 0, 0, 0, 0], rfl⟩))
    (horth _ (mem_starRowSpan.mpr ⟨![0, 1, 0, 0, 0], rfl⟩))
    (horth _ (mem_starRowSpan.mpr ⟨![0, 0, 1, 0, 0], rfl⟩))
    (horth _ (mem_starRowSpan.mpr ⟨![0, 0, 0, 1, 0], rfl⟩))
    (horth _ (mem_starRowSpan.mpr ⟨![0, 0, 0, 0, 1], rfl⟩))
  rw [hu, zero_vecStarMul]

end NonaryTableCodes

end Matrix

end Papers.arxiv_2411_09829
