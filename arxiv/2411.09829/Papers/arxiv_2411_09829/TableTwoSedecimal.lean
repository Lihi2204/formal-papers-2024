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
# Left `*-LCD` and Minimum-Distance Theorems for Table 2 Row 4 over `GF(16)`

This module formalizes Table 2 Row 4 in `main.tex`
(`arXiv:2411.09829v1`, Section 3.1, lines 744–751) inside `namespace Papers.«arxiv-2411.09829»`:

* `Matrix.isLeftStarLCD_starRowSpan_sedecimal17610` proves that
  `starRowSpan (frobeniusEquiv F 2) (sedecimal17610GenMatrix w)` is left
  `(frobeniusEquiv F 2)`-`*`-LCD over any characteristic-`2` perfect field `F` with
  `w ^ 4 + w + 1 = 0`.
* `Matrix.hammingMinDist_starRowSpan_sedecimal17610_le_nine` exhibits the nonzero codeword
  `vecStarMul (frobeniusEquiv F 2) ![0, 0, 0, 1, 0, w ^ 6] (sedecimal17610GenMatrix w)` of Hamming
  weight `9` (`< 10`, versus `[17, 6, 10]_{16}` printed).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2411.09829»`:

* `Matrix.isLeftStarLCD_starRowSpan_sedecimal17610`,
  `Matrix.hammingMinDist_starRowSpan_sedecimal17610_le_nine`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2411.09829v1`, Section 3.1,
lines 744–751):
* Table 2 Row 4 (`lines 744–751`): `Matrix.isLeftStarLCD_starRowSpan_sedecimal17610`,
  `Matrix.hammingMinDist_starRowSpan_sedecimal17610_le_nine`.

-/

public section

namespace Papers.arxiv_2411_09829

namespace Matrix

open _root_.Matrix

/-! ### Table 2 Row 4 over `GF(16)` -/

section SedecimalTableCodes

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]

private theorem frobeniusEquiv_two_symm_of_quart {w : F} (hw : w ^ 4 + w + 1 = 0) :
    (frobeniusEquiv F 2).symm w = w ^ 8 ∧ w ^ 4 = w + 1 ∧ w ^ 8 = w ^ 2 + 1 ∧ w ^ 15 = 1 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hw4 : w ^ 4 = w + 1 := by linear_combination hw - (w + 1) * h2
  have hw8 : w ^ 8 = w ^ 2 + 1 := by
    calc
      w ^ 8 = (w ^ 4) ^ 2 := by ring
      _ = (w + 1) ^ 2 := by rw [hw4]
      _ = w ^ 2 + 1 := by linear_combination w * h2
  have hw15 : w ^ 15 = 1 := by
    linear_combination
      (w ^ 11 - w ^ 8 - w ^ 7 + w ^ 5 + 2 * w ^ 4 + w ^ 3 - w ^ 2 - 3 * w - 3) * hw +
      (2 * w ^ 2 + 3 * w + 1) * h2
  have hinv : (frobeniusEquiv F 2).symm w = w ^ 8 := by
    apply (frobeniusEquiv F 2 : F ≃+* F).injective
    rw [RingEquiv.apply_symm_apply, frobeniusEquiv_def]
    calc
      w = w ^ 15 * w := by rw [hw15]; ring
      _ = (w ^ 8) ^ 2 := by ring
  exact ⟨hinv, hw4, hw8, hw15⟩

private theorem frobeniusEquiv_two_zpow_neg_powers {w : F} (hw : w ^ 4 + w + 1 = 0) :
    ((frobeniusEquiv F 2) ^ (0 : ℤ)) w = w ∧
    ((frobeniusEquiv F 2) ^ (-1 : ℤ)) w = w ^ 8 ∧
    ((frobeniusEquiv F 2) ^ (-2 : ℤ)) w = w ^ 4 ∧
    ((frobeniusEquiv F 2) ^ (-3 : ℤ)) w = w ^ 2 ∧
    ((frobeniusEquiv F 2) ^ (-4 : ℤ)) w = w ∧
    ((frobeniusEquiv F 2) ^ (-5 : ℤ)) w = w ^ 8 ∧
    ((frobeniusEquiv F 2) ^ (-6 : ℤ)) w = w ^ 4 ∧
    ((frobeniusEquiv F 2) ^ (-7 : ℤ)) w = w ^ 2 ∧
    ((frobeniusEquiv F 2) ^ (-8 : ℤ)) w = w ∧
    ((frobeniusEquiv F 2) ^ (-9 : ℤ)) w = w ^ 8 ∧
    ((frobeniusEquiv F 2) ^ (-10 : ℤ)) w = w ^ 4 ∧
    ((frobeniusEquiv F 2) ^ (-11 : ℤ)) w = w ^ 2 ∧
    ((frobeniusEquiv F 2) ^ (-12 : ℤ)) w = w ∧
    ((frobeniusEquiv F 2) ^ (-13 : ℤ)) w = w ^ 8 ∧
    ((frobeniusEquiv F 2) ^ (-14 : ℤ)) w = w ^ 4 ∧
    ((frobeniusEquiv F 2) ^ (-15 : ℤ)) w = w ^ 2 ∧
    ((frobeniusEquiv F 2) ^ (-16 : ℤ)) w = w := by
  have hchar2 : (2 : F) = 0 := CharTwo.two_eq_zero
  obtain ⟨hinv1, hw4, hw8, _⟩ := frobeniusEquiv_two_symm_of_quart hw
  have hinv2 : (frobeniusEquiv F 2).symm (w ^ 8) = w ^ 4 := by
    apply (frobeniusEquiv F 2 : F ≃+* F).injective
    rw [RingEquiv.apply_symm_apply, frobeniusEquiv_def]
    calc
      w ^ 8 = w ^ 2 + 1 := hw8
      _ = (w + 1) ^ 2 := by linear_combination -w * hchar2
      _ = (w ^ 4) ^ 2 := by rw [hw4]
  have hinv3 : (frobeniusEquiv F 2).symm (w ^ 4) = w ^ 2 := by
    apply (frobeniusEquiv F 2 : F ≃+* F).injective
    rw [RingEquiv.apply_symm_apply, frobeniusEquiv_def]
    ring
  have hinv4 : (frobeniusEquiv F 2).symm (w ^ 2) = w := by
    apply (frobeniusEquiv F 2 : F ≃+* F).injective
    rw [RingEquiv.apply_symm_apply, frobeniusEquiv_def]
  have step (k : ℕ) :
      ((frobeniusEquiv F 2) ^ (k + 1)).symm w =
        (frobeniusEquiv F 2).symm (((frobeniusEquiv F 2) ^ k).symm w) := by
    rw [pow_succ]
    apply ((frobeniusEquiv F 2) ^ k * frobeniusEquiv F 2).injective
    change ((frobeniusEquiv F 2) ^ k * frobeniusEquiv F 2)
      (((frobeniusEquiv F 2) ^ k * frobeniusEquiv F 2).symm w) =
      ((frobeniusEquiv F 2) ^ k)
        ((frobeniusEquiv F 2) ((frobeniusEquiv F 2).symm (((frobeniusEquiv F 2) ^ k).symm w)))
    simp
  have s1 : ((frobeniusEquiv F 2) ^ 1).symm w = w ^ 8 := by simp [hinv1]
  have s2 : ((frobeniusEquiv F 2) ^ 2).symm w = w ^ 4 := by rw [step 1, s1, hinv2]
  have s3 : ((frobeniusEquiv F 2) ^ 3).symm w = w ^ 2 := by rw [step 2, s2, hinv3]
  have s4 : ((frobeniusEquiv F 2) ^ 4).symm w = w := by rw [step 3, s3, hinv4]
  have s5 : ((frobeniusEquiv F 2) ^ 5).symm w = w ^ 8 := by rw [step 4, s4, hinv1]
  have s6 : ((frobeniusEquiv F 2) ^ 6).symm w = w ^ 4 := by rw [step 5, s5, hinv2]
  have s7 : ((frobeniusEquiv F 2) ^ 7).symm w = w ^ 2 := by rw [step 6, s6, hinv3]
  have s8 : ((frobeniusEquiv F 2) ^ 8).symm w = w := by rw [step 7, s7, hinv4]
  have s9 : ((frobeniusEquiv F 2) ^ 9).symm w = w ^ 8 := by rw [step 8, s8, hinv1]
  have s10 : ((frobeniusEquiv F 2) ^ 10).symm w = w ^ 4 := by rw [step 9, s9, hinv2]
  have s11 : ((frobeniusEquiv F 2) ^ 11).symm w = w ^ 2 := by rw [step 10, s10, hinv3]
  have s12 : ((frobeniusEquiv F 2) ^ 12).symm w = w := by rw [step 11, s11, hinv4]
  have s13 : ((frobeniusEquiv F 2) ^ 13).symm w = w ^ 8 := by rw [step 12, s12, hinv1]
  have s14 : ((frobeniusEquiv F 2) ^ 14).symm w = w ^ 4 := by rw [step 13, s13, hinv2]
  have s15 : ((frobeniusEquiv F 2) ^ 15).symm w = w ^ 2 := by rw [step 14, s14, hinv3]
  have s16 : ((frobeniusEquiv F 2) ^ 16).symm w = w := by rw [step 15, s15, hinv4]
  exact ⟨rfl, by simpa [zpow_negSucc] using s1, by simpa [zpow_negSucc] using s2,
    by simpa [zpow_negSucc] using s3, by simpa [zpow_negSucc] using s4,
    by simpa [zpow_negSucc] using s5, by simpa [zpow_negSucc] using s6,
    by simpa [zpow_negSucc] using s7, by simpa [zpow_negSucc] using s8,
    by simpa [zpow_negSucc] using s9, by simpa [zpow_negSucc] using s10,
    by simpa [zpow_negSucc] using s11, by simpa [zpow_negSucc] using s12,
    by simpa [zpow_negSucc] using s13, by simpa [zpow_negSucc] using s14,
    by simpa [zpow_negSucc] using s15, by simpa [zpow_negSucc] using s16⟩
private theorem quart_pows_base {w : F} (hw : w ^ 4 + w + 1 = 0) :
    (w ^ 4 = w + 1) ∧
    (w ^ 5 = w ^ 2 + w) ∧
    (w ^ 6 = w ^ 3 + w ^ 2) ∧
    (w ^ 7 = w ^ 3 + w + 1) ∧
    (w ^ 8 = w ^ 2 + 1) ∧
    (w ^ 9 = w ^ 3 + w) ∧
    (w ^ 10 = w ^ 2 + w + 1) ∧
    (w ^ 11 = w ^ 3 + w ^ 2 + w) ∧
    (w ^ 12 = w ^ 3 + w ^ 2 + w + 1) ∧
    (w ^ 13 = w ^ 3 + w ^ 2 + 1) ∧
    (w ^ 14 = w ^ 3 + 1) ∧
    (w ^ 15 = 1) := by
  have hchar2 : (2 : F) = 0 := CharTwo.two_eq_zero
  obtain ⟨_, hw4, hw8, hw15⟩ := frobeniusEquiv_two_symm_of_quart hw
  have p4 : w ^ 4 = w + 1 := hw4
  have p5 : w ^ 5 = w ^ 2 + w := by
    calc w ^ 5 = w * w ^ 4 := by ring
      _ = w * (w + 1) := by rw [hw4]
      _ = w ^ 2 + w := by ring
  have p6 : w ^ 6 = w ^ 3 + w ^ 2 := by
    calc w ^ 6 = w * w ^ 5 := by ring
      _ = w * (w ^ 2 + w) := by rw [p5]
      _ = w ^ 3 + w ^ 2 := by ring
  have p7 : w ^ 7 = w ^ 3 + w + 1 := by
    calc w ^ 7 = w * w ^ 6 := by ring
      _ = w * (w ^ 3 + w ^ 2) := by rw [p6]
      _ = w ^ 4 + w ^ 3 := by ring
      _ = w ^ 3 + w + 1 := by rw [hw4]; ring
  have p8 : w ^ 8 = w ^ 2 + 1 := hw8
  have p9 : w ^ 9 = w ^ 3 + w := by
    calc w ^ 9 = w * w ^ 8 := by ring
      _ = w * (w ^ 2 + 1) := by rw [hw8]
      _ = w ^ 3 + w := by ring
  have p10 : w ^ 10 = w ^ 2 + w + 1 := by
    calc w ^ 10 = w * w ^ 9 := by ring
      _ = w * (w ^ 3 + w) := by rw [p9]
      _ = w ^ 4 + w ^ 2 := by ring
      _ = w ^ 2 + w + 1 := by rw [hw4]; ring
  have p11 : w ^ 11 = w ^ 3 + w ^ 2 + w := by
    calc w ^ 11 = w * w ^ 10 := by ring
      _ = w * (w ^ 2 + w + 1) := by rw [p10]
      _ = w ^ 3 + w ^ 2 + w := by ring
  have p12 : w ^ 12 = w ^ 3 + w ^ 2 + w + 1 := by
    calc w ^ 12 = w * w ^ 11 := by ring
      _ = w * (w ^ 3 + w ^ 2 + w) := by rw [p11]
      _ = w ^ 4 + w ^ 3 + w ^ 2 := by ring
      _ = w ^ 3 + w ^ 2 + w + 1 := by rw [hw4]; ring
  have p13 : w ^ 13 = w ^ 3 + w ^ 2 + 1 := by
    calc w ^ 13 = w * w ^ 12 := by ring
      _ = w * (w ^ 3 + w ^ 2 + w + 1) := by rw [p12]
      _ = w ^ 4 + w ^ 3 + w ^ 2 + w := by ring
      _ = w ^ 3 + w ^ 2 + 1 := by rw [hw4]; linear_combination w * hchar2
  have p14 : w ^ 14 = w ^ 3 + 1 := by
    calc w ^ 14 = w * w ^ 13 := by ring
      _ = w * (w ^ 3 + w ^ 2 + 1) := by rw [p13]
      _ = w ^ 4 + w ^ 3 + w := by ring
      _ = w ^ 3 + 1 := by rw [hw4]; linear_combination w * hchar2
  exact ⟨p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, hw15⟩

private theorem quart_pows_a {w : F} (hw : w ^ 4 + w + 1 = 0) :
    (w ^ 4 = w + 1) ∧
    (w ^ 5 = w ^ 2 + w) ∧
    (w ^ 6 = w ^ 3 + w ^ 2) ∧
    (w ^ 7 = w ^ 3 + w + 1) ∧
    (w ^ 8 = w ^ 2 + 1) ∧
    (w ^ 9 = w ^ 3 + w) ∧
    (w ^ 10 = w ^ 2 + w + 1) ∧
    (w ^ 11 = w ^ 3 + w ^ 2 + w) ∧
    (w ^ 12 = w ^ 3 + w ^ 2 + w + 1) ∧
    (w ^ 13 = w ^ 3 + w ^ 2 + 1) ∧
    (w ^ 14 = w ^ 3 + 1) ∧
    (w ^ 16 = w) ∧
    (w ^ 17 = w ^ 2) ∧
    (w ^ 18 = w ^ 3) ∧
    (w ^ 19 = w + 1) ∧
    (w ^ 20 = w ^ 2 + w) ∧
    (w ^ 21 = w ^ 3 + w ^ 2) ∧
    (w ^ 22 = w ^ 3 + w + 1) ∧
    (w ^ 24 = w ^ 3 + w) ∧
    (w ^ 26 = w ^ 3 + w ^ 2 + w) ∧
    (w ^ 28 = w ^ 3 + w ^ 2 + 1) ∧
    (w ^ 30 = 1) ∧
    (w ^ 32 = w ^ 2) ∧
    (w ^ 34 = w + 1) ∧
    (w ^ 36 = w ^ 3 + w ^ 2) ∧
    (w ^ 38 = w ^ 2 + 1) ∧
    (w ^ 40 = w ^ 2 + w + 1) ∧
    (w ^ 42 = w ^ 3 + w ^ 2 + w + 1) ∧
    (w ^ 44 = w ^ 3 + 1) ∧
    (w ^ 46 = w) ∧
    (w ^ 48 = w ^ 3) ∧
    (w ^ 50 = w ^ 2 + w) ∧
    (w ^ 52 = w ^ 3 + w + 1) ∧
    (w ^ 54 = w ^ 3 + w) ∧
    (w ^ 58 = w ^ 3 + w ^ 2 + 1) ∧
    (w ^ 60 = 1) ∧
    (w ^ 62 = w ^ 2) ∧
    (w ^ 64 = w + 1) ∧
    (w ^ 68 = w ^ 2 + 1) ∧
    (w ^ 72 = w ^ 3 + w ^ 2 + w + 1) := by
  obtain ⟨p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, hw15⟩ := quart_pows_base hw
  exact ⟨
    p4,
    p5,
    p6,
    p7,
    p8,
    p9,
    p10,
    p11,
    p12,
    p13,
    p14,
    by rw [show (16 : ℕ) = 15 * 1 + 1 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (17 : ℕ) = 15 * 1 + 2 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (18 : ℕ) = 15 * 1 + 3 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (19 : ℕ) = 15 * 1 + 4 by decide, pow_add, pow_mul, hw15, p4]; ring,
    by rw [show (20 : ℕ) = 15 * 1 + 5 by decide, pow_add, pow_mul, hw15, p5]; ring,
    by rw [show (21 : ℕ) = 15 * 1 + 6 by decide, pow_add, pow_mul, hw15, p6]; ring,
    by rw [show (22 : ℕ) = 15 * 1 + 7 by decide, pow_add, pow_mul, hw15, p7]; ring,
    by rw [show (24 : ℕ) = 15 * 1 + 9 by decide, pow_add, pow_mul, hw15, p9]; ring,
    by rw [show (26 : ℕ) = 15 * 1 + 11 by decide, pow_add, pow_mul, hw15, p11]; ring,
    by rw [show (28 : ℕ) = 15 * 1 + 13 by decide, pow_add, pow_mul, hw15, p13]; ring,
    by rw [show (30 : ℕ) = 15 * 2 + 0 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (32 : ℕ) = 15 * 2 + 2 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (34 : ℕ) = 15 * 2 + 4 by decide, pow_add, pow_mul, hw15, p4]; ring,
    by rw [show (36 : ℕ) = 15 * 2 + 6 by decide, pow_add, pow_mul, hw15, p6]; ring,
    by rw [show (38 : ℕ) = 15 * 2 + 8 by decide, pow_add, pow_mul, hw15, p8]; ring,
    by rw [show (40 : ℕ) = 15 * 2 + 10 by decide, pow_add, pow_mul, hw15, p10]; ring,
    by rw [show (42 : ℕ) = 15 * 2 + 12 by decide, pow_add, pow_mul, hw15, p12]; ring,
    by rw [show (44 : ℕ) = 15 * 2 + 14 by decide, pow_add, pow_mul, hw15, p14]; ring,
    by rw [show (46 : ℕ) = 15 * 3 + 1 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (48 : ℕ) = 15 * 3 + 3 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (50 : ℕ) = 15 * 3 + 5 by decide, pow_add, pow_mul, hw15, p5]; ring,
    by rw [show (52 : ℕ) = 15 * 3 + 7 by decide, pow_add, pow_mul, hw15, p7]; ring,
    by rw [show (54 : ℕ) = 15 * 3 + 9 by decide, pow_add, pow_mul, hw15, p9]; ring,
    by rw [show (58 : ℕ) = 15 * 3 + 13 by decide, pow_add, pow_mul, hw15, p13]; ring,
    by rw [show (60 : ℕ) = 15 * 4 + 0 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (62 : ℕ) = 15 * 4 + 2 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (64 : ℕ) = 15 * 4 + 4 by decide, pow_add, pow_mul, hw15, p4]; ring,
    by rw [show (68 : ℕ) = 15 * 4 + 8 by decide, pow_add, pow_mul, hw15, p8]; ring,
    by rw [show (72 : ℕ) = 15 * 4 + 12 by decide, pow_add, pow_mul, hw15, p12]; ring⟩

private theorem quart_pows_b {w : F} (hw : w ^ 4 + w + 1 = 0) :
    (w ^ 74 = w ^ 3 + 1) ∧
    (w ^ 76 = w) ∧
    (w ^ 78 = w ^ 3) ∧
    (w ^ 80 = w ^ 2 + w) ∧
    (w ^ 88 = w ^ 3 + w ^ 2 + 1) ∧
    (w ^ 92 = w ^ 2) ∧
    (w ^ 96 = w ^ 3 + w ^ 2) ∧
    (w ^ 100 = w ^ 2 + w + 1) ∧
    (w ^ 104 = w ^ 3 + 1) ∧
    (w ^ 108 = w ^ 3) ∧
    (w ^ 112 = w ^ 3 + w + 1) ∧
    (w ^ 116 = w ^ 3 + w ^ 2 + w) ∧
    (w ^ 120 = 1) ∧
    (w ^ 128 = w ^ 2 + 1) ∧
    (w ^ 132 = w ^ 3 + w ^ 2 + w + 1) ∧
    (w ^ 136 = w) ∧
    (w ^ 140 = w ^ 2 + w) ∧
    (w ^ 144 = w ^ 3 + w) ∧
    (w ^ 164 = w ^ 3 + 1) ∧
    (w ^ 172 = w ^ 3 + w + 1) ∧
    (w ^ 176 = w ^ 3 + w ^ 2 + w) ∧
    (w ^ 180 = 1) ∧
    (w ^ 184 = w + 1) ∧
    (w ^ 192 = w ^ 3 + w ^ 2 + w + 1) ∧
    (w ^ 196 = w) ∧
    (w ^ 200 = w ^ 2 + w) ∧
    (w ^ 204 = w ^ 3 + w) ∧
    (w ^ 208 = w ^ 3 + w ^ 2 + 1) ∧
    (w ^ 212 = w ^ 2) ∧
    (w ^ 216 = w ^ 3 + w ^ 2) ∧
    (w ^ 220 = w ^ 2 + w + 1) ∧
    (w ^ 228 = w ^ 3) ∧
    (w ^ 232 = w ^ 3 + w + 1) ∧
    (w ^ 236 = w ^ 3 + w ^ 2 + w) ∧
    (w ^ 240 = 1) ∧
    (w ^ 244 = w + 1) ∧
    (w ^ 248 = w ^ 2 + 1) ∧
    (w ^ 256 = w) ∧
    (w ^ 260 = w ^ 2 + w) ∧
    (w ^ 264 = w ^ 3 + w) := by
  obtain ⟨p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, hw15⟩ := quart_pows_base hw
  exact ⟨
    by rw [show (74 : ℕ) = 15 * 4 + 14 by decide, pow_add, pow_mul, hw15, p14]; ring,
    by rw [show (76 : ℕ) = 15 * 5 + 1 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (78 : ℕ) = 15 * 5 + 3 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (80 : ℕ) = 15 * 5 + 5 by decide, pow_add, pow_mul, hw15, p5]; ring,
    by rw [show (88 : ℕ) = 15 * 5 + 13 by decide, pow_add, pow_mul, hw15, p13]; ring,
    by rw [show (92 : ℕ) = 15 * 6 + 2 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (96 : ℕ) = 15 * 6 + 6 by decide, pow_add, pow_mul, hw15, p6]; ring,
    by rw [show (100 : ℕ) = 15 * 6 + 10 by decide, pow_add, pow_mul, hw15, p10]; ring,
    by rw [show (104 : ℕ) = 15 * 6 + 14 by decide, pow_add, pow_mul, hw15, p14]; ring,
    by rw [show (108 : ℕ) = 15 * 7 + 3 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (112 : ℕ) = 15 * 7 + 7 by decide, pow_add, pow_mul, hw15, p7]; ring,
    by rw [show (116 : ℕ) = 15 * 7 + 11 by decide, pow_add, pow_mul, hw15, p11]; ring,
    by rw [show (120 : ℕ) = 15 * 8 + 0 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (128 : ℕ) = 15 * 8 + 8 by decide, pow_add, pow_mul, hw15, p8]; ring,
    by rw [show (132 : ℕ) = 15 * 8 + 12 by decide, pow_add, pow_mul, hw15, p12]; ring,
    by rw [show (136 : ℕ) = 15 * 9 + 1 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (140 : ℕ) = 15 * 9 + 5 by decide, pow_add, pow_mul, hw15, p5]; ring,
    by rw [show (144 : ℕ) = 15 * 9 + 9 by decide, pow_add, pow_mul, hw15, p9]; ring,
    by rw [show (164 : ℕ) = 15 * 10 + 14 by decide, pow_add, pow_mul, hw15, p14]; ring,
    by rw [show (172 : ℕ) = 15 * 11 + 7 by decide, pow_add, pow_mul, hw15, p7]; ring,
    by rw [show (176 : ℕ) = 15 * 11 + 11 by decide, pow_add, pow_mul, hw15, p11]; ring,
    by rw [show (180 : ℕ) = 15 * 12 + 0 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (184 : ℕ) = 15 * 12 + 4 by decide, pow_add, pow_mul, hw15, p4]; ring,
    by rw [show (192 : ℕ) = 15 * 12 + 12 by decide, pow_add, pow_mul, hw15, p12]; ring,
    by rw [show (196 : ℕ) = 15 * 13 + 1 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (200 : ℕ) = 15 * 13 + 5 by decide, pow_add, pow_mul, hw15, p5]; ring,
    by rw [show (204 : ℕ) = 15 * 13 + 9 by decide, pow_add, pow_mul, hw15, p9]; ring,
    by rw [show (208 : ℕ) = 15 * 13 + 13 by decide, pow_add, pow_mul, hw15, p13]; ring,
    by rw [show (212 : ℕ) = 15 * 14 + 2 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (216 : ℕ) = 15 * 14 + 6 by decide, pow_add, pow_mul, hw15, p6]; ring,
    by rw [show (220 : ℕ) = 15 * 14 + 10 by decide, pow_add, pow_mul, hw15, p10]; ring,
    by rw [show (228 : ℕ) = 15 * 15 + 3 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (232 : ℕ) = 15 * 15 + 7 by decide, pow_add, pow_mul, hw15, p7]; ring,
    by rw [show (236 : ℕ) = 15 * 15 + 11 by decide, pow_add, pow_mul, hw15, p11]; ring,
    by rw [show (240 : ℕ) = 15 * 16 + 0 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (244 : ℕ) = 15 * 16 + 4 by decide, pow_add, pow_mul, hw15, p4]; ring,
    by rw [show (248 : ℕ) = 15 * 16 + 8 by decide, pow_add, pow_mul, hw15, p8]; ring,
    by rw [show (256 : ℕ) = 15 * 17 + 1 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (260 : ℕ) = 15 * 17 + 5 by decide, pow_add, pow_mul, hw15, p5]; ring,
    by rw [show (264 : ℕ) = 15 * 17 + 9 by decide, pow_add, pow_mul, hw15, p9]; ring⟩

private theorem quart_pows_c {w : F} (hw : w ^ 4 + w + 1 = 0) :
    (w ^ 272 = w ^ 2) ∧
    (w ^ 280 = w ^ 2 + w + 1) ∧
    (w ^ 296 = w ^ 3 + w ^ 2 + w) ∧
    (w ^ 320 = w ^ 2 + w) ∧
    (w ^ 344 = w ^ 3 + 1) ∧
    (w ^ 360 = 1) ∧
    (w ^ 368 = w ^ 2 + 1) ∧
    (w ^ 384 = w ^ 3 + w) ∧
    (w ^ 392 = w ^ 2) ∧
    (w ^ 408 = w ^ 3) ∧
    (w ^ 416 = w ^ 3 + w ^ 2 + w) ∧
    (w ^ 424 = w + 1) ∧
    (w ^ 432 = w ^ 3 + w ^ 2 + w + 1) ∧
    (w ^ 456 = w ^ 3 + w ^ 2) ∧
    (w ^ 472 = w ^ 3 + w + 1) ∧
    (w ^ 480 = 1) ∧
    (w ^ 488 = w ^ 2 + 1) ∧
    (w ^ 576 = w ^ 3 + w ^ 2) ∧
    (w ^ 600 = 1) ∧
    (w ^ 616 = w) ∧
    (w ^ 624 = w ^ 3 + w) ∧
    (w ^ 648 = w ^ 3) ∧
    (w ^ 664 = w + 1) ∧
    (w ^ 672 = w ^ 3 + w ^ 2 + w + 1) ∧
    (w ^ 680 = w ^ 2 + w) ∧
    (w ^ 744 = w ^ 3 + w) ∧
    (w ^ 752 = w ^ 2) ∧
    (w ^ 776 = w ^ 3 + w ^ 2 + w) ∧
    (w ^ 792 = w ^ 3 + w ^ 2 + w + 1) ∧
    (w ^ 800 = w ^ 2 + w) ∧
    (w ^ 808 = w ^ 3 + w ^ 2 + 1) ∧
    (w ^ 816 = w ^ 3 + w ^ 2) ∧
    (w ^ 832 = w ^ 3 + w + 1) ∧
    (w ^ 840 = 1) ∧
    (w ^ 856 = w) ∧
    (w ^ 864 = w ^ 3 + w) ∧
    (w ^ 872 = w ^ 2) ∧
    (w ^ 880 = w ^ 2 + w + 1) ∧
    (w ^ 904 = w + 1) ∧
    (w ^ 936 = w ^ 3 + w ^ 2) := by
  obtain ⟨p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, hw15⟩ := quart_pows_base hw
  exact ⟨
    by rw [show (272 : ℕ) = 15 * 18 + 2 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (280 : ℕ) = 15 * 18 + 10 by decide, pow_add, pow_mul, hw15, p10]; ring,
    by rw [show (296 : ℕ) = 15 * 19 + 11 by decide, pow_add, pow_mul, hw15, p11]; ring,
    by rw [show (320 : ℕ) = 15 * 21 + 5 by decide, pow_add, pow_mul, hw15, p5]; ring,
    by rw [show (344 : ℕ) = 15 * 22 + 14 by decide, pow_add, pow_mul, hw15, p14]; ring,
    by rw [show (360 : ℕ) = 15 * 24 + 0 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (368 : ℕ) = 15 * 24 + 8 by decide, pow_add, pow_mul, hw15, p8]; ring,
    by rw [show (384 : ℕ) = 15 * 25 + 9 by decide, pow_add, pow_mul, hw15, p9]; ring,
    by rw [show (392 : ℕ) = 15 * 26 + 2 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (408 : ℕ) = 15 * 27 + 3 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (416 : ℕ) = 15 * 27 + 11 by decide, pow_add, pow_mul, hw15, p11]; ring,
    by rw [show (424 : ℕ) = 15 * 28 + 4 by decide, pow_add, pow_mul, hw15, p4]; ring,
    by rw [show (432 : ℕ) = 15 * 28 + 12 by decide, pow_add, pow_mul, hw15, p12]; ring,
    by rw [show (456 : ℕ) = 15 * 30 + 6 by decide, pow_add, pow_mul, hw15, p6]; ring,
    by rw [show (472 : ℕ) = 15 * 31 + 7 by decide, pow_add, pow_mul, hw15, p7]; ring,
    by rw [show (480 : ℕ) = 15 * 32 + 0 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (488 : ℕ) = 15 * 32 + 8 by decide, pow_add, pow_mul, hw15, p8]; ring,
    by rw [show (576 : ℕ) = 15 * 38 + 6 by decide, pow_add, pow_mul, hw15, p6]; ring,
    by rw [show (600 : ℕ) = 15 * 40 + 0 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (616 : ℕ) = 15 * 41 + 1 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (624 : ℕ) = 15 * 41 + 9 by decide, pow_add, pow_mul, hw15, p9]; ring,
    by rw [show (648 : ℕ) = 15 * 43 + 3 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (664 : ℕ) = 15 * 44 + 4 by decide, pow_add, pow_mul, hw15, p4]; ring,
    by rw [show (672 : ℕ) = 15 * 44 + 12 by decide, pow_add, pow_mul, hw15, p12]; ring,
    by rw [show (680 : ℕ) = 15 * 45 + 5 by decide, pow_add, pow_mul, hw15, p5]; ring,
    by rw [show (744 : ℕ) = 15 * 49 + 9 by decide, pow_add, pow_mul, hw15, p9]; ring,
    by rw [show (752 : ℕ) = 15 * 50 + 2 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (776 : ℕ) = 15 * 51 + 11 by decide, pow_add, pow_mul, hw15, p11]; ring,
    by rw [show (792 : ℕ) = 15 * 52 + 12 by decide, pow_add, pow_mul, hw15, p12]; ring,
    by rw [show (800 : ℕ) = 15 * 53 + 5 by decide, pow_add, pow_mul, hw15, p5]; ring,
    by rw [show (808 : ℕ) = 15 * 53 + 13 by decide, pow_add, pow_mul, hw15, p13]; ring,
    by rw [show (816 : ℕ) = 15 * 54 + 6 by decide, pow_add, pow_mul, hw15, p6]; ring,
    by rw [show (832 : ℕ) = 15 * 55 + 7 by decide, pow_add, pow_mul, hw15, p7]; ring,
    by rw [show (840 : ℕ) = 15 * 56 + 0 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (856 : ℕ) = 15 * 57 + 1 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (864 : ℕ) = 15 * 57 + 9 by decide, pow_add, pow_mul, hw15, p9]; ring,
    by rw [show (872 : ℕ) = 15 * 58 + 2 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (880 : ℕ) = 15 * 58 + 10 by decide, pow_add, pow_mul, hw15, p10]; ring,
    by rw [show (904 : ℕ) = 15 * 60 + 4 by decide, pow_add, pow_mul, hw15, p4]; ring,
    by rw [show (936 : ℕ) = 15 * 62 + 6 by decide, pow_add, pow_mul, hw15, p6]; ring⟩

private theorem quart_pows_d {w : F} (hw : w ^ 4 + w + 1 = 0) :
    (w ^ 25 = w ^ 2 + w + 1) ∧
    (w ^ 27 = w ^ 3 + w ^ 2 + w + 1) ∧
    (w ^ 29 = w ^ 3 + 1) ∧
    (w ^ 31 = w) ∧
    (w ^ 33 = w ^ 3) ∧
    (w ^ 35 = w ^ 2 + w) ∧
    (w ^ 37 = w ^ 3 + w + 1) ∧
    (w ^ 39 = w ^ 3 + w) ∧
    (w ^ 41 = w ^ 3 + w ^ 2 + w) ∧
    (w ^ 43 = w ^ 3 + w ^ 2 + 1) ∧
    (w ^ 45 = 1) ∧
    (w ^ 49 = w + 1) ∧
    (w ^ 51 = w ^ 3 + w ^ 2) ∧
    (w ^ 56 = w ^ 3 + w ^ 2 + w) ∧
    (w ^ 57 = w ^ 3 + w ^ 2 + w + 1) ∧
    (w ^ 73 = w ^ 3 + w ^ 2 + 1) ∧
    (w ^ 75 = 1) ∧
    (w ^ 81 = w ^ 3 + w ^ 2) ∧
    (w ^ 82 = w ^ 3 + w + 1) ∧
    (w ^ 83 = w ^ 2 + 1) ∧
    (w ^ 84 = w ^ 3 + w) ∧
    (w ^ 89 = w ^ 3 + 1) ∧
    (w ^ 90 = 1) ∧
    (w ^ 97 = w ^ 3 + w + 1) ∧
    (w ^ 98 = w ^ 2 + 1) ∧
    (w ^ 99 = w ^ 3 + w) ∧
    (w ^ 106 = w) ∧
    (w ^ 107 = w ^ 2) ∧
    (w ^ 160 = w ^ 2 + w + 1) ∧
    (w ^ 161 = w ^ 3 + w ^ 2 + w) ∧
    (w ^ 162 = w ^ 3 + w ^ 2 + w + 1) ∧
    (w ^ 163 = w ^ 3 + w ^ 2 + 1) ∧
    (w ^ 169 = w + 1) ∧
    (w ^ 173 = w ^ 2 + 1) ∧
    (w ^ 224 = w ^ 3 + 1) ∧
    (w ^ 226 = w) ∧
    (w ^ 227 = w ^ 2) ∧
    (w ^ 229 = w + 1) ∧
    (w ^ 288 = w ^ 3) ∧
    (w ^ 289 = w + 1) ∧
    (w ^ 290 = w ^ 2 + w) ∧
    (w ^ 291 = w ^ 3 + w ^ 2) ∧
    (w ^ 293 = w ^ 2 + 1) ∧
    (w ^ 304 = w + 1) ∧
    (w ^ 321 = w ^ 3 + w ^ 2) ∧
    (w ^ 322 = w ^ 3 + w + 1) ∧
    (w ^ 323 = w ^ 2 + 1) ∧
    (w ^ 324 = w ^ 3 + w) ∧
    (w ^ 325 = w ^ 2 + w + 1) ∧
    (w ^ 328 = w ^ 3 + w ^ 2 + 1) ∧
    (w ^ 352 = w ^ 3 + w + 1) ∧
    (w ^ 353 = w ^ 2 + 1) ∧
    (w ^ 354 = w ^ 3 + w) ∧
    (w ^ 355 = w ^ 2 + w + 1) ∧
    (w ^ 356 = w ^ 3 + w ^ 2 + w) ∧
    (w ^ 362 = w ^ 2) ∧
    (w ^ 376 = w) ∧
    (w ^ 385 = w ^ 2 + w + 1) ∧
    (w ^ 386 = w ^ 3 + w ^ 2 + w) ∧
    (w ^ 387 = w ^ 3 + w ^ 2 + w + 1) ∧
    (w ^ 389 = w ^ 3 + 1) ∧
    (w ^ 393 = w ^ 3) ∧
    (w ^ 440 = w ^ 2 + w) ∧
    (w ^ 464 = w ^ 3 + 1) ∧
    (w ^ 704 = w ^ 3 + 1) ∧
    (w ^ 705 = 1) ∧
    (w ^ 706 = w) ∧
    (w ^ 707 = w ^ 2) ∧
    (w ^ 709 = w + 1) ∧
    (w ^ 740 = w ^ 2 + w) := by
  obtain ⟨p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, hw15⟩ := quart_pows_base hw
  exact ⟨
    by rw [show (25 : ℕ) = 15 * 1 + 10 by decide, pow_add, pow_mul, hw15, p10]; ring,
    by rw [show (27 : ℕ) = 15 * 1 + 12 by decide, pow_add, pow_mul, hw15, p12]; ring,
    by rw [show (29 : ℕ) = 15 * 1 + 14 by decide, pow_add, pow_mul, hw15, p14]; ring,
    by rw [show (31 : ℕ) = 15 * 2 + 1 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (33 : ℕ) = 15 * 2 + 3 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (35 : ℕ) = 15 * 2 + 5 by decide, pow_add, pow_mul, hw15, p5]; ring,
    by rw [show (37 : ℕ) = 15 * 2 + 7 by decide, pow_add, pow_mul, hw15, p7]; ring,
    by rw [show (39 : ℕ) = 15 * 2 + 9 by decide, pow_add, pow_mul, hw15, p9]; ring,
    by rw [show (41 : ℕ) = 15 * 2 + 11 by decide, pow_add, pow_mul, hw15, p11]; ring,
    by rw [show (43 : ℕ) = 15 * 2 + 13 by decide, pow_add, pow_mul, hw15, p13]; ring,
    by rw [show (45 : ℕ) = 15 * 3 + 0 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (49 : ℕ) = 15 * 3 + 4 by decide, pow_add, pow_mul, hw15, p4]; ring,
    by rw [show (51 : ℕ) = 15 * 3 + 6 by decide, pow_add, pow_mul, hw15, p6]; ring,
    by rw [show (56 : ℕ) = 15 * 3 + 11 by decide, pow_add, pow_mul, hw15, p11]; ring,
    by rw [show (57 : ℕ) = 15 * 3 + 12 by decide, pow_add, pow_mul, hw15, p12]; ring,
    by rw [show (73 : ℕ) = 15 * 4 + 13 by decide, pow_add, pow_mul, hw15, p13]; ring,
    by rw [show (75 : ℕ) = 15 * 5 + 0 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (81 : ℕ) = 15 * 5 + 6 by decide, pow_add, pow_mul, hw15, p6]; ring,
    by rw [show (82 : ℕ) = 15 * 5 + 7 by decide, pow_add, pow_mul, hw15, p7]; ring,
    by rw [show (83 : ℕ) = 15 * 5 + 8 by decide, pow_add, pow_mul, hw15, p8]; ring,
    by rw [show (84 : ℕ) = 15 * 5 + 9 by decide, pow_add, pow_mul, hw15, p9]; ring,
    by rw [show (89 : ℕ) = 15 * 5 + 14 by decide, pow_add, pow_mul, hw15, p14]; ring,
    by rw [show (90 : ℕ) = 15 * 6 + 0 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (97 : ℕ) = 15 * 6 + 7 by decide, pow_add, pow_mul, hw15, p7]; ring,
    by rw [show (98 : ℕ) = 15 * 6 + 8 by decide, pow_add, pow_mul, hw15, p8]; ring,
    by rw [show (99 : ℕ) = 15 * 6 + 9 by decide, pow_add, pow_mul, hw15, p9]; ring,
    by rw [show (106 : ℕ) = 15 * 7 + 1 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (107 : ℕ) = 15 * 7 + 2 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (160 : ℕ) = 15 * 10 + 10 by decide, pow_add, pow_mul, hw15, p10]; ring,
    by rw [show (161 : ℕ) = 15 * 10 + 11 by decide, pow_add, pow_mul, hw15, p11]; ring,
    by rw [show (162 : ℕ) = 15 * 10 + 12 by decide, pow_add, pow_mul, hw15, p12]; ring,
    by rw [show (163 : ℕ) = 15 * 10 + 13 by decide, pow_add, pow_mul, hw15, p13]; ring,
    by rw [show (169 : ℕ) = 15 * 11 + 4 by decide, pow_add, pow_mul, hw15, p4]; ring,
    by rw [show (173 : ℕ) = 15 * 11 + 8 by decide, pow_add, pow_mul, hw15, p8]; ring,
    by rw [show (224 : ℕ) = 15 * 14 + 14 by decide, pow_add, pow_mul, hw15, p14]; ring,
    by rw [show (226 : ℕ) = 15 * 15 + 1 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (227 : ℕ) = 15 * 15 + 2 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (229 : ℕ) = 15 * 15 + 4 by decide, pow_add, pow_mul, hw15, p4]; ring,
    by rw [show (288 : ℕ) = 15 * 19 + 3 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (289 : ℕ) = 15 * 19 + 4 by decide, pow_add, pow_mul, hw15, p4]; ring,
    by rw [show (290 : ℕ) = 15 * 19 + 5 by decide, pow_add, pow_mul, hw15, p5]; ring,
    by rw [show (291 : ℕ) = 15 * 19 + 6 by decide, pow_add, pow_mul, hw15, p6]; ring,
    by rw [show (293 : ℕ) = 15 * 19 + 8 by decide, pow_add, pow_mul, hw15, p8]; ring,
    by rw [show (304 : ℕ) = 15 * 20 + 4 by decide, pow_add, pow_mul, hw15, p4]; ring,
    by rw [show (321 : ℕ) = 15 * 21 + 6 by decide, pow_add, pow_mul, hw15, p6]; ring,
    by rw [show (322 : ℕ) = 15 * 21 + 7 by decide, pow_add, pow_mul, hw15, p7]; ring,
    by rw [show (323 : ℕ) = 15 * 21 + 8 by decide, pow_add, pow_mul, hw15, p8]; ring,
    by rw [show (324 : ℕ) = 15 * 21 + 9 by decide, pow_add, pow_mul, hw15, p9]; ring,
    by rw [show (325 : ℕ) = 15 * 21 + 10 by decide, pow_add, pow_mul, hw15, p10]; ring,
    by rw [show (328 : ℕ) = 15 * 21 + 13 by decide, pow_add, pow_mul, hw15, p13]; ring,
    by rw [show (352 : ℕ) = 15 * 23 + 7 by decide, pow_add, pow_mul, hw15, p7]; ring,
    by rw [show (353 : ℕ) = 15 * 23 + 8 by decide, pow_add, pow_mul, hw15, p8]; ring,
    by rw [show (354 : ℕ) = 15 * 23 + 9 by decide, pow_add, pow_mul, hw15, p9]; ring,
    by rw [show (355 : ℕ) = 15 * 23 + 10 by decide, pow_add, pow_mul, hw15, p10]; ring,
    by rw [show (356 : ℕ) = 15 * 23 + 11 by decide, pow_add, pow_mul, hw15, p11]; ring,
    by rw [show (362 : ℕ) = 15 * 24 + 2 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (376 : ℕ) = 15 * 25 + 1 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (385 : ℕ) = 15 * 25 + 10 by decide, pow_add, pow_mul, hw15, p10]; ring,
    by rw [show (386 : ℕ) = 15 * 25 + 11 by decide, pow_add, pow_mul, hw15, p11]; ring,
    by rw [show (387 : ℕ) = 15 * 25 + 12 by decide, pow_add, pow_mul, hw15, p12]; ring,
    by rw [show (389 : ℕ) = 15 * 25 + 14 by decide, pow_add, pow_mul, hw15, p14]; ring,
    by rw [show (393 : ℕ) = 15 * 26 + 3 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (440 : ℕ) = 15 * 29 + 5 by decide, pow_add, pow_mul, hw15, p5]; ring,
    by rw [show (464 : ℕ) = 15 * 30 + 14 by decide, pow_add, pow_mul, hw15, p14]; ring,
    by rw [show (704 : ℕ) = 15 * 46 + 14 by decide, pow_add, pow_mul, hw15, p14]; ring,
    by rw [show (705 : ℕ) = 15 * 47 + 0 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (706 : ℕ) = 15 * 47 + 1 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (707 : ℕ) = 15 * 47 + 2 by decide, pow_add, pow_mul, hw15]; ring,
    by rw [show (709 : ℕ) = 15 * 47 + 4 by decide, pow_add, pow_mul, hw15, p4]; ring,
    by rw [show (740 : ℕ) = 15 * 49 + 5 by decide, pow_add, pow_mul, hw15, p5]; ring⟩

private theorem sedecimal17610_rows_eq {w : F} (hw : w ^ 4 + w + 1 = 0) (u : Fin 6 → F)
    (h0 : autStarDot (frobeniusEquiv F 2)
      (vecStarMul (frobeniusEquiv F 2) u (sedecimal17610GenMatrix w))
      (vecStarMul (frobeniusEquiv F 2) ![1, 0, 0, 0, 0, 0] (sedecimal17610GenMatrix w)) = 0)
    (h1 : autStarDot (frobeniusEquiv F 2)
      (vecStarMul (frobeniusEquiv F 2) u (sedecimal17610GenMatrix w))
      (vecStarMul (frobeniusEquiv F 2) ![0, 1, 0, 0, 0, 0] (sedecimal17610GenMatrix w)) = 0)
    (h2 : autStarDot (frobeniusEquiv F 2)
      (vecStarMul (frobeniusEquiv F 2) u (sedecimal17610GenMatrix w))
      (vecStarMul (frobeniusEquiv F 2) ![0, 0, 1, 0, 0, 0] (sedecimal17610GenMatrix w)) = 0)
    (h3 : autStarDot (frobeniusEquiv F 2)
      (vecStarMul (frobeniusEquiv F 2) u (sedecimal17610GenMatrix w))
      (vecStarMul (frobeniusEquiv F 2) ![0, 0, 0, 1, 0, 0] (sedecimal17610GenMatrix w)) = 0)
    (h4 : autStarDot (frobeniusEquiv F 2)
      (vecStarMul (frobeniusEquiv F 2) u (sedecimal17610GenMatrix w))
      (vecStarMul (frobeniusEquiv F 2) ![0, 0, 0, 0, 1, 0] (sedecimal17610GenMatrix w)) = 0)
    (h5 : autStarDot (frobeniusEquiv F 2)
      (vecStarMul (frobeniusEquiv F 2) u (sedecimal17610GenMatrix w))
      (vecStarMul (frobeniusEquiv F 2) ![0, 0, 0, 0, 0, 1] (sedecimal17610GenMatrix w)) = 0) :
    ((w ^ 3 + w ^ 2 + 1) * u 0 + (w + 1) * u 1 + (w ^ 3) * u 2 + (w ^ 2 + 1) * u 3 + w * u 4 +
      w * u 5 = 0) ∧
    ((w ^ 3 + w ^ 2 + w) * u 0 + (w ^ 2) * u 1 + (w ^ 3 + w ^ 2) * u 2 + (w ^ 3 + 1) * u 3 +
      u 4 + (w ^ 2 + w + 1) * u 5 = 0) ∧
    ((w ^ 2) * u 1 + (w ^ 3 + w ^ 2 + w) * u 2 + w * u 3 = 0) ∧
    ((w ^ 2 + 1) * u 0 + (w + 1) * u 1 + (w ^ 3) * u 2 + (w ^ 2 + w) * u 3 + (w + 1) * u 4 +
      (w ^ 3 + 1) * u 5 = 0) ∧
    ((w ^ 3 + 1) * u 0 + (w ^ 2) * u 1 + (w ^ 2) * u 2 + (w + 1) * u 3 +
      (w ^ 3 + w ^ 2 + w) * u 4 + (w ^ 2) * u 5 = 0) ∧
    ((w ^ 2 + w + 1) * u 1 + (w ^ 3 + w) * u 3 + (w + 1) * u 4 +
      (w ^ 2 + w + 1) * u 5 = 0) := by
  have hchar2 : (2 : F) = 0 := CharTwo.two_eq_zero
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ :=
    frobeniusEquiv_two_zpow_neg_powers hw
  have hpa := quart_pows_a hw
  have hpb := quart_pows_b hw
  have hpc := quart_pows_c hw
  have hpd := quart_pows_d hw
  simp only [autStarDot_eq_sum] at h0 h1 h2 h3 h4 h5
  repeat rw [Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5
  rw [Fin.sum_univ_zero] at h0 h1 h2 h3 h4 h5
  simp only [vecStarMul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, sedecimal17610GenMatrix_def,
    of_apply, cons_val_zero, cons_val_succ, map_pow, map_zero, map_one,
    Fin.val_zero, Fin.val_succ, Nat.cast_zero, Nat.cast_one, Nat.cast_add,
    neg_zero, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero] at h0 h1 h2 h3 h4 h5
  norm_num only [Int.reduceNeg] at h0 h1 h2 h3 h4 h5
  simp only [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16,
    map_pow, ← pow_mul] at h0 h1 h2 h3 h4 h5
  norm_num only at h0 h1 h2 h3 h4 h5
  simp only [hpa, hpb, hpc, hpd] at h0 h1 h2 h3 h4 h5
  clear hpa hpb hpc hpd s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16
  set x0 := u 0
  set x1 := u (Fin.succ 0)
  set x2 := u (Fin.succ 0).succ
  set x3 := u (Fin.succ 0).succ.succ
  set x4 := u (Fin.succ 0).succ.succ.succ
  set x5 := u (Fin.succ 0).succ.succ.succ.succ
  have e0 : (w ^ 3 + w ^ 2 + 1) * x0 + (w + 1) * x1 + (w ^ 3) * x2 + (w ^ 2 + 1) * x3 + w * x4 +
      w * x5 = 0 := by
    linear_combination h0 -
      (
        4 * w ^ 2 * x0 + 4 * w ^ 2 * x1 + 2 * w ^ 2 * x2 + 3 * w ^ 2 * x3 + 3 * w ^ 2 * x4 +
        5 * w * x0 + 6 * w * x1 + 3 * w * x2 + 6 * w * x3 + 5 * w * x4 + 2 * w * x5 + 7 * x0 +
        9 * x1 + 6 * x2 + 11 * x3 + 11 * x4 + 2 * x5
      ) * hw -
      (
        3 * w ^ 3 * x0 + 5 * w ^ 3 * x1 + 3 * w ^ 3 * x2 + 3 * w ^ 3 * x3 + 5 * w ^ 3 * x4 +
        4 * w ^ 3 * x5 - w ^ 2 * x1 + 2 * w ^ 2 * x2 - 3 * w ^ 2 * x3 + 2 * w ^ 2 * x4 +
        4 * w ^ 2 * x5 - 2 * w * x0 - 6 * w * x1 - w * x2 - 7 * w * x3 - 4 * w * x4 + w * x5 -
        2 * x0 - 4 * x1 - 2 * x2 - 5 * x3 - 4 * x4 + x5
      ) * hchar2
  have e1 : (w ^ 3 + w ^ 2 + w) * x0 + (w ^ 2) * x1 + (w ^ 3 + w ^ 2) * x2 + (w ^ 3 + 1) * x3 +
      x4 + (w ^ 2 + w + 1) * x5 = 0 := by
    linear_combination h1 -
      (
        4 * w ^ 2 * x0 + 9 * w ^ 2 * x1 + 3 * w ^ 2 * x2 + 7 * w ^ 2 * x3 + 5 * w ^ 2 * x4 +
        5 * w * x0 + 12 * w * x1 + 6 * w * x2 + 9 * w * x3 + 11 * w * x4 + 5 * w * x5 + 10 * x0 +
        13 * x1 + 10 * x2 + 12 * x3 + 17 * x4 + 6 * x5
      ) * hw -
      (
        5 * w ^ 3 * x0 + 5 * w ^ 3 * x1 + 5 * w ^ 3 * x2 + 4 * w ^ 3 * x3 + 7 * w ^ 3 * x4 +
        6 * w ^ 3 * x5 + 2 * w ^ 2 * x0 - 6 * w ^ 2 * x1 + 2 * w ^ 2 * x2 - 4 * w ^ 2 * x3 +
        w ^ 2 * x4 + 3 * w ^ 2 * x5 - 3 * w * x0 - 10 * w * x1 - 4 * w * x2 - 8 * w * x3 -
        9 * w * x4 - 2 * w * x5 - 3 * x0 - 4 * x1 - 3 * x2 - 6 * x3 - 7 * x4 - x5
      ) * hchar2
  have e2 : (w ^ 2) * x1 + (w ^ 3 + w ^ 2 + w) * x2 + w * x3 = 0 := by
    linear_combination h2 -
      (
        2 * w ^ 2 * x0 + 3 * w ^ 2 * x1 + 4 * w ^ 2 * x2 + 3 * w ^ 2 * x3 + w ^ 2 * x4 +
        6 * w * x0 + 9 * w * x1 + 5 * w * x2 + 7 * w * x3 + 7 * w * x4 + 3 * w * x5 + 6 * x0 +
        10 * x1 + 8 * x2 + 8 * x3 + 11 * x4 + 7 * x5
      ) * hw -
      (
        5 * w ^ 3 * x0 + 6 * w ^ 3 * x1 + 3 * w ^ 3 * x2 + 4 * w ^ 3 * x3 + 6 * w ^ 3 * x4 +
        5 * w ^ 3 * x5 + 2 * w ^ 2 * x0 - w ^ 2 * x1 + w ^ 2 * x2 + 3 * w ^ 2 * x4 +
        4 * w ^ 2 * x5 - 2 * w * x0 - 8 * w * x1 - 2 * w * x2 - 5 * w * x3 - 4 * w * x4 -
        w * x5 - x0 - 4 * x1 - x2 - 2 * x3 - 3 * x4 - x5
      ) * hchar2
  have e3 : (w ^ 2 + 1) * x0 + (w + 1) * x1 + (w ^ 3) * x2 + (w ^ 2 + w) * x3 + (w + 1) * x4 +
      (w ^ 3 + 1) * x5 = 0 := by
    linear_combination h3 -
      (
        3 * w ^ 2 * x0 + 7 * w ^ 2 * x1 + 3 * w ^ 2 * x2 + 8 * w ^ 2 * x3 + 3 * w ^ 2 * x4 +
        6 * w * x0 + 10 * w * x1 + 8 * w * x2 + 10 * w * x3 + 9 * w * x4 + 4 * w * x5 + 11 * x0 +
        10 * x1 + 9 * x2 + 10 * x3 + 11 * x4 + 5 * x5
      ) * hw -
      (
        5 * w ^ 3 * x0 + 4 * w ^ 3 * x1 + 4 * w ^ 3 * x2 + w ^ 3 * x3 + 6 * w ^ 3 * x4 +
        4 * w ^ 3 * x5 - 4 * w ^ 2 * x1 - w ^ 2 * x2 - 7 * w ^ 2 * x3 + 3 * w ^ 2 * x5 -
        6 * w * x0 - 9 * w * x1 - 5 * w * x2 - 9 * w * x3 - 6 * w * x4 - w * x5 - 4 * x0 -
        5 * x1 - 2 * x2 - 3 * x3 - 4 * x4
      ) * hchar2
  have e4 : (w ^ 3 + 1) * x0 + (w ^ 2) * x1 + (w ^ 2) * x2 + (w + 1) * x3 +
      (w ^ 3 + w ^ 2 + w) * x4 + (w ^ 2) * x5 = 0 := by
    linear_combination h4 -
      (
        3 * w ^ 2 * x0 + 5 * w ^ 2 * x1 + w ^ 2 * x2 + 3 * w ^ 2 * x3 + 5 * w ^ 2 * x4 +
        4 * w * x0 + 11 * w * x1 + 5 * w * x2 + 7 * w * x3 + 7 * w * x4 + 2 * w * x5 + 7 * x0 +
        15 * x1 + 10 * x2 + 10 * x3 + 13 * x4 + 7 * x5
      ) * hw -
      (
        4 * w ^ 3 * x0 + 5 * w ^ 3 * x1 + 6 * w ^ 3 * x2 + 5 * w ^ 3 * x3 + 7 * w ^ 3 * x4 +
        7 * w ^ 3 * x5 + 2 * w ^ 2 * x0 - 3 * w ^ 2 * x1 + 3 * w ^ 2 * x2 - w ^ 2 * x3 +
        2 * w ^ 2 * x4 + 5 * w ^ 2 * x5 - w * x0 - 10 * w * x1 - 3 * w * x2 - 6 * w * x3 -
        5 * w * x4 - 2 * x0 - 6 * x1 - 3 * x2 - 4 * x3 - 4 * x4 - 2 * x5
      ) * hchar2
  have e5 : (w ^ 2 + w + 1) * x1 + (w ^ 3 + w) * x3 + (w + 1) * x4 +
      (w ^ 2 + w + 1) * x5 = 0 := by
    linear_combination h5 -
      (
        2 * w * x0 + 5 * w * x1 + 3 * w * x2 + 4 * w * x3 + 2 * w * x4 + 4 * x0 + 10 * x1 +
        8 * x2 + 6 * x3 + 6 * x4 + 6 * x5
      ) * hw -
      (
        4 * w ^ 3 * x0 + 6 * w ^ 3 * x1 + 5 * w ^ 3 * x2 + 4 * w ^ 3 * x3 + 7 * w ^ 3 * x4 +
        6 * w ^ 3 * x5 + 4 * w ^ 2 * x0 + 2 * w ^ 2 * x1 + 2 * w ^ 2 * x2 + 3 * w ^ 2 * x3 +
        6 * w ^ 2 * x4 + 4 * w ^ 2 * x5 - 6 * w * x1 - 3 * w * x2 - 4 * w * x3 - w * x4 -
        2 * w * x5 - 5 * x1 - 2 * x2 - 2 * x3 - 2 * x4
      ) * hchar2
  exact ⟨e0, e1, e2, e3, e4, e5⟩

private theorem sedecimal17610_starDot_sys {w : F} (hw : w ^ 4 + w + 1 = 0) (u : Fin 6 → F)
    (h0 : autStarDot (frobeniusEquiv F 2)
      (vecStarMul (frobeniusEquiv F 2) u (sedecimal17610GenMatrix w))
      (vecStarMul (frobeniusEquiv F 2) ![1, 0, 0, 0, 0, 0] (sedecimal17610GenMatrix w)) = 0)
    (h1 : autStarDot (frobeniusEquiv F 2)
      (vecStarMul (frobeniusEquiv F 2) u (sedecimal17610GenMatrix w))
      (vecStarMul (frobeniusEquiv F 2) ![0, 1, 0, 0, 0, 0] (sedecimal17610GenMatrix w)) = 0)
    (h2 : autStarDot (frobeniusEquiv F 2)
      (vecStarMul (frobeniusEquiv F 2) u (sedecimal17610GenMatrix w))
      (vecStarMul (frobeniusEquiv F 2) ![0, 0, 1, 0, 0, 0] (sedecimal17610GenMatrix w)) = 0)
    (h3 : autStarDot (frobeniusEquiv F 2)
      (vecStarMul (frobeniusEquiv F 2) u (sedecimal17610GenMatrix w))
      (vecStarMul (frobeniusEquiv F 2) ![0, 0, 0, 1, 0, 0] (sedecimal17610GenMatrix w)) = 0)
    (h4 : autStarDot (frobeniusEquiv F 2)
      (vecStarMul (frobeniusEquiv F 2) u (sedecimal17610GenMatrix w))
      (vecStarMul (frobeniusEquiv F 2) ![0, 0, 0, 0, 1, 0] (sedecimal17610GenMatrix w)) = 0)
    (h5 : autStarDot (frobeniusEquiv F 2)
      (vecStarMul (frobeniusEquiv F 2) u (sedecimal17610GenMatrix w))
      (vecStarMul (frobeniusEquiv F 2) ![0, 0, 0, 0, 0, 1] (sedecimal17610GenMatrix w)) = 0) :
    u = 0 := by
  have hchar2 : (2 : F) = 0 := CharTwo.two_eq_zero
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := sedecimal17610_rows_eq hw u h0 h1 h2 h3 h4 h5
  clear h0 h1 h2 h3 h4 h5
  have hu0 : u 0 = 0 := by
    linear_combination
      (w ^ 3 + w) * e0 + (w ^ 3 + w) * e1 + (w ^ 3 + 1) * e2 + (w ^ 3 + 1) * e3 +
      (w ^ 3 + w ^ 2 + w) * e4 + (w ^ 3 + w + 1) * e5 -
      (
        3 * w ^ 2 * u 0 + 4 * w ^ 2 * u 2 + 2 * w ^ 2 * u 3 + w ^ 2 * u 4 + w ^ 2 * u 5 +
        4 * w * u 0 + 4 * w * u 1 + 3 * w * u 2 + 2 * w * u 3 + 2 * w * u 4 + 3 * w * u 5 +
        4 * u 0 + 4 * u 1 + 4 * u 2 + 6 * u 3 + 6 * u 4 + 4 * u 5
      ) * hw -
      (
        w ^ 3 * u 0 + 3 * w ^ 3 * u 1 + 2 * w ^ 3 * u 3 + 2 * w ^ 3 * u 4 + 3 * w ^ 3 * u 5 -
        2 * w ^ 2 * u 0 - 3 * w ^ 2 * u 2 - 3 * w * u 0 - 2 * w * u 1 - 3 * w * u 2 - w * u 3 -
        2 * w * u 4 - 2 * w * u 5 - 2 * u 0 - u 1 - 2 * u 2 - 3 * u 3 - 2 * u 4 - u 5
      ) * hchar2
  have hu1 : u 1 = 0 := by
    linear_combination
      (w ^ 3 + w ^ 2) * e0 + (w ^ 2) * e1 + (w ^ 3 + 1) * e2 + (w ^ 2 + w + 1) * e3 +
      (w ^ 3 + w ^ 2) * e4 + (w ^ 3 + w ^ 2 + w + 1) * e5 -
      (
        2 * w ^ 2 * u 0 + 2 * w ^ 2 * u 2 + w ^ 2 * u 3 + w ^ 2 * u 4 + 4 * w * u 0 +
        3 * w * u 1 + 5 * w * u 2 + 3 * w * u 3 + 2 * w * u 4 + 3 * w * u 5 + 3 * u 0 +
        5 * u 1 + 4 * u 2 + 6 * u 3 + 4 * u 4 + 6 * u 5
      ) * hw -
      (
        w ^ 3 * u 0 + 3 * w ^ 3 * u 1 + 3 * w ^ 3 * u 3 + 2 * w ^ 3 * u 4 + 3 * w ^ 3 * u 5 -
        w ^ 2 * u 0 + 2 * w ^ 2 * u 1 - 3 * w ^ 2 * u 2 + w ^ 2 * u 3 + w ^ 2 * u 4 +
        w ^ 2 * u 5 - 3 * w * u 0 - 2 * w * u 1 - 4 * w * u 2 - 3 * w * u 3 - w * u 4 -
        3 * w * u 5 - u 0 - 2 * u 1 - 2 * u 2 - 3 * u 3 - u 4 - 2 * u 5
      ) * hchar2
  have hu2 : u 2 = 0 := by
    linear_combination
      (w ^ 3 + w + 1) * e0 + (w ^ 3 + w) * e1 + (w + 1) * e2 + e3 + (w ^ 3 + w) * e4 +
      (w ^ 2 + w) * e5 -
      (
        3 * w ^ 2 * u 0 + 2 * w ^ 2 * u 2 + w ^ 2 * u 3 + w ^ 2 * u 4 + 2 * w * u 0 +
        2 * w * u 1 + 2 * w * u 2 + 2 * w * u 3 + w * u 4 + 2 * w * u 5 + 4 * u 0 + 2 * u 1 +
        3 * u 2 + 3 * u 3 + 3 * u 4 + 3 * u 5
      ) * hw -
      (
        w ^ 3 * u 0 + 3 * w ^ 3 * u 1 + 2 * w ^ 3 * u 2 + 2 * w ^ 3 * u 3 + w ^ 3 * u 4 +
        3 * w ^ 3 * u 5 - w ^ 2 * u 0 + w ^ 2 * u 1 - w ^ 2 * u 2 + w ^ 2 * u 3 + w ^ 2 * u 4 +
        w ^ 2 * u 5 - 2 * w * u 0 - 2 * w * u 2 - w * u 5 - u 0 - 2 * u 2 - u 3 - u 4 - u 5
      ) * hchar2
  have hu3 : u 3 = 0 := by
    linear_combination
      (w ^ 3 + w ^ 2 + w + 1) * e0 + (w ^ 3 + w + 1) * e1 + e2 + (w ^ 3 + 1) * e3 +
      (w ^ 3) * e4 + (w ^ 3 + w ^ 2) * e5 -
      (
        3 * w ^ 2 * u 0 + 3 * w ^ 2 * u 2 + 2 * w ^ 2 * u 3 + w ^ 2 * u 4 + w ^ 2 * u 5 +
        4 * w * u 0 + 3 * w * u 1 + 3 * w * u 2 + 3 * w * u 3 + w * u 4 + 3 * w * u 5 +
        4 * u 0 + 4 * u 1 + 2 * u 2 + 5 * u 3 + 4 * u 4 + 4 * u 5
      ) * hw -
      (
        2 * w ^ 3 * u 0 + 3 * w ^ 3 * u 1 + w ^ 3 * u 2 + 2 * w ^ 3 * u 3 + 2 * w ^ 3 * u 4 +
        3 * w ^ 3 * u 5 - w ^ 2 * u 0 + w ^ 2 * u 1 - 2 * w ^ 2 * u 2 - w ^ 2 * u 3 -
        3 * w * u 0 - 2 * w * u 1 - 2 * w * u 2 - 2 * w * u 3 - w * u 4 - 2 * w * u 5 - u 0 -
        u 1 - u 2 - 2 * u 3 - u 4 - u 5
      ) * hchar2
  have hu4 : u 4 = 0 := by
    linear_combination
      (w ^ 2 + w + 1) * e0 + w * e1 + (w ^ 3 + w ^ 2) * e2 + (w ^ 2 + 1) * e3 +
      (w + 1) * e4 + e5 -
      (
        w ^ 2 * u 2 + w * u 0 + w * u 1 + 4 * w * u 2 + w * u 5 + 5 * u 0 + u 1 + 4 * u 2 +
        4 * u 3 + u 4
      ) * hw -
      (
        2 * w ^ 3 * u 0 + 2 * w ^ 3 * u 1 + 2 * w ^ 3 * u 2 + 2 * w ^ 3 * u 3 + 2 * w ^ 3 * u 4 +
        2 * w ^ 3 * u 5 + 2 * w ^ 2 * u 0 + 2 * w ^ 2 * u 1 - 2 * w ^ 2 * u 2 +
        2 * w ^ 2 * u 3 + 2 * w ^ 2 * u 4 + 2 * w ^ 2 * u 5 - 2 * w * u 0 + w * u 1 -
        4 * w * u 2 + w * u 3 + 2 * w * u 4 + w * u 5 - u 0 + u 1 - 2 * u 2 - u 3 + u 5
      ) * hchar2
  have hu5 : u 5 = 0 := by
    linear_combination
      e0 + (w ^ 3 + w ^ 2 + w + 1) * e1 + e2 + (w ^ 3 + w ^ 2 + w) * e3 + (w ^ 2 + 1) * e4 +
      (w ^ 2 + 1) * e5 -
      (
        w ^ 2 * u 0 + 2 * w ^ 2 * u 2 + w ^ 2 * u 3 + w ^ 2 * u 5 + 4 * w * u 0 + w * u 1 +
        3 * w * u 2 + 3 * w * u 3 + w * u 4 + 2 * w * u 5 + 4 * u 0 + 4 * u 1 + 4 * u 2 +
        3 * u 3 + 2 * u 4 + 5 * u 5
      ) * hw -
      (
        3 * w ^ 3 * u 0 + 2 * w ^ 3 * u 1 + w ^ 3 * u 2 + 3 * w ^ 3 * u 3 + 3 * w ^ 3 * u 4 +
        2 * w ^ 3 * u 5 + 3 * w ^ 2 * u 1 - w ^ 2 * u 2 + 2 * w ^ 2 * u 4 + 2 * w ^ 2 * u 5 -
        3 * w * u 0 - w * u 1 - 3 * w * u 2 - w * u 3 + w * u 4 - w * u 5 - u 0 - u 1 -
        2 * u 2 - 2 * u 5
      ) * hchar2
  ext i
  fin_cases i <;> assumption

/-- Table 2 Row 4 (`main.tex` lines 744–751): over a characteristic-`2` perfect field `F` with
`w ^ 4 + w + 1 = 0`, `starRowSpan (frobeniusEquiv F 2) (sedecimal17610GenMatrix w)` is left
`(frobeniusEquiv F 2)`-`*`-LCD. -/
theorem isLeftStarLCD_starRowSpan_sedecimal17610 {w : F} (hw : w ^ 4 + w + 1 = 0) :
    Submodule.IsLeftStarLCD (frobeniusEquiv F 2)
      (starRowSpan (frobeniusEquiv F 2) (sedecimal17610GenMatrix w)) := by
  rw [Submodule.isLeftStarLCD_iff_forall]
  intro x hx horth
  obtain ⟨u, rfl⟩ := mem_starRowSpan.mp hx
  have hu := sedecimal17610_starDot_sys hw u
    (horth _ (mem_starRowSpan.mpr ⟨![1, 0, 0, 0, 0, 0], rfl⟩))
    (horth _ (mem_starRowSpan.mpr ⟨![0, 1, 0, 0, 0, 0], rfl⟩))
    (horth _ (mem_starRowSpan.mpr ⟨![0, 0, 1, 0, 0, 0], rfl⟩))
    (horth _ (mem_starRowSpan.mpr ⟨![0, 0, 0, 1, 0, 0], rfl⟩))
    (horth _ (mem_starRowSpan.mpr ⟨![0, 0, 0, 0, 1, 0], rfl⟩))
    (horth _ (mem_starRowSpan.mpr ⟨![0, 0, 0, 0, 0, 1], rfl⟩))
  rw [hu, zero_vecStarMul]

/-- Table 2 Row 4 (`main.tex` lines 744–751): over a characteristic-`2` perfect field `F` with
`w ^ 4 + w + 1 = 0`, `starRowSpan (frobeniusEquiv F 2) (sedecimal17610GenMatrix w)` contains a
nonzero codeword of Hamming weight `9` (`u = ![0, 0, 0, 1, 0, w ^ 6]`, versus `[17, 6, 10]_{16}`
printed). -/
theorem hammingMinDist_starRowSpan_sedecimal17610_le_nine [DecidableEq F] {w : F}
    (hw : w ^ 4 + w + 1 = 0) :
    (starRowSpan (frobeniusEquiv F 2) (sedecimal17610GenMatrix w) :
      Set (Fin 17 → F)).hammingMinDist ≤ 9 := by
  obtain ⟨_, _, _, s3, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    frobeniusEquiv_two_zpow_neg_powers hw
  have s3' : (frobeniusEquiv F 2 ^ 3).symm w = w ^ 2 := by simpa [zpow_neg] using s3
  have hpa := quart_pows_a hw
  have hs3_3 : (frobeniusEquiv F 2 ^ 3).symm w ^ 3 = w ^ 3 + w ^ 2 := by
    rw [s3', ← pow_mul]
    norm_num only
    exact hpa.2.2.1
  have hw6 : w ^ 6 = w ^ 3 + w ^ 2 := hpa.2.2.1
  let c : Fin 17 → F :=
    vecStarMul (frobeniusEquiv F 2) ![0, 0, 0, 1, 0, w ^ 6] (sedecimal17610GenMatrix w)
  have hc_mem : c ∈ starRowSpan (frobeniusEquiv F 2) (sedecimal17610GenMatrix w) :=
    mem_starRowSpan.mpr ⟨![0, 0, 0, 1, 0, w ^ 6], rfl⟩
  have hc3 : c 3 = 1 := by
    simp [c, vecStarMul_apply, Fin.sum_univ_six, sedecimal17610GenMatrix_def]
  have hc_ne : c ≠ 0 := fun h0 ↦ one_ne_zero (α := F) (hc3 ▸ congrFun h0 3)
  have hwt : hammingNorm c ≤ 9 := by
    rw [hammingNorm]
    refine le_trans (Finset.card_le_card (t := {3, 5, 6, 8, 9, 10, 12, 14, 16}) ?_) (by decide)
    intro j hj
    rw [Finset.mem_filter] at hj
    dsimp only [c] at hj
    rw [vecStarMul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at hj
    fin_cases j <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, or_true, true_or] at ⊢ <;>
      simp [sedecimal17610GenMatrix_def, hs3_3, hw6, CharTwo.add_self_eq_zero] at hj
  exact hwt.trans' (Set.hammingMinDist_le_hammingNorm
    (starRowSpan (frobeniusEquiv F 2) (sedecimal17610GenMatrix w)).zero_mem hc_mem hc_ne)

end SedecimalTableCodes

end Matrix

end Papers.arxiv_2411_09829
