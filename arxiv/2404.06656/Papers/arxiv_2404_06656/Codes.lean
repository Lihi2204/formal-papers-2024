module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eudes Antonio Costa and Ronaldo Antônio Santos, "Reverse Divisors and Magic Numbers",
arXiv:2404.06656 (v1), https://arxiv.org/abs/2404.06656v1 (DOI: 10.2478/rmm-2025-0012).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Computability.Automata.Substitution
public import Papers.arxiv_2404_06656.Defs

import PaperLib.Data.Nat.Repunit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Borrow Codes, Ball's Magic Numbers, and Undulating Numbers

This module formalizes Section 2 and Subsection 2.1 of Costa and Santos's paper "Reverse Divisors
and Magic Numbers" (`arXiv:2404.06656v1`) under standard Lean axioms.

## Main declarations

- Outer-zero scaling, the borrow-sum formula, and the full characterization of Ball's magic numbers:
  `Papers.arxiv_2404_06656.revDigits_mul_ten_pow`,
  `Papers.arxiv_2404_06656.ballStep_pad_outer`,
  `Papers.arxiv_2404_06656.IsBallMagicOfLen.mul_ten`,
  `Papers.arxiv_2404_06656.IsBallMagic.mul_ten`,
  `Papers.arxiv_2404_06656.ballStep_eq_99_mul_truncCode`,
  `Papers.arxiv_2404_06656.isBallMagicOfLen_of_isCodeList`,
  `Papers.arxiv_2404_06656.isBallMagicOfLen_of_isCodeList_mul_pow`,
  `Papers.arxiv_2404_06656.isBallMagicOfLen_iff_exists_codeList`,
  `Papers.arxiv_2404_06656.IsBallMagic.dvd_99`,
  `Papers.arxiv_2404_06656.IsBallMagic.exists_binary_quotient`,
  `Papers.arxiv_2404_06656.isBallMagic_of_isTruncatedCode`,
  `Papers.arxiv_2404_06656.isBallMagic_of_isExtendedCode_div_ten`,
  `Papers.arxiv_2404_06656.isBallMagic_of_isExtendedCode`.
- Webster characterization of borrow codes, discrepancy witnesses, freedom witnesses, and
  odd-length center equality:
  `Papers.arxiv_2404_06656.borrowSeq_endpoints`,
  `Papers.arxiv_2404_06656.borrowSeq_symmetry`,
  `Papers.arxiv_2404_06656.IsCodeList.isWebsterCode`,
  `Papers.arxiv_2404_06656.IsWebsterCode.isCodeList`,
  `Papers.arxiv_2404_06656.isCodeList_iff_isWebsterCode`,
  `Papers.arxiv_2404_06656.isPaperSymCode_100`,
  `Papers.arxiv_2404_06656.not_isCodeList_100`,
  `Papers.arxiv_2404_06656.isPaperSymCode_1000`,
  `Papers.arxiv_2404_06656.not_isCodeList_1000`,
  `Papers.arxiv_2404_06656.isCodeList_111000`,
  `Papers.arxiv_2404_06656.isCodeList_111110`,
  `Papers.arxiv_2404_06656.isCodeList_100010`,
  `Papers.arxiv_2404_06656.isCodeList_100110`,
  `Papers.arxiv_2404_06656.IsCodeList.center_eq`.
- Explicit code families and additive repunit decompositions:
  `Papers.arxiv_2404_06656.isCodeList_one_zeros_one_zero`,
  `Papers.arxiv_2404_06656.fromDigitsMSB_one_zeros_one`,
  `Papers.arxiv_2404_06656.isBallMagicOfLen_99_mul_ten_pow_add_one`,
  `Papers.arxiv_2404_06656.isBallMagic_99_mul_ten_pow_add_one`,
  `Papers.arxiv_2404_06656.isCodeList_replicate_one_zero`,
  `Papers.arxiv_2404_06656.fromDigitsMSB_replicate_one`,
  `Papers.arxiv_2404_06656.isBallMagicOfLen_99_mul_repunit`,
  `Papers.arxiv_2404_06656.isBallMagic_99_mul_repunit`,
  `Papers.arxiv_2404_06656.repunit_eq_pow_sub_one_div_nine`,
  `Papers.arxiv_2404_06656.ten_le_of_isCode`,
  `Papers.arxiv_2404_06656.ten_le_of_isExtendedCode`,
  `Papers.arxiv_2404_06656.not_exists_code_add_extendedCode_eq_ten`,
  `Papers.arxiv_2404_06656.exists_code_add_extendedCode_repunit`,
  `Papers.arxiv_2404_06656.complement_inner_isCodeList`.
- Undulating numbers and Section 2 worked examples:
  `Papers.arxiv_2404_06656.eleven_mul_undulating_even`,
  `Papers.arxiv_2404_06656.eleven_mul_undulating_odd`,
  `Papers.arxiv_2404_06656.isCode_eleven_mul_undulating_of_even`,
  `Papers.arxiv_2404_06656.isTruncatedCode_eleven_mul_undulating_of_odd`,
  `Papers.arxiv_2404_06656.isCodeList_undulatingDigits_of_even`,
  `Papers.arxiv_2404_06656.isCode_undulating_of_even`,
  `Papers.arxiv_2404_06656.isTruncatedCode_undulating_of_odd`,
  `Papers.arxiv_2404_06656.isExtendedCode_append_zero`,
  `Papers.arxiv_2404_06656.IsCode.mul_ten_isExtendedCode`,
  `Papers.arxiv_2404_06656.ballStep_three_572`,
  `Papers.arxiv_2404_06656.example_TB2`,
  `Papers.arxiv_2404_06656.example_TB3`,
  `Papers.arxiv_2404_06656.example_PCod_11110`,
  `Papers.arxiv_2404_06656.example_PUZ`.

## Source correspondence

- Section 2: `\ref{PBb-1}` (`IsBallMagic.dvd_99`), Intro example `572` (`ballStep_three_572`).
- Section 2.1: Eq. `\ref{ECT}` (`ballStep_eq_99_mul_truncCode`), Examples `\ref{TB2}` and
  `\ref{TB3}` (`example_TB2`, `example_TB3`), `\ref{Pcod}` (`borrowSeq_endpoints`),
  `\ref{simetria}` and Converse (`borrowSeq_symmetry`, `isCodeList_iff_isWebsterCode`),
  Remark `\ref{simetria2}` (`isCodeList_111000`, `isCodeList_111110`, `isCodeList_100010`,
  `isCodeList_100110`), odd-length center remark (`IsCodeList.center_eq`), `\ref{PP2}` and
  `\ref{CNMP2}` (`isCodeList_one_zeros_one_zero`, `isBallMagic_99_mul_ten_pow_add_one`),
  `\ref{PRU}`, `\ref{CRu}`, and `\ref{ERb10}` (`isCodeList_replicate_one_zero`,
  `isBallMagic_99_mul_repunit`, `repunit_eq_pow_sub_one_div_nine`), Remark `\ref{est}`
  (`isBallMagicOfLen_iff_exists_codeList`), `\ref{PCod}` and `11110` examples
  (`exists_code_add_extendedCode_repunit`, `complement_inner_isCodeList`, `example_PCod_11110`),
  `\ref{PUZ}`, `\ref{PUZd}`, odd corollary, and `PUZ` examples
  (`isCode_eleven_mul_undulating_of_even`, `isTruncatedCode_eleven_mul_undulating_of_odd`,
  `isCode_undulating_of_even`, `isTruncatedCode_undulating_of_odd`, `example_PUZ`),
  `\ref{PBD}` (`IsBallMagicOfLen.mul_ten`), and `\ref{C10C}` (`isExtendedCode_append_zero`,
  `IsCode.mul_ten_isExtendedCode`).

## Formalization Notes

- Proposition `\ref{simetria}` quantifies over `i = 1, ..., n - 1` rather than `i = 0, ..., n - 1`,
  under which the literal Converse fails at `[1, 0, 0]` (`isPaperSymCode_100`, `not_isCodeList_100`)
  and `[1, 0, 0, 0]` (`isPaperSymCode_1000`, `not_isCodeList_1000`). Including `i = 0` yields the
  exact Webster characterization (`isCodeList_iff_isWebsterCode`).
- Proposition `\ref{PCod}` states the decomposition `10 * R_n = A + C` for `n ≥ 1`, which fails at
  `n = 1` because every code and every extended code is at least `10` (`ten_le_of_isCode`,
  `ten_le_of_isExtendedCode`, `not_exists_code_add_extendedCode_eq_ten`). It holds for all `n ≥ 2`
  (`exists_code_add_extendedCode_repunit`), with the paper's inner-complement construction holding
  for all `n ≥ 3` (`complement_inner_isCodeList`).
- In the proof of Proposition `\ref{PUZ}` for odd `n`, `11 * uz(n)` equals `R_{n + 1}` rather than
  `R_n` (`eleven_mul_undulating_odd`), matching the paper's own worked examples (`example_PUZ`).
-/

public section

namespace Papers.arxiv_2404_06656

/-! ### Part 1: Outer-zero scaling, borrow-sum identity, and Ball magic number characterization -/

/-- Multiplying `y < 10 ^ n` by `10 ^ j` and widening the reversal width by `2 * j` multiplies the
reversed number by `10 ^ j`. -/
theorem revDigits_mul_ten_pow {n j y : ℕ} (hy : y < 10 ^ n) :
    revDigits (n + 2 * j) (10 ^ j * y) = 10 ^ j * revDigits n y := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hyj : 10 ^ j * y < 10 ^ (n + 2 * j) := by
      have hle : 10 ^ (j + n) ≤ 10 ^ (n + 2 * j) :=
        Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)
      have hlt : 10 ^ j * y < 10 ^ (j + n) := by
        rw [pow_add]
        exact Nat.mul_lt_mul_of_pos_left hy (pow_pos (by decide : 0 < 10) j)
      exact lt_of_lt_of_le hlt hle
    have hwidth : n + 2 * (j + 1) = (n + 2 * j) + 2 := by omega
    have harg : 10 ^ (j + 1) * y =
        0 * 10 ^ ((n + 2 * j) + 1) + 10 * (10 ^ j * y) + 0 := by
      rw [pow_succ']; ring
    rw [hwidth, harg, revDigits_pad_outer hyj (by decide : 0 < 10), ih]
    rw [pow_succ']; ring

/-- Padding `x < 10 ^ n` on both ends with the same base-10 digit `a < 10` multiplies `ballStep` by
`10`. -/
theorem ballStep_pad_outer {n x a : ℕ} (hx : x < 10 ^ n) (ha : a < 10) :
    ballStep (n + 2) (a * 10 ^ (n + 1) + 10 * x + a) = 10 * ballStep n x := by
  have hdiff : ballDiff (n + 2) (a * 10 ^ (n + 1) + 10 * x + a) = 10 * ballDiff n x := by
    rw [ballDiff_def, ballDiff_def, revDigits_pad_outer hx ha]
    have hsub : ((a * 10 ^ (n + 1) + 10 * x + a : ℕ) : ℤ) -
        ((a * 10 ^ (n + 1) + 10 * revDigits n x + a : ℕ) : ℤ) =
        (10 : ℤ) * ((x : ℤ) - (revDigits n x : ℤ)) := by
      push_cast; ring
    rw [hsub, Int.natAbs_mul]; rfl
  have hrev : revDigits (n + 2) (10 * ballDiff n x) = 10 * revDigits n (ballDiff n x) := by
    simpa only [mul_one, pow_one] using
      revDigits_mul_ten_pow (n := n) (j := 1) (ballDiff_lt_pow hx)
  rw [ballStep_def, ballStep_def, hdiff, hrev, mul_add]

/-- If `B` is a Ball magic number of length `n`, then `10 * B` is a Ball magic number of length
`n + 2`. -/
theorem IsBallMagicOfLen.mul_ten {n B : ℕ} (h : IsBallMagicOfLen n B) :
    IsBallMagicOfLen (n + 2) (10 * B) := by
  rcases (isBallMagicOfLen_def n B).mp h with ⟨x, hn, hx, hne, rfl⟩
  rw [isBallMagicOfLen_def]
  refine ⟨1 * 10 ^ (n + 1) + 10 * x + 1, by omega, ?_, ?_,
    ballStep_pad_outer hx.lt_pow (by decide : 1 < 10)⟩
  · rw [hasDigits_def]
    have hpow1 : 10 ^ (n + 1) = 10 * 10 ^ n := by rw [pow_succ']
    have hpow2 : 10 ^ (n + 2) = 10 * 10 ^ (n + 1) := by rw [pow_succ']
    have hlt := hx.lt_pow
    exact ⟨by omega, by simp; omega, by omega⟩
  · intro heq
    rw [revDigits_pad_outer hx.lt_pow (by decide : 1 < 10)] at heq
    exact hne (by omega)

/-- Multiplying any Ball magic number by `10` produces another Ball magic number. -/
theorem IsBallMagic.mul_ten {B : ℕ} (h : IsBallMagic B) : IsBallMagic (10 * B) := by
  rcases (isBallMagic_def B).mp h with ⟨n, hn⟩
  exact (isBallMagic_def _).mpr ⟨n + 2, hn.mul_ten⟩

private theorem borrowSeq_telescope_zero {n x : ℕ} (hn : 1 ≤ n)
    (hlt : digit x 0 < digit x n) :
    ∑ i ∈ Finset.range (n + 1),
      (10 * (borrowSeq n x i : ℤ) -
        (if i = 0 then (0 : ℤ) else (borrowSeq n x (i - 1) : ℤ))) * (10 : ℤ) ^ i = 0 := by
  let g : ℕ → ℤ := fun k ↦ if k = 0 then 0 else (borrowSeq n x (k - 1) : ℤ) * (10 : ℤ) ^ k
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (10 * (borrowSeq n x i : ℤ) -
        (if i = 0 then (0 : ℤ) else (borrowSeq n x (i - 1) : ℤ))) * (10 : ℤ) ^ i =
        g (i + 1) - g i := by
    intro i _
    cases i with
    | zero => simp [g]; ring
    | succ i => simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, pow_succ']; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub g (n + 1)]
  simp [g, borrowSeq_last_of_lt hn hlt]

private theorem truncCode_eq_sum (n x : ℕ) :
    truncCode n x = ∑ i ∈ Finset.range n, borrowSeq n x (n - 1 - i) * 10 ^ i := by
  rw [truncCode_def, fromDigitsMSB_eq_sum, length_truncCodeList]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < n := Finset.mem_range.mp hi
  have hsub : n - 1 - i < (truncCodeList n x).length := by rw [length_truncCodeList]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsub, Option.getD_some,
    getElem_truncCodeList]

/-- The borrow-sum identity: for an `(n + 1)`-digit number `x` (`n ≥ 1`) with
`digit x 0 < digit x n`, applying Ball's algorithm yields `99 * truncCode n x`. -/
theorem ballStep_eq_99_mul_truncCode {n x : ℕ} (hn : 1 ≤ n) (hx : HasDigits (n + 1) x)
    (hlt : digit x 0 < digit x n) : ballStep (n + 1) x = 99 * truncCode n x := by
  let d : ℕ → ℤ := fun i ↦
    (digit x i : ℤ) - (digit x (n - i) : ℤ) -
      (if i = 0 then (0 : ℤ) else (borrowSeq n x (i - 1) : ℤ)) + 10 * (borrowSeq n x i : ℤ)
  let f : ℕ → ℕ := fun i ↦ (d i).toNat
  have hf_cast : ∀ i, (f i : ℤ) = d i := fun i ↦
    Int.toNat_of_nonneg (borrowSeq_diff_digit_nonneg n x i)
  have hf_lt : ∀ i, f i < 10 := fun i ↦ by
    have h1 := borrowSeq_diff_digit_nonneg n x i
    have h2 := borrowSeq_diff_digit_lt_ten n x i
    have h3 : (f i : ℤ) = _ := hf_cast i
    dsimp only [d] at h3
    omega
  let y : ℕ := ∑ i ∈ Finset.range (n + 1), f i * 10 ^ i
  have hy_int : (y : ℤ) = (x : ℤ) - (revDigits (n + 1) x : ℤ) := by
    have hsum_y : (y : ℤ) = ∑ i ∈ Finset.range (n + 1), d i * (10 : ℤ) ^ i := by
      simp only [y, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hf_cast i]
    have hsplit : ∑ i ∈ Finset.range (n + 1), d i * (10 : ℤ) ^ i =
        (∑ i ∈ Finset.range (n + 1), (digit x i : ℤ) * (10 : ℤ) ^ i) -
        (∑ i ∈ Finset.range (n + 1), (digit x (n - i) : ℤ) * (10 : ℤ) ^ i) +
        (∑ i ∈ Finset.range (n + 1),
          (10 * (borrowSeq n x i : ℤ) -
            (if i = 0 then (0 : ℤ) else (borrowSeq n x (i - 1) : ℤ))) * (10 : ℤ) ^ i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [d]; ring
    have hx_sum : ∑ i ∈ Finset.range (n + 1), (digit x i : ℤ) * (10 : ℤ) ^ i = (x : ℤ) := by
      have h := congrArg (Nat.cast (R := ℤ)) (sum_digit_mul_pow_eq (n + 1) x hx.lt_pow)
      simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
    have hrev_sum : ∑ i ∈ Finset.range (n + 1), (digit x (n - i) : ℤ) * (10 : ℤ) ^ i =
        (revDigits (n + 1) x : ℤ) := by
      have h := congrArg (Nat.cast (R := ℤ)) (revDigits_def (n + 1) x)
      simpa only [Nat.add_sub_cancel, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat] using h.symm
    rw [hsum_y, hsplit, hx_sum, hrev_sum, borrowSeq_telescope_zero hn hlt, add_zero]
  have hdiff : ballDiff (n + 1) x = y := by
    rw [ballDiff_def, ← hy_int, Int.natAbs_natCast]
  have hrev_y : revDigits (n + 1) y = ∑ i ∈ Finset.range (n + 1), f (n - i) * 10 ^ i := by
    rw [revDigits_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n + 1 := Finset.mem_range.mp hi
    have hsub : n + 1 - 1 - i = n - i := by omega
    rw [hsub, digit_sum_eq (fun k _ ↦ hf_lt k) (by omega)]
  have hstep_int : ((ballStep (n + 1) x : ℕ) : ℤ) = ((99 * truncCode n x : ℕ) : ℤ) := by
    rw [ballStep_def, hdiff, Nat.cast_add, hrev_y]
    have hsum_add : (y : ℤ) + ((∑ i ∈ Finset.range (n + 1), f (n - i) * 10 ^ i : ℕ) : ℤ) =
        ∑ i ∈ Finset.range (n + 1), (d i + d (n - i)) * (10 : ℤ) ^ i := by
      simp only [y, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hf_cast i, hf_cast (n - i)]; ring
    rw [hsum_add]
    have hcancel : ∑ i ∈ Finset.range (n + 1), (d i + d (n - i)) * (10 : ℤ) ^ i =
        (∑ i ∈ Finset.range (n + 1),
          (10 * (borrowSeq n x i : ℤ) -
            (if i = 0 then (0 : ℤ) else (borrowSeq n x (i - 1) : ℤ))) * (10 : ℤ) ^ i) +
        (∑ i ∈ Finset.range (n + 1), 10 * (borrowSeq n x (n - i) : ℤ) * (10 : ℤ) ^ i) -
        (∑ i ∈ Finset.range (n + 1),
          (if n - i = 0 then (0 : ℤ) else (borrowSeq n x (n - i - 1) : ℤ)) * (10 : ℤ) ^ i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub_sub : n - (n - i) = i := by omega
      dsimp [d]
      rw [hsub_sub]; ring
    have hS1 : ∑ i ∈ Finset.range (n + 1), 10 * (borrowSeq n x (n - i) : ℤ) * (10 : ℤ) ^ i =
        100 * ∑ i ∈ Finset.range n, (borrowSeq n x (n - 1 - i) : ℤ) * (10 : ℤ) ^ i := by
      rw [Finset.sum_range_succ', Nat.sub_zero, borrowSeq_last_of_lt hn hlt]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : n - (i + 1) = n - 1 - i := by omega
      rw [hsub, pow_succ']; ring
    have hS2 : ∑ i ∈ Finset.range (n + 1),
        (if n - i = 0 then (0 : ℤ) else (borrowSeq n x (n - i - 1) : ℤ)) * (10 : ℤ) ^ i =
        ∑ i ∈ Finset.range n, (borrowSeq n x (n - 1 - i) : ℤ) * (10 : ℤ) ^ i := by
      rw [Finset.sum_range_succ, Nat.sub_self]
      simp only [↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hne : n - i ≠ 0 := by omega
      have hsub : n - i - 1 = n - 1 - i := by omega
      simp [hne, hsub]
    rw [hcancel, borrowSeq_telescope_zero hn hlt, zero_add, hS1, hS2]
    have htrunc : ((99 * truncCode n x : ℕ) : ℤ) =
        99 * ∑ i ∈ Finset.range n, (borrowSeq n x (n - 1 - i) : ℤ) * (10 : ℤ) ^ i := by
      rw [truncCode_eq_sum]
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_pow]
    rw [htrunc]; ring
  exact Int.ofNat.inj hstep_int

/-- Every code list `z` produces a Ball magic number `99 * fromDigitsMSB z.dropLast` of length
`z.length`. -/
theorem isBallMagicOfLen_of_isCodeList {z : List ℕ} (hz : IsCodeList z) :
    IsBallMagicOfLen z.length (99 * fromDigitsMSB z.dropLast) := by
  rcases (isCodeList_def z).mp hz with ⟨x, hlen, hx, hlt, hcode⟩
  set n := z.length - 1
  have hn : 1 ≤ n := by omega
  have hzlen : n + 1 = z.length := by omega
  have hx' : HasDigits (n + 1) x := hzlen ▸ hx
  have hne : x ≠ revDigits z.length x := by
    intro heq
    have h0 : digit x 0 = digit (revDigits z.length x) 0 := congrArg (fun t ↦ digit t 0) heq
    rw [digit_revDigits (by omega), Nat.sub_zero] at h0
    have hlt' : digit x 0 < digit x (z.length - 1) := hlt
    omega
  have hstep : ballStep z.length x = 99 * fromDigitsMSB z.dropLast := by
    rw [← hzlen, ballStep_eq_99_mul_truncCode hn hx' hlt, truncCode_def,
      ← dropLast_borrowCodeList n x, hcode]
  exact (isBallMagicOfLen_def _ _).mpr ⟨x, hlen, hx, hne, hstep⟩

/-- Padding a code list `z` with `j` outer zeros on both ends yields a Ball magic number of length
`z.length + 2 * j`. -/
theorem isBallMagicOfLen_of_isCodeList_mul_pow {z : List ℕ} (hz : IsCodeList z) (j : ℕ) :
    IsBallMagicOfLen (z.length + 2 * j) (99 * (10 ^ j * fromDigitsMSB z.dropLast)) := by
  induction j with
  | zero => simpa using isBallMagicOfLen_of_isCodeList hz
  | succ j ih =>
    have hlen : z.length + 2 * (j + 1) = (z.length + 2 * j) + 2 := by omega
    have hval : 99 * (10 ^ (j + 1) * fromDigitsMSB z.dropLast) =
        10 * (99 * (10 ^ j * fromDigitsMSB z.dropLast)) := by rw [pow_succ']; ring
    rw [hlen, hval]
    exact ih.mul_ten

private theorem exists_codeList_of_revDigits_lt :
    ∀ {L x : ℕ}, x < 10 ^ L → revDigits L x < x →
      ∃ j c, IsCodeList c ∧ c.length + 2 * j = L ∧
        ballStep L x = 99 * (10 ^ j * fromDigitsMSB c.dropLast) := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro x hx hlt
    match L with
    | 0 =>
      have hx0 : x = 0 := by simpa using hx
      simp [hx0] at hlt
    | 1 =>
      have hdig : digit x 0 = x := by
        rw [digit_def, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by simpa using hx)]
      rw [revDigits_one, hdig] at hlt
      exact absurd hlt (Nat.lt_irrefl x)
    | m + 2 =>
      rcases lt_trichotomy (digit x 0) (digit x (m + 1)) with h0lt | h0eq | h0gt
      · have hge : 10 ^ (m + 1) ≤ x := by
          rw [← sum_digit_mul_pow_eq (m + 2) x hx]
          have hmem : m + 1 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
          have hsingle := Finset.single_le_sum (f := fun i ↦ digit x i * 10 ^ i)
            (fun _ _ ↦ Nat.zero_le _) hmem
          have h1 : 1 * 10 ^ (m + 1) ≤ digit x (m + 1) * 10 ^ (m + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hx_dig : HasDigits (m + 2) x := (hasDigits_def _ _).mpr ⟨by omega, hge, hx⟩
        let c := borrowCodeList (m + 1) x
        have hc : IsCodeList c := by
          rw [isCodeList_def]
          refine ⟨x, by simp [c], by simpa [c] using hx_dig, ?_, ?_⟩
          · simpa [c] using h0lt
          · simp [c]
        refine ⟨0, c, hc, by simp [c], ?_⟩
        rw [ballStep_eq_99_mul_truncCode (by omega) hx_dig h0lt, pow_zero, one_mul, truncCode_def,
          ← dropLast_borrowCodeList (m + 1) x]
      · set a := digit x 0
        have ha : a < 10 := digit_lt_ten x 0
        set u := (x / 10) % 10 ^ m
        have hu : u < 10 ^ m := Nat.mod_lt _ (pow_pos (by decide : 0 < 10) m)
        have hdiv_top : x / 10 ^ (m + 1) = a := by
          have hlt10 : x / 10 ^ (m + 1) < 10 := by
            rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0 < 10) (m + 1))]
            calc
              x < 10 ^ (m + 2) := hx
              _ = 10 * 10 ^ (m + 1) := by ring
          calc
            x / 10 ^ (m + 1) = digit x (m + 1) := by rw [digit_def, Nat.mod_eq_of_lt hlt10]
            _ = a := h0eq.symm
        have hdiv_u : x / 10 / 10 ^ m = a := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ', hdiv_top]
        have hx_eq : x = a * 10 ^ (m + 1) + 10 * u + a := by
          have h1 : 10 ^ m * (x / 10 / 10 ^ m) + u = x / 10 := Nat.div_add_mod (x / 10) (10 ^ m)
          have h2 : 10 * (x / 10) + x % 10 = x := Nat.div_add_mod x 10
          have ha_mod : x % 10 = a := by simp [a, digit_def]
          rw [hdiv_u] at h1
          rw [← h1, ha_mod] at h2
          rw [← h2, pow_succ']; ring
        have hrev_eq : revDigits (m + 2) x = a * 10 ^ (m + 1) + 10 * revDigits m u + a := by
          conv_lhs => rw [hx_eq]
          exact revDigits_pad_outer hu ha
        have hult : revDigits m u < u := by
          rw [hrev_eq] at hlt
          have hlt' : a * 10 ^ (m + 1) + 10 * revDigits m u + a <
              a * 10 ^ (m + 1) + 10 * u + a := by rwa [← hx_eq]
          omega
        obtain ⟨j, c, hc, hlen, hstep⟩ := ih m (by omega) hu hult
        refine ⟨j + 1, c, hc, by omega, ?_⟩
        rw [hx_eq, ballStep_pad_outer hu ha, hstep, pow_succ']; ring
      · have hx_lt : x < (digit x (m + 1) + 1) * 10 ^ (m + 1) := by
          have hsum := sum_digit_mul_pow_eq (m + 2) x hx
          rw [Finset.sum_range_succ] at hsum
          have hlow : ∑ i ∈ Finset.range (m + 1), digit x i * 10 ^ i < 10 ^ (m + 1) :=
            sum_mul_pow_lt_pow fun i _ ↦ digit_lt_ten x i
          rw [add_mul, one_mul]; omega
        have hrev_ge : digit x 0 * 10 ^ (m + 1) ≤ revDigits (m + 2) x := by
          rw [revDigits_def]
          have hmem : m + 1 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
          have hsingle := Finset.single_le_sum
            (f := fun i ↦ digit x (m + 2 - 1 - i) * 10 ^ i) (fun _ _ ↦ Nat.zero_le _) hmem
          simpa [Nat.sub_self] using hsingle
        have hcmp : (digit x (m + 1) + 1) * 10 ^ (m + 1) ≤ digit x 0 * 10 ^ (m + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega

/-- Complete characterization of Ball magic numbers of length `L`: they are precisely the multiples
`99 * (10 ^ j * fromDigitsMSB c.dropLast)` where `c` is a code list with `c.length + 2 * j = L`. -/
theorem isBallMagicOfLen_iff_exists_codeList {L B : ℕ} :
    IsBallMagicOfLen L B ↔
      ∃ j c, IsCodeList c ∧ c.length + 2 * j = L ∧
        B = 99 * (10 ^ j * fromDigitsMSB c.dropLast) := by
  constructor
  · intro h
    rcases isBallMagicOfLen_iff_exists_revDigits_lt.mp h with ⟨x, _, hx, hlt, rfl⟩
    exact exists_codeList_of_revDigits_lt hx.lt_pow hlt
  · rintro ⟨j, c, hc, rfl, rfl⟩
    exact isBallMagicOfLen_of_isCodeList_mul_pow hc j

/-- Every Ball magic number is divisible by `99`. -/
theorem IsBallMagic.dvd_99 {B : ℕ} (h : IsBallMagic B) : 99 ∣ B := by
  rcases (isBallMagic_def B).mp h with ⟨L, hL⟩
  rcases isBallMagicOfLen_iff_exists_codeList.mp hL with ⟨j, c, _, _, rfl⟩
  exact ⟨10 ^ j * fromDigitsMSB c.dropLast, rfl⟩

private theorem IsCodeList.mem_le_one {z : List ℕ} (hz : IsCodeList z) {d : ℕ} (hd : d ∈ z) :
    d ≤ 1 := by
  rcases (isCodeList_def z).mp hz with ⟨x, _, _, _, hcode⟩
  rw [← hcode] at hd
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  rw [getElem_borrowCodeList]
  exact borrowSeq_le_one _ _ _

/-- Every Ball magic number has the form `99 * m` where every base-10 digit of `m` is `0` or `1`. -/
theorem IsBallMagic.exists_binary_quotient {B : ℕ} (h : IsBallMagic B) :
    ∃ m, B = 99 * m ∧ ∀ i, digit m i ≤ 1 := by
  rcases (isBallMagic_def B).mp h with ⟨L, hL⟩
  rcases isBallMagicOfLen_iff_exists_codeList.mp hL with ⟨j, c, hc, _, rfl⟩
  let l := c.dropLast ++ List.replicate j 0
  have hl_le : ∀ d ∈ l, d ≤ 1 := by
    intro d hd
    rcases List.mem_append.mp hd with hcd | hrep
    · exact hc.mem_le_one (List.dropLast_subset c hcd)
    · rw [(List.mem_replicate.mp hrep).2]; decide
  have hl_lt : ∀ d ∈ l, d < 10 := fun d hd ↦ lt_of_le_of_lt (hl_le d hd) (by decide)
  have hm_eq : fromDigitsMSB l = 10 ^ j * fromDigitsMSB c.dropLast := by
    simp [l, mul_comm]
  refine ⟨fromDigitsMSB l, by rw [hm_eq], fun i ↦ ?_⟩
  by_cases hi : i < l.length
  · rw [digit_fromDigitsMSB hl_lt hi]
    exact hl_le _ (List.getElem_mem _)
  · have hlt : fromDigitsMSB l < 10 ^ i :=
      lt_of_lt_of_le (fromDigitsMSB_lt_pow hl_lt)
        (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
    rw [digit_eq_zero_of_lt_pow hlt]
    exact Nat.zero_le 1

/-- If `T` is a truncated code, then `99 * T` is a Ball magic number. -/
theorem isBallMagic_of_isTruncatedCode {T : ℕ} (h : IsTruncatedCode T) : IsBallMagic (99 * T) := by
  rcases (isTruncatedCode_def T).mp h with ⟨z, hz, rfl⟩
  exact (isBallMagic_def _).mpr ⟨z.length, isBallMagicOfLen_of_isCodeList hz⟩

private theorem IsCodeList.fromDigitsMSB_eq_ten_mul_dropLast {z : List ℕ} (hz : IsCodeList z) :
    fromDigitsMSB z = 10 * fromDigitsMSB z.dropLast := by
  rcases (isCodeList_def z).mp hz with ⟨x, hlen, _, hlt, hcode⟩
  have hlast : borrowSeq (z.length - 1) x (z.length - 1) = 0 :=
    borrowSeq_last_of_lt (by omega) hlt
  have hbc := borrowCode_eq_ten_mul_truncCode hlast
  rw [borrowCode_def, truncCode_def, ← dropLast_borrowCodeList, hcode] at hbc
  exact hbc

/-- If `E` is an extended code, then `99 * (E / 10)` is a Ball magic number. -/
theorem isBallMagic_of_isExtendedCode_div_ten {E : ℕ} (h : IsExtendedCode E) :
    IsBallMagic (99 * (E / 10)) := by
  rcases (isExtendedCode_iff E).mp h with ⟨j, c, hc, rfl⟩
  have hdiv : 10 ^ j * fromDigitsMSB c / 10 = 10 ^ j * fromDigitsMSB c.dropLast := by
    rw [hc.fromDigitsMSB_eq_ten_mul_dropLast, ← mul_assoc, mul_comm (10 ^ j) 10, mul_assoc,
      Nat.mul_div_cancel_left _ (by decide : 0 < 10)]
  rw [hdiv]
  exact (isBallMagic_def _).mpr ⟨c.length + 2 * j, isBallMagicOfLen_of_isCodeList_mul_pow hc j⟩

/-- If `E` is an extended code, then `99 * E` is a Ball magic number. -/
theorem isBallMagic_of_isExtendedCode {E : ℕ} (h : IsExtendedCode E) : IsBallMagic (99 * E) := by
  rcases (isExtendedCode_iff E).mp h with ⟨j, c, hc, rfl⟩
  have hE : 10 ^ j * fromDigitsMSB c = 10 ^ (j + 1) * fromDigitsMSB c.dropLast := by
    rw [hc.fromDigitsMSB_eq_ten_mul_dropLast, pow_succ']; ring
  rw [hE]
  exact (isBallMagic_def _).mpr
    ⟨c.length + 2 * (j + 1), isBallMagicOfLen_of_isCodeList_mul_pow hc (j + 1)⟩

/-! ### Part 2: Webster characterization of borrow codes, counterexamples, and symmetries -/

/-- Endpoint values of the borrow sequence: when `1 ≤ n` and `digit x 0 < digit x n`, the initial
borrow is `1` and the final borrow is `0`. -/
theorem borrowSeq_endpoints {n x : ℕ} (hn : 1 ≤ n) (hlt : digit x 0 < digit x n) :
    borrowSeq n x 0 = 1 ∧ borrowSeq n x n = 0 :=
  ⟨borrowSeq_zero_of_lt hlt, borrowSeq_last_of_lt hn hlt⟩

/-- Full Webster symmetry of the borrow sequence for all `0 ≤ i < n` (including `i = 0`). -/
theorem borrowSeq_symmetry {n x i : ℕ} (hi : i < n) :
    (borrowSeq n x (i + 1) = 1 → borrowSeq n x i = 0 → borrowSeq n x (n - i - 1) = 0) ∧
    (borrowSeq n x (i + 1) = 0 → borrowSeq n x i = 1 → borrowSeq n x (n - i - 1) = 1) := by
  set k := n - i - 1
  have hnk : n - (i + 1) = k := by omega
  have hkn : n - k = i + 1 := by omega
  constructor
  · intro h1 h0
    rw [borrowSeq_succ, h0, hnk] at h1
    have hneg : (digit x (i + 1) : ℤ) - (digit x k : ℤ) < 0 := by
      by_contra hc
      have hif : (if (digit x (i + 1) : ℤ) - (digit x k : ℤ) - (0 : ℕ) < 0 then 1 else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      omega
    cases hk : k with
    | zero =>
      rw [hk] at hneg hkn
      have hni : i + 1 = n := by omega
      rw [hni] at hneg
      rw [borrowSeq_zero, ite_eq_right_iff]
      intro hlt0; omega
    | succ m =>
      rw [borrowSeq_succ, ← hk, hkn, ite_eq_right_iff]
      have hbm := borrowSeq_le_one n x m
      intro hltm; omega
  · intro h0 h1
    rw [borrowSeq_succ, h1, hnk] at h0
    have hnonneg : 0 ≤ (digit x (i + 1) : ℤ) - (digit x k : ℤ) - 1 := by
      by_contra hc
      have hif : (if (digit x (i + 1) : ℤ) - (digit x k : ℤ) - (1 : ℕ) < 0 then 1 else 0) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
      omega
    cases hk : k with
    | zero =>
      rw [hk] at hnonneg hkn
      have hni : i + 1 = n := by omega
      rw [hni] at hnonneg
      rw [borrowSeq_zero, ite_eq_left_iff]
      intro hnot; omega
    | succ m =>
      rw [borrowSeq_succ, ← hk, hkn, ite_eq_left_iff]
      have hbm : (0 : ℤ) ≤ (borrowSeq n x m : ℤ) := Int.natCast_nonneg _
      intro hnot; omega

/-- Every borrow code list satisfies Webster's characterization. -/
theorem IsCodeList.isWebsterCode {z : List ℕ} (hz : IsCodeList z) : IsWebsterCode z := by
  rcases (isCodeList_def z).mp hz with ⟨x, hlen, _, hlt, hcode⟩
  set n := z.length - 1
  have hn : 1 ≤ n := by omega
  have hlen_eq : n + 1 = z.length := by omega
  rw [← hcode, isWebsterCode_def]
  have hend := borrowSeq_endpoints hn hlt
  refine ⟨by rw [length_borrowCodeList]; omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    rw [getElem_borrowCodeList]
    exact borrowSeq_eq_zero_or_one n x i
  · rw [getElem?_borrowCodeList (Nat.zero_le n), hend.1]
  · rw [length_borrowCodeList, Nat.add_sub_cancel, getElem?_borrowCodeList le_rfl, hend.2]
  · intro i hi h1 h0
    rw [length_borrowCodeList] at hi ⊢
    have hi_lt : i < n := by omega
    rw [getElem?_borrowCodeList (by omega)] at h1
    rw [getElem?_borrowCodeList (by omega)] at h0
    have h1' : borrowSeq n x (i + 1) = 1 := Option.some.inj h1
    have h0' : borrowSeq n x i = 0 := Option.some.inj h0
    rw [Nat.add_sub_cancel, getElem?_borrowCodeList (by omega),
      (borrowSeq_symmetry hi_lt).1 h1' h0']
  · intro i hi h0 h1
    rw [length_borrowCodeList] at hi ⊢
    have hi_lt : i < n := by omega
    rw [getElem?_borrowCodeList (by omega)] at h0
    rw [getElem?_borrowCodeList (by omega)] at h1
    have h0' : borrowSeq n x (i + 1) = 0 := Option.some.inj h0
    have h1' : borrowSeq n x i = 1 := Option.some.inj h1
    rw [Nat.add_sub_cancel, getElem?_borrowCodeList (by omega),
      (borrowSeq_symmetry hi_lt).2 h0' h1']

/-- Every list satisfying Webster's characterization is a borrow code list (witnessed by its own
base-10 MSB decoding `fromDigitsMSB z`). -/
theorem IsWebsterCode.isCodeList {z : List ℕ} (hz : IsWebsterCode z) : IsCodeList z := by
  rcases (isWebsterCode_def z).mp hz with ⟨hlen, hbin, h0, hlast, hsym1, hsym2⟩
  set n := z.length - 1
  have hn : 1 ≤ n := by omega
  have hlen_eq : z.length = n + 1 := by omega
  have hlt10 : ∀ d ∈ z, d < 10 := fun d hd ↦ by
    rcases hbin d hd with rfl | rfl <;> decide
  have hz_get : ∀ i (hi : i < z.length), z[i] = 0 ∨ z[i] = 1 := fun i hi ↦
    hbin _ (List.getElem_mem hi)
  have hz0 : z[0]'(by omega) = 1 := by
    have h := List.getElem?_eq_getElem (by omega : 0 < z.length)
    rw [h0] at h; exact Option.some.inj h.symm
  have hzn : z[n]'(by omega) = 0 := by
    have h := List.getElem?_eq_getElem (by omega : n < z.length)
    rw [hlast] at h; exact Option.some.inj h.symm
  let x := fromDigitsMSB z
  have hx_lt : x < 10 ^ (n + 1) := hlen_eq ▸ fromDigitsMSB_lt_pow hlt10
  have hdig : ∀ k (hk : k ≤ n), digit x k = z[n - k]'(by omega) := fun k hk ↦ by
    have h := digit_fromDigitsMSB hlt10 (i := k) (by omega)
    simpa [x, n] using h
  have hdig0 : digit x 0 = 0 := by
    have h := hdig 0 (Nat.zero_le n)
    simp only [Nat.sub_zero] at h
    exact h.trans hzn
  have hdign : digit x n = 1 := by
    have h := hdig n le_rfl
    simp only [Nat.sub_self] at h
    exact h.trans hz0
  have hdig_lt : digit x 0 < digit x n := by omega
  have hx_has : HasDigits z.length x := by
    rw [hasDigits_def, hlen_eq]
    refine ⟨by omega, ?_, hx_lt⟩
    rw [Nat.add_sub_cancel, ← sum_digit_mul_pow_eq (n + 1) x hx_lt]
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum (f := fun i ↦ digit x i * 10 ^ i)
      (fun _ _ ↦ Nat.zero_le _) hmem
    rw [hdign, one_mul] at hsingle
    exact hsingle
  have hseq : ∀ i (hi : i ≤ n), borrowSeq n x i = z[i]'(by omega) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [borrowSeq_zero_of_lt hdig_lt, hz0]
    | succ i ih =>
      intro hi
      have hih := ih (by omega)
      rw [borrowSeq_succ, hih, hdig (i + 1) hi, hdig (n - (i + 1)) (by omega)]
      have hsub1 : n - (i + 1) = n - i - 1 := by omega
      have hsub2 : n - (n - (i + 1)) = i + 1 := by omega
      have hz_i := hz_get i (by omega)
      have hz_i1 := hz_get (i + 1) (by omega)
      have hz_sym := hz_get (n - i - 1) (by omega)
      have heq1 : z[n - (i + 1)]'(by omega) = z[n - i - 1]'(by omega) := by congr 1
      have heq2 : z[n - (n - (i + 1))]'(by omega) = z[i + 1]'(by omega) := by congr 1
      rw [heq1, heq2]
      rcases hz_i with hi0 | hi1 <;> rcases hz_i1 with hi10 | hi11
      · simp only [hi0, hi10, Nat.cast_zero, sub_zero]
        split_ifs <;> omega
      · have hsym_opt := hsym1 i (by omega)
          (by rw [List.getElem?_eq_getElem (by omega), hi11])
          (by rw [List.getElem?_eq_getElem (by omega), hi0])
        rw [List.getElem?_eq_getElem (by omega)] at hsym_opt
        have hsym_val : z[n - i - 1]'(by omega) = 0 := by
          simpa [n] using Option.some.inj hsym_opt
        simp [hi0, hi11, hsym_val]
      · have hsym_opt := hsym2 i (by omega)
          (by rw [List.getElem?_eq_getElem (by omega), hi10])
          (by rw [List.getElem?_eq_getElem (by omega), hi1])
        rw [List.getElem?_eq_getElem (by omega)] at hsym_opt
        have hsym_val : z[n - i - 1]'(by omega) = 1 := by
          simpa [n] using Option.some.inj hsym_opt
        simp [hi1, hi10, hsym_val]
      · simp only [hi1, hi11, Nat.cast_one]
        split_ifs <;> omega
  rw [isCodeList_def]
  refine ⟨x, hlen, hx_has, hdig_lt, ?_⟩
  refine List.ext_getElem (by rw [length_borrowCodeList]; omega) fun i hi1 hi2 ↦ ?_
  rw [getElem_borrowCodeList]
  exact hseq i (by omega)

/-- Webster's theorem: a list is a borrow code list if and only if it satisfies `IsWebsterCode`. -/
theorem isCodeList_iff_isWebsterCode (z : List ℕ) : IsCodeList z ↔ IsWebsterCode z :=
  ⟨IsCodeList.isWebsterCode, IsWebsterCode.isCodeList⟩

/-- Discrepancy witness: `[1, 0, 0]` satisfies the restricted symmetry condition (`1 ≤ i`). -/
theorem isPaperSymCode_100 : IsPaperSymCode [1, 0, 0] := by
  rw [isPaperSymCode_def]
  refine ⟨by decide, by decide, rfl, rfl, ?_, ?_⟩
  · intro i hi1 hi2 h1 _
    have hi : i = 1 := by simp at hi2; omega
    subst hi; simp at h1
  · intro i hi1 hi2 _ h1
    have hi : i = 1 := by simp at hi2; omega
    subst hi; simp at h1

/-- Discrepancy witness: `[1, 0, 0]` is not a borrow code list. -/
theorem not_isCodeList_100 : ¬ IsCodeList [1, 0, 0] := by
  intro h
  have hw := (isWebsterCode_def _).mp h.isWebsterCode
  have hcontra := hw.2.2.2.2.2 0 (by decide) rfl rfl
  simp at hcontra

/-- Discrepancy witness: `[1, 0, 0, 0]` satisfies the restricted symmetry condition (`1 ≤ i`). -/
theorem isPaperSymCode_1000 : IsPaperSymCode [1, 0, 0, 0] := by
  rw [isPaperSymCode_def]
  refine ⟨by decide, by decide, rfl, rfl, ?_, ?_⟩
  · intro i hi1 hi2 h1 _
    have hi_lt : i < 3 := by simp at hi2; omega
    interval_cases i <;> simp at h1
  · intro i hi1 hi2 _ h1
    have hi_lt : i < 3 := by simp at hi2; omega
    interval_cases i <;> simp at h1

/-- Discrepancy witness: `[1, 0, 0, 0]` is not a borrow code list. -/
theorem not_isCodeList_1000 : ¬ IsCodeList [1, 0, 0, 0] := by
  intro h
  have hw := (isWebsterCode_def _).mp h.isWebsterCode
  have hcontra := hw.2.2.2.2.2 0 (by decide) rfl rfl
  simp at hcontra

private theorem isCodeList_of_len_six {z : List ℕ} (hlen : z.length = 6)
    (hbin : ∀ d ∈ z, d = 0 ∨ d = 1) (h0 : z[0]? = some 1) (h5 : z[5]? = some 0)
    (hs1 : ∀ i : Fin 5, z[i.val + 1]? = some 1 → z[i.val]? = some 0 → z[4 - i.val]? = some 0)
    (hs2 : ∀ i : Fin 5, z[i.val + 1]? = some 0 → z[i.val]? = some 1 → z[4 - i.val]? = some 1) :
    IsCodeList z := by
  rw [isCodeList_iff_isWebsterCode, isWebsterCode_def, hlen]
  refine ⟨by decide, hbin, h0, h5, ?_, ?_⟩
  · intro i hi h1 h0'
    rw [show 6 - 1 - i - 1 = 4 - i by omega]; exact hs1 ⟨i, by omega⟩ h1 h0'
  · intro i hi h0' h1
    rw [show 6 - 1 - i - 1 = 4 - i by omega]; exact hs2 ⟨i, by omega⟩ h0' h1

/-- Freedom witness: `[1, 1, 1, 0, 0, 0]` is a borrow code list (`z_1 = z_2 = 1`, `z_3 = 0`). -/
theorem isCodeList_111000 : IsCodeList [1, 1, 1, 0, 0, 0] :=
  isCodeList_of_len_six rfl (by decide) rfl rfl (by decide) (by decide)

/-- Freedom witness: `[1, 1, 1, 1, 1, 0]` is a borrow code list (`z_1 = z_2 = 1`, `z_3 = 1`). -/
theorem isCodeList_111110 : IsCodeList [1, 1, 1, 1, 1, 0] :=
  isCodeList_of_len_six rfl (by decide) rfl rfl (by decide) (by decide)

/-- Freedom witness: `[1, 0, 0, 0, 1, 0]` is a borrow code list (`z_1 = z_2 = 0`, `z_3 = 0`). -/
theorem isCodeList_100010 : IsCodeList [1, 0, 0, 0, 1, 0] :=
  isCodeList_of_len_six rfl (by decide) rfl rfl (by decide) (by decide)

/-- Freedom witness: `[1, 0, 0, 1, 1, 0]` is a borrow code list (`z_1 = z_2 = 0`, `z_3 = 1`). -/
theorem isCodeList_100110 : IsCodeList [1, 0, 0, 1, 1, 0] :=
  isCodeList_of_len_six rfl (by decide) rfl rfl (by decide) (by decide)

/-- In any odd-length borrow code list of length `2 * n + 1` (`n ≥ 1`), the two central digits at
indices `n - 1` and `n` coincide. -/
theorem IsCodeList.center_eq {z : List ℕ} {n : ℕ} (hz : IsCodeList z)
    (hlen : z.length = 2 * n + 1) (hn : 1 ≤ n) : z[n]? = z[n - 1]? := by
  rcases (isWebsterCode_def z).mp hz.isWebsterCode with ⟨_, hbin, _, _, hsym1, hsym2⟩
  have hn1 : n - 1 < z.length := by omega
  have hn0 : n < z.length := by omega
  rw [List.getElem?_eq_getElem hn0, List.getElem?_eq_getElem hn1]
  have hbn : z[n]'hn0 = 0 ∨ z[n]'hn0 = 1 := hbin _ (List.getElem_mem hn0)
  have hbn1 : z[n - 1]'hn1 = 0 ∨ z[n - 1]'hn1 = 1 := hbin _ (List.getElem_mem hn1)
  have hidx1 : (n - 1) + 1 = n := by omega
  have hidx2 : z.length - 1 - (n - 1) - 1 = n := by omega
  rcases hbn with hn_0 | hn_1 <;> rcases hbn1 with hn1_0 | hn1_1
  · rw [hn_0, hn1_0]
  · have h := hsym2 (n - 1) (by omega)
      (by rw [hidx1, List.getElem?_eq_getElem hn0, hn_0])
      (by rw [List.getElem?_eq_getElem hn1, hn1_1])
    rw [hidx2, List.getElem?_eq_getElem hn0, hn_0] at h
    exact absurd (Option.some.inj h) (by decide)
  · have h := hsym1 (n - 1) (by omega)
      (by rw [hidx1, List.getElem?_eq_getElem hn0, hn_1])
      (by rw [List.getElem?_eq_getElem hn1, hn1_0])
    rw [hidx2, List.getElem?_eq_getElem hn0, hn_1] at h
    exact absurd (Option.some.inj h) (by decide)
  · rw [hn_1, hn1_1]

/-! ### Part 3: Explicit code families and additive repunit decompositions -/

private theorem getElem?_one_zeros_one_zero (m k : ℕ) (hk : k < m + 3) :
    ([1] ++ List.replicate m 0 ++ [1, 0])[k]? =
      some (if k = 0 ∨ k = m + 1 then 1 else 0) := by
  have hlen : ([1] ++ List.replicate m 0 ++ [1, 0]).length = m + 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]; omega
  rw [List.getElem?_eq_getElem (by omega)]
  congr 1
  cases k with
  | zero => simp
  | succ k =>
    simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
    by_cases hkm : k < m
    · rw [List.getElem_append_left (by simp [hkm]), List.getElem_replicate]
      have hne : k ≠ m := by omega
      simp [hne]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate]
      have hcases : k - m = 0 ∨ k - m = 1 := by omega
      rcases hcases with h0 | h1
      · have hkeq : k = m := by omega
        simp [hkeq]
      · have hne : k ≠ m := by omega
        simp [h1, hne]

/-- For every `m : ℕ`, the `(m + 3)`-digit list `[1, 0, ..., 0, 1, 0]` with `m` zeros is a borrow
code list. -/
theorem isCodeList_one_zeros_one_zero (m : ℕ) :
    IsCodeList ([1] ++ List.replicate m 0 ++ [1, 0]) := by
  rw [isCodeList_iff_isWebsterCode, isWebsterCode_def]
  have hlen : ([1] ++ List.replicate m 0 ++ [1, 0]).length = m + 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]; omega
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hd
    rcases hd with (rfl | ⟨_, rfl⟩) | (rfl | rfl) <;> simp
  · rw [getElem?_one_zeros_one_zero m 0 (by omega)]; simp
  · rw [hlen, show m + 3 - 1 = m + 2 by omega, getElem?_one_zeros_one_zero m (m + 2) (by omega)]
    simp
  · intro i hi h1 h0
    rw [hlen] at hi ⊢
    rw [getElem?_one_zeros_one_zero m (i + 1) hi] at h1
    rw [getElem?_one_zeros_one_zero m i (by omega)] at h0
    have h1' : i + 1 = 0 ∨ i + 1 = m + 1 := by
      by_contra hnot
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at h1
      simp at h1
    have h0' : ¬ (i = 0 ∨ i = m + 1) := by
      intro hy
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h] at h0
      simp at h0
    have hsub : m + 3 - 1 - i - 1 = 1 := by omega
    rw [hsub, getElem?_one_zeros_one_zero m 1 (by omega)]
    have hne : ¬ (1 = 0 ∨ 1 = m + 1) := by omega
    exact congrArg some (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
  · intro i hi h0 h1
    rw [hlen] at hi ⊢
    rw [getElem?_one_zeros_one_zero m (i + 1) hi] at h0
    rw [getElem?_one_zeros_one_zero m i (by omega)] at h1
    have h0' : ¬ (i + 1 = 0 ∨ i + 1 = m + 1) := by
      intro hy
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h] at h0
      simp at h0
    have h1' : i = 0 ∨ i = m + 1 := by
      by_contra hnot
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at h1
      simp at h1
    rw [getElem?_one_zeros_one_zero m (m + 3 - 1 - i - 1) (by omega)]
    have hyes : m + 3 - 1 - i - 1 = 0 ∨ m + 3 - 1 - i - 1 = m + 1 := by omega
    exact congrArg some (ite_eq_left_iff.mpr fun h ↦ absurd hyes h)

/-- The MSB base-10 value of `[1] ++ List.replicate m 0 ++ [1]` is `10 ^ (m + 1) + 1`. -/
theorem fromDigitsMSB_one_zeros_one (m : ℕ) :
    fromDigitsMSB ([1] ++ List.replicate m 0 ++ [1]) = 10 ^ (m + 1) + 1 := by
  rw [fromDigitsMSB_append_singleton, fromDigitsMSB_append_replicate_zero,
    fromDigitsMSB_singleton, one_mul, pow_succ']

/-- For every `m > 0`, `99 * (10 ^ m + 1)` is a Ball magic number of length `m + 2`. -/
theorem isBallMagicOfLen_99_mul_ten_pow_add_one {m : ℕ} (hm : 0 < m) :
    IsBallMagicOfLen (m + 2) (99 * (10 ^ m + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hcode := isBallMagicOfLen_of_isCodeList (isCodeList_one_zeros_one_zero k)
  have hlen : ([1] ++ List.replicate k 0 ++ [1, 0]).length = k + 1 + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]; omega
  have hdrop : ([1] ++ List.replicate k 0 ++ [1, 0]).dropLast =
      [1] ++ List.replicate k 0 ++ [1] := by
    have heq : [1] ++ List.replicate k 0 ++ [1, 0] = ([1] ++ List.replicate k 0 ++ [1]) ++ [0] := by
      simp [List.append_assoc]
    rw [heq, List.dropLast_concat]
  rwa [hlen, hdrop, fromDigitsMSB_one_zeros_one] at hcode

/-- For every `m > 0`, `99 * (10 ^ m + 1)` is a Ball magic number. -/
theorem isBallMagic_99_mul_ten_pow_add_one {m : ℕ} (hm : 0 < m) :
    IsBallMagic (99 * (10 ^ m + 1)) :=
  (isBallMagic_def _).mpr ⟨m + 2, isBallMagicOfLen_99_mul_ten_pow_add_one hm⟩

/-- For every `n ≥ 1`, the `(n + 1)`-digit list `[1, ..., 1, 0]` with `n` ones is a borrow code
list. -/
theorem isCodeList_replicate_one_zero {n : ℕ} (hn : 1 ≤ n) :
    IsCodeList (List.replicate n 1 ++ [0]) := by
  rw [isCodeList_iff_isWebsterCode, isWebsterCode_def]
  have hlen : (List.replicate n 1 ++ [0]).length = n + 1 := by simp
  have hget : ∀ k (hk : k < n + 1), (List.replicate n 1 ++ [0])[k]? =
      some (if k < n then 1 else 0) := fun k hk ↦ by
    rw [List.getElem?_eq_getElem (by omega)]
    congr 1
    by_cases hkn : k < n
    · rw [List.getElem_append_left (by simp [hkn]), List.getElem_replicate]; simp [hkn]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate, show k - n = 0 by omega, List.getElem_cons_zero]
      simp [hkn]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with ⟨_, rfl⟩ | rfl <;> simp
  · rw [hget 0 (by omega)]
    exact congrArg some (ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h)
  · rw [hlen, Nat.add_sub_cancel, hget n (by omega)]; simp
  · intro i hi h1 h0
    rw [hlen] at hi
    rw [hget i (by omega)] at h0
    have hlt : i < n := by omega
    simp [hlt] at h0
  · intro i hi h0 h1
    rw [hlen] at hi ⊢
    rw [hget (i + 1) hi] at h0
    have hge : ¬ i + 1 < n := by intro hlt; simp [hlt] at h0
    have hsub : n + 1 - 1 - i - 1 = 0 := by omega
    rw [hsub, hget 0 (by omega)]
    exact congrArg some (ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h)

/-- Decoding `List.replicate n 1` in base `10` yields the `n`-digit decimal repunit
`Nat.baseRepunit 10 n`. -/
theorem fromDigitsMSB_replicate_one (n : ℕ) :
    fromDigitsMSB (List.replicate n 1) = Nat.baseRepunit 10 n := by
  induction n with
  | zero => simp [Nat.baseRepunit_zero]
  | succ n ih =>
    rw [List.replicate_succ', fromDigitsMSB_append_singleton, ih, Nat.baseRepunit_succ, add_comm]

/-- For every `n > 0`, `99 * Nat.baseRepunit 10 n` is a Ball magic number of length `n + 1`. -/
theorem isBallMagicOfLen_99_mul_repunit {n : ℕ} (hn : 0 < n) :
    IsBallMagicOfLen (n + 1) (99 * Nat.baseRepunit 10 n) := by
  have hcode := isBallMagicOfLen_of_isCodeList (isCodeList_replicate_one_zero hn)
  have hlen : (List.replicate n 1 ++ [0]).length = n + 1 := by simp
  rwa [hlen, List.dropLast_concat, fromDigitsMSB_replicate_one] at hcode

/-- For every `n > 0`, `99 * Nat.baseRepunit 10 n` is a Ball magic number. -/
theorem isBallMagic_99_mul_repunit {n : ℕ} (hn : 0 < n) :
    IsBallMagic (99 * Nat.baseRepunit 10 n) :=
  (isBallMagic_def _).mpr ⟨n + 1, isBallMagicOfLen_99_mul_repunit hn⟩

/-- Closed-form decimal repunit identity `Nat.baseRepunit 10 n = (10 ^ n - 1) / 9`. -/
theorem repunit_eq_pow_sub_one_div_nine (n : ℕ) :
    Nat.baseRepunit 10 n = (10 ^ n - 1) / 9 :=
  Nat.baseRepunit_eq_pow_sub_one_div (by decide : 2 ≤ 10) n

/-- Every code is at least `10`. -/
theorem ten_le_of_isCode {Z : ℕ} (h : IsCode Z) : 10 ≤ Z := by
  rcases (isCode_def Z).mp h with ⟨z, hz, rfl⟩
  rcases (isWebsterCode_def z).mp hz.isWebsterCode with ⟨hlen, _, h0, _, _, _⟩
  cases z with
  | nil => simp at hlen
  | cons d t =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
    subst h0
    simp only [List.length_cons] at hlen
    rw [fromDigitsMSB_cons, one_mul]
    have hpow : 10 ^ 1 ≤ 10 ^ t.length := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)
    omega

/-- Every extended code is at least `10`. -/
theorem ten_le_of_isExtendedCode {E : ℕ} (h : IsExtendedCode E) : 10 ≤ E := by
  rcases (isExtendedCode_iff E).mp h with ⟨j, c, hc, rfl⟩
  have hc10 : 10 ≤ fromDigitsMSB c := ten_le_of_isCode ((isCode_def _).mpr ⟨c, hc, rfl⟩)
  have hpow : 1 ≤ 10 ^ j := Nat.one_le_pow j 10 (by decide)
  exact le_trans (by simpa using Nat.mul_le_mul_right 10 hpow) (Nat.mul_le_mul_left _ hc10)

/-- Counterexample at `n = 1`: `10 * Nat.baseRepunit 10 1 = 10` cannot be written as the sum of a
code and an extended code. -/
theorem not_exists_code_add_extendedCode_eq_ten :
    ¬ ∃ A C, IsCode A ∧ IsExtendedCode C ∧ A + C = 10 * Nat.baseRepunit 10 1 := by
  rintro ⟨A, C, hA, hC, hsum⟩
  have hA10 := ten_le_of_isCode hA
  have hC10 := ten_le_of_isExtendedCode hC
  rw [Nat.baseRepunit_one] at hsum
  omega

/-- Inner-complement construction for `n ≥ 3`: given an `(n + 1)`-digit code list `A` with
`A[1] = 0` and `A[n - 1] = 1`, complementing its inner `n - 1` digits produces a code list `c` such
that `10 * fromDigitsMSB c` is an extended code and
`fromDigitsMSB A + 10 * fromDigitsMSB c = 10 * Nat.baseRepunit 10 n`. -/
theorem complement_inner_isCodeList {n : ℕ} {A : List ℕ} (hn : 3 ≤ n) (hA : IsCodeList A)
    (hlen : A.length = n + 1) (h1 : A[1]? = some 0) (hn1 : A[n - 1]? = some 1) :
    let c := (A.drop 1).dropLast.map (fun d ↦ 1 - d)
    IsCodeList c ∧ IsExtendedCode (10 * fromDigitsMSB c) ∧
      fromDigitsMSB A + 10 * fromDigitsMSB c = 10 * Nat.baseRepunit 10 n := by
  rcases (isWebsterCode_def A).mp hA.isWebsterCode with ⟨_, hbin, hA0, hAn, hsym1, hsym2⟩
  intro c
  have hclen : c.length = n - 1 := by simp [c, hlen]
  have hc_get : ∀ k (hk : k < n - 1), c[k]'(by omega) = 1 - A[k + 1]'(by omega) := fun k hk ↦ by
    simp [c]
  have hA_bin : ∀ k (hk : k < A.length), A[k]'hk = 0 ∨ A[k]'hk = 1 := fun k hk ↦
    hbin _ (List.getElem_mem hk)
  have hc_code : IsCodeList c := by
    rw [isCodeList_iff_isWebsterCode, isWebsterCode_def]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
      rw [hc_get k (by omega)]
      rcases hA_bin (k + 1) (by omega) with h0 | h1'
      · simp [h0]
      · simp [h1']
    · rw [List.getElem?_eq_getElem (by omega), hc_get 0 (by omega)]
      have hA1 : A[1]'(by omega) = 0 := by
        have h := List.getElem?_eq_getElem (by omega : 1 < A.length)
        rw [h1] at h; exact Option.some.inj h.symm
      simp [hA1]
    · rw [hclen, List.getElem?_eq_getElem (by omega), hc_get (n - 1 - 1) (by omega)]
      have hAn1 : A[n - 1]'(by omega) = 1 := by
        have h := List.getElem?_eq_getElem (by omega : n - 1 < A.length)
        rw [hn1] at h; exact Option.some.inj h.symm
      have hidx : n - 1 - 1 + 1 = n - 1 := by omega
      simp [hidx, hAn1]
    · intro i hi hc1 hc0
      rw [hclen] at hi ⊢
      rw [List.getElem?_eq_getElem (by omega), hc_get (i + 1) hi] at hc1
      rw [List.getElem?_eq_getElem (by omega), hc_get i (by omega)] at hc0
      have hAi2 : A[i + 2]'(by omega) = 0 := by
        have h := Option.some.inj hc1
        have hge : A[i + 1 + 1]'(by omega) = A[i + 2]'(by omega) := by congr 1
        rw [hge] at h
        rcases hA_bin (i + 2) (by omega) with h0 | h1'
        · exact h0
        · exfalso; rw [h1'] at h; simp at h
      have hAi1 : A[i + 1]'(by omega) = 1 := by
        have h := Option.some.inj hc0
        rcases hA_bin (i + 1) (by omega) with h0 | h1'
        · exfalso; rw [h0] at h; simp at h
        · exact h1'
      have hAsym := hsym2 (i + 1) (by omega)
        (by rw [List.getElem?_eq_getElem (by omega), hAi2])
        (by rw [List.getElem?_eq_getElem (by omega), hAi1])
      have hAidx : A.length - 1 - (i + 1) - 1 = n - i - 2 := by omega
      rw [hAidx, List.getElem?_eq_getElem (by omega)] at hAsym
      have hAval : A[n - i - 2]'(by omega) = 1 := Option.some.inj hAsym
      have hcidx : n - 1 - 1 - i - 1 = n - i - 3 := by omega
      rw [hcidx, List.getElem?_eq_getElem (by omega), hc_get (n - i - 3) (by omega)]
      have hsub : n - i - 3 + 1 = n - i - 2 := by omega
      simp [hsub, hAval]
    · intro i hi hc0 hc1
      rw [hclen] at hi ⊢
      rw [List.getElem?_eq_getElem (by omega), hc_get (i + 1) hi] at hc0
      rw [List.getElem?_eq_getElem (by omega), hc_get i (by omega)] at hc1
      have hAi2 : A[i + 2]'(by omega) = 1 := by
        have h := Option.some.inj hc0
        have hge : A[i + 1 + 1]'(by omega) = A[i + 2]'(by omega) := by congr 1
        rw [hge] at h
        rcases hA_bin (i + 2) (by omega) with h0 | h1'
        · exfalso; rw [h0] at h; simp at h
        · exact h1'
      have hAi1 : A[i + 1]'(by omega) = 0 := by
        have h := Option.some.inj hc1
        rcases hA_bin (i + 1) (by omega) with h0 | h1'
        · exact h0
        · exfalso; rw [h1'] at h; simp at h
      have hAsym := hsym1 (i + 1) (by omega)
        (by rw [List.getElem?_eq_getElem (by omega), hAi2])
        (by rw [List.getElem?_eq_getElem (by omega), hAi1])
      have hAidx : A.length - 1 - (i + 1) - 1 = n - i - 2 := by omega
      rw [hAidx, List.getElem?_eq_getElem (by omega)] at hAsym
      have hAval : A[n - i - 2]'(by omega) = 0 := Option.some.inj hAsym
      have hcidx : n - 1 - 1 - i - 1 = n - i - 3 := by omega
      rw [hcidx, List.getElem?_eq_getElem (by omega), hc_get (n - i - 3) (by omega)]
      have hsub : n - i - 3 + 1 = n - i - 2 := by omega
      simp [hsub, hAval]
  have hc_ext : IsExtendedCode (10 * fromDigitsMSB c) :=
    (isExtendedCode_iff _).mpr ⟨1, c, hc_code, by simp⟩
  have hsum : fromDigitsMSB A + 10 * fromDigitsMSB c = 10 * Nat.baseRepunit 10 n := by
    let cpad := [0] ++ c ++ [0]
    have hcpad_len : cpad.length = n + 1 := by simp [cpad, hclen]; omega
    have hcpad_val : fromDigitsMSB cpad = 10 * fromDigitsMSB c := by
      simp [cpad, fromDigitsMSB_cons]
    have hrep_val : fromDigitsMSB (List.replicate n 1 ++ [0]) = 10 * Nat.baseRepunit 10 n := by
      rw [fromDigitsMSB_append_singleton, fromDigitsMSB_replicate_one, add_zero]
    have hreplen : (List.replicate n 1 ++ [0]).length = n + 1 := by simp
    rw [← hcpad_val, ← hrep_val, fromDigitsMSB_eq_sum A, fromDigitsMSB_eq_sum cpad,
      fromDigitsMSB_eq_sum (List.replicate n 1 ++ [0]), hlen, hcpad_len, hreplen,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n + 1 := Finset.mem_range.mp hi
    rw [← add_mul]
    congr 1
    set idx := n + 1 - 1 - i
    have hidx_lt : idx < n + 1 := by omega
    have hA_getD : A.getD idx 0 = A[idx]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hc_getD : cpad.getD idx 0 = cpad[idx]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hr_getD : (List.replicate n 1 ++ [0]).getD idx 0 =
        (List.replicate n 1 ++ [0])[idx]'(by simp; omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
    rw [hA_getD, hc_getD, hr_getD]
    by_cases hidx0 : idx = 0
    · simp only [hidx0]
      have hA0' : A[0]'(by omega) = 1 := by
        have h := List.getElem?_eq_getElem (by omega : 0 < A.length)
        rw [hA0] at h; exact Option.some.inj h.symm
      have hc0 : cpad[0]'(by omega) = 0 := by simp [cpad]
      have hr0 : (List.replicate n 1 ++ [0])[0]'(by simp) = 1 := by
        rw [List.getElem_append_left (by simp only [List.length_replicate]; omega),
          List.getElem_replicate]
      rw [hA0', hc0, hr0]
    · by_cases hidxn : idx = n
      · simp only [hidxn]
        have hAn' : A[n]'(by omega) = 0 := by
          have h := List.getElem?_eq_getElem (by omega : n < A.length)
          rw [show A[n]? = A[A.length - 1]? by congr 1; omega, hAn] at h
          exact Option.some.inj h.symm
        have hcpad_n : cpad[n]'(by omega) = 0 := by
          simp only [cpad]
          rw [List.getElem_append_right (by simp [hclen]; omega)]
          simp [hclen]
        rw [hAn', hcpad_n, List.getElem_append_right (by simp)]
        simp
      · have hidx_mid : 1 ≤ idx ∧ idx < n := by omega
        have hcpad_mid : cpad[idx]'(by omega) = 1 - A[idx]'(by omega) := by
          have h1' : idx < ([0] ++ c).length := by simp [hclen]; omega
          simp only [cpad]
          rw [List.getElem_append_left h1', List.getElem_append_right (by simp; omega)]
          simp only [List.length_singleton]
          rw [hc_get (idx - 1) (by omega)]
          congr 2; omega
        rw [hcpad_mid, List.getElem_append_left (by simp; omega), List.getElem_replicate]
        rcases hA_bin idx (by omega) with h0 | h1' <;> omega
  exact ⟨hc_code, hc_ext, hsum⟩

/-- For every `n ≥ 2`, `10 * Nat.baseRepunit 10 n` can be written as the sum of a code and an
extended code. -/
theorem exists_code_add_extendedCode_repunit {n : ℕ} (hn : 2 ≤ n) :
    ∃ A C, IsCode A ∧ IsExtendedCode C ∧ A + C = 10 * Nat.baseRepunit 10 n := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have h10_list : IsCodeList [1, 0] := by
      simpa using isCodeList_replicate_one_zero (n := 1) le_rfl
    have h10_val : fromDigitsMSB [1, 0] = 10 := by
      rw [fromDigitsMSB_cons, fromDigitsMSB_singleton]; decide
    refine ⟨10, 100, (isCode_def _).mpr ⟨[1, 0], h10_list, h10_val⟩,
      (isExtendedCode_iff _).mpr ⟨1, [1, 0], h10_list, by rw [h10_val]; decide⟩, ?_⟩
    rw [Nat.baseRepunit_succ, Nat.baseRepunit_one]
  · let A := [1] ++ List.replicate (n - 2) 0 ++ [1, 0]
    have hA : IsCodeList A := isCodeList_one_zeros_one_zero (n - 2)
    have hlen : A.length = n + 1 := by
      simp only [A, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
      omega
    have h1 : A[1]? = some 0 := by
      have h := getElem?_one_zeros_one_zero (n - 2) 1 (by omega)
      have hne : ¬ (1 = 0 ∨ 1 = n - 2 + 1) := by omega
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne] at h
      exact h
    have hn1 : A[n - 1]? = some 1 := by
      have h := getElem?_one_zeros_one_zero (n - 2) (n - 1) (by omega)
      have hyes : n - 1 = 0 ∨ n - 1 = n - 2 + 1 := Or.inr (by omega)
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hyes hc] at h
      exact h
    have hcomp := complement_inner_isCodeList (by omega) hA hlen h1 hn1
    dsimp only at hcomp
    exact ⟨fromDigitsMSB A, _, (isCode_def _).mpr ⟨A, hA, rfl⟩, hcomp.2.1, hcomp.2.2⟩

/-! ### Part 4: Undulating numbers and Section 2 worked examples -/

/-- For every `k : ℕ`, `11 * undulating (2 * k) = 10 * Nat.baseRepunit 10 (2 * k)`. -/
theorem eleven_mul_undulating_even (k : ℕ) :
    11 * undulating (2 * k) = 10 * Nat.baseRepunit 10 (2 * k) := by
  induction k with
  | zero => simp [Nat.baseRepunit_zero]
  | succ k ih =>
    have hodd : undulating (2 * k + 1) = 10 * undulating (2 * k) + 1 := by
      rw [undulating_succ]; simp
    have heven : undulating (2 * (k + 1)) = 10 * undulating (2 * k + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, undulating_succ]
      simp
    rw [heven, hodd, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.baseRepunit_succ,
      Nat.baseRepunit_succ]
    calc
      11 * (10 * (10 * undulating (2 * k) + 1)) =
          10 * (10 * (11 * undulating (2 * k)) + 11) := by ring
      _ = 10 * (10 * (10 * Nat.baseRepunit 10 (2 * k)) + 11) := by rw [ih]
      _ = 10 * (1 + 10 * (1 + 10 * Nat.baseRepunit 10 (2 * k))) := by ring

/-- For every `k : ℕ`, `11 * undulating (2 * k + 1) = Nat.baseRepunit 10 (2 * k + 2)`. -/
theorem eleven_mul_undulating_odd (k : ℕ) :
    11 * undulating (2 * k + 1) = Nat.baseRepunit 10 (2 * k + 2) := by
  have hodd : undulating (2 * k + 1) = 10 * undulating (2 * k) + 1 := by
    rw [undulating_succ]; simp
  rw [hodd, Nat.baseRepunit_succ, Nat.baseRepunit_succ]
  calc
    11 * (10 * undulating (2 * k) + 1) = 10 * (11 * undulating (2 * k)) + 11 := by ring
    _ = 10 * (10 * Nat.baseRepunit 10 (2 * k)) + 11 := by rw [eleven_mul_undulating_even k]
    _ = 1 + 10 * (1 + 10 * Nat.baseRepunit 10 (2 * k)) := by ring

/-- For every positive even `n`, `11 * undulating n` is a code. -/
theorem isCode_eleven_mul_undulating_of_even {n : ℕ} (hn : 1 ≤ n) (he : Even n) :
    IsCode (11 * undulating n) := by
  obtain ⟨k, rfl⟩ := he
  rw [← two_mul] at hn ⊢
  rw [eleven_mul_undulating_even k, isCode_def]
  refine ⟨List.replicate (2 * k) 1 ++ [0], isCodeList_replicate_one_zero hn, ?_⟩
  rw [fromDigitsMSB_append_singleton, fromDigitsMSB_replicate_one, add_zero]

/-- For every odd `n`, `11 * undulating n` is a truncated code. -/
theorem isTruncatedCode_eleven_mul_undulating_of_odd {n : ℕ} (ho : Odd n) :
    IsTruncatedCode (11 * undulating n) := by
  obtain ⟨k, rfl⟩ := ho
  rw [eleven_mul_undulating_odd k, isTruncatedCode_def]
  refine ⟨List.replicate (2 * k + 2) 1 ++ [0], isCodeList_replicate_one_zero (by omega), ?_⟩
  rw [List.dropLast_concat, fromDigitsMSB_replicate_one]

/-- For every even `n > 1`, `undulatingDigits n` is a borrow code list. -/
theorem isCodeList_undulatingDigits_of_even {n : ℕ} (hn : 1 < n) (he : Even n) :
    IsCodeList (undulatingDigits n) := by
  obtain ⟨k, rfl⟩ := he
  rw [← two_mul] at hn ⊢
  rw [isCodeList_iff_isWebsterCode, isWebsterCode_def]
  refine ⟨by rw [length_undulatingDigits]; omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    rw [getElem_undulatingDigits]
    split_ifs <;> simp
  · rw [List.getElem?_eq_getElem (by rw [length_undulatingDigits]; omega),
      getElem_undulatingDigits]
    simp
  · rw [length_undulatingDigits, List.getElem?_eq_getElem (by rw [length_undulatingDigits]; omega),
      getElem_undulatingDigits]
    have hodd : ¬ Even (2 * k - 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨k - 1, by omega⟩
    simp [hodd]
  · intro i hi h1 h0
    rw [length_undulatingDigits] at hi ⊢
    rw [List.getElem?_eq_getElem (by rw [length_undulatingDigits]; omega),
      getElem_undulatingDigits] at h0
    have hnot : ¬ Even i := by intro hev; simp [hev] at h0
    rw [List.getElem?_eq_getElem (by rw [length_undulatingDigits]; omega),
      getElem_undulatingDigits]
    have hsym_odd : ¬ Even (2 * k - 1 - i - 1) := by
      obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hnot
      rw [Nat.not_even_iff_odd]; exact ⟨k - r - 2, by omega⟩
    simp [hsym_odd]
  · intro i hi h0 h1
    rw [length_undulatingDigits] at hi ⊢
    rw [List.getElem?_eq_getElem (by rw [length_undulatingDigits]; omega),
      getElem_undulatingDigits] at h1
    have hev : Even i := by by_contra hnot; simp [hnot] at h1
    rw [List.getElem?_eq_getElem (by rw [length_undulatingDigits]; omega),
      getElem_undulatingDigits]
    have hsym_ev : Even (2 * k - 1 - i - 1) := by
      obtain ⟨r, hr⟩ := hev
      exact ⟨k - r - 1, by omega⟩
    simp [hsym_ev]

/-- For every even `n > 1`, `undulating n` is a code. -/
theorem isCode_undulating_of_even {n : ℕ} (hn : 1 < n) (he : Even n) :
    IsCode (undulating n) :=
  (isCode_def _).mpr ⟨undulatingDigits n, isCodeList_undulatingDigits_of_even hn he,
    (undulating_def n).symm⟩

/-- For every odd `n`, `undulating n` is a truncated code. -/
theorem isTruncatedCode_undulating_of_odd {n : ℕ} (ho : Odd n) :
    IsTruncatedCode (undulating n) := by
  have he : Even (n + 1) := ho.add_one
  have hn1 : 1 < n + 1 := by obtain ⟨k, rfl⟩ := ho; omega
  have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr ho
  have hdrop : (undulatingDigits (n + 1)).dropLast = undulatingDigits n := by
    rw [undulatingDigits_succ, List.dropLast_concat]
  rw [isTruncatedCode_def, undulating_def]
  exact ⟨undulatingDigits (n + 1), isCodeList_undulatingDigits_of_even hn1 he, by rw [hdrop]⟩

/-- Appending a trailing zero to any borrow code list produces an extended code. -/
theorem isExtendedCode_append_zero {z : List ℕ} (hz : IsCodeList z) :
    IsExtendedCode (fromDigitsMSB (z ++ [0])) := by
  rw [fromDigitsMSB_append_singleton, add_zero, isExtendedCode_iff]
  exact ⟨1, z, hz, by simp⟩

/-- Multiplying any code by `10` produces an extended code. -/
theorem IsCode.mul_ten_isExtendedCode {Z : ℕ} (h : IsCode Z) : IsExtendedCode (10 * Z) := by
  rcases (isCode_def Z).mp h with ⟨z, hz, rfl⟩
  exact (isExtendedCode_iff _).mpr ⟨1, z, hz, by simp⟩

/-- Worked example: applying Ball's algorithm to the 3-digit number `572` yields `1089`. -/
theorem ballStep_three_572 : ballStep 3 572 = 1089 := by
  simp only [ballStep_def, ballDiff_def, revDigits_three, digit_def]
  decide

/-- Worked example for `x = 397862`: its borrow code list is `[1, 1, 0, 1, 0, 0]`, its truncated
code is `11010`, and Ball's algorithm produces `1089990`. -/
theorem example_TB2 :
    borrowCodeList 5 397862 = [1, 1, 0, 1, 0, 0] ∧
    truncCode 5 397862 = 11010 ∧
    ballStep 6 397862 = 1089990 := by
  have hlist : borrowCodeList 5 397862 = [1, 1, 0, 1, 0, 0] := by
    rw [borrowCodeList_def]
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, borrowSeq_succ,
      borrowSeq_zero, digit_def]
    decide
  have htrunc : truncCode 5 397862 = 11010 := by
    rw [truncCode_def, ← dropLast_borrowCodeList, hlist, fromDigitsMSB_def]
    decide
  have hstep : ballStep 6 397862 = 1089990 := by
    have hx : HasDigits 6 397862 := (hasDigits_def _ _).mpr ⟨by decide, by decide, by decide⟩
    have hlt : digit 397862 0 < digit 397862 5 := by simp only [digit_def]; decide
    rw [ballStep_eq_99_mul_truncCode (by decide) hx hlt, htrunc]
  exact ⟨hlist, htrunc, hstep⟩

/-- Parametric worked example: for any 4-digit number `x = accd` with `d < a < 10` and `c < 10`,
its borrow code list is `[1, 1, 1, 0]` and Ball's algorithm produces `10989`. -/
theorem example_TB3 {a c d : ℕ} (ha : a < 10) (hc : c < 10) (hd : d < a) :
    let x := 1000 * a + 100 * c + 10 * c + d
    borrowCodeList 3 x = [1, 1, 1, 0] ∧ ballStep 4 x = 10989 := by
  intro x
  have hlt10 : ∀ t ∈ ([a, c, c, d] : List ℕ), t < 10 := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> omega
  have hx_eq : x = fromDigitsMSB [a, c, c, d] := by
    simp only [x, fromDigitsMSB_cons, fromDigitsMSB_nil, List.length_cons, List.length_nil]
    ring
  have hd0 : digit x 0 = d := by rw [hx_eq, digit_fromDigitsMSB hlt10 (by simp)]; rfl
  have hd1 : digit x 1 = c := by rw [hx_eq, digit_fromDigitsMSB hlt10 (by simp)]; rfl
  have hd2 : digit x 2 = c := by rw [hx_eq, digit_fromDigitsMSB hlt10 (by simp)]; rfl
  have hd3 : digit x 3 = a := by rw [hx_eq, digit_fromDigitsMSB hlt10 (by simp)]; rfl
  have hz0 : borrowSeq 3 x 0 = 1 := borrowSeq_zero_of_lt (by rw [hd0, hd3]; exact hd)
  have hz1 : borrowSeq 3 x 1 = 1 := by
    rw [borrowSeq_succ, hz0, hd1, show 3 - 1 = 2 by rfl, hd2]; simp
  have hz2 : borrowSeq 3 x 2 = 1 := by
    rw [borrowSeq_succ, hz1, hd2, show 3 - 2 = 1 by rfl, hd1]; simp
  have hz3 : borrowSeq 3 x 3 = 0 := borrowSeq_last_of_lt (by decide) (by rw [hd0, hd3]; exact hd)
  have hlist : borrowCodeList 3 x = [1, 1, 1, 0] := by
    rw [borrowCodeList_def]
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
    rw [hz0, hz1, hz2, hz3]
  have hx_has : HasDigits 4 x := (hasDigits_def _ _).mpr ⟨by decide, by omega, by omega⟩
  have hstep : ballStep 4 x = 10989 := by
    rw [ballStep_eq_99_mul_truncCode (by decide) hx_has (by rw [hd0, hd3]; exact hd),
      truncCode_def, ← dropLast_borrowCodeList, hlist, fromDigitsMSB_def]
    decide
  exact ⟨hlist, hstep⟩

/-- Worked decompositions of `11110`: `10010 + 1100` and `11100 + 10` as sums of a code and an
extended code. -/
theorem example_PCod_11110 :
    IsCode 10010 ∧ IsExtendedCode 1100 ∧ 10010 + 1100 = 11110 ∧
    IsCode 10 ∧ IsExtendedCode 11100 ∧ 11100 + 10 = 11110 := by
  have h10010 : IsCode 10010 := by
    refine (isCode_def _).mpr ⟨[1] ++ List.replicate 2 0 ++ [1, 0],
      isCodeList_one_zeros_one_zero 2, ?_⟩
    rw [fromDigitsMSB_def]; decide
  have h1100 : IsExtendedCode 1100 := by
    refine (isExtendedCode_iff _).mpr ⟨1, List.replicate 2 1 ++ [0],
      isCodeList_replicate_one_zero (by decide), ?_⟩
    rw [fromDigitsMSB_def]; decide
  have h10 : IsCode 10 := by
    refine (isCode_def _).mpr ⟨List.replicate 1 1 ++ [0],
      isCodeList_replicate_one_zero le_rfl, ?_⟩
    rw [fromDigitsMSB_def]; decide
  have h11100 : IsExtendedCode 11100 := by
    refine (isExtendedCode_iff _).mpr ⟨1, List.replicate 3 1 ++ [0],
      isCodeList_replicate_one_zero (by decide), ?_⟩
    rw [fromDigitsMSB_def]; decide
  exact ⟨h10010, h1100, rfl, h10, h11100, rfl⟩

/-- Worked undulating-number multiples `11 * undulating n` for `n = 1, 2, 3, 4, 5`. -/
theorem example_PUZ :
    11 * undulating 1 = 11 ∧
    11 * undulating 2 = 110 ∧
    11 * undulating 3 = 1111 ∧
    11 * undulating 4 = 11110 ∧
    11 * undulating 5 = 111111 := by
  rw [undulating_one, undulating_two, undulating_three, undulating_four, undulating_five]
  decide

end Papers.arxiv_2404_06656
