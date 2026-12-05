module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan and Rylan Gajek-Leonard,
   "On the discriminants of truncated logarithmic polynomials", arXiv:2401.14138 (2024-01-25),
   https://arxiv.org/abs/2401.14138. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2401_14138.Certificates
public import Papers.arxiv_2401_14138.ModularCriterion
public import Papers.arxiv_2401_14138.Preliminary
public import Papers.arxiv_2401_14138.ProdCase
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Explicit Examples and Proposition `\label{pqprop}`

This module provides formal proofs of Example `\label{n=9}`, the Section 5 table of
`(X p, Y p, E p)` for `p = 3, 5, 7`, the exceptional cases `n = 25, 33, 49, 77, 505, 685, 15005`,
and Proposition `\label{pqprop}` of `arXiv:2401.14138v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2401.14138».discr_truncLogPoly_nine`,
  `Papers.«arxiv-2401.14138».isSquare_discr_nine_iff_P_nine`, `Papers.«arxiv-2401.14138».P_nine_eq`,
  `Papers.«arxiv-2401.14138».P_nine_prime_factors`,
  `Papers.«arxiv-2401.14138».not_isSquare_discr_truncLogPoly_nine`: Example `\label{n=9}`.
* `Papers.«arxiv-2401.14138».X_three_eq`, `Papers.«arxiv-2401.14138».Y_three_eq`,
  `Papers.«arxiv-2401.14138».exceptionalPrimes_three`, `Papers.«arxiv-2401.14138».X_five_eq`,
  `Papers.«arxiv-2401.14138».Y_five_eq`, `Papers.«arxiv-2401.14138».exceptionalPrimes_five`,
  `Papers.«arxiv-2401.14138».X_seven_eq`, `Papers.«arxiv-2401.14138».Y_seven_eq`,
  `Papers.«arxiv-2401.14138».exceptionalPrimes_seven`: exact table values for `p = 3, 5, 7`.
* `Papers.«arxiv-2401.14138».not_isSquare_discr_truncLogPoly_mul_prime_three_five_seven`:
  Proposition `\label{pqprop}` (`¬ IsSquare (truncLogPoly n).discr` for `n = 3q, 5q, 7q`).

## Source correspondence

* `\label{n=9}`: `Papers.«arxiv-2401.14138».discr_truncLogPoly_nine`,
  `Papers.«arxiv-2401.14138».isSquare_discr_nine_iff_P_nine`,
  `Papers.«arxiv-2401.14138».P_nine_eq`, `Papers.«arxiv-2401.14138».P_nine_prime_factors`,
  `Papers.«arxiv-2401.14138».not_isSquare_discr_truncLogPoly_nine`.
* Section 5 table: `Papers.«arxiv-2401.14138».X_three_eq`,
  `Papers.«arxiv-2401.14138».Y_three_eq`, `Papers.«arxiv-2401.14138».exceptionalPrimes_three`,
  `Papers.«arxiv-2401.14138».X_five_eq`, `Papers.«arxiv-2401.14138».Y_five_eq`,
  `Papers.«arxiv-2401.14138».exceptionalPrimes_five`, `Papers.«arxiv-2401.14138».X_seven_eq`,
  `Papers.«arxiv-2401.14138».Y_seven_eq`, `Papers.«arxiv-2401.14138».exceptionalPrimes_seven`.
* `\label{pqprop}`:
  `Papers.«arxiv-2401.14138».not_isSquare_discr_truncLogPoly_mul_prime_three_five_seven`.

## Formalization notes

* In the Section 5 table for `p = 7`, `Y 7 = (3 * 11 ^ 2) / (2 ^ 2 * 5 * 7)` has `v_3(Y 7) = 1 > 0`
  and `7 * 3 ≡ 1 (mod 4)`, so `exceptionalPrimes 7 = {3, 11}` rather than `{11}` (filtering to
  primes `> 7` yields `{11}`).
-/

public section

namespace Papers.arxiv_2401_14138

open Finset
open Polynomial hiding X

/-! ### Part 3: Example `\label{n=9}` -/

private def gtP9 : List ℤ := [2485, 2205, 945, 525, 315, 189, 105, 45]

private def chainP9 : List (ℤ × List ℤ × ℤ × List ℤ × ℤ) := [
    (135, [-4, 3], 1, [10075, 1500, -2700, -600, -180, -54, -12],
    220134699705992121271269689985917353125), (8, [65, -30], 9, [-70555, 24710, 25340, -4200,
    -420, -42], 754068638116403203723144055654400000), (7, [-11, 2], 20, [-35279, 21171, 10521,
    -5054, 126], 2245187004113943566640958429596), (27, [-451, -9], 1, [-17815814, 9897780,
    5619690, -2298065], 75156489459140733371078205390711), (150888649835, [311609702, -8273034],
    27, [8458511625869, -1376722428313, -3028361883475],
    2483820997651300305327876383295016006965832996295), (1834195139456849895615125, [
    -4036450524033347419, 1391874490349595175], 30177729967, [48535268958780254383,
    27311578529249562234], 1000512898473635019562453559822034458584625132756375),
    (745922321759365680944589628880639070756, [109381895805127822885556806889683,
    -82709343395513574665275468683150], 1000512898473635019562453559822034458584625132756375, [1
    ], 1)
]

private theorem gtP9_eq : (List.range (9 - 1)).map (reducedCoeff 9) = gtP9 := by decide
private theorem chkP9 :
    checkResChain (List.replicate 9 1) gtP9 chainP9 545477892155962965656209531 = true := by decide

/-- Exact discriminant formula for `truncLogPoly 9` in Example `\label{n=9}`. -/
theorem discr_truncLogPoly_nine :
    (truncLogPoly 9).discr =
      (3 / (2 ^ 12 * 3 ^ 8 * 5 ^ 4 * 7 ^ 4 : ℚ)) ^ 2 * (P 9 : ℚ) := by
  rw [discr_truncLogPoly (by decide : 1 ≤ 9),
    show Nat.lcmUpto 9 = 2 ^ 3 * 3 ^ 2 * 5 * 7 by decide]
  norm_num

/-- `(truncLogPoly 9).discr` is a rational square if and only if `P 9` is. -/
theorem isSquare_discr_nine_iff_P_nine : IsSquare (truncLogPoly 9).discr ↔ IsSquare (P 9 : ℚ) := by
  rw [discr_truncLogPoly_nine]
  let c : ℚ := 3 / (2 ^ 12 * 3 ^ 8 * 5 ^ 4 * 7 ^ 4 : ℚ)
  have hc0 : c ≠ 0 := by norm_num [c]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y / c, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨c * y, ?_⟩⟩
  · rw [← sq] at hy
    change c ^ 2 * (P 9 : ℚ) = y ^ 2 at hy
    rw [div_mul_div_comm, ← sq, ← sq, ← hy, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc0)]
  · rw [hy]
    change c ^ 2 * (y * y) = (c * y) * (c * y)
    ring

/-- Prime factorization of `P 9 = 1531 * 3137311 * 113564970051005791`. -/
theorem P_nine_eq : P 9 = 1531 * 3137311 * 113564970051005791 := by
  have hP := P_eq_of_checkResChain (by decide : 2 ≤ 9) gtP9 chainP9
    545477892155962965656209531 gtP9_eq chkP9
  exact hP.trans (by decide)

/-- Primality of all prime factors of `P 9`. -/
theorem P_nine_prime_factors :
    Nat.Prime 1531 ∧ Nat.Prime 3137311 ∧ Nat.Prime 113564970051005791 :=
  ⟨prime_1531, prime_3137311, prime_113564970051005791⟩

/-- `(truncLogPoly 9).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_nine : ¬ IsSquare (truncLogPoly 9).discr := by
  rw [isSquare_discr_nine_iff_P_nine]
  have : Fact (Nat.Prime 1531) := ⟨prime_1531⟩
  refine not_isSquare_rat_of_odd_padicValRat prime_1531 ?_
  have hnat : (P 9).natAbs = 1531 * (3137311 * 113564970051005791) := by
    rw [P_nine_eq]; decide
  have hv1 : padicValInt 1531 (P 9) = 1 := by
    rw [padicValInt, hnat, Nat.multiplicity_mul (by decide) (by decide),
      Nat.multiplicity_self prime_1531.one_lt, multiplicity_eq_zero_of_not_dvd (by decide),
      add_zero]
  rw [padicValRat.of_int, hv1]
  exact ⟨0, by ring⟩

/-! ### Part 4: Section 5 Table (`X p`, `Y p`, `E p` for `p = 3, 5, 7`) -/

private def gtX3 : List ℤ := [2, 6, 3]

private def chainX3 : List (ℤ × List ℤ × ℤ × List ℤ × ℤ) := [
    (3, [1], 1, [1, -3], 39), (3, [-7, -3], 13, [1], 1)
]

private theorem gtX3_eq :
    ((List.range 3).map fun k : ℕ ↦
      if k = 0 then ((Nat.lcmUpto 3 / 3 : ℕ) : ℤ) else ((Nat.lcmUpto 3 / k : ℕ) : ℤ))
      = gtX3 := by decide
private theorem chkX3 :
    checkResChain (List.replicate 3 1) gtX3 chainX3 13 = true := by decide

private def gtX5 : List ℤ := [12, 60, 30, 20, 15]

private def chainX5 : List (ℤ × List ℤ × ℤ × List ℤ × ℤ) := [
    (15, [1], 1, [3, -45, -15, -5], 11252624625), (1, [5, -3], 3, [-1, 98, -10], 16670555), (10, [
    64, 5], 1, [94, -6717], 16670555), (45118089, [-657326, 67170], 16670555, [1], 1)
]

private theorem gtX5_eq :
    ((List.range 5).map fun k : ℕ ↦
      if k = 0 then ((Nat.lcmUpto 5 / 5 : ℕ) : ℤ) else ((Nat.lcmUpto 5 / k : ℕ) : ℤ))
      = gtX5 := by decide
private theorem chkX5 :
    checkResChain (List.replicate 5 1) gtX5 chainX5 3334111 = true := by decide

private def gtX7 : List ℤ := [60, 420, 210, 140, 105, 84, 70]

private def chainX7 : List (ℤ × List ℤ × ℤ × List ℤ × ℤ) := [
    (70, [1], 1, [10, -350, -140, -70, -35, -14], 1967643668945563014700000), (2, [13, -10], 5, [
    -2, 1098, -252, -42, -7], 102799342704094720768), (1, [-7, 2], 4, [-1, 1835, -1025, 35],
    8195100661997347), (35, [-247, -7], 1, [-317, 491668, -249150], 286828523169907145),
    (6207572250, [23817037, -872025], 7, [191775497, -45636614413], 3633691389669382915058625),
    (2082700575080839334569, [-22390282070133334, 11370362480998950], 3633691389669382915058625, [
    1], 1)
]

private theorem gtX7_eq :
    ((List.range 7).map fun k : ℕ ↦
      if k = 0 then ((Nat.lcmUpto 7 / 7 : ℕ) : ℤ) else ((Nat.lcmUpto 7 / k : ℕ) : ℤ))
      = gtX7 := by decide
private theorem chkX7 :
    checkResChain (List.replicate 7 1) gtX7 chainX7 1170728665999621 = true := by decide

/-- Exact value `X 3 = 13 / 36`. -/
theorem X_three_eq : X 3 = 13 / 36 := by
  have hX := X_eq_of_checkResChain (by decide : 2 ≤ 3) gtX3 chainX3 13 gtX3_eq chkX3
  rw [hX, show Nat.lcmUpto 3 = 6 by decide]
  norm_num

/-- Exact value `Y 3 = 11 / 6`. -/
theorem Y_three_eq : Y 3 = 11 / 6 := by
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [Y_def, harmonic_eq_sum_Icc, hIcc]
  norm_num

/-- Exact exceptional set `exceptionalPrimes 3 = {11}`. -/
theorem exceptionalPrimes_three : exceptionalPrimes 3 = {11} := by
  rw [exceptionalPrimes_def, X_three_eq, show harmonic 3 = 11 / 6 from Y_three_eq]
  have hXnum : ((13 / 36 : ℚ).num.natAbs) = 13 := by norm_num
  have hYnum : ((11 / 6 : ℚ).num.natAbs) = 11 := by norm_num
  rw [hXnum, hYnum, prime_13.primeFactors, prime_11.primeFactors]
  decide

/-- Exact value `X 5 = (11 * 101 * 3001) / (2 ^ 8 * 3 ^ 4 * 5 ^ 4)`. -/
theorem X_five_eq : X 5 = (11 * 101 * 3001 : ℚ) / (2 ^ 8 * 3 ^ 4 * 5 ^ 4) := by
  have hX := X_eq_of_checkResChain (by decide : 2 ≤ 5) gtX5 chainX5 3334111 gtX5_eq chkX5
  rw [hX, show Nat.lcmUpto 5 = 60 by decide]
  norm_num

/-- Exact value `Y 5 = 137 / (2 ^ 2 * 3 * 5)`. -/
theorem Y_five_eq : Y 5 = 137 / (2 ^ 2 * 3 * 5) := by
  have hIcc : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  rw [Y_def, harmonic_eq_sum_Icc, hIcc]
  norm_num

/-- Exact exceptional set `exceptionalPrimes 5 = {101, 137, 3001}`. -/
theorem exceptionalPrimes_five : exceptionalPrimes 5 = {101, 137, 3001} := by
  rw [exceptionalPrimes_def, X_five_eq,
    show harmonic 5 = 137 / (2 ^ 2 * 3 * 5) from Y_five_eq]
  have hXnum : (((11 * 101 * 3001 : ℚ) / (2 ^ 8 * 3 ^ 4 * 5 ^ 4)).num.natAbs) =
      11 * 101 * 3001 := by norm_num
  have hYnum : ((137 / (2 ^ 2 * 3 * 5) : ℚ).num.natAbs) = 137 := by norm_num
  rw [hXnum, hYnum, Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide), prime_11.primeFactors, prime_101.primeFactors,
    prime_3001.primeFactors, prime_137.primeFactors]
  decide

/-- Exact value `X 7 = 1170728665999621 / (2 ^ 12 * 3 ^ 6 * 5 ^ 6 * 7 ^ 6)`. -/
theorem X_seven_eq : X 7 = 1170728665999621 / (2 ^ 12 * 3 ^ 6 * 5 ^ 6 * 7 ^ 6) := by
  have hX := X_eq_of_checkResChain (by decide : 2 ≤ 7) gtX7 chainX7
    1170728665999621 gtX7_eq chkX7
  rw [hX, show Nat.lcmUpto 7 = 420 by decide]
  norm_num

/-- Exact value `Y 7 = (3 * 11 ^ 2) / (2 ^ 2 * 5 * 7)`. -/
theorem Y_seven_eq : Y 7 = (3 * 11 ^ 2 : ℚ) / (2 ^ 2 * 5 * 7) := by
  have hIcc : Finset.Icc 1 7 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) := by decide
  rw [Y_def, harmonic_eq_sum_Icc, hIcc]
  norm_num

/-- Exact exceptional set `exceptionalPrimes 7 = {3, 11}`. -/
theorem exceptionalPrimes_seven : exceptionalPrimes 7 = {3, 11} := by
  rw [exceptionalPrimes_def, X_seven_eq,
    show harmonic 7 = (3 * 11 ^ 2 : ℚ) / (2 ^ 2 * 5 * 7) from Y_seven_eq]
  have hXnum : ((1170728665999621 / (2 ^ 12 * 3 ^ 6 * 5 ^ 6 * 7 ^ 6) : ℚ).num.natAbs) =
      1170728665999621 := by norm_num
  have hYnum : (((3 * 11 ^ 2 : ℚ) / (2 ^ 2 * 5 * 7)).num.natAbs) = 3 * 11 ^ 2 := by norm_num
  rw [hXnum, hYnum, prime_1170728665999621.primeFactors,
    Nat.primeFactors_mul (by decide) (by decide), Nat.prime_three.primeFactors,
    Nat.primeFactors_pow 11 (by decide), prime_11.primeFactors]
  decide

/-- Restricted to primes `> 7`, `exceptionalPrimes 7` reduces to `{11}`. -/
theorem exceptionalPrimes_seven_gt : (exceptionalPrimes 7).filter (7 < ·) = {11} := by
  rw [exceptionalPrimes_seven]; decide

/-! ### Part 5: Exceptional Cases and Proposition `\label{pqprop}` -/

private def zm25_0 : List (ZMod 37) × List (ZMod 37) × ZMod 37 :=
  ([3, 17, 29, 32, 30, 13, 2, 35, 24, 7, 5, 8, 20, 34, 27, 26, 33, 14, 16, 31, 15, 28, 25, 19,
  1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1)
private def zm25_8 : List (ZMod 37) × List (ZMod 37) × ZMod 37 :=
  ([28, 33, 5, 22, 10, 15, 4, 22, 8, 27, 12, 32, 18, 36, 21, 28, 35, 14], [34, 20, 24, 8, 18,
  22, 32, 31, 3, 18, 23, 25, 31, 1, 5, 22, 12], 7)
private def zm25_16 : List (ZMod 37) × List (ZMod 37) × ZMod 37 :=
  ([18, 27, 5, 9, 32, 14, 0, 30, 34, 18], [33, 4, 10, 7, 1, 9, 35, 10, 8], 9)
private def zm25_24 : List (ZMod 37) × List (ZMod 37) × ZMod 37 := ([25, 28], [20], 21)
private def zm25_26 : List (ZMod 37) × List (ZMod 37) × ZMod 37 := ([], [], 13)
private theorem zm25_init : (zmodTruncList 37 25).reverse = zm25_0.1 := by decide
private theorem zm25_s8 : (resStepBy (zmodInv 37))^[8] zm25_0 = zm25_8 := by decide
private theorem zm25_s16 : (resStepBy (zmodInv 37))^[8] zm25_8 = zm25_16 := by decide
private theorem zm25_s24 : (resStepBy (zmodInv 37))^[8] zm25_16 = zm25_24 := by decide
private theorem zm25_s26 : (resStepBy (zmodInv 37))^[2] zm25_24 = zm25_26 := by decide
private theorem zm25_all : (resStepBy (zmodInv 37))^[26] zm25_0 = zm25_26 :=
  resStepBy_chain (zmodInv 37) rfl
    (resStepBy_chain (zmodInv 37) rfl (resStepBy_chain (zmodInv 37) rfl zm25_s8 zm25_s16) zm25_s24)
    zm25_s26

private def zm33_0 : List (ZMod 37) × List (ZMod 37) × ZMod 37 :=
  ([9, 22, 6, 21, 23, 4, 11, 10, 3, 17, 29, 32, 30, 13, 2, 35, 24, 7, 5, 8, 20, 34, 27, 26, 33,
  14, 16, 31, 15, 28, 25, 19, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1)
private def zm33_8 : List (ZMod 37) × List (ZMod 37) × ZMod 37 :=
  ([28, 11, 22, 16, 30, 34, 27, 30, 13, 36, 20, 21, 11, 12, 21, 7, 32, 27, 4, 23, 29, 20, 0,
  31, 16, 20], [10, 24, 36, 33, 29, 27, 18, 6, 35, 13, 29, 7, 18, 36, 33, 31, 30, 34, 9, 25, 9,
  28, 33, 30, 28], 25)
private def zm33_16 : List (ZMod 37) × List (ZMod 37) × ZMod 37 :=
  ([1, 25, 33, 5, 25, 23, 30, 18, 26, 27, 19, 7, 7, 35, 33, 4, 35, 2], [17, 32, 5, 7, 7, 35, 6,
  21, 28, 9, 1, 7, 17, 34, 3, 6, 2], 1)
private def zm33_24 : List (ZMod 37) × List (ZMod 37) × ZMod 37 :=
  ([35, 13, 2, 28, 32, 22, 31, 14, 6, 16], [23, 32, 26, 34, 26, 3, 4, 5, 22], 12)
private def zm33_32 : List (ZMod 37) × List (ZMod 37) × ZMod 37 := ([1, 18], [8], 25)
private def zm33_34 : List (ZMod 37) × List (ZMod 37) × ZMod 37 := ([], [], 15)
private theorem zm33_init : (zmodTruncList 37 33).reverse = zm33_0.1 := by decide
private theorem zm33_s8 : (resStepBy (zmodInv 37))^[8] zm33_0 = zm33_8 := by decide
private theorem zm33_s16 : (resStepBy (zmodInv 37))^[8] zm33_8 = zm33_16 := by decide
private theorem zm33_s24 : (resStepBy (zmodInv 37))^[8] zm33_16 = zm33_24 := by decide
private theorem zm33_s32 : (resStepBy (zmodInv 37))^[8] zm33_24 = zm33_32 := by decide
private theorem zm33_s34 : (resStepBy (zmodInv 37))^[2] zm33_32 = zm33_34 := by decide
private theorem zm33_all : (resStepBy (zmodInv 37))^[34] zm33_0 = zm33_34 :=
  have h2 := resStepBy_chain (zmodInv 37) rfl zm33_s8 zm33_s16
  have h3 := resStepBy_chain (zmodInv 37) rfl h2 zm33_s24
  resStepBy_chain (zmodInv 37) rfl (resStepBy_chain (zmodInv 37) rfl h3 zm33_s32) zm33_s34

private def zm77_0 : List (ZMod 79) × List (ZMod 79) × ZMod 79 :=
  ([39, 26, 59, 63, 13, 45, 69, 35, 71, 43, 46, 6, 62, 21, 74, 65, 57, 54, 75, 15, 61, 24, 23,
  60, 3, 38, 31, 49, 50, 28, 37, 67, 72, 9, 68, 32, 27, 2, 77, 52, 47, 11, 70, 7, 12, 42, 51,
  29, 30, 48, 41, 76, 19, 56, 55, 18, 64, 4, 25, 22, 14, 5, 58, 17, 73, 33, 36, 8, 44, 10, 34,
  66, 16, 20, 53, 40, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1)
private def zm77_8 : List (ZMod 79) × List (ZMod 79) × ZMod 79 :=
  ([18, 15, 61, 12, 57, 28, 27, 41, 31, 46, 14, 5, 1, 37, 7, 37, 63, 16, 13, 45, 44, 7, 8, 26,
  44, 1, 36, 60, 11, 78, 40, 33, 45, 17, 20, 30, 50, 62, 5, 51, 67, 54, 5, 40, 23, 73, 6, 70,
  54, 70, 62, 44, 27, 46, 2, 15, 14, 53, 69, 71, 58, 41, 21, 76, 40, 6, 14, 20, 10, 72], [58,
  7, 21, 74, 12, 65, 66, 42, 46, 1, 69, 13, 51, 8, 32, 26, 67, 78, 73, 54, 68, 54, 23, 50, 64,
  39, 13, 74, 31, 76, 10, 72, 44, 59, 32, 37, 46, 2, 49, 75, 34, 75, 36, 58, 18, 16, 13, 52,
  19, 32, 69, 21, 64, 40, 47, 38, 61, 59, 1, 3, 78, 76, 23, 15, 51, 24, 70, 49, 0], 44)
private def zm77_16 : List (ZMod 79) × List (ZMod 79) × ZMod 79 :=
  ([20, 74, 75, 54, 41, 42, 37, 16, 9, 21, 14, 78, 25, 44, 31, 17, 39, 59, 27, 5, 18, 53, 55,
  18, 26, 24, 18, 49, 12, 47, 63, 33, 13, 72, 73, 71, 57, 38, 36, 40, 60, 19, 58, 6, 77, 30,
  32, 10, 24, 5, 18, 45, 55, 23, 17, 76, 47, 12, 63, 58, 6, 26], [13, 50, 13, 51, 52, 34, 59,
  7, 13, 19, 30, 69, 26, 8, 34, 47, 26, 74, 36, 39, 2, 46, 27, 21, 9, 43, 40, 28, 25, 34, 47,
  22, 25, 14, 48, 55, 50, 59, 7, 47, 52, 5, 50, 13, 50, 61, 78, 37, 63, 14, 73, 60, 44, 34, 32,
  60, 21, 35, 4, 2, 10], 50)
private def zm77_24 : List (ZMod 79) × List (ZMod 79) × ZMod 79 :=
  ([1, 74, 65, 16, 42, 75, 64, 18, 21, 45, 29, 34, 3, 25, 28, 7, 61, 62, 69, 27, 48, 52, 55,
  51, 2, 47, 67, 8, 36, 6, 49, 13, 70, 15, 3, 5, 77, 20, 32, 67, 74, 0, 76, 42, 0, 76, 8, 20,
  46, 30, 0, 52, 39, 45], [13, 28, 38, 50, 54, 26, 63, 16, 13, 68, 6, 23, 27, 25, 41, 23, 33,
  25, 30, 77, 26, 31, 48, 13, 56, 51, 38, 29, 26, 7, 23, 11, 44, 2, 48, 20, 0, 77, 13, 22, 68,
  21, 58, 31, 59, 43, 74, 51, 49, 61, 51, 58, 60], 50)
private def zm77_32 : List (ZMod 79) × List (ZMod 79) × ZMod 79 :=
  ([73, 60, 51, 4, 69, 5, 20, 44, 2, 8, 75, 10, 55, 27, 46, 42, 52, 52, 55, 49, 40, 37, 19, 50,
  65, 56, 65, 19, 5, 41, 55, 10, 29, 69, 55, 13, 24, 58, 2, 45, 6, 51, 6, 33, 49, 3], [74, 27,
  6, 57, 46, 43, 5, 41, 16, 24, 70, 77, 74, 57, 69, 63, 56, 48, 76, 49, 71, 71, 7, 65, 44, 78,
  76, 31, 52, 34, 70, 6, 20, 78, 20, 28, 39, 11, 43, 54, 10, 23, 48, 21, 44], 64)
private def zm77_40 : List (ZMod 79) × List (ZMod 79) × ZMod 79 :=
  ([9, 34, 17, 77, 69, 8, 37, 43, 18, 8, 35, 74, 38, 56, 29, 76, 69, 17, 51, 32, 60, 73, 2, 64,
  23, 16, 8, 37, 15, 2, 10, 1, 39, 66, 72, 58, 15, 69], [77, 7, 24, 42, 20, 70, 52, 39, 18, 34,
  67, 54, 21, 40, 21, 19, 20, 0, 35, 15, 73, 26, 23, 55, 63, 18, 58, 47, 39, 48, 43, 51, 39,
  10, 72, 39, 28], 42)
private def zm77_48 : List (ZMod 79) × List (ZMod 79) × ZMod 79 :=
  ([24, 4, 22, 48, 22, 67, 32, 69, 49, 25, 58, 70, 51, 72, 3, 4, 62, 23, 4, 49, 40, 16, 58, 19,
  44, 68, 22, 16, 13, 12], [25, 70, 59, 22, 71, 36, 18, 38, 5, 6, 34, 52, 20, 75, 72, 38, 30,
  32, 11, 46, 31, 23, 55, 39, 58, 47, 54, 36, 32], 5)
private def zm77_56 : List (ZMod 79) × List (ZMod 79) × ZMod 79 :=
  ([31, 75, 25, 32, 45, 5, 60, 66, 10, 24, 7, 41, 30, 48, 48, 2, 55, 65, 17, 3, 30, 58], [51,
  47, 8, 27, 19, 17, 71, 27, 48, 69, 10, 25, 46, 19, 32, 4, 48, 78, 5, 54, 12], 65)
private def zm77_64 : List (ZMod 79) × List (ZMod 79) × ZMod 79 :=
  ([39, 26, 45, 24, 23, 7, 38, 12, 25, 34, 14, 62, 20, 17], [28, 47, 8, 75, 15, 52, 50, 14, 50,
  21, 43, 68, 7], 9)
private def zm77_72 : List (ZMod 79) × List (ZMod 79) × ZMod 79 :=
  ([15, 40, 23, 20, 61, 11], [66, 51, 25, 14, 46], 62)
private def zm77_78 : List (ZMod 79) × List (ZMod 79) × ZMod 79 := ([], [], 20)
private theorem zm77_init : (zmodTruncList 79 77).reverse = zm77_0.1 := by decide
private theorem zm77_s8 : (resStepBy (zmodInv 79))^[8] zm77_0 = zm77_8 := by decide
private theorem zm77_s16 : (resStepBy (zmodInv 79))^[8] zm77_8 = zm77_16 := by decide
private theorem zm77_s24 : (resStepBy (zmodInv 79))^[8] zm77_16 = zm77_24 := by decide
private theorem zm77_s32 : (resStepBy (zmodInv 79))^[8] zm77_24 = zm77_32 := by decide
private theorem zm77_s40 : (resStepBy (zmodInv 79))^[8] zm77_32 = zm77_40 := by decide
private theorem zm77_s48 : (resStepBy (zmodInv 79))^[8] zm77_40 = zm77_48 := by decide
private theorem zm77_s56 : (resStepBy (zmodInv 79))^[8] zm77_48 = zm77_56 := by decide
private theorem zm77_s64 : (resStepBy (zmodInv 79))^[8] zm77_56 = zm77_64 := by decide
private theorem zm77_s72 : (resStepBy (zmodInv 79))^[8] zm77_64 = zm77_72 := by decide
private theorem zm77_s78 : (resStepBy (zmodInv 79))^[6] zm77_72 = zm77_78 := by decide
private theorem zm77_all : (resStepBy (zmodInv 79))^[78] zm77_0 = zm77_78 :=
  have h1 := resStepBy_chain (zmodInv 79) (by decide : 8 + 8 = 16) zm77_s8 zm77_s16
  have h2 := resStepBy_chain (zmodInv 79) (by decide : 16 + 8 = 24) h1 zm77_s24
  have h3 := resStepBy_chain (zmodInv 79) (by decide : 24 + 8 = 32) h2 zm77_s32
  have h4 := resStepBy_chain (zmodInv 79) (by decide : 32 + 8 = 40) h3 zm77_s40
  have h5 := resStepBy_chain (zmodInv 79) (by decide : 40 + 8 = 48) h4 zm77_s48
  have h6 := resStepBy_chain (zmodInv 79) (by decide : 48 + 8 = 56) h5 zm77_s56
  have h7 := resStepBy_chain (zmodInv 79) (by decide : 56 + 8 = 64) h6 zm77_s64
  have h8 := resStepBy_chain (zmodInv 79) (by decide : 64 + 8 = 72) h7 zm77_s72
  resStepBy_chain (zmodInv 79) (by decide : 72 + 6 = 78) h8 zm77_s78

private theorem discr_25_zmod_37 :
    listDiscrBy (zmodInv 37) (zmodTruncList 37 25) = (29 : ZMod 37) := by
  rw [listDiscrBy_zmodTruncList_eq prime_37 (by decide) (by decide) zm25_init _ zm25_all]
  decide

private theorem discr_33_zmod_37_val :
    listDiscrBy (zmodInv 37) (zmodTruncList 37 33) = (14 : ZMod 37) := by
  rw [listDiscrBy_zmodTruncList_eq prime_37 (by decide) (by decide) zm33_init _ zm33_all]
  decide

private theorem discr_77_zmod_79_val :
    listDiscrBy (zmodInv 79) (zmodTruncList 79 77) = (39 : ZMod 79) := by
  have hinit : zm77_0 = (zm77_0.1, List.replicate 77 (1 : ZMod 79), (1 : ZMod 79)) := by decide
  have hsteps : (resStepBy (zmodInv 79))^[78] (zm77_0.1, List.replicate 77 1, 1) =
      ([], [], (20 : ZMod 79)) := by
    rw [← hinit]
    exact zm77_all
  rw [listDiscrBy_zmodTruncList_eq prime_79 (by decide) (by decide) zm77_init 20 hsteps]
  decide

/-- `(truncLogPoly 25).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_25 : ¬ IsSquare (truncLogPoly 25).discr :=
  not_isSquare_discr_of_zmodTruncList prime_37 (by decide) (by decide) (by decide)
    discr_25_zmod_37 (by decide)

/-- Congruence `(truncLogPoly 33).discr ≡ 14 (mod 37)` (`37 ∤ den`). -/
theorem discr_truncLogPoly_33_zmod_37 :
    ¬ 37 ∣ (truncLogPoly 33).discr.den ∧
      (((truncLogPoly 33).discr.num : ZMod 37) *
        ((truncLogPoly 33).discr.den : ZMod 37)⁻¹) = 14 := by
  have h := zmod_discr_truncLogPoly_eq_listDiscrBy prime_37 (by decide : 1 ≤ 33)
    (by decide : 33 < 37)
  exact ⟨h.1, h.2.trans discr_33_zmod_37_val⟩

/-- `(truncLogPoly 33).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_33 : ¬ IsSquare (truncLogPoly 33).discr :=
  not_isSquare_discr_of_zmodTruncList prime_37 (by decide) (by decide) (by decide)
    discr_33_zmod_37_val (by decide)

/-- Congruence `(truncLogPoly 77).discr ≡ 39 (mod 79)` (`79 ∤ den`). -/
theorem discr_truncLogPoly_77_zmod_79 :
    ¬ 79 ∣ (truncLogPoly 77).discr.den ∧
      (((truncLogPoly 77).discr.num : ZMod 79) *
        ((truncLogPoly 77).discr.den : ZMod 79)⁻¹) = 39 := by
  have h := zmod_discr_truncLogPoly_eq_listDiscrBy prime_79 (by decide : 1 ≤ 77)
    (by decide : 77 < 79)
  exact ⟨h.1, h.2.trans discr_77_zmod_79_val⟩

/-- `(truncLogPoly 77).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_77 : ¬ IsSquare (truncLogPoly 77).discr :=
  not_isSquare_discr_of_zmodTruncList prime_79 (by decide) (by decide) (by decide)
    discr_77_zmod_79_val (by decide)

/-- Non-squareness witness wrapper around `not_isSquare_discr_of_two_mul_primePow_le` using
base-16 modular exponentiation `modPow16`. -/
theorem not_isSquare_discr_of_two_mul_prime_witness {n p e : ℕ} (hn4 : n % 4 = 1)
    (hp : p.Prime) (hp3 : 3 < p) (hndvd : ¬ p ∣ n) (he : 1 ≤ e) (h2le : 2 * p ^ e ≤ n)
    (hlt3 : n < 3 * p ^ e) (hpow : modPow16 (3 * n * (modPow16 2 n p + 1)) (p / 2) p = p - 1) :
    ¬ IsSquare (truncLogPoly n).discr := by
  have hp2 : 2 < p := by omega
  have hns := not_isSquare_zmod_of_modPow16 hp hp2 hpow
  have heq : ((3 * n * (modPow16 2 n p + 1) : ℕ) : ZMod p) =
      ((3 * n * (modPow 2 n p + 1) : ℕ) : ZMod p) := by
    simp [modPow16_eq, modPow_eq]
  rw [heq] at hns
  exact not_isSquare_discr_of_two_mul_primePow_le hn4 hp hp3 hndvd he h2le hlt3 hns

/-- `(truncLogPoly 49).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_49 : ¬ IsSquare (truncLogPoly 49).discr :=
  not_isSquare_discr_of_two_mul_prime_witness (n := 49) (p := 19) (e := 1) (by decide) prime_19
    (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)

/-- `(truncLogPoly 505).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_505 : ¬ IsSquare (truncLogPoly 505).discr :=
  not_isSquare_discr_of_two_mul_prime_witness (n := 505) (p := 229) (e := 1) (by decide) prime_229
    (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)

/-- `(truncLogPoly 685).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_685 : ¬ IsSquare (truncLogPoly 685).discr :=
  not_isSquare_discr_of_two_mul_prime_witness (n := 685) (p := 229) (e := 1) (by decide) prime_229
    (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)

/-- `(truncLogPoly 15005).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_15005 : ¬ IsSquare (truncLogPoly 15005).discr :=
  not_isSquare_discr_of_two_mul_prime_witness (n := 15005) (p := 5503) (e := 1) (by decide)
    prime_5503 (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)

/-- **Proposition `pqprop`**: for every prime `q`, if `n = 3 * q`, `5 * q`, or `7 * q`, then
`(truncLogPoly n).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_mul_prime_three_five_seven {q n : ℕ} (hq : q.Prime)
    (hn : n = 3 * q ∨ n = 5 * q ∨ n = 7 * q) : ¬ IsSquare (truncLogPoly n).discr := by
  have hq2 := hq.two_le
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl | rfl <;> omega
  by_cases hmod : n % 4 = 1
  · rcases hn with rfl | rfl | rfl
    · rcases le_or_gt q 3 with hle | hlt
      · interval_cases q <;> first | omega | exact not_isSquare_discr_truncLogPoly_nine
      · by_cases hq11 : q = 11
        · subst hq11; exact not_isSquare_discr_truncLogPoly_33
        · have hqE : q ∉ exceptionalPrimes 3 := by rw [exceptionalPrimes_three]; simp [hq11]
          have hcop : Nat.Coprime q 3 := hq.coprime_iff_not_dvd.mpr
            (Nat.not_dvd_of_pos_of_lt (by decide) hlt)
          exact not_isSquare_discr_mul_prime (by decide : 1 ≤ 3) hq hlt hqE hcop hmod
    · rcases le_or_gt q 5 with hle | hlt
      · interval_cases q <;> first | omega | exact not_isSquare_discr_truncLogPoly_25
      · by_cases hq101 : q = 101
        · subst hq101; exact not_isSquare_discr_truncLogPoly_505
        · by_cases hq137 : q = 137
          · subst hq137; exact not_isSquare_discr_truncLogPoly_685
          · by_cases hq3001 : q = 3001
            · subst hq3001; exact not_isSquare_discr_truncLogPoly_15005
            · have hqE : q ∉ exceptionalPrimes 5 := by
                rw [exceptionalPrimes_five]; simp [hq101, hq137, hq3001]
              have hcop : Nat.Coprime q 5 := hq.coprime_iff_not_dvd.mpr
                (Nat.not_dvd_of_pos_of_lt (by decide) hlt)
              exact not_isSquare_discr_mul_prime (by decide : 1 ≤ 5) hq hlt hqE hcop hmod
    · rcases le_or_gt q 7 with hle | hlt
      · interval_cases q <;> first
          | omega
          | exact not_isSquare_discr_truncLogPoly_49
          | (have h7E : 7 ∉ exceptionalPrimes 3 := by rw [exceptionalPrimes_three]; decide
             rw [show 7 * 3 = 3 * 7 by decide]
             exact not_isSquare_discr_mul_prime (by decide : 1 ≤ 3) (by decide : Nat.Prime 7)
               (by decide) h7E (by decide) (by decide))
      · by_cases hq11 : q = 11
        · subst hq11; exact not_isSquare_discr_truncLogPoly_77
        · have hqE : q ∉ exceptionalPrimes 7 := by
            rw [exceptionalPrimes_seven]; simp [show q ≠ 3 by omega, hq11]
          have hcop : Nat.Coprime q 7 := hq.coprime_iff_not_dvd.mpr
            (Nat.not_dvd_of_pos_of_lt (by decide) hlt)
          exact not_isSquare_discr_mul_prime (by decide : 1 ≤ 7) hq hlt hqE hcop hmod
  · exact not_isSquare_discr_truncLogPoly_of_mod_four_ne_one hn1 (by omega)

end Papers.arxiv_2401_14138
