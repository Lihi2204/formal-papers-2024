module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Somphong Jitman, "Characterizations and Constructions of Linear Intersection Pairs of Cyclic
Codes over Finite Fields", arXiv:2401.02077 (v1, 2024), https://arxiv.org/abs/2401.02077v1.
Original paper copyright (c) 2024 Somphong Jitman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2401_02077.BinaryCodeSpec
public import Papers.arxiv_2401_02077.MDSPairs

import Mathlib.Algebra.Field.ZMod

/-!
# Numerical Examples and Concrete Instantiations of Linear Intersection Pairs

Formalization of Section 4 (Tables 1, 2, and 3) of Somphong Jitman, *"Characterizations and
Constructions of Linear Intersection Pairs of Cyclic Codes over Finite Fields"*
(`arXiv:2401.02077v1`), together with concrete intended-domain instantiations of the main
theorems.

## Main declarations

* `Papers.arxiv_2401_02077.table1_row1` .. `table1_row24`: all 24 linear `0`-intersection
  pairs of binary cyclic codes from Table 1.
* `Papers.arxiv_2401_02077.table2_row1` .. `table2_row5`: all 5 linear `1`-intersection pairs
  of binary cyclic codes from Table 2.
* `Papers.arxiv_2401_02077.table3_row1` .. `table3_row13`: all 13 linear `2`-intersection
  pairs of binary cyclic codes from Table 3.
* `Papers.arxiv_2401_02077.mds_cyclic_pair_zmod_five_witness`,
  `Papers.arxiv_2401_02077.repeated_root_pair_zmod_two_witness`,
  `Papers.arxiv_2401_02077.exists_irred_quad_witness`: concrete intended-domain witnesses
  exercising the MDS, repeated-root, and irreducible-quadratic constructions.

## Source correspondence

* `main.tex` (`arXiv:2401.02077v1`), Section 4 (lines 402–654):
  * Table 1 (`\label{t1}`, lines 408–540): `table1_row1` .. `table1_row24`.
  * Table 2 (`\label{t2}`, lines 543–575): `table2_row1` .. `table2_row5`.
  * Table 3 (`\label{t3}`, lines 578–650): `table3_row1` .. `table3_row13`.

## Formalization Notes

None in Section 4.
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2401_02077

section BinaryExamples

local instance instFactPrimeTwoExamples : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma code_7_3_4_23 : IsBinaryCyclicCodeSpec 7 3 4 23 :=
  isBinaryCyclicCodeSpec_of_small_k 7 3 4 23 11 1 isOptimalBinaryLinearCode_7_3_4 (by decide)

private lemma code_7_3_4_29 : IsBinaryCyclicCodeSpec 7 3 4 29 :=
  isBinaryCyclicCodeSpec_of_small_k 7 3 4 29 13 1 isOptimalBinaryLinearCode_7_3_4 (by decide)

private lemma code_7_4_3_11 : IsBinaryCyclicCodeSpec 7 4 3 11 :=
  isBinaryCyclicCodeSpec_of_small_k 7 4 3 11 23 1 isOptimalBinaryLinearCode_7_4_3 (by decide)

private lemma code_7_4_3_13 : IsBinaryCyclicCodeSpec 7 4 3 13 :=
  isBinaryCyclicCodeSpec_of_small_k 7 4 3 13 29 1 isOptimalBinaryLinearCode_7_4_3 (by decide)

private lemma code_9_2_6_219 : IsBinaryCyclicCodeSpec 9 2 6 219 :=
  isBinaryCyclicCodeSpec_of_small_k 9 2 6 219 7 1 isOptimalBinaryLinearCode_9_2_6 (by decide)

private lemma code_9_6_2_9 : IsBinaryCyclicCodeSpec 9 6 2 9 :=
  isBinaryCyclicCodeSpec_of_small_k 9 6 2 9 73 1 isOptimalBinaryLinearCode_9_6_2 (by decide)

private lemma code_9_7_2_7 : IsBinaryCyclicCodeSpec 9 7 2 7 :=
  isBinaryCyclicCodeSpec_of_small_k 9 7 2 7 219 3 isOptimalBinaryLinearCode_9_7_2 (by decide)

private lemma code_9_8_2_3 : IsBinaryCyclicCodeSpec 9 8 2 3 :=
  isBinaryCyclicCodeSpec_of_small_k 9 8 2 3 511 1 isOptimalBinaryLinearCode_9_8_2 (by decide)

private lemma code_15_2_10_14043 : IsBinaryCyclicCodeSpec 15 2 10 14043 :=
  isBinaryCyclicCodeSpec_of_small_k 15 2 10 14043 7 1
    isOptimalBinaryLinearCode_15_2_10 (by decide)

private lemma code_15_4_8_2479 : IsBinaryCyclicCodeSpec 15 4 8 2479 :=
  isBinaryCyclicCodeSpec_of_small_k 15 4 8 2479 19 1 isOptimalBinaryLinearCode_15_4_8 (by decide)

private lemma code_15_4_8_3929 : IsBinaryCyclicCodeSpec 15 4 8 3929 :=
  isBinaryCyclicCodeSpec_of_small_k 15 4 8 3929 25 1 isOptimalBinaryLinearCode_15_4_8 (by decide)

private lemma code_15_5_7_1335 : IsBinaryCyclicCodeSpec 15 5 7 1335 :=
  isBinaryCyclicCodeSpec_of_small_k 15 5 7 1335 43 1 isOptimalBinaryLinearCode_15_5_7 (by decide)

private lemma code_15_5_7_1893 : IsBinaryCyclicCodeSpec 15 5 7 1893 :=
  isBinaryCyclicCodeSpec_of_small_k 15 5 7 1893 53 1 isOptimalBinaryLinearCode_15_5_7 (by decide)

private lemma code_15_6_6_627 : IsBinaryCyclicCodeSpec 15 6 6 627 :=
  isBinaryCyclicCodeSpec_of_small_k 15 6 6 627 79 1 isOptimalBinaryLinearCode_15_6_6 (by decide)

private lemma code_15_6_6_717 : IsBinaryCyclicCodeSpec 15 6 6 717 :=
  isBinaryCyclicCodeSpec_of_small_k 15 6 6 717 93 1 isOptimalBinaryLinearCode_15_6_6 (by decide)

private lemma code_15_6_6_825 : IsBinaryCyclicCodeSpec 15 6 6 825 :=
  isBinaryCyclicCodeSpec_of_small_k 15 6 6 825 121 1 isOptimalBinaryLinearCode_15_6_6 (by decide)

private lemma code_15_7_5_279 : IsBinaryCyclicCodeSpec 15 7 5 279 :=
  isBinaryCyclicCodeSpec_of_small_k 15 7 5 279 139 1 isOptimalBinaryLinearCode_15_7_5 (by decide)

private lemma code_15_7_5_465 : IsBinaryCyclicCodeSpec 15 7 5 465 :=
  isBinaryCyclicCodeSpec_of_small_k 15 7 5 465 209 1 isOptimalBinaryLinearCode_15_7_5 (by decide)

private lemma code_15_8_4_139 : IsBinaryCyclicCodeSpec 15 8 4 139 :=
  isBinaryCyclicCodeSpec_of_small_k 15 8 4 139 279 1 isOptimalBinaryLinearCode_15_8_4 (by decide)

private lemma code_15_8_4_209 : IsBinaryCyclicCodeSpec 15 8 4 209 :=
  isBinaryCyclicCodeSpec_of_small_k 15 8 4 209 465 1 isOptimalBinaryLinearCode_15_8_4 (by decide)

private lemma code_15_8_4_231 : IsBinaryCyclicCodeSpec 15 8 4 231 :=
  isBinaryCyclicCodeSpec_of_small_k 15 8 4 231 443 3 isOptimalBinaryLinearCode_15_8_4 (by decide)

private lemma code_15_9_4_93 : IsBinaryCyclicCodeSpec 15 9 4 93 :=
  isBinaryCyclicCodeSpec_of_small_k 15 9 4 93 717 5 isOptimalBinaryLinearCode_15_9_4 (by decide)

private lemma code_15_10_4_43 : IsBinaryCyclicCodeSpec 15 10 4 43 :=
  isBinaryCyclicCodeSpec_of_d4 15 10 43 1335 1 25 isOptimalBinaryLinearCode_15_10_4 (by decide)

private lemma code_15_10_4_53 : IsBinaryCyclicCodeSpec 15 10 4 53 :=
  isBinaryCyclicCodeSpec_of_d4 15 10 53 1893 1 19 isOptimalBinaryLinearCode_15_10_4 (by decide)

private lemma code_15_11_3_19 : IsBinaryCyclicCodeSpec 15 11 3 19 :=
  isBinaryCyclicCodeSpec_of_d3 15 11 19 2479 1 isOptimalBinaryLinearCode_15_11_3 (by decide)

private lemma code_15_11_3_25 : IsBinaryCyclicCodeSpec 15 11 3 25 :=
  isBinaryCyclicCodeSpec_of_d3 15 11 25 3929 1 isOptimalBinaryLinearCode_15_11_3 (by decide)

private lemma code_15_12_2_9 : IsBinaryCyclicCodeSpec 15 12 2 9 :=
  isBinaryCyclicCodeSpec_of_d2 15 12 9 4681 1 isOptimalBinaryLinearCode_15_12_2 (by decide)

private lemma code_15_13_2_7 : IsBinaryCyclicCodeSpec 15 13 2 7 :=
  isBinaryCyclicCodeSpec_of_d2 15 13 7 14043 3 isOptimalBinaryLinearCode_15_13_2 (by decide)

private lemma code_15_14_2_3 : IsBinaryCyclicCodeSpec 15 14 2 3 :=
  isBinaryCyclicCodeSpec_of_d2 15 14 3 32767 1 isOptimalBinaryLinearCode_15_14_2 (by decide)

private lemma code_17_8_6_633 : IsBinaryCyclicCodeSpec 17 8 6 633 :=
  isBinaryCyclicCodeSpec_of_small_k 17 8 6 633 313 1 isOptimalBinaryLinearCode_17_8_6 (by decide)

private lemma code_17_8_6_843 : IsBinaryCyclicCodeSpec 17 8 6 843 :=
  isBinaryCyclicCodeSpec_of_small_k 17 8 6 843 471 1 isOptimalBinaryLinearCode_17_8_6 (by decide)

private lemma code_17_9_5_313 : IsBinaryCyclicCodeSpec 17 9 5 313 :=
  isBinaryCyclicCodeSpec_of_small_k 17 9 5 313 633 1 isOptimalBinaryLinearCode_17_9_5 (by decide)

private lemma code_17_9_5_471 : IsBinaryCyclicCodeSpec 17 9 5 471 :=
  isBinaryCyclicCodeSpec_of_small_k 17 9 5 471 843 7 isOptimalBinaryLinearCode_17_9_5 (by decide)

/-- Table 1, Row 1: `[7, 3, 4]_2` and `[7, 3, 4]_2` binary cyclic codes generated by
`x ^ 4 + x ^ 2 + x + 1` and `x ^ 4 + x ^ 3 + x ^ 2 + 1` form a linear `0`-intersection pair. -/
theorem table1_row1 :
    IsBinaryCyclicPair 7 3 4 3 4 0 (X ^ 4 + X ^ 2 + X + 1) (X ^ 4 + X ^ 3 + X ^ 2 + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_ code_7_3_4_23 code_7_3_4_29 3 13 11 3 2 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 2: `[7, 4, 3]_2` and `[7, 3, 4]_2` binary cyclic codes generated by
`x ^ 3 + x ^ 2 + 1` and `x ^ 4 + x ^ 3 + x ^ 2 + 1` form a linear `0`-intersection pair. -/
theorem table1_row2 :
    IsBinaryCyclicPair 7 4 3 3 4 0 (X ^ 3 + X ^ 2 + 1) (X ^ 4 + X ^ 3 + X ^ 2 + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_ code_7_4_3_13 code_7_3_4_29 1 13 29 8 5 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 3: `[9, 2, 6]_2` and `[9, 6, 2]_2` binary cyclic codes generated by
`x ^ 7 + x ^ 6 + x ^ 4 + x ^ 3 + x + 1` and `x ^ 3 + 1` form a linear `0`-intersection pair. -/
theorem table1_row3 :
    IsBinaryCyclicPair 9 2 6 6 2 0 (X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1) (X ^ 3 + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_ code_9_2_6_219 code_9_6_2_9 3 73 7 1 24 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 4: `[9, 7, 2]_2` and `[9, 2, 6]_2` binary cyclic codes generated by
`x ^ 2 + x + 1` and `x ^ 7 + x ^ 6 + x ^ 4 + x ^ 3 + x + 1` form a linear `0`-intersection pair. -/
theorem table1_row4 :
    IsBinaryCyclicPair 9 7 2 2 6 0 (X ^ 2 + X + 1) (X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_ code_9_7_2_7 code_9_2_6_219 1 7 219 81 2 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 5: `[15, 2, 10]_2` and `[15, 4, 8]_2` binary cyclic codes generated by
`x ^ 13 + x ^ 12 + x ^ 10 + x ^ 9 + x ^ 7 + x ^ 6 + x ^ 4 + x ^ 3 + x + 1` and `x ^ 11 + x ^ 8
+ x ^ 7 + x ^ 5 + x ^ 3 + x ^ 2 + x + 1` form a linear `0`-intersection pair. -/
theorem table1_row5 :
    IsBinaryCyclicPair 15 2 10 4 8 0
      (X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1)
      (X ^ 11 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 3 + X ^ 2 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_2_10_14043 code_15_4_8_2479 825 19 7 1 6 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 6: `[15, 2, 10]_2` and `[15, 8, 4]_2` binary cyclic codes generated by
`x ^ 13 + x ^ 12 + x ^ 10 + x ^ 9 + x ^ 7 + x ^ 6 + x ^ 4 + x ^ 3 + x + 1` and `x ^ 7 + x ^ 6 +
x ^ 5 + x ^ 2 + x + 1` form a linear `0`-intersection pair. -/
theorem table1_row6 :
    IsBinaryCyclicPair 15 2 10 8 4 0
      (X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1)
      (X ^ 7 + X ^ 6 + X ^ 5 + X ^ 2 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_2_10_14043 code_15_8_4_231 33 443 7 3 244 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 7: `[15, 2, 10]_2` and `[15, 12, 2]_2` binary cyclic codes generated by
`x ^ 13 + x ^ 12 + x ^ 10 + x ^ 9 + x ^ 7 + x ^ 6 + x ^ 4 + x ^ 3 + x + 1` and `x ^ 3 + 1` form
a linear `0`-intersection pair. -/
theorem table1_row7 :
    IsBinaryCyclicPair 15 2 10 12 2 0
      (X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1) (X ^ 3 + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_2_10_14043 code_15_12_2_9 3 4681 7 1 1560 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 8: `[15, 4, 8]_2` and `[15, 8, 4]_2` binary cyclic codes generated by
`x ^ 11 + x ^ 8 + x ^ 7 + x ^ 5 + x ^ 3 + x ^ 2 + x + 1` and `x ^ 7 + x ^ 3 + x + 1` form a
linear `0`-intersection pair. -/
theorem table1_row8 :
    IsBinaryCyclicPair 15 4 8 8 4 0
      (X ^ 11 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 3 + X ^ 2 + X + 1) (X ^ 7 + X ^ 3 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_4_8_2479 code_15_8_4_139 9 279 19 1 18 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 9: `[15, 4, 8]_2` and `[15, 4, 8]_2` binary cyclic codes generated by
`x ^ 11 + x ^ 8 + x ^ 7 + x ^ 5 + x ^ 3 + x ^ 2 + x + 1` and `x ^ 11 + x ^ 10 + x ^ 9 + x ^ 8 +
x ^ 6 + x ^ 4 + x ^ 3 + 1` form a linear `0`-intersection pair. -/
theorem table1_row9 :
    IsBinaryCyclicPair 15 4 8 4 8 0
      (X ^ 11 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 3 + X ^ 2 + X + 1)
      (X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 4 + X ^ 3 + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_4_8_2479 code_15_4_8_3929 231 25 19 12 11 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 10: `[15, 5, 7]_2` and `[15, 2, 10]_2` binary cyclic codes generated by
`x ^ 10 + x ^ 9 + x ^ 8 + x ^ 6 + x ^ 5 + x ^ 2 + 1` and `x ^ 13 + x ^ 12 + x ^ 10 + x ^ 9 + x
^ 7 + x ^ 6 + x ^ 4 + x ^ 3 + x + 1` form a linear `0`-intersection pair. -/
theorem table1_row10 :
    IsBinaryCyclicPair 15 5 7 2 10 0
      (X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 5 + X ^ 2 + 1)
      (X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_5_7_1893 code_15_2_10_14043 279 7 53 21 2 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 11: `[15, 5, 7]_2` and `[15, 6, 6]_2` binary cyclic codes generated by
`x ^ 10 + x ^ 9 + x ^ 8 + x ^ 6 + x ^ 5 + x ^ 2 + 1` and `x ^ 9 + x ^ 6 + x ^ 5 + x ^ 4 + x +
1` form a linear `0`-intersection pair. -/
theorem table1_row11 :
    IsBinaryCyclicPair 15 5 7 6 6 0
      (X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 5 + X ^ 2 + 1)
      (X ^ 9 + X ^ 6 + X ^ 5 + X ^ 4 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_5_7_1893 code_15_6_6_627 31 79 53 14 23 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 12: `[15, 5, 7]_2` and `[15, 8, 4]_2` binary cyclic codes generated by
`x ^ 10 + x ^ 9 + x ^ 8 + x ^ 6 + x ^ 5 + x ^ 2 + 1` and `x ^ 7 + x ^ 3 + x + 1` form a linear
`0`-intersection pair. -/
theorem table1_row12 :
    IsBinaryCyclicPair 15 5 7 8 4 0
      (X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 5 + X ^ 2 + 1) (X ^ 7 + X ^ 3 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_5_7_1893 code_15_8_4_139 7 279 53 1 14 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 13: `[15, 5, 7]_2` and `[15, 10, 4]_2` binary cyclic codes generated by
`x ^ 10 + x ^ 9 + x ^ 8 + x ^ 6 + x ^ 5 + x ^ 2 + 1` and `x ^ 5 + x ^ 4 + x ^ 2 + 1` form a
linear `0`-intersection pair. -/
theorem table1_row13 :
    IsBinaryCyclicPair 15 5 7 10 4 0
      (X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 5 + X ^ 2 + 1) (X ^ 5 + X ^ 4 + X ^ 2 + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_5_7_1893 code_15_10_4_53 1 1893 53 21 544 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 14: `[15, 6, 6]_2` and `[15, 4, 8]_2` binary cyclic codes generated by
`x ^ 9 + x ^ 8 + x ^ 5 + x ^ 4 + x ^ 3 + 1` and `x ^ 11 + x ^ 10 + x ^ 9 + x ^ 8 + x ^ 6 + x ^
4 + x ^ 3 + 1` form a linear `0`-intersection pair. -/
theorem table1_row14 :
    IsBinaryCyclicPair 15 6 6 4 8 0
      (X ^ 9 + X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1)
      (X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 4 + X ^ 3 + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_6_6_825 code_15_4_8_3929 33 25 121 31 6 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 15: `[15, 6, 6]_2` and `[15, 8, 4]_2` binary cyclic codes generated by
`x ^ 9 + x ^ 6 + x ^ 5 + x ^ 4 + x + 1` and `x ^ 7 + x ^ 6 + x ^ 4 + 1` form a linear
`0`-intersection pair. -/
theorem table1_row15 :
    IsBinaryCyclicPair 15 6 6 8 4 0
      (X ^ 9 + X ^ 6 + X ^ 5 + X ^ 4 + X + 1) (X ^ 7 + X ^ 6 + X ^ 4 + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_6_6_627 code_15_8_4_209 3 465 79 30 81 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 16: `[15, 7, 5]_2` and `[15, 4, 8]_2` binary cyclic codes generated by
`x ^ 8 + x ^ 4 + x ^ 2 + x + 1` and `x ^ 11 + x ^ 10 + x ^ 9 + x ^ 8 + x ^ 6 + x ^ 4 + x ^ 3 +
1` form a linear `0`-intersection pair. -/
theorem table1_row16 :
    IsBinaryCyclicPair 15 7 5 4 8 0
      (X ^ 8 + X ^ 4 + X ^ 2 + X + 1)
      (X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 4 + X ^ 3 + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_7_5_279 code_15_4_8_3929 31 25 139 31 2 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 17: `[15, 7, 5]_2` and `[15, 8, 4]_2` binary cyclic codes generated by
`x ^ 8 + x ^ 7 + x ^ 6 + x ^ 4 + 1` and `x ^ 7 + x ^ 6 + x ^ 4 + 1` form a linear
`0`-intersection pair. -/
theorem table1_row17 :
    IsBinaryCyclicPair 15 7 5 8 4 0
      (X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + 1) (X ^ 7 + X ^ 6 + X ^ 4 + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_7_5_465 code_15_8_4_209 1 465 209 81 128 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 18: `[15, 9, 4]_2` and `[15, 6, 6]_2` binary cyclic codes generated by
`x ^ 6 + x ^ 4 + x ^ 3 + x ^ 2 + 1` and `x ^ 9 + x ^ 7 + x ^ 6 + x ^ 3 + x ^ 2 + 1` form a
linear `0`-intersection pair. -/
theorem table1_row18 :
    IsBinaryCyclicPair 15 9 4 6 6 0
      (X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + 1) (X ^ 9 + X ^ 7 + X ^ 6 + X ^ 3 + X ^ 2 + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_9_4_93 code_15_6_6_717 1 93 717 69 8 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 19: `[15, 9, 4]_2` and `[15, 2, 10]_2` binary cyclic codes generated by
`x ^ 6 + x ^ 4 + x ^ 3 + x ^ 2 + 1` and `x ^ 13 + x ^ 12 + x ^ 10 + x ^ 9 + x ^ 7 + x ^ 6 + x ^
4 + x ^ 3 + x + 1` form a linear `0`-intersection pair. -/
theorem table1_row19 :
    IsBinaryCyclicPair 15 9 4 2 10 0
      (X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + 1)
      (X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_9_4_93 code_15_2_10_14043 31 7 717 244 1 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 20: `[15, 10, 4]_2` and `[15, 4, 8]_2` binary cyclic codes generated by
`x ^ 5 + x ^ 3 + x + 1` and `x ^ 11 + x ^ 10 + x ^ 9 + x ^ 8 + x ^ 6 + x ^ 4 + x ^ 3 + 1` form
a linear `0`-intersection pair. -/
theorem table1_row20 :
    IsBinaryCyclicPair 15 10 4 4 8 0
      (X ^ 5 + X ^ 3 + X + 1)
      (X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 4 + X ^ 3 + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_10_4_43 code_15_4_8_3929 3 25 1335 102 1 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 21: `[15, 11, 3]_2` and `[15, 4, 8]_2` binary cyclic codes generated by
`x ^ 4 + x + 1` and `x ^ 11 + x ^ 8 + x ^ 7 + x ^ 5 + x ^ 3 + x ^ 2 + x + 1` form a linear
`0`-intersection pair. -/
theorem table1_row21 :
    IsBinaryCyclicPair 15 11 3 4 8 0
      (X ^ 4 + X + 1) (X ^ 11 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 3 + X ^ 2 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_11_3_19 code_15_4_8_2479 1 19 2479 261 2 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 22: `[15, 13, 2]_2` and `[15, 2, 10]_2` binary cyclic codes generated by
`x ^ 2 + x + 1` and `x ^ 13 + x ^ 12 + x ^ 10 + x ^ 9 + x ^ 7 + x ^ 6 + x ^ 4 + x ^ 3 + x + 1`
form a linear `0`-intersection pair. -/
theorem table1_row22 :
    IsBinaryCyclicPair 15 13 2 2 10 0
      (X ^ 2 + X + 1)
      (X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_13_2_7 code_15_2_10_14043 1 7 14043 5201 2 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 23: `[17, 8, 6]_2` and `[17, 8, 6]_2` binary cyclic codes generated by
`x ^ 9 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + 1` and `x ^ 9 + x ^ 8 + x ^ 6 + x ^ 3 + x + 1` form a
linear `0`-intersection pair. -/
theorem table1_row23 :
    IsBinaryCyclicPair 17 8 6 8 6 0
      (X ^ 9 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + 1) (X ^ 9 + X ^ 8 + X ^ 6 + X ^ 3 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_17_8_6_633 code_17_8_6_843 3 471 313 120 81 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 1, Row 24: `[17, 9, 5]_2` and `[17, 8, 6]_2` binary cyclic codes generated by
`x ^ 8 + x ^ 7 + x ^ 6 + x ^ 4 + x ^ 2 + x + 1` and `x ^ 9 + x ^ 8 + x ^ 6 + x ^ 3 + x + 1`
form a linear `0`-intersection pair. -/
theorem table1_row24 :
    IsBinaryCyclicPair 17 9 5 8 6 0
      (X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + X + 1)
      (X ^ 9 + X ^ 8 + X ^ 6 + X ^ 3 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_17_9_5_471 code_17_8_6_843 1 471 843 321 130 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 2, Row 1: `[7, 4, 3]_2` and `[7, 4, 3]_2` binary cyclic codes generated by
`x ^ 3 + x ^ 2 + 1` and `x ^ 3 + x + 1` form a linear `1`-intersection pair. -/
theorem table2_row1 :
    IsBinaryCyclicPair 7 4 3 4 3 1 (X ^ 3 + X ^ 2 + 1) (X ^ 3 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_ code_7_4_3_13 code_7_4_3_11 1 13 11 3 2 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 2, Row 2: `[15, 5, 7]_2` and `[15, 5, 7]_2` binary cyclic codes generated by
`x ^ 10 + x ^ 9 + x ^ 8 + x ^ 6 + x ^ 5 + x ^ 2 + 1` and `x ^ 10 + x ^ 8 + x ^ 5 + x ^ 4 + x ^
2 + x + 1` form a linear `1`-intersection pair. -/
theorem table2_row2 :
    IsBinaryCyclicPair 15 5 7 5 7 1
      (X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 5 + X ^ 2 + 1)
      (X ^ 10 + X ^ 8 + X ^ 5 + X ^ 4 + X ^ 2 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_5_7_1893 code_15_5_7_1335 93 25 19 12 11 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 2, Row 3: `[15, 7, 5]_2` and `[15, 5, 7]_2` binary cyclic codes generated by
`x ^ 8 + x ^ 4 + x ^ 2 + x + 1` and `x ^ 10 + x ^ 8 + x ^ 5 + x ^ 4 + x ^ 2 + x + 1` form a
linear `1`-intersection pair. -/
theorem table2_row3 :
    IsBinaryCyclicPair 15 7 5 5 7 1
      (X ^ 8 + X ^ 4 + X ^ 2 + X + 1) (X ^ 10 + X ^ 8 + X ^ 5 + X ^ 4 + X ^ 2 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_7_5_279 code_15_5_7_1335 31 25 121 31 6 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 2, Row 4: `[15, 11, 3]_2` and `[15, 5, 7]_2` binary cyclic codes generated by
`x ^ 4 + x + 1` and `x ^ 10 + x ^ 9 + x ^ 8 + x ^ 6 + x ^ 5 + x ^ 2 + 1` form a linear
`1`-intersection pair. -/
theorem table2_row4 :
    IsBinaryCyclicPair 15 11 3 5 7 1
      (X ^ 4 + X + 1) (X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 5 + X ^ 2 + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_11_3_19 code_15_5_7_1893 1 19 1893 261 6 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 2, Row 5: `[17, 9, 5]_2` and `[17, 9, 5]_2` binary cyclic codes generated by
`x ^ 8 + x ^ 7 + x ^ 6 + x ^ 4 + x ^ 2 + x + 1` and `x ^ 8 + x ^ 5 + x ^ 4 + x ^ 3 + 1` form a
linear `1`-intersection pair. -/
theorem table2_row5 :
    IsBinaryCyclicPair 17 9 5 9 5 1
      (X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + X + 1) (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_17_9_5_471 code_17_9_5_313 1 471 313 120 81 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 3, Row 1: `[9, 2, 6]_2` and `[9, 2, 6]_2` binary cyclic codes generated by
`x ^ 7 + x ^ 6 + x ^ 4 + x ^ 3 + x + 1` and `x ^ 7 + x ^ 6 + x ^ 4 + x ^ 3 + x + 1` form a
linear `2`-intersection pair. -/
theorem table3_row1 :
    IsBinaryCyclicPair 9 2 6 2 6 2
      (X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1) (X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_9_2_6_219 code_9_2_6_219 219 1 1 0 1 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 3, Row 2: `[9, 8, 2]_2` and `[9, 2, 6]_2` binary cyclic codes generated by
`x + 1` and `x ^ 7 + x ^ 6 + x ^ 4 + x ^ 3 + x + 1` form a linear `2`-intersection pair. -/
theorem table3_row2 :
    IsBinaryCyclicPair 9 8 2 2 6 2 (X + 1) (X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_ code_9_8_2_3 code_9_2_6_219 3 1 73 1 0 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 3, Row 3: `[15, 6, 6]_2` and `[15, 2, 10]_2` binary cyclic codes generated by
`x ^ 9 + x ^ 6 + x ^ 5 + x ^ 4 + x + 1` and `x ^ 13 + x ^ 12 + x ^ 10 + x ^ 9 + x ^ 7 + x ^ 6 +
x ^ 4 + x ^ 3 + x + 1` form a linear `2`-intersection pair. -/
theorem table3_row3 :
    IsBinaryCyclicPair 15 6 6 2 10 2
      (X ^ 9 + X ^ 6 + X ^ 5 + X ^ 4 + X + 1)
      (X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_6_6_627 code_15_2_10_14043 627 1 25 1 0 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 3, Row 4: `[15, 6, 6]_2` and `[15, 6, 6]_2` binary cyclic codes generated by
`x ^ 9 + x ^ 8 + x ^ 5 + x ^ 4 + x ^ 3 + 1` and `x ^ 9 + x ^ 7 + x ^ 6 + x ^ 3 + x ^ 2 + 1`
form a linear `2`-intersection pair. -/
theorem table3_row4 :
    IsBinaryCyclicPair 15 6 6 6 6 2
      (X ^ 9 + X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1)
      (X ^ 9 + X ^ 7 + X ^ 6 + X ^ 3 + X ^ 2 + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_6_6_825 code_15_6_6_717 43 31 19 10 13 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 3, Row 5: `[15, 6, 6]_2` and `[15, 10, 4]_2` binary cyclic codes generated by
`x ^ 9 + x ^ 8 + x ^ 5 + x ^ 4 + x ^ 3 + 1` and `x ^ 5 + x ^ 4 + x ^ 2 + 1` form a linear
`2`-intersection pair. -/
theorem table3_row5 :
    IsBinaryCyclicPair 15 6 6 10 4 2
      (X ^ 9 + X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1) (X ^ 5 + X ^ 4 + X ^ 2 + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_6_6_825 code_15_10_4_53 3 279 19 1 18 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 3, Row 6: `[15, 7, 5]_2` and `[15, 2, 10]_2` binary cyclic codes generated by
`x ^ 8 + x ^ 4 + x ^ 2 + x + 1` and `x ^ 13 + x ^ 12 + x ^ 10 + x ^ 9 + x ^ 7 + x ^ 6 + x ^ 4 +
x ^ 3 + x + 1` form a linear `2`-intersection pair. -/
theorem table3_row6 :
    IsBinaryCyclicPair 15 7 5 2 10 2
      (X ^ 8 + X ^ 4 + X ^ 2 + X + 1)
      (X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_7_5_279 code_15_2_10_14043 279 1 53 1 0 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 3, Row 7: `[15, 7, 5]_2` and `[15, 6, 6]_2` binary cyclic codes generated by
`x ^ 8 + x ^ 4 + x ^ 2 + x + 1` and `x ^ 9 + x ^ 6 + x ^ 5 + x ^ 4 + x + 1` form a linear
`2`-intersection pair. -/
theorem table3_row7 :
    IsBinaryCyclicPair 15 7 5 6 6 2
      (X ^ 8 + X ^ 4 + X ^ 2 + X + 1) (X ^ 9 + X ^ 6 + X ^ 5 + X ^ 4 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_7_5_279 code_15_6_6_627 31 25 53 31 14 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 3, Row 8: `[15, 7, 5]_2` and `[15, 10, 4]_2` binary cyclic codes generated by
`x ^ 8 + x ^ 4 + x ^ 2 + x + 1` and `x ^ 5 + x ^ 4 + x ^ 2 + 1` form a linear `2`-intersection
pair. -/
theorem table3_row8 :
    IsBinaryCyclicPair 15 7 5 10 4 2
      (X ^ 8 + X ^ 4 + X ^ 2 + X + 1) (X ^ 5 + X ^ 4 + X ^ 2 + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_7_5_279 code_15_10_4_53 1 279 53 1 14 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 3, Row 9: `[15, 10, 4]_2` and `[15, 2, 10]_2` binary cyclic codes generated by
`x ^ 5 + x ^ 3 + x + 1` and `x ^ 13 + x ^ 12 + x ^ 10 + x ^ 9 + x ^ 7 + x ^ 6 + x ^ 4 + x ^ 3 +
x + 1` form a linear `2`-intersection pair. -/
theorem table3_row9 :
    IsBinaryCyclicPair 15 10 4 2 10 2
      (X ^ 5 + X ^ 3 + X + 1)
      (X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_10_4_43 code_15_2_10_14043 43 1 465 1 0 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 3, Row 10: `[15, 10, 4]_2` and `[15, 6, 6]_2` binary cyclic codes generated by
`x ^ 5 + x ^ 3 + x + 1` and `x ^ 9 + x ^ 6 + x ^ 5 + x ^ 4 + x + 1` form a linear
`2`-intersection pair. -/
theorem table3_row10 :
    IsBinaryCyclicPair 15 10 4 6 6 2
      (X ^ 5 + X ^ 3 + X + 1) (X ^ 9 + X ^ 6 + X ^ 5 + X ^ 4 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_10_4_43 code_15_6_6_627 3 25 465 102 7 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 3, Row 11: `[15, 11, 3]_2` and `[15, 2, 10]_2` binary cyclic codes generated by
`x ^ 4 + x ^ 3 + 1` and `x ^ 13 + x ^ 12 + x ^ 10 + x ^ 9 + x ^ 7 + x ^ 6 + x ^ 4 + x ^ 3 + x +
1` form a linear `2`-intersection pair. -/
theorem table3_row11 :
    IsBinaryCyclicPair 15 11 3 2 10 2
      (X ^ 4 + X ^ 3 + 1)
      (X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_11_3_25 code_15_2_10_14043 25 1 627 1 0 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 3, Row 12: `[15, 11, 3]_2` and `[15, 6, 6]_2` binary cyclic codes generated by
`x ^ 4 + x ^ 3 + 1` and `x ^ 9 + x ^ 6 + x ^ 5 + x ^ 4 + x + 1` form a linear `2`-intersection
pair. -/
theorem table3_row12 :
    IsBinaryCyclicPair 15 11 3 6 6 2
      (X ^ 4 + X ^ 3 + 1) (X ^ 9 + X ^ 6 + X ^ 5 + X ^ 4 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_11_3_25 code_15_6_6_627 1 25 627 439 10 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Table 3, Row 13: `[15, 14, 2]_2` and `[15, 2, 10]_2` binary cyclic codes generated by
`x + 1` and `x ^ 13 + x ^ 12 + x ^ 10 + x ^ 9 + x ^ 7 + x ^ 6 + x ^ 4 + x ^ 3 + x + 1` form a
linear `2`-intersection pair. -/
theorem table3_row13 :
    IsBinaryCyclicPair 15 14 2 2 10 2
      (X + 1) (X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1) := by
  refine isBinaryCyclicPair_of_specs ?_ ?_
    code_15_14_2_3 code_15_2_10_14043 3 1 4681 1 0 (by decide) <;>
    · rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring

/-- Concrete non-binary MDS witness exercising `exists_isMDS_cyclic_linearIntersectionPair`
over `F = ZMod 5` (`q = 5`, `n = 4`, `k₁ = 2`, `k₂ = 3`, `ℓ = 1`). -/
theorem mds_cyclic_pair_zmod_five_witness :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ∃ C₁ C₂ : TauCeti.LinearCode (ZMod 5) (Fin 4),
      TauCeti.IsCyclicCode C₁ ∧ TauCeti.IsCyclicCode C₂ ∧
      TauCeti.IsMDS C₁ ∧ TauCeti.IsMDS C₂ ∧
      Module.finrank (ZMod 5) C₁ = 2 ∧ Module.finrank (ZMod 5) C₂ = 3 ∧
      (C₁ : Set (Fin 4 → ZMod 5)).hammingMinDist = 3 ∧
      (C₂ : Set (Fin 4 → ZMod 5)).hammingMinDist = 2 ∧
      IsLinearIntersectionPair C₁ C₂ 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact exists_isMDS_cyclic_linearIntersectionPair (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Concrete repeated-root witness exercising `isLinearIntersectionPair_pow_char_pow` over
`ZMod 2` at length `n = 2 ^ 1 * 3 = 6` with `L = X - 1` (`ℓ = 1`),
`g₁ = g₂ = X ^ 2 + X + 1`, and `s = 1`. -/
theorem repeated_root_pair_zmod_two_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let g₁ : (ZMod 2)[X] := X ^ 2 + X + 1
    IsLinearIntersectionPair
      (TauCeti.cyclicCodeOfGenPoly 6 (g₁ ^ 2))
      (TauCeti.cyclicCodeOfGenPoly 6 ((g₁ * (X ^ 6 - 1)) / ((X - 1) ^ 1 * g₁ ^ 2)))
      1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : CharP (ZMod 2) 2 := inferInstance
  have hL_mon : (X - 1 : (ZMod 2)[X]).Monic := monic_X_sub_C 1
  have hL_dvd : (X - 1 : (ZMod 2)[X]) ∣ X ^ 3 - 1 := by
    simpa only [one_pow] using sub_dvd_pow_sub_pow (X : (ZMod 2)[X]) 1 3
  have hL_deg : (X - 1 : (ZMod 2)[X]).natDegree = 1 := by rw [← C_1, natDegree_X_sub_C]
  have hg₁_mon : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := by
    have h7 : (X ^ 2 + X + 1 : (ZMod 2)[X]) = polyOfMask 7 := by
      rw [polyOfMask_eq_rec]; simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]; norm_num; ring
    rw [h7]
    exact (polyOfMask_spec (d := 2) (by decide) (by decide) (by decide)).1
  have hg₁_dvd : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ (X ^ 3 - 1) / (X - 1) := by
    have hmul : (X ^ 3 - 1 : (ZMod 2)[X]) = (X - 1) * (X ^ 2 + X + 1) := by ring
    have hdiv : (X ^ 3 - 1 : (ZMod 2)[X]) / (X - 1) = X ^ 2 + X + 1 :=
      mul_left_cancel₀ hL_mon.ne_zero
        ((EuclideanDomain.mul_div_cancel' hL_mon.ne_zero hL_dvd).trans hmul)
    rw [hdiv]
  simpa using isLinearIntersectionPair_pow_char_pow (ν := 1) (n' := 3) hp (by decide)
    hL_mon hL_dvd hL_deg hg₁_mon hg₁_mon hg₁_dvd
    (dvd_pow_self (X ^ 2 + X + 1 : (ZMod 2)[X]) (by decide)) (s := 1) (by decide)

/-- Concrete irreducible-quadratic witness exercising
`exists_irred_quad_and_isLinearIntersectionPair`
over `ZMod 2` at length `n = 2 ^ 1 * 3 = 6` (`ord_3(2) = 2`). -/
theorem exists_irred_quad_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ a : (ZMod 2)[X], a.Monic ∧ Irreducible a ∧ a ∣ X ^ 3 - 1 ∧ a.natDegree = 2 ∧
      ∀ {g₁ g₂ : (ZMod 2)[X]}, g₁.Monic → g₂.Monic →
        g₁ ∣ (X ^ 3 - 1) / a → g₂ ∣ g₁ ^ 2 →
        ∀ {s : ℕ}, s ≤ 2 →
          IsLinearIntersectionPair (TauCeti.cyclicCodeOfGenPoly 6 (g₁ ^ 2))
            (TauCeti.cyclicCodeOfGenPoly 6 ((g₂ * (X ^ 6 - 1)) / (a ^ s * g₁ ^ 2)))
            (2 * s) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : CharP (ZMod 2) 2 := inferInstance
  have hord : ∃ d ∈ (3 : ℕ).divisors, orderOf (Fintype.card (ZMod 2) : ZMod d) = 2 := by
    refine ⟨3, by decide, ?_⟩
    rw [ZMod.card 2]
    exact orderOf_eq_prime (by decide) (by decide)
  simpa using exists_irred_quad_and_isLinearIntersectionPair (ν := 1) (n' := 3) hp (by decide) hord

end BinaryExamples

end Papers.arxiv_2401_02077
