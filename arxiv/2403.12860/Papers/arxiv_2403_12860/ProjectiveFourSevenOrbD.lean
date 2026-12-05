module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Saaltink, "Mutually orthogoval
   projective and affine spaces", arXiv:2403.12860 (v1), https://arxiv.org/abs/2403.12860. Original
   paper copyright (c) 2024 Mark Saaltink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2403_12860.ProjectiveFourSevenCovRight

/-!
# Orbit-Covering Quarter `D` (`[12288, 16384)`) for `PG(6, F_4)`

Verifies `anyFrobMem` over `[ 12288, 16384 )` against `cov47` for the
`(q, r) = (4, 7)` row of `\label{thm:big-sets-pg}` (`higher-dimensions.tex`, lines 365–395),
formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.12860».pg47_orbD`

## Source correspondence

- `higher-dimensions.tex`, Section 3
  (`\label{thm:big-sets-pg}`, lines 365–395): table row `(4, 7)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_12860

private lemma pg47_orbD_6_12288 : checkOrbSlice 2 32 14 33587233 2 cov47 6 12288 = true := by decide
private lemma pg47_orbD_6_12352 : checkOrbSlice 2 32 14 33587233 2 cov47 6 12352 = true := by decide
private lemma pg47_orbD_7_12288 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 12288 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 12288 pg47_orbD_6_12288 pg47_orbD_6_12352
private lemma pg47_orbD_6_12416 : checkOrbSlice 2 32 14 33587233 2 cov47 6 12416 = true := by decide
private lemma pg47_orbD_6_12480 : checkOrbSlice 2 32 14 33587233 2 cov47 6 12480 = true := by decide
private lemma pg47_orbD_7_12416 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 12416 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 12416 pg47_orbD_6_12416 pg47_orbD_6_12480
private lemma pg47_orbD_8_12288 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 12288 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 12288 pg47_orbD_7_12288 pg47_orbD_7_12416
private lemma pg47_orbD_6_12544 : checkOrbSlice 2 32 14 33587233 2 cov47 6 12544 = true := by decide
private lemma pg47_orbD_6_12608 : checkOrbSlice 2 32 14 33587233 2 cov47 6 12608 = true := by decide
private lemma pg47_orbD_7_12544 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 12544 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 12544 pg47_orbD_6_12544 pg47_orbD_6_12608
private lemma pg47_orbD_6_12672 : checkOrbSlice 2 32 14 33587233 2 cov47 6 12672 = true := by decide
private lemma pg47_orbD_6_12736 : checkOrbSlice 2 32 14 33587233 2 cov47 6 12736 = true := by decide
private lemma pg47_orbD_7_12672 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 12672 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 12672 pg47_orbD_6_12672 pg47_orbD_6_12736
private lemma pg47_orbD_8_12544 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 12544 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 12544 pg47_orbD_7_12544 pg47_orbD_7_12672
private lemma pg47_orbD_9_12288 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 12288 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 12288 pg47_orbD_8_12288 pg47_orbD_8_12544
private lemma pg47_orbD_6_12800 : checkOrbSlice 2 32 14 33587233 2 cov47 6 12800 = true := by decide
private lemma pg47_orbD_6_12864 : checkOrbSlice 2 32 14 33587233 2 cov47 6 12864 = true := by decide
private lemma pg47_orbD_7_12800 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 12800 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 12800 pg47_orbD_6_12800 pg47_orbD_6_12864
private lemma pg47_orbD_6_12928 : checkOrbSlice 2 32 14 33587233 2 cov47 6 12928 = true := by decide
private lemma pg47_orbD_6_12992 : checkOrbSlice 2 32 14 33587233 2 cov47 6 12992 = true := by decide
private lemma pg47_orbD_7_12928 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 12928 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 12928 pg47_orbD_6_12928 pg47_orbD_6_12992
private lemma pg47_orbD_8_12800 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 12800 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 12800 pg47_orbD_7_12800 pg47_orbD_7_12928
private lemma pg47_orbD_6_13056 : checkOrbSlice 2 32 14 33587233 2 cov47 6 13056 = true := by decide
private lemma pg47_orbD_6_13120 : checkOrbSlice 2 32 14 33587233 2 cov47 6 13120 = true := by decide
private lemma pg47_orbD_7_13056 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 13056 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 13056 pg47_orbD_6_13056 pg47_orbD_6_13120
private lemma pg47_orbD_6_13184 : checkOrbSlice 2 32 14 33587233 2 cov47 6 13184 = true := by decide
private lemma pg47_orbD_6_13248 : checkOrbSlice 2 32 14 33587233 2 cov47 6 13248 = true := by decide
private lemma pg47_orbD_7_13184 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 13184 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 13184 pg47_orbD_6_13184 pg47_orbD_6_13248
private lemma pg47_orbD_8_13056 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 13056 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 13056 pg47_orbD_7_13056 pg47_orbD_7_13184
private lemma pg47_orbD_9_12800 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 12800 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 12800 pg47_orbD_8_12800 pg47_orbD_8_13056
private lemma pg47_orbD_10_12288 :
    checkOrbSlice 2 32 14 33587233 2 cov47 10 12288 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 9 12288 pg47_orbD_9_12288 pg47_orbD_9_12800
private lemma pg47_orbD_6_13312 : checkOrbSlice 2 32 14 33587233 2 cov47 6 13312 = true := by decide
private lemma pg47_orbD_6_13376 : checkOrbSlice 2 32 14 33587233 2 cov47 6 13376 = true := by decide
private lemma pg47_orbD_7_13312 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 13312 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 13312 pg47_orbD_6_13312 pg47_orbD_6_13376
private lemma pg47_orbD_6_13440 : checkOrbSlice 2 32 14 33587233 2 cov47 6 13440 = true := by decide
private lemma pg47_orbD_6_13504 : checkOrbSlice 2 32 14 33587233 2 cov47 6 13504 = true := by decide
private lemma pg47_orbD_7_13440 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 13440 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 13440 pg47_orbD_6_13440 pg47_orbD_6_13504
private lemma pg47_orbD_8_13312 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 13312 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 13312 pg47_orbD_7_13312 pg47_orbD_7_13440
private lemma pg47_orbD_6_13568 : checkOrbSlice 2 32 14 33587233 2 cov47 6 13568 = true := by decide
private lemma pg47_orbD_6_13632 : checkOrbSlice 2 32 14 33587233 2 cov47 6 13632 = true := by decide
private lemma pg47_orbD_7_13568 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 13568 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 13568 pg47_orbD_6_13568 pg47_orbD_6_13632
private lemma pg47_orbD_6_13696 : checkOrbSlice 2 32 14 33587233 2 cov47 6 13696 = true := by decide
private lemma pg47_orbD_6_13760 : checkOrbSlice 2 32 14 33587233 2 cov47 6 13760 = true := by decide
private lemma pg47_orbD_7_13696 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 13696 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 13696 pg47_orbD_6_13696 pg47_orbD_6_13760
private lemma pg47_orbD_8_13568 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 13568 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 13568 pg47_orbD_7_13568 pg47_orbD_7_13696
private lemma pg47_orbD_9_13312 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 13312 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 13312 pg47_orbD_8_13312 pg47_orbD_8_13568
private lemma pg47_orbD_6_13824 : checkOrbSlice 2 32 14 33587233 2 cov47 6 13824 = true := by decide
private lemma pg47_orbD_6_13888 : checkOrbSlice 2 32 14 33587233 2 cov47 6 13888 = true := by decide
private lemma pg47_orbD_7_13824 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 13824 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 13824 pg47_orbD_6_13824 pg47_orbD_6_13888
private lemma pg47_orbD_6_13952 : checkOrbSlice 2 32 14 33587233 2 cov47 6 13952 = true := by decide
private lemma pg47_orbD_6_14016 : checkOrbSlice 2 32 14 33587233 2 cov47 6 14016 = true := by decide
private lemma pg47_orbD_7_13952 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 13952 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 13952 pg47_orbD_6_13952 pg47_orbD_6_14016
private lemma pg47_orbD_8_13824 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 13824 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 13824 pg47_orbD_7_13824 pg47_orbD_7_13952
private lemma pg47_orbD_6_14080 : checkOrbSlice 2 32 14 33587233 2 cov47 6 14080 = true := by decide
private lemma pg47_orbD_6_14144 : checkOrbSlice 2 32 14 33587233 2 cov47 6 14144 = true := by decide
private lemma pg47_orbD_7_14080 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 14080 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 14080 pg47_orbD_6_14080 pg47_orbD_6_14144
private lemma pg47_orbD_6_14208 : checkOrbSlice 2 32 14 33587233 2 cov47 6 14208 = true := by decide
private lemma pg47_orbD_6_14272 : checkOrbSlice 2 32 14 33587233 2 cov47 6 14272 = true := by decide
private lemma pg47_orbD_7_14208 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 14208 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 14208 pg47_orbD_6_14208 pg47_orbD_6_14272
private lemma pg47_orbD_8_14080 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 14080 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 14080 pg47_orbD_7_14080 pg47_orbD_7_14208
private lemma pg47_orbD_9_13824 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 13824 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 13824 pg47_orbD_8_13824 pg47_orbD_8_14080
private lemma pg47_orbD_10_13312 :
    checkOrbSlice 2 32 14 33587233 2 cov47 10 13312 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 9 13312 pg47_orbD_9_13312 pg47_orbD_9_13824
private lemma pg47_orbD_11_12288 :
    checkOrbSlice 2 32 14 33587233 2 cov47 11 12288 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 10 12288 pg47_orbD_10_12288 pg47_orbD_10_13312
private lemma pg47_orbD_6_14336 : checkOrbSlice 2 32 14 33587233 2 cov47 6 14336 = true := by decide
private lemma pg47_orbD_6_14400 : checkOrbSlice 2 32 14 33587233 2 cov47 6 14400 = true := by decide
private lemma pg47_orbD_7_14336 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 14336 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 14336 pg47_orbD_6_14336 pg47_orbD_6_14400
private lemma pg47_orbD_6_14464 : checkOrbSlice 2 32 14 33587233 2 cov47 6 14464 = true := by decide
private lemma pg47_orbD_6_14528 : checkOrbSlice 2 32 14 33587233 2 cov47 6 14528 = true := by decide
private lemma pg47_orbD_7_14464 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 14464 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 14464 pg47_orbD_6_14464 pg47_orbD_6_14528
private lemma pg47_orbD_8_14336 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 14336 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 14336 pg47_orbD_7_14336 pg47_orbD_7_14464
private lemma pg47_orbD_6_14592 : checkOrbSlice 2 32 14 33587233 2 cov47 6 14592 = true := by decide
private lemma pg47_orbD_6_14656 : checkOrbSlice 2 32 14 33587233 2 cov47 6 14656 = true := by decide
private lemma pg47_orbD_7_14592 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 14592 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 14592 pg47_orbD_6_14592 pg47_orbD_6_14656
private lemma pg47_orbD_6_14720 : checkOrbSlice 2 32 14 33587233 2 cov47 6 14720 = true := by decide
private lemma pg47_orbD_6_14784 : checkOrbSlice 2 32 14 33587233 2 cov47 6 14784 = true := by decide
private lemma pg47_orbD_7_14720 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 14720 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 14720 pg47_orbD_6_14720 pg47_orbD_6_14784
private lemma pg47_orbD_8_14592 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 14592 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 14592 pg47_orbD_7_14592 pg47_orbD_7_14720
private lemma pg47_orbD_9_14336 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 14336 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 14336 pg47_orbD_8_14336 pg47_orbD_8_14592
private lemma pg47_orbD_6_14848 : checkOrbSlice 2 32 14 33587233 2 cov47 6 14848 = true := by decide
private lemma pg47_orbD_6_14912 : checkOrbSlice 2 32 14 33587233 2 cov47 6 14912 = true := by decide
private lemma pg47_orbD_7_14848 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 14848 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 14848 pg47_orbD_6_14848 pg47_orbD_6_14912
private lemma pg47_orbD_6_14976 : checkOrbSlice 2 32 14 33587233 2 cov47 6 14976 = true := by decide
private lemma pg47_orbD_6_15040 : checkOrbSlice 2 32 14 33587233 2 cov47 6 15040 = true := by decide
private lemma pg47_orbD_7_14976 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 14976 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 14976 pg47_orbD_6_14976 pg47_orbD_6_15040
private lemma pg47_orbD_8_14848 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 14848 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 14848 pg47_orbD_7_14848 pg47_orbD_7_14976
private lemma pg47_orbD_6_15104 : checkOrbSlice 2 32 14 33587233 2 cov47 6 15104 = true := by decide
private lemma pg47_orbD_6_15168 : checkOrbSlice 2 32 14 33587233 2 cov47 6 15168 = true := by decide
private lemma pg47_orbD_7_15104 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 15104 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 15104 pg47_orbD_6_15104 pg47_orbD_6_15168
private lemma pg47_orbD_6_15232 : checkOrbSlice 2 32 14 33587233 2 cov47 6 15232 = true := by decide
private lemma pg47_orbD_6_15296 : checkOrbSlice 2 32 14 33587233 2 cov47 6 15296 = true := by decide
private lemma pg47_orbD_7_15232 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 15232 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 15232 pg47_orbD_6_15232 pg47_orbD_6_15296
private lemma pg47_orbD_8_15104 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 15104 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 15104 pg47_orbD_7_15104 pg47_orbD_7_15232
private lemma pg47_orbD_9_14848 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 14848 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 14848 pg47_orbD_8_14848 pg47_orbD_8_15104
private lemma pg47_orbD_10_14336 :
    checkOrbSlice 2 32 14 33587233 2 cov47 10 14336 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 9 14336 pg47_orbD_9_14336 pg47_orbD_9_14848
private lemma pg47_orbD_6_15360 : checkOrbSlice 2 32 14 33587233 2 cov47 6 15360 = true := by decide
private lemma pg47_orbD_6_15424 : checkOrbSlice 2 32 14 33587233 2 cov47 6 15424 = true := by decide
private lemma pg47_orbD_7_15360 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 15360 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 15360 pg47_orbD_6_15360 pg47_orbD_6_15424
private lemma pg47_orbD_6_15488 : checkOrbSlice 2 32 14 33587233 2 cov47 6 15488 = true := by decide
private lemma pg47_orbD_6_15552 : checkOrbSlice 2 32 14 33587233 2 cov47 6 15552 = true := by decide
private lemma pg47_orbD_7_15488 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 15488 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 15488 pg47_orbD_6_15488 pg47_orbD_6_15552
private lemma pg47_orbD_8_15360 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 15360 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 15360 pg47_orbD_7_15360 pg47_orbD_7_15488
private lemma pg47_orbD_6_15616 : checkOrbSlice 2 32 14 33587233 2 cov47 6 15616 = true := by decide
private lemma pg47_orbD_6_15680 : checkOrbSlice 2 32 14 33587233 2 cov47 6 15680 = true := by decide
private lemma pg47_orbD_7_15616 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 15616 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 15616 pg47_orbD_6_15616 pg47_orbD_6_15680
private lemma pg47_orbD_6_15744 : checkOrbSlice 2 32 14 33587233 2 cov47 6 15744 = true := by decide
private lemma pg47_orbD_6_15808 : checkOrbSlice 2 32 14 33587233 2 cov47 6 15808 = true := by decide
private lemma pg47_orbD_7_15744 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 15744 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 15744 pg47_orbD_6_15744 pg47_orbD_6_15808
private lemma pg47_orbD_8_15616 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 15616 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 15616 pg47_orbD_7_15616 pg47_orbD_7_15744
private lemma pg47_orbD_9_15360 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 15360 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 15360 pg47_orbD_8_15360 pg47_orbD_8_15616
private lemma pg47_orbD_6_15872 : checkOrbSlice 2 32 14 33587233 2 cov47 6 15872 = true := by decide
private lemma pg47_orbD_6_15936 : checkOrbSlice 2 32 14 33587233 2 cov47 6 15936 = true := by decide
private lemma pg47_orbD_7_15872 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 15872 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 15872 pg47_orbD_6_15872 pg47_orbD_6_15936
private lemma pg47_orbD_6_16000 : checkOrbSlice 2 32 14 33587233 2 cov47 6 16000 = true := by decide
private lemma pg47_orbD_6_16064 : checkOrbSlice 2 32 14 33587233 2 cov47 6 16064 = true := by decide
private lemma pg47_orbD_7_16000 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 16000 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 16000 pg47_orbD_6_16000 pg47_orbD_6_16064
private lemma pg47_orbD_8_15872 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 15872 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 15872 pg47_orbD_7_15872 pg47_orbD_7_16000
private lemma pg47_orbD_6_16128 : checkOrbSlice 2 32 14 33587233 2 cov47 6 16128 = true := by decide
private lemma pg47_orbD_6_16192 : checkOrbSlice 2 32 14 33587233 2 cov47 6 16192 = true := by decide
private lemma pg47_orbD_7_16128 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 16128 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 16128 pg47_orbD_6_16128 pg47_orbD_6_16192
private lemma pg47_orbD_6_16256 : checkOrbSlice 2 32 14 33587233 2 cov47 6 16256 = true := by decide
private lemma pg47_orbD_6_16320 : checkOrbSlice 2 32 14 33587233 2 cov47 6 16320 = true := by decide
private lemma pg47_orbD_7_16256 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 16256 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 16256 pg47_orbD_6_16256 pg47_orbD_6_16320
private lemma pg47_orbD_8_16128 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 16128 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 16128 pg47_orbD_7_16128 pg47_orbD_7_16256
private lemma pg47_orbD_9_15872 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 15872 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 15872 pg47_orbD_8_15872 pg47_orbD_8_16128
private lemma pg47_orbD_10_15360 :
    checkOrbSlice 2 32 14 33587233 2 cov47 10 15360 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 9 15360 pg47_orbD_9_15360 pg47_orbD_9_15872
private lemma pg47_orbD_11_14336 :
    checkOrbSlice 2 32 14 33587233 2 cov47 11 14336 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 10 14336 pg47_orbD_10_14336 pg47_orbD_10_15360
/-- Orbit-covering slice `[ 12288, 16384 )` for `(q, r) = (4, 7)`. -/
theorem pg47_orbD :
    checkOrbSlice 2 32 14 33587233 2 cov47 12 12288 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 11 12288 pg47_orbD_11_12288 pg47_orbD_11_14336

end Papers.arxiv_2403_12860

end
