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
# Orbit-Covering Quarter `B` (`[4096, 8192)`) for `PG(6, F_4)`

Verifies `anyFrobMem` over `[ 4096, 8192 )` against `cov47` for the
`(q, r) = (4, 7)` row of `\label{thm:big-sets-pg}` (`higher-dimensions.tex`, lines 365–395),
formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.12860».pg47_orbB`

## Source correspondence

- `higher-dimensions.tex`, Section 3
  (`\label{thm:big-sets-pg}`, lines 365–395): table row `(4, 7)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_12860

private lemma pg47_orbB_6_4096 : checkOrbSlice 2 32 14 33587233 2 cov47 6 4096 = true := by decide
private lemma pg47_orbB_6_4160 : checkOrbSlice 2 32 14 33587233 2 cov47 6 4160 = true := by decide
private lemma pg47_orbB_7_4096 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 4096 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 4096 pg47_orbB_6_4096 pg47_orbB_6_4160
private lemma pg47_orbB_6_4224 : checkOrbSlice 2 32 14 33587233 2 cov47 6 4224 = true := by decide
private lemma pg47_orbB_6_4288 : checkOrbSlice 2 32 14 33587233 2 cov47 6 4288 = true := by decide
private lemma pg47_orbB_7_4224 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 4224 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 4224 pg47_orbB_6_4224 pg47_orbB_6_4288
private lemma pg47_orbB_8_4096 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 4096 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 4096 pg47_orbB_7_4096 pg47_orbB_7_4224
private lemma pg47_orbB_6_4352 : checkOrbSlice 2 32 14 33587233 2 cov47 6 4352 = true := by decide
private lemma pg47_orbB_6_4416 : checkOrbSlice 2 32 14 33587233 2 cov47 6 4416 = true := by decide
private lemma pg47_orbB_7_4352 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 4352 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 4352 pg47_orbB_6_4352 pg47_orbB_6_4416
private lemma pg47_orbB_6_4480 : checkOrbSlice 2 32 14 33587233 2 cov47 6 4480 = true := by decide
private lemma pg47_orbB_6_4544 : checkOrbSlice 2 32 14 33587233 2 cov47 6 4544 = true := by decide
private lemma pg47_orbB_7_4480 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 4480 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 4480 pg47_orbB_6_4480 pg47_orbB_6_4544
private lemma pg47_orbB_8_4352 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 4352 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 4352 pg47_orbB_7_4352 pg47_orbB_7_4480
private lemma pg47_orbB_9_4096 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 4096 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 4096 pg47_orbB_8_4096 pg47_orbB_8_4352
private lemma pg47_orbB_6_4608 : checkOrbSlice 2 32 14 33587233 2 cov47 6 4608 = true := by decide
private lemma pg47_orbB_6_4672 : checkOrbSlice 2 32 14 33587233 2 cov47 6 4672 = true := by decide
private lemma pg47_orbB_7_4608 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 4608 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 4608 pg47_orbB_6_4608 pg47_orbB_6_4672
private lemma pg47_orbB_6_4736 : checkOrbSlice 2 32 14 33587233 2 cov47 6 4736 = true := by decide
private lemma pg47_orbB_6_4800 : checkOrbSlice 2 32 14 33587233 2 cov47 6 4800 = true := by decide
private lemma pg47_orbB_7_4736 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 4736 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 4736 pg47_orbB_6_4736 pg47_orbB_6_4800
private lemma pg47_orbB_8_4608 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 4608 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 4608 pg47_orbB_7_4608 pg47_orbB_7_4736
private lemma pg47_orbB_6_4864 : checkOrbSlice 2 32 14 33587233 2 cov47 6 4864 = true := by decide
private lemma pg47_orbB_6_4928 : checkOrbSlice 2 32 14 33587233 2 cov47 6 4928 = true := by decide
private lemma pg47_orbB_7_4864 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 4864 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 4864 pg47_orbB_6_4864 pg47_orbB_6_4928
private lemma pg47_orbB_6_4992 : checkOrbSlice 2 32 14 33587233 2 cov47 6 4992 = true := by decide
private lemma pg47_orbB_6_5056 : checkOrbSlice 2 32 14 33587233 2 cov47 6 5056 = true := by decide
private lemma pg47_orbB_7_4992 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 4992 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 4992 pg47_orbB_6_4992 pg47_orbB_6_5056
private lemma pg47_orbB_8_4864 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 4864 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 4864 pg47_orbB_7_4864 pg47_orbB_7_4992
private lemma pg47_orbB_9_4608 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 4608 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 4608 pg47_orbB_8_4608 pg47_orbB_8_4864
private lemma pg47_orbB_10_4096 :
    checkOrbSlice 2 32 14 33587233 2 cov47 10 4096 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 9 4096 pg47_orbB_9_4096 pg47_orbB_9_4608
private lemma pg47_orbB_6_5120 : checkOrbSlice 2 32 14 33587233 2 cov47 6 5120 = true := by decide
private lemma pg47_orbB_6_5184 : checkOrbSlice 2 32 14 33587233 2 cov47 6 5184 = true := by decide
private lemma pg47_orbB_7_5120 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 5120 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 5120 pg47_orbB_6_5120 pg47_orbB_6_5184
private lemma pg47_orbB_6_5248 : checkOrbSlice 2 32 14 33587233 2 cov47 6 5248 = true := by decide
private lemma pg47_orbB_6_5312 : checkOrbSlice 2 32 14 33587233 2 cov47 6 5312 = true := by decide
private lemma pg47_orbB_7_5248 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 5248 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 5248 pg47_orbB_6_5248 pg47_orbB_6_5312
private lemma pg47_orbB_8_5120 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 5120 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 5120 pg47_orbB_7_5120 pg47_orbB_7_5248
private lemma pg47_orbB_6_5376 : checkOrbSlice 2 32 14 33587233 2 cov47 6 5376 = true := by decide
private lemma pg47_orbB_6_5440 : checkOrbSlice 2 32 14 33587233 2 cov47 6 5440 = true := by decide
private lemma pg47_orbB_7_5376 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 5376 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 5376 pg47_orbB_6_5376 pg47_orbB_6_5440
private lemma pg47_orbB_6_5504 : checkOrbSlice 2 32 14 33587233 2 cov47 6 5504 = true := by decide
private lemma pg47_orbB_6_5568 : checkOrbSlice 2 32 14 33587233 2 cov47 6 5568 = true := by decide
private lemma pg47_orbB_7_5504 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 5504 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 5504 pg47_orbB_6_5504 pg47_orbB_6_5568
private lemma pg47_orbB_8_5376 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 5376 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 5376 pg47_orbB_7_5376 pg47_orbB_7_5504
private lemma pg47_orbB_9_5120 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 5120 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 5120 pg47_orbB_8_5120 pg47_orbB_8_5376
private lemma pg47_orbB_6_5632 : checkOrbSlice 2 32 14 33587233 2 cov47 6 5632 = true := by decide
private lemma pg47_orbB_6_5696 : checkOrbSlice 2 32 14 33587233 2 cov47 6 5696 = true := by decide
private lemma pg47_orbB_7_5632 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 5632 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 5632 pg47_orbB_6_5632 pg47_orbB_6_5696
private lemma pg47_orbB_6_5760 : checkOrbSlice 2 32 14 33587233 2 cov47 6 5760 = true := by decide
private lemma pg47_orbB_6_5824 : checkOrbSlice 2 32 14 33587233 2 cov47 6 5824 = true := by decide
private lemma pg47_orbB_7_5760 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 5760 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 5760 pg47_orbB_6_5760 pg47_orbB_6_5824
private lemma pg47_orbB_8_5632 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 5632 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 5632 pg47_orbB_7_5632 pg47_orbB_7_5760
private lemma pg47_orbB_6_5888 : checkOrbSlice 2 32 14 33587233 2 cov47 6 5888 = true := by decide
private lemma pg47_orbB_6_5952 : checkOrbSlice 2 32 14 33587233 2 cov47 6 5952 = true := by decide
private lemma pg47_orbB_7_5888 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 5888 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 5888 pg47_orbB_6_5888 pg47_orbB_6_5952
private lemma pg47_orbB_6_6016 : checkOrbSlice 2 32 14 33587233 2 cov47 6 6016 = true := by decide
private lemma pg47_orbB_6_6080 : checkOrbSlice 2 32 14 33587233 2 cov47 6 6080 = true := by decide
private lemma pg47_orbB_7_6016 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 6016 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 6016 pg47_orbB_6_6016 pg47_orbB_6_6080
private lemma pg47_orbB_8_5888 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 5888 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 5888 pg47_orbB_7_5888 pg47_orbB_7_6016
private lemma pg47_orbB_9_5632 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 5632 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 5632 pg47_orbB_8_5632 pg47_orbB_8_5888
private lemma pg47_orbB_10_5120 :
    checkOrbSlice 2 32 14 33587233 2 cov47 10 5120 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 9 5120 pg47_orbB_9_5120 pg47_orbB_9_5632
private lemma pg47_orbB_11_4096 :
    checkOrbSlice 2 32 14 33587233 2 cov47 11 4096 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 10 4096 pg47_orbB_10_4096 pg47_orbB_10_5120
private lemma pg47_orbB_6_6144 : checkOrbSlice 2 32 14 33587233 2 cov47 6 6144 = true := by decide
private lemma pg47_orbB_6_6208 : checkOrbSlice 2 32 14 33587233 2 cov47 6 6208 = true := by decide
private lemma pg47_orbB_7_6144 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 6144 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 6144 pg47_orbB_6_6144 pg47_orbB_6_6208
private lemma pg47_orbB_6_6272 : checkOrbSlice 2 32 14 33587233 2 cov47 6 6272 = true := by decide
private lemma pg47_orbB_6_6336 : checkOrbSlice 2 32 14 33587233 2 cov47 6 6336 = true := by decide
private lemma pg47_orbB_7_6272 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 6272 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 6272 pg47_orbB_6_6272 pg47_orbB_6_6336
private lemma pg47_orbB_8_6144 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 6144 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 6144 pg47_orbB_7_6144 pg47_orbB_7_6272
private lemma pg47_orbB_6_6400 : checkOrbSlice 2 32 14 33587233 2 cov47 6 6400 = true := by decide
private lemma pg47_orbB_6_6464 : checkOrbSlice 2 32 14 33587233 2 cov47 6 6464 = true := by decide
private lemma pg47_orbB_7_6400 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 6400 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 6400 pg47_orbB_6_6400 pg47_orbB_6_6464
private lemma pg47_orbB_6_6528 : checkOrbSlice 2 32 14 33587233 2 cov47 6 6528 = true := by decide
private lemma pg47_orbB_6_6592 : checkOrbSlice 2 32 14 33587233 2 cov47 6 6592 = true := by decide
private lemma pg47_orbB_7_6528 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 6528 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 6528 pg47_orbB_6_6528 pg47_orbB_6_6592
private lemma pg47_orbB_8_6400 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 6400 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 6400 pg47_orbB_7_6400 pg47_orbB_7_6528
private lemma pg47_orbB_9_6144 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 6144 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 6144 pg47_orbB_8_6144 pg47_orbB_8_6400
private lemma pg47_orbB_6_6656 : checkOrbSlice 2 32 14 33587233 2 cov47 6 6656 = true := by decide
private lemma pg47_orbB_6_6720 : checkOrbSlice 2 32 14 33587233 2 cov47 6 6720 = true := by decide
private lemma pg47_orbB_7_6656 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 6656 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 6656 pg47_orbB_6_6656 pg47_orbB_6_6720
private lemma pg47_orbB_6_6784 : checkOrbSlice 2 32 14 33587233 2 cov47 6 6784 = true := by decide
private lemma pg47_orbB_6_6848 : checkOrbSlice 2 32 14 33587233 2 cov47 6 6848 = true := by decide
private lemma pg47_orbB_7_6784 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 6784 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 6784 pg47_orbB_6_6784 pg47_orbB_6_6848
private lemma pg47_orbB_8_6656 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 6656 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 6656 pg47_orbB_7_6656 pg47_orbB_7_6784
private lemma pg47_orbB_6_6912 : checkOrbSlice 2 32 14 33587233 2 cov47 6 6912 = true := by decide
private lemma pg47_orbB_6_6976 : checkOrbSlice 2 32 14 33587233 2 cov47 6 6976 = true := by decide
private lemma pg47_orbB_7_6912 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 6912 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 6912 pg47_orbB_6_6912 pg47_orbB_6_6976
private lemma pg47_orbB_6_7040 : checkOrbSlice 2 32 14 33587233 2 cov47 6 7040 = true := by decide
private lemma pg47_orbB_6_7104 : checkOrbSlice 2 32 14 33587233 2 cov47 6 7104 = true := by decide
private lemma pg47_orbB_7_7040 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 7040 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 7040 pg47_orbB_6_7040 pg47_orbB_6_7104
private lemma pg47_orbB_8_6912 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 6912 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 6912 pg47_orbB_7_6912 pg47_orbB_7_7040
private lemma pg47_orbB_9_6656 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 6656 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 6656 pg47_orbB_8_6656 pg47_orbB_8_6912
private lemma pg47_orbB_10_6144 :
    checkOrbSlice 2 32 14 33587233 2 cov47 10 6144 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 9 6144 pg47_orbB_9_6144 pg47_orbB_9_6656
private lemma pg47_orbB_6_7168 : checkOrbSlice 2 32 14 33587233 2 cov47 6 7168 = true := by decide
private lemma pg47_orbB_6_7232 : checkOrbSlice 2 32 14 33587233 2 cov47 6 7232 = true := by decide
private lemma pg47_orbB_7_7168 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 7168 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 7168 pg47_orbB_6_7168 pg47_orbB_6_7232
private lemma pg47_orbB_6_7296 : checkOrbSlice 2 32 14 33587233 2 cov47 6 7296 = true := by decide
private lemma pg47_orbB_6_7360 : checkOrbSlice 2 32 14 33587233 2 cov47 6 7360 = true := by decide
private lemma pg47_orbB_7_7296 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 7296 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 7296 pg47_orbB_6_7296 pg47_orbB_6_7360
private lemma pg47_orbB_8_7168 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 7168 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 7168 pg47_orbB_7_7168 pg47_orbB_7_7296
private lemma pg47_orbB_6_7424 : checkOrbSlice 2 32 14 33587233 2 cov47 6 7424 = true := by decide
private lemma pg47_orbB_6_7488 : checkOrbSlice 2 32 14 33587233 2 cov47 6 7488 = true := by decide
private lemma pg47_orbB_7_7424 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 7424 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 7424 pg47_orbB_6_7424 pg47_orbB_6_7488
private lemma pg47_orbB_6_7552 : checkOrbSlice 2 32 14 33587233 2 cov47 6 7552 = true := by decide
private lemma pg47_orbB_6_7616 : checkOrbSlice 2 32 14 33587233 2 cov47 6 7616 = true := by decide
private lemma pg47_orbB_7_7552 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 7552 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 7552 pg47_orbB_6_7552 pg47_orbB_6_7616
private lemma pg47_orbB_8_7424 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 7424 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 7424 pg47_orbB_7_7424 pg47_orbB_7_7552
private lemma pg47_orbB_9_7168 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 7168 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 7168 pg47_orbB_8_7168 pg47_orbB_8_7424
private lemma pg47_orbB_6_7680 : checkOrbSlice 2 32 14 33587233 2 cov47 6 7680 = true := by decide
private lemma pg47_orbB_6_7744 : checkOrbSlice 2 32 14 33587233 2 cov47 6 7744 = true := by decide
private lemma pg47_orbB_7_7680 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 7680 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 7680 pg47_orbB_6_7680 pg47_orbB_6_7744
private lemma pg47_orbB_6_7808 : checkOrbSlice 2 32 14 33587233 2 cov47 6 7808 = true := by decide
private lemma pg47_orbB_6_7872 : checkOrbSlice 2 32 14 33587233 2 cov47 6 7872 = true := by decide
private lemma pg47_orbB_7_7808 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 7808 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 7808 pg47_orbB_6_7808 pg47_orbB_6_7872
private lemma pg47_orbB_8_7680 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 7680 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 7680 pg47_orbB_7_7680 pg47_orbB_7_7808
private lemma pg47_orbB_6_7936 : checkOrbSlice 2 32 14 33587233 2 cov47 6 7936 = true := by decide
private lemma pg47_orbB_6_8000 : checkOrbSlice 2 32 14 33587233 2 cov47 6 8000 = true := by decide
private lemma pg47_orbB_7_7936 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 7936 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 7936 pg47_orbB_6_7936 pg47_orbB_6_8000
private lemma pg47_orbB_6_8064 : checkOrbSlice 2 32 14 33587233 2 cov47 6 8064 = true := by decide
private lemma pg47_orbB_6_8128 : checkOrbSlice 2 32 14 33587233 2 cov47 6 8128 = true := by decide
private lemma pg47_orbB_7_8064 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 8064 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 8064 pg47_orbB_6_8064 pg47_orbB_6_8128
private lemma pg47_orbB_8_7936 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 7936 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 7936 pg47_orbB_7_7936 pg47_orbB_7_8064
private lemma pg47_orbB_9_7680 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 7680 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 7680 pg47_orbB_8_7680 pg47_orbB_8_7936
private lemma pg47_orbB_10_7168 :
    checkOrbSlice 2 32 14 33587233 2 cov47 10 7168 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 9 7168 pg47_orbB_9_7168 pg47_orbB_9_7680
private lemma pg47_orbB_11_6144 :
    checkOrbSlice 2 32 14 33587233 2 cov47 11 6144 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 10 6144 pg47_orbB_10_6144 pg47_orbB_10_7168
/-- Orbit-covering slice `[ 4096, 8192 )` for `(q, r) = (4, 7)`. -/
theorem pg47_orbB :
    checkOrbSlice 2 32 14 33587233 2 cov47 12 4096 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 11 4096 pg47_orbB_11_4096 pg47_orbB_11_6144

end Papers.arxiv_2403_12860

end
