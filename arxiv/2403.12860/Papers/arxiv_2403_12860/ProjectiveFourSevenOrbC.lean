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
# Orbit-Covering Quarter `C` (`[8192, 12288)`) for `PG(6, F_4)`

Verifies `anyFrobMem` over `[ 8192, 12288 )` against `cov47` for the
`(q, r) = (4, 7)` row of `\label{thm:big-sets-pg}` (`higher-dimensions.tex`, lines 365–395),
formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.12860».pg47_orbC`

## Source correspondence

- `higher-dimensions.tex`, Section 3
  (`\label{thm:big-sets-pg}`, lines 365–395): table row `(4, 7)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_12860

private lemma pg47_orbC_6_8192 : checkOrbSlice 2 32 14 33587233 2 cov47 6 8192 = true := by decide
private lemma pg47_orbC_6_8256 : checkOrbSlice 2 32 14 33587233 2 cov47 6 8256 = true := by decide
private lemma pg47_orbC_7_8192 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 8192 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 8192 pg47_orbC_6_8192 pg47_orbC_6_8256
private lemma pg47_orbC_6_8320 : checkOrbSlice 2 32 14 33587233 2 cov47 6 8320 = true := by decide
private lemma pg47_orbC_6_8384 : checkOrbSlice 2 32 14 33587233 2 cov47 6 8384 = true := by decide
private lemma pg47_orbC_7_8320 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 8320 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 8320 pg47_orbC_6_8320 pg47_orbC_6_8384
private lemma pg47_orbC_8_8192 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 8192 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 8192 pg47_orbC_7_8192 pg47_orbC_7_8320
private lemma pg47_orbC_6_8448 : checkOrbSlice 2 32 14 33587233 2 cov47 6 8448 = true := by decide
private lemma pg47_orbC_6_8512 : checkOrbSlice 2 32 14 33587233 2 cov47 6 8512 = true := by decide
private lemma pg47_orbC_7_8448 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 8448 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 8448 pg47_orbC_6_8448 pg47_orbC_6_8512
private lemma pg47_orbC_6_8576 : checkOrbSlice 2 32 14 33587233 2 cov47 6 8576 = true := by decide
private lemma pg47_orbC_6_8640 : checkOrbSlice 2 32 14 33587233 2 cov47 6 8640 = true := by decide
private lemma pg47_orbC_7_8576 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 8576 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 8576 pg47_orbC_6_8576 pg47_orbC_6_8640
private lemma pg47_orbC_8_8448 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 8448 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 8448 pg47_orbC_7_8448 pg47_orbC_7_8576
private lemma pg47_orbC_9_8192 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 8192 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 8192 pg47_orbC_8_8192 pg47_orbC_8_8448
private lemma pg47_orbC_6_8704 : checkOrbSlice 2 32 14 33587233 2 cov47 6 8704 = true := by decide
private lemma pg47_orbC_6_8768 : checkOrbSlice 2 32 14 33587233 2 cov47 6 8768 = true := by decide
private lemma pg47_orbC_7_8704 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 8704 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 8704 pg47_orbC_6_8704 pg47_orbC_6_8768
private lemma pg47_orbC_6_8832 : checkOrbSlice 2 32 14 33587233 2 cov47 6 8832 = true := by decide
private lemma pg47_orbC_6_8896 : checkOrbSlice 2 32 14 33587233 2 cov47 6 8896 = true := by decide
private lemma pg47_orbC_7_8832 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 8832 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 8832 pg47_orbC_6_8832 pg47_orbC_6_8896
private lemma pg47_orbC_8_8704 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 8704 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 8704 pg47_orbC_7_8704 pg47_orbC_7_8832
private lemma pg47_orbC_6_8960 : checkOrbSlice 2 32 14 33587233 2 cov47 6 8960 = true := by decide
private lemma pg47_orbC_6_9024 : checkOrbSlice 2 32 14 33587233 2 cov47 6 9024 = true := by decide
private lemma pg47_orbC_7_8960 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 8960 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 8960 pg47_orbC_6_8960 pg47_orbC_6_9024
private lemma pg47_orbC_6_9088 : checkOrbSlice 2 32 14 33587233 2 cov47 6 9088 = true := by decide
private lemma pg47_orbC_6_9152 : checkOrbSlice 2 32 14 33587233 2 cov47 6 9152 = true := by decide
private lemma pg47_orbC_7_9088 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 9088 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 9088 pg47_orbC_6_9088 pg47_orbC_6_9152
private lemma pg47_orbC_8_8960 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 8960 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 8960 pg47_orbC_7_8960 pg47_orbC_7_9088
private lemma pg47_orbC_9_8704 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 8704 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 8704 pg47_orbC_8_8704 pg47_orbC_8_8960
private lemma pg47_orbC_10_8192 :
    checkOrbSlice 2 32 14 33587233 2 cov47 10 8192 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 9 8192 pg47_orbC_9_8192 pg47_orbC_9_8704
private lemma pg47_orbC_6_9216 : checkOrbSlice 2 32 14 33587233 2 cov47 6 9216 = true := by decide
private lemma pg47_orbC_6_9280 : checkOrbSlice 2 32 14 33587233 2 cov47 6 9280 = true := by decide
private lemma pg47_orbC_7_9216 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 9216 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 9216 pg47_orbC_6_9216 pg47_orbC_6_9280
private lemma pg47_orbC_6_9344 : checkOrbSlice 2 32 14 33587233 2 cov47 6 9344 = true := by decide
private lemma pg47_orbC_6_9408 : checkOrbSlice 2 32 14 33587233 2 cov47 6 9408 = true := by decide
private lemma pg47_orbC_7_9344 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 9344 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 9344 pg47_orbC_6_9344 pg47_orbC_6_9408
private lemma pg47_orbC_8_9216 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 9216 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 9216 pg47_orbC_7_9216 pg47_orbC_7_9344
private lemma pg47_orbC_6_9472 : checkOrbSlice 2 32 14 33587233 2 cov47 6 9472 = true := by decide
private lemma pg47_orbC_6_9536 : checkOrbSlice 2 32 14 33587233 2 cov47 6 9536 = true := by decide
private lemma pg47_orbC_7_9472 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 9472 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 9472 pg47_orbC_6_9472 pg47_orbC_6_9536
private lemma pg47_orbC_6_9600 : checkOrbSlice 2 32 14 33587233 2 cov47 6 9600 = true := by decide
private lemma pg47_orbC_6_9664 : checkOrbSlice 2 32 14 33587233 2 cov47 6 9664 = true := by decide
private lemma pg47_orbC_7_9600 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 9600 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 9600 pg47_orbC_6_9600 pg47_orbC_6_9664
private lemma pg47_orbC_8_9472 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 9472 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 9472 pg47_orbC_7_9472 pg47_orbC_7_9600
private lemma pg47_orbC_9_9216 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 9216 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 9216 pg47_orbC_8_9216 pg47_orbC_8_9472
private lemma pg47_orbC_6_9728 : checkOrbSlice 2 32 14 33587233 2 cov47 6 9728 = true := by decide
private lemma pg47_orbC_6_9792 : checkOrbSlice 2 32 14 33587233 2 cov47 6 9792 = true := by decide
private lemma pg47_orbC_7_9728 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 9728 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 9728 pg47_orbC_6_9728 pg47_orbC_6_9792
private lemma pg47_orbC_6_9856 : checkOrbSlice 2 32 14 33587233 2 cov47 6 9856 = true := by decide
private lemma pg47_orbC_6_9920 : checkOrbSlice 2 32 14 33587233 2 cov47 6 9920 = true := by decide
private lemma pg47_orbC_7_9856 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 9856 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 9856 pg47_orbC_6_9856 pg47_orbC_6_9920
private lemma pg47_orbC_8_9728 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 9728 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 9728 pg47_orbC_7_9728 pg47_orbC_7_9856
private lemma pg47_orbC_6_9984 : checkOrbSlice 2 32 14 33587233 2 cov47 6 9984 = true := by decide
private lemma pg47_orbC_6_10048 : checkOrbSlice 2 32 14 33587233 2 cov47 6 10048 = true := by decide
private lemma pg47_orbC_7_9984 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 9984 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 9984 pg47_orbC_6_9984 pg47_orbC_6_10048
private lemma pg47_orbC_6_10112 : checkOrbSlice 2 32 14 33587233 2 cov47 6 10112 = true := by decide
private lemma pg47_orbC_6_10176 : checkOrbSlice 2 32 14 33587233 2 cov47 6 10176 = true := by decide
private lemma pg47_orbC_7_10112 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 10112 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 10112 pg47_orbC_6_10112 pg47_orbC_6_10176
private lemma pg47_orbC_8_9984 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 9984 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 9984 pg47_orbC_7_9984 pg47_orbC_7_10112
private lemma pg47_orbC_9_9728 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 9728 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 9728 pg47_orbC_8_9728 pg47_orbC_8_9984
private lemma pg47_orbC_10_9216 :
    checkOrbSlice 2 32 14 33587233 2 cov47 10 9216 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 9 9216 pg47_orbC_9_9216 pg47_orbC_9_9728
private lemma pg47_orbC_11_8192 :
    checkOrbSlice 2 32 14 33587233 2 cov47 11 8192 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 10 8192 pg47_orbC_10_8192 pg47_orbC_10_9216
private lemma pg47_orbC_6_10240 : checkOrbSlice 2 32 14 33587233 2 cov47 6 10240 = true := by decide
private lemma pg47_orbC_6_10304 : checkOrbSlice 2 32 14 33587233 2 cov47 6 10304 = true := by decide
private lemma pg47_orbC_7_10240 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 10240 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 10240 pg47_orbC_6_10240 pg47_orbC_6_10304
private lemma pg47_orbC_6_10368 : checkOrbSlice 2 32 14 33587233 2 cov47 6 10368 = true := by decide
private lemma pg47_orbC_6_10432 : checkOrbSlice 2 32 14 33587233 2 cov47 6 10432 = true := by decide
private lemma pg47_orbC_7_10368 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 10368 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 10368 pg47_orbC_6_10368 pg47_orbC_6_10432
private lemma pg47_orbC_8_10240 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 10240 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 10240 pg47_orbC_7_10240 pg47_orbC_7_10368
private lemma pg47_orbC_6_10496 : checkOrbSlice 2 32 14 33587233 2 cov47 6 10496 = true := by decide
private lemma pg47_orbC_6_10560 : checkOrbSlice 2 32 14 33587233 2 cov47 6 10560 = true := by decide
private lemma pg47_orbC_7_10496 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 10496 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 10496 pg47_orbC_6_10496 pg47_orbC_6_10560
private lemma pg47_orbC_6_10624 : checkOrbSlice 2 32 14 33587233 2 cov47 6 10624 = true := by decide
private lemma pg47_orbC_6_10688 : checkOrbSlice 2 32 14 33587233 2 cov47 6 10688 = true := by decide
private lemma pg47_orbC_7_10624 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 10624 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 10624 pg47_orbC_6_10624 pg47_orbC_6_10688
private lemma pg47_orbC_8_10496 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 10496 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 10496 pg47_orbC_7_10496 pg47_orbC_7_10624
private lemma pg47_orbC_9_10240 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 10240 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 10240 pg47_orbC_8_10240 pg47_orbC_8_10496
private lemma pg47_orbC_6_10752 : checkOrbSlice 2 32 14 33587233 2 cov47 6 10752 = true := by decide
private lemma pg47_orbC_6_10816 : checkOrbSlice 2 32 14 33587233 2 cov47 6 10816 = true := by decide
private lemma pg47_orbC_7_10752 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 10752 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 10752 pg47_orbC_6_10752 pg47_orbC_6_10816
private lemma pg47_orbC_6_10880 : checkOrbSlice 2 32 14 33587233 2 cov47 6 10880 = true := by decide
private lemma pg47_orbC_6_10944 : checkOrbSlice 2 32 14 33587233 2 cov47 6 10944 = true := by decide
private lemma pg47_orbC_7_10880 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 10880 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 10880 pg47_orbC_6_10880 pg47_orbC_6_10944
private lemma pg47_orbC_8_10752 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 10752 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 10752 pg47_orbC_7_10752 pg47_orbC_7_10880
private lemma pg47_orbC_6_11008 : checkOrbSlice 2 32 14 33587233 2 cov47 6 11008 = true := by decide
private lemma pg47_orbC_6_11072 : checkOrbSlice 2 32 14 33587233 2 cov47 6 11072 = true := by decide
private lemma pg47_orbC_7_11008 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 11008 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 11008 pg47_orbC_6_11008 pg47_orbC_6_11072
private lemma pg47_orbC_6_11136 : checkOrbSlice 2 32 14 33587233 2 cov47 6 11136 = true := by decide
private lemma pg47_orbC_6_11200 : checkOrbSlice 2 32 14 33587233 2 cov47 6 11200 = true := by decide
private lemma pg47_orbC_7_11136 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 11136 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 11136 pg47_orbC_6_11136 pg47_orbC_6_11200
private lemma pg47_orbC_8_11008 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 11008 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 11008 pg47_orbC_7_11008 pg47_orbC_7_11136
private lemma pg47_orbC_9_10752 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 10752 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 10752 pg47_orbC_8_10752 pg47_orbC_8_11008
private lemma pg47_orbC_10_10240 :
    checkOrbSlice 2 32 14 33587233 2 cov47 10 10240 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 9 10240 pg47_orbC_9_10240 pg47_orbC_9_10752
private lemma pg47_orbC_6_11264 : checkOrbSlice 2 32 14 33587233 2 cov47 6 11264 = true := by decide
private lemma pg47_orbC_6_11328 : checkOrbSlice 2 32 14 33587233 2 cov47 6 11328 = true := by decide
private lemma pg47_orbC_7_11264 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 11264 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 11264 pg47_orbC_6_11264 pg47_orbC_6_11328
private lemma pg47_orbC_6_11392 : checkOrbSlice 2 32 14 33587233 2 cov47 6 11392 = true := by decide
private lemma pg47_orbC_6_11456 : checkOrbSlice 2 32 14 33587233 2 cov47 6 11456 = true := by decide
private lemma pg47_orbC_7_11392 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 11392 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 11392 pg47_orbC_6_11392 pg47_orbC_6_11456
private lemma pg47_orbC_8_11264 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 11264 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 11264 pg47_orbC_7_11264 pg47_orbC_7_11392
private lemma pg47_orbC_6_11520 : checkOrbSlice 2 32 14 33587233 2 cov47 6 11520 = true := by decide
private lemma pg47_orbC_6_11584 : checkOrbSlice 2 32 14 33587233 2 cov47 6 11584 = true := by decide
private lemma pg47_orbC_7_11520 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 11520 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 11520 pg47_orbC_6_11520 pg47_orbC_6_11584
private lemma pg47_orbC_6_11648 : checkOrbSlice 2 32 14 33587233 2 cov47 6 11648 = true := by decide
private lemma pg47_orbC_6_11712 : checkOrbSlice 2 32 14 33587233 2 cov47 6 11712 = true := by decide
private lemma pg47_orbC_7_11648 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 11648 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 11648 pg47_orbC_6_11648 pg47_orbC_6_11712
private lemma pg47_orbC_8_11520 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 11520 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 11520 pg47_orbC_7_11520 pg47_orbC_7_11648
private lemma pg47_orbC_9_11264 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 11264 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 11264 pg47_orbC_8_11264 pg47_orbC_8_11520
private lemma pg47_orbC_6_11776 : checkOrbSlice 2 32 14 33587233 2 cov47 6 11776 = true := by decide
private lemma pg47_orbC_6_11840 : checkOrbSlice 2 32 14 33587233 2 cov47 6 11840 = true := by decide
private lemma pg47_orbC_7_11776 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 11776 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 11776 pg47_orbC_6_11776 pg47_orbC_6_11840
private lemma pg47_orbC_6_11904 : checkOrbSlice 2 32 14 33587233 2 cov47 6 11904 = true := by decide
private lemma pg47_orbC_6_11968 : checkOrbSlice 2 32 14 33587233 2 cov47 6 11968 = true := by decide
private lemma pg47_orbC_7_11904 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 11904 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 11904 pg47_orbC_6_11904 pg47_orbC_6_11968
private lemma pg47_orbC_8_11776 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 11776 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 11776 pg47_orbC_7_11776 pg47_orbC_7_11904
private lemma pg47_orbC_6_12032 : checkOrbSlice 2 32 14 33587233 2 cov47 6 12032 = true := by decide
private lemma pg47_orbC_6_12096 : checkOrbSlice 2 32 14 33587233 2 cov47 6 12096 = true := by decide
private lemma pg47_orbC_7_12032 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 12032 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 12032 pg47_orbC_6_12032 pg47_orbC_6_12096
private lemma pg47_orbC_6_12160 : checkOrbSlice 2 32 14 33587233 2 cov47 6 12160 = true := by decide
private lemma pg47_orbC_6_12224 : checkOrbSlice 2 32 14 33587233 2 cov47 6 12224 = true := by decide
private lemma pg47_orbC_7_12160 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 12160 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 12160 pg47_orbC_6_12160 pg47_orbC_6_12224
private lemma pg47_orbC_8_12032 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 12032 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 12032 pg47_orbC_7_12032 pg47_orbC_7_12160
private lemma pg47_orbC_9_11776 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 11776 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 11776 pg47_orbC_8_11776 pg47_orbC_8_12032
private lemma pg47_orbC_10_11264 :
    checkOrbSlice 2 32 14 33587233 2 cov47 10 11264 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 9 11264 pg47_orbC_9_11264 pg47_orbC_9_11776
private lemma pg47_orbC_11_10240 :
    checkOrbSlice 2 32 14 33587233 2 cov47 11 10240 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 10 10240 pg47_orbC_10_10240 pg47_orbC_10_11264
/-- Orbit-covering slice `[ 8192, 12288 )` for `(q, r) = (4, 7)`. -/
theorem pg47_orbC :
    checkOrbSlice 2 32 14 33587233 2 cov47 12 8192 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 11 8192 pg47_orbC_11_8192 pg47_orbC_11_10240

end Papers.arxiv_2403_12860

end
