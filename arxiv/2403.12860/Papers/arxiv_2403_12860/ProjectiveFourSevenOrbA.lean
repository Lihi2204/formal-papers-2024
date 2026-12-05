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
# Orbit-Covering Quarter `A` (`[0, 4096)`) for `PG(6, F_4)`

Verifies `anyFrobMem` over `[ 0, 4096 )` against `cov47` for the
`(q, r) = (4, 7)` row of `\label{thm:big-sets-pg}` (`higher-dimensions.tex`, lines 365–395),
formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.12860».pg47_orbA`

## Source correspondence

- `higher-dimensions.tex`, Section 3
  (`\label{thm:big-sets-pg}`, lines 365–395): table row `(4, 7)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_12860

private lemma pg47_orbA_6_0 : checkOrbSlice 2 32 14 33587233 2 cov47 6 0 = true := by decide
private lemma pg47_orbA_6_64 : checkOrbSlice 2 32 14 33587233 2 cov47 6 64 = true := by decide
private lemma pg47_orbA_7_0 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 0 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 0 pg47_orbA_6_0 pg47_orbA_6_64
private lemma pg47_orbA_6_128 : checkOrbSlice 2 32 14 33587233 2 cov47 6 128 = true := by decide
private lemma pg47_orbA_6_192 : checkOrbSlice 2 32 14 33587233 2 cov47 6 192 = true := by decide
private lemma pg47_orbA_7_128 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 128 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 128 pg47_orbA_6_128 pg47_orbA_6_192
private lemma pg47_orbA_8_0 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 0 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 0 pg47_orbA_7_0 pg47_orbA_7_128
private lemma pg47_orbA_6_256 : checkOrbSlice 2 32 14 33587233 2 cov47 6 256 = true := by decide
private lemma pg47_orbA_6_320 : checkOrbSlice 2 32 14 33587233 2 cov47 6 320 = true := by decide
private lemma pg47_orbA_7_256 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 256 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 256 pg47_orbA_6_256 pg47_orbA_6_320
private lemma pg47_orbA_6_384 : checkOrbSlice 2 32 14 33587233 2 cov47 6 384 = true := by decide
private lemma pg47_orbA_6_448 : checkOrbSlice 2 32 14 33587233 2 cov47 6 448 = true := by decide
private lemma pg47_orbA_7_384 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 384 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 384 pg47_orbA_6_384 pg47_orbA_6_448
private lemma pg47_orbA_8_256 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 256 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 256 pg47_orbA_7_256 pg47_orbA_7_384
private lemma pg47_orbA_9_0 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 0 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 0 pg47_orbA_8_0 pg47_orbA_8_256
private lemma pg47_orbA_6_512 : checkOrbSlice 2 32 14 33587233 2 cov47 6 512 = true := by decide
private lemma pg47_orbA_6_576 : checkOrbSlice 2 32 14 33587233 2 cov47 6 576 = true := by decide
private lemma pg47_orbA_7_512 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 512 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 512 pg47_orbA_6_512 pg47_orbA_6_576
private lemma pg47_orbA_6_640 : checkOrbSlice 2 32 14 33587233 2 cov47 6 640 = true := by decide
private lemma pg47_orbA_6_704 : checkOrbSlice 2 32 14 33587233 2 cov47 6 704 = true := by decide
private lemma pg47_orbA_7_640 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 640 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 640 pg47_orbA_6_640 pg47_orbA_6_704
private lemma pg47_orbA_8_512 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 512 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 512 pg47_orbA_7_512 pg47_orbA_7_640
private lemma pg47_orbA_6_768 : checkOrbSlice 2 32 14 33587233 2 cov47 6 768 = true := by decide
private lemma pg47_orbA_6_832 : checkOrbSlice 2 32 14 33587233 2 cov47 6 832 = true := by decide
private lemma pg47_orbA_7_768 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 768 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 768 pg47_orbA_6_768 pg47_orbA_6_832
private lemma pg47_orbA_6_896 : checkOrbSlice 2 32 14 33587233 2 cov47 6 896 = true := by decide
private lemma pg47_orbA_6_960 : checkOrbSlice 2 32 14 33587233 2 cov47 6 960 = true := by decide
private lemma pg47_orbA_7_896 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 896 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 896 pg47_orbA_6_896 pg47_orbA_6_960
private lemma pg47_orbA_8_768 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 768 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 768 pg47_orbA_7_768 pg47_orbA_7_896
private lemma pg47_orbA_9_512 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 512 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 512 pg47_orbA_8_512 pg47_orbA_8_768
private lemma pg47_orbA_10_0 :
    checkOrbSlice 2 32 14 33587233 2 cov47 10 0 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 9 0 pg47_orbA_9_0 pg47_orbA_9_512
private lemma pg47_orbA_6_1024 : checkOrbSlice 2 32 14 33587233 2 cov47 6 1024 = true := by decide
private lemma pg47_orbA_6_1088 : checkOrbSlice 2 32 14 33587233 2 cov47 6 1088 = true := by decide
private lemma pg47_orbA_7_1024 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 1024 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 1024 pg47_orbA_6_1024 pg47_orbA_6_1088
private lemma pg47_orbA_6_1152 : checkOrbSlice 2 32 14 33587233 2 cov47 6 1152 = true := by decide
private lemma pg47_orbA_6_1216 : checkOrbSlice 2 32 14 33587233 2 cov47 6 1216 = true := by decide
private lemma pg47_orbA_7_1152 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 1152 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 1152 pg47_orbA_6_1152 pg47_orbA_6_1216
private lemma pg47_orbA_8_1024 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 1024 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 1024 pg47_orbA_7_1024 pg47_orbA_7_1152
private lemma pg47_orbA_6_1280 : checkOrbSlice 2 32 14 33587233 2 cov47 6 1280 = true := by decide
private lemma pg47_orbA_6_1344 : checkOrbSlice 2 32 14 33587233 2 cov47 6 1344 = true := by decide
private lemma pg47_orbA_7_1280 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 1280 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 1280 pg47_orbA_6_1280 pg47_orbA_6_1344
private lemma pg47_orbA_6_1408 : checkOrbSlice 2 32 14 33587233 2 cov47 6 1408 = true := by decide
private lemma pg47_orbA_6_1472 : checkOrbSlice 2 32 14 33587233 2 cov47 6 1472 = true := by decide
private lemma pg47_orbA_7_1408 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 1408 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 1408 pg47_orbA_6_1408 pg47_orbA_6_1472
private lemma pg47_orbA_8_1280 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 1280 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 1280 pg47_orbA_7_1280 pg47_orbA_7_1408
private lemma pg47_orbA_9_1024 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 1024 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 1024 pg47_orbA_8_1024 pg47_orbA_8_1280
private lemma pg47_orbA_6_1536 : checkOrbSlice 2 32 14 33587233 2 cov47 6 1536 = true := by decide
private lemma pg47_orbA_6_1600 : checkOrbSlice 2 32 14 33587233 2 cov47 6 1600 = true := by decide
private lemma pg47_orbA_7_1536 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 1536 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 1536 pg47_orbA_6_1536 pg47_orbA_6_1600
private lemma pg47_orbA_6_1664 : checkOrbSlice 2 32 14 33587233 2 cov47 6 1664 = true := by decide
private lemma pg47_orbA_6_1728 : checkOrbSlice 2 32 14 33587233 2 cov47 6 1728 = true := by decide
private lemma pg47_orbA_7_1664 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 1664 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 1664 pg47_orbA_6_1664 pg47_orbA_6_1728
private lemma pg47_orbA_8_1536 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 1536 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 1536 pg47_orbA_7_1536 pg47_orbA_7_1664
private lemma pg47_orbA_6_1792 : checkOrbSlice 2 32 14 33587233 2 cov47 6 1792 = true := by decide
private lemma pg47_orbA_6_1856 : checkOrbSlice 2 32 14 33587233 2 cov47 6 1856 = true := by decide
private lemma pg47_orbA_7_1792 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 1792 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 1792 pg47_orbA_6_1792 pg47_orbA_6_1856
private lemma pg47_orbA_6_1920 : checkOrbSlice 2 32 14 33587233 2 cov47 6 1920 = true := by decide
private lemma pg47_orbA_6_1984 : checkOrbSlice 2 32 14 33587233 2 cov47 6 1984 = true := by decide
private lemma pg47_orbA_7_1920 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 1920 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 1920 pg47_orbA_6_1920 pg47_orbA_6_1984
private lemma pg47_orbA_8_1792 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 1792 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 1792 pg47_orbA_7_1792 pg47_orbA_7_1920
private lemma pg47_orbA_9_1536 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 1536 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 1536 pg47_orbA_8_1536 pg47_orbA_8_1792
private lemma pg47_orbA_10_1024 :
    checkOrbSlice 2 32 14 33587233 2 cov47 10 1024 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 9 1024 pg47_orbA_9_1024 pg47_orbA_9_1536
private lemma pg47_orbA_11_0 :
    checkOrbSlice 2 32 14 33587233 2 cov47 11 0 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 10 0 pg47_orbA_10_0 pg47_orbA_10_1024
private lemma pg47_orbA_6_2048 : checkOrbSlice 2 32 14 33587233 2 cov47 6 2048 = true := by decide
private lemma pg47_orbA_6_2112 : checkOrbSlice 2 32 14 33587233 2 cov47 6 2112 = true := by decide
private lemma pg47_orbA_7_2048 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 2048 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 2048 pg47_orbA_6_2048 pg47_orbA_6_2112
private lemma pg47_orbA_6_2176 : checkOrbSlice 2 32 14 33587233 2 cov47 6 2176 = true := by decide
private lemma pg47_orbA_6_2240 : checkOrbSlice 2 32 14 33587233 2 cov47 6 2240 = true := by decide
private lemma pg47_orbA_7_2176 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 2176 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 2176 pg47_orbA_6_2176 pg47_orbA_6_2240
private lemma pg47_orbA_8_2048 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 2048 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 2048 pg47_orbA_7_2048 pg47_orbA_7_2176
private lemma pg47_orbA_6_2304 : checkOrbSlice 2 32 14 33587233 2 cov47 6 2304 = true := by decide
private lemma pg47_orbA_6_2368 : checkOrbSlice 2 32 14 33587233 2 cov47 6 2368 = true := by decide
private lemma pg47_orbA_7_2304 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 2304 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 2304 pg47_orbA_6_2304 pg47_orbA_6_2368
private lemma pg47_orbA_6_2432 : checkOrbSlice 2 32 14 33587233 2 cov47 6 2432 = true := by decide
private lemma pg47_orbA_6_2496 : checkOrbSlice 2 32 14 33587233 2 cov47 6 2496 = true := by decide
private lemma pg47_orbA_7_2432 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 2432 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 2432 pg47_orbA_6_2432 pg47_orbA_6_2496
private lemma pg47_orbA_8_2304 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 2304 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 2304 pg47_orbA_7_2304 pg47_orbA_7_2432
private lemma pg47_orbA_9_2048 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 2048 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 2048 pg47_orbA_8_2048 pg47_orbA_8_2304
private lemma pg47_orbA_6_2560 : checkOrbSlice 2 32 14 33587233 2 cov47 6 2560 = true := by decide
private lemma pg47_orbA_6_2624 : checkOrbSlice 2 32 14 33587233 2 cov47 6 2624 = true := by decide
private lemma pg47_orbA_7_2560 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 2560 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 2560 pg47_orbA_6_2560 pg47_orbA_6_2624
private lemma pg47_orbA_6_2688 : checkOrbSlice 2 32 14 33587233 2 cov47 6 2688 = true := by decide
private lemma pg47_orbA_6_2752 : checkOrbSlice 2 32 14 33587233 2 cov47 6 2752 = true := by decide
private lemma pg47_orbA_7_2688 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 2688 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 2688 pg47_orbA_6_2688 pg47_orbA_6_2752
private lemma pg47_orbA_8_2560 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 2560 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 2560 pg47_orbA_7_2560 pg47_orbA_7_2688
private lemma pg47_orbA_6_2816 : checkOrbSlice 2 32 14 33587233 2 cov47 6 2816 = true := by decide
private lemma pg47_orbA_6_2880 : checkOrbSlice 2 32 14 33587233 2 cov47 6 2880 = true := by decide
private lemma pg47_orbA_7_2816 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 2816 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 2816 pg47_orbA_6_2816 pg47_orbA_6_2880
private lemma pg47_orbA_6_2944 : checkOrbSlice 2 32 14 33587233 2 cov47 6 2944 = true := by decide
private lemma pg47_orbA_6_3008 : checkOrbSlice 2 32 14 33587233 2 cov47 6 3008 = true := by decide
private lemma pg47_orbA_7_2944 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 2944 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 2944 pg47_orbA_6_2944 pg47_orbA_6_3008
private lemma pg47_orbA_8_2816 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 2816 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 2816 pg47_orbA_7_2816 pg47_orbA_7_2944
private lemma pg47_orbA_9_2560 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 2560 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 2560 pg47_orbA_8_2560 pg47_orbA_8_2816
private lemma pg47_orbA_10_2048 :
    checkOrbSlice 2 32 14 33587233 2 cov47 10 2048 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 9 2048 pg47_orbA_9_2048 pg47_orbA_9_2560
private lemma pg47_orbA_6_3072 : checkOrbSlice 2 32 14 33587233 2 cov47 6 3072 = true := by decide
private lemma pg47_orbA_6_3136 : checkOrbSlice 2 32 14 33587233 2 cov47 6 3136 = true := by decide
private lemma pg47_orbA_7_3072 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 3072 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 3072 pg47_orbA_6_3072 pg47_orbA_6_3136
private lemma pg47_orbA_6_3200 : checkOrbSlice 2 32 14 33587233 2 cov47 6 3200 = true := by decide
private lemma pg47_orbA_6_3264 : checkOrbSlice 2 32 14 33587233 2 cov47 6 3264 = true := by decide
private lemma pg47_orbA_7_3200 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 3200 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 3200 pg47_orbA_6_3200 pg47_orbA_6_3264
private lemma pg47_orbA_8_3072 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 3072 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 3072 pg47_orbA_7_3072 pg47_orbA_7_3200
private lemma pg47_orbA_6_3328 : checkOrbSlice 2 32 14 33587233 2 cov47 6 3328 = true := by decide
private lemma pg47_orbA_6_3392 : checkOrbSlice 2 32 14 33587233 2 cov47 6 3392 = true := by decide
private lemma pg47_orbA_7_3328 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 3328 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 3328 pg47_orbA_6_3328 pg47_orbA_6_3392
private lemma pg47_orbA_6_3456 : checkOrbSlice 2 32 14 33587233 2 cov47 6 3456 = true := by decide
private lemma pg47_orbA_6_3520 : checkOrbSlice 2 32 14 33587233 2 cov47 6 3520 = true := by decide
private lemma pg47_orbA_7_3456 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 3456 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 3456 pg47_orbA_6_3456 pg47_orbA_6_3520
private lemma pg47_orbA_8_3328 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 3328 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 3328 pg47_orbA_7_3328 pg47_orbA_7_3456
private lemma pg47_orbA_9_3072 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 3072 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 3072 pg47_orbA_8_3072 pg47_orbA_8_3328
private lemma pg47_orbA_6_3584 : checkOrbSlice 2 32 14 33587233 2 cov47 6 3584 = true := by decide
private lemma pg47_orbA_6_3648 : checkOrbSlice 2 32 14 33587233 2 cov47 6 3648 = true := by decide
private lemma pg47_orbA_7_3584 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 3584 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 3584 pg47_orbA_6_3584 pg47_orbA_6_3648
private lemma pg47_orbA_6_3712 : checkOrbSlice 2 32 14 33587233 2 cov47 6 3712 = true := by decide
private lemma pg47_orbA_6_3776 : checkOrbSlice 2 32 14 33587233 2 cov47 6 3776 = true := by decide
private lemma pg47_orbA_7_3712 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 3712 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 3712 pg47_orbA_6_3712 pg47_orbA_6_3776
private lemma pg47_orbA_8_3584 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 3584 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 3584 pg47_orbA_7_3584 pg47_orbA_7_3712
private lemma pg47_orbA_6_3840 : checkOrbSlice 2 32 14 33587233 2 cov47 6 3840 = true := by decide
private lemma pg47_orbA_6_3904 : checkOrbSlice 2 32 14 33587233 2 cov47 6 3904 = true := by decide
private lemma pg47_orbA_7_3840 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 3840 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 3840 pg47_orbA_6_3840 pg47_orbA_6_3904
private lemma pg47_orbA_6_3968 : checkOrbSlice 2 32 14 33587233 2 cov47 6 3968 = true := by decide
private lemma pg47_orbA_6_4032 : checkOrbSlice 2 32 14 33587233 2 cov47 6 4032 = true := by decide
private lemma pg47_orbA_7_3968 :
    checkOrbSlice 2 32 14 33587233 2 cov47 7 3968 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 6 3968 pg47_orbA_6_3968 pg47_orbA_6_4032
private lemma pg47_orbA_8_3840 :
    checkOrbSlice 2 32 14 33587233 2 cov47 8 3840 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 7 3840 pg47_orbA_7_3840 pg47_orbA_7_3968
private lemma pg47_orbA_9_3584 :
    checkOrbSlice 2 32 14 33587233 2 cov47 9 3584 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 8 3584 pg47_orbA_8_3584 pg47_orbA_8_3840
private lemma pg47_orbA_10_3072 :
    checkOrbSlice 2 32 14 33587233 2 cov47 10 3072 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 9 3072 pg47_orbA_9_3072 pg47_orbA_9_3584
private lemma pg47_orbA_11_2048 :
    checkOrbSlice 2 32 14 33587233 2 cov47 11 2048 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 10 2048 pg47_orbA_10_2048 pg47_orbA_10_3072
/-- Orbit-covering slice `[ 0, 4096 )` for `(q, r) = (4, 7)`. -/
theorem pg47_orbA :
    checkOrbSlice 2 32 14 33587233 2 cov47 12 0 = true :=
  checkOrbSlice_succ 2 32 14 33587233 2 cov47 11 0 pg47_orbA_11_0 pg47_orbA_11_2048

end Papers.arxiv_2403_12860

end
