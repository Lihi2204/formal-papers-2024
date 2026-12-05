module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18075.FESBasisDataSixIdx
public import Papers.arxiv_2403_18075.FESBasisDataSixA
public import Papers.arxiv_2403_18075.FESBasisDataSixEq
public import Papers.arxiv_2403_18075.FESBasisDataSixX
public import Papers.arxiv_2403_18075.FESBasisDataSixU
public import Papers.arxiv_2403_18075.FESBasisDataSixLU

/-!
# Verified FES Certificate and Span Witnesses for Weight 6

Composition coverage, balanced `(L, U)` verification (`fesCertSix`), and FMTV/Conjecture 3.11
integer span witnesses for weight $6$.
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

section WeightSixCertData

private lemma sTree6_cov_pos1_p0 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.pos 1, .pos 1] 4 = true := by
  decide
private lemma sTree6_cov_pos1_n0 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.pos 1, .neg 1] 4 = true := by
  decide
private lemma sTree6_cov_pos1_p1 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.pos 1, .pos 2] 3 = true := by
  decide
private lemma sTree6_cov_pos1_n1 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.pos 1, .neg 2] 3 = true := by
  decide
private lemma sTree6_cov_pos1_p2 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.pos 1, .pos 3] 2 = true := by
  decide
private lemma sTree6_cov_pos1_n2 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.pos 1, .neg 3] 2 = true := by
  decide
private lemma sTree6_cov_pos1_p3 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.pos 1, .pos 4] 1 = true := by
  decide
private lemma sTree6_cov_pos1_n3 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.pos 1, .neg 4] 1 = true := by
  decide
private lemma sTree6_cov_pos1_p4 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.pos 1, .pos 5] 0 = true := by
  decide
private lemma sTree6_cov_pos1_n4 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.pos 1, .neg 5] 0 = true := by
  decide
private lemma sTree6_cov_neg1_p0 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.neg 1, .pos 1] 4 = true := by
  decide
private lemma sTree6_cov_neg1_n0 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.neg 1, .neg 1] 4 = true := by
  decide
private lemma sTree6_cov_neg1_p1 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.neg 1, .pos 2] 3 = true := by
  decide
private lemma sTree6_cov_neg1_n1 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.neg 1, .neg 2] 3 = true := by
  decide
private lemma sTree6_cov_neg1_p2 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.neg 1, .pos 3] 2 = true := by
  decide
private lemma sTree6_cov_neg1_n2 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.neg 1, .neg 3] 2 = true := by
  decide
private lemma sTree6_cov_neg1_p3 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.neg 1, .pos 4] 1 = true := by
  decide
private lemma sTree6_cov_neg1_n3 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.neg 1, .neg 4] 1 = true := by
  decide
private lemma sTree6_cov_neg1_p4 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.neg 1, .pos 5] 0 = true := by
  decide
private lemma sTree6_cov_neg1_n4 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.neg 1, .neg 5] 0 = true := by
  decide
private lemma sTree6_cov_pos1 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.pos 2] 4 = true := by
  decide
private lemma sTree6_cov_neg1 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.neg 2] 4 = true := by
  decide
private lemma sTree6_cov_pos2 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.pos 3] 3 = true := by
  decide
private lemma sTree6_cov_neg2 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.neg 3] 3 = true := by
  decide
private lemma sTree6_cov_pos3 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.pos 4] 2 = true := by
  decide
private lemma sTree6_cov_neg3 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.neg 4] 2 = true := by
  decide
private lemma sTree6_cov_pos4 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.pos 5] 1 = true := by
  decide
private lemma sTree6_cov_neg4 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.neg 5] 1 = true := by
  decide
private lemma sTree6_cov_pos5 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.pos 6] 0 = true := by
  decide
private lemma sTree6_cov_neg5 :
    checkPrefixAll sTree6 cTree6 9 256 486 [.neg 6] 0 = true := by
  decide
lemma sTree6_hcov :
    ∀ s ∈ allSignedLists 6, ∃ j < 486, sTree6.get [] 9 256 j = s := by
  refine forall_mem_allSignedLists_succ _ (fun i hi r hr ↦ ?_) (fun i hi r hr ↦ ?_)
  · have hi6 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases hi6 with rfl | rfl | rfl | rfl | rfl | rfl
    · revert r hr
      refine forall_mem_allSignedLists_succ _
        (fun j hj r' hr' ↦ ?_) (fun j hj r' hr' ↦ ?_)
      · have hj5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        rcases hj5 with rfl | rfl | rfl | rfl | rfl
        · exact checkPrefixAll_sound sTree6_cov_pos1_p0 r' hr'
        · exact checkPrefixAll_sound sTree6_cov_pos1_p1 r' hr'
        · exact checkPrefixAll_sound sTree6_cov_pos1_p2 r' hr'
        · exact checkPrefixAll_sound sTree6_cov_pos1_p3 r' hr'
        · exact checkPrefixAll_sound sTree6_cov_pos1_p4 r' hr'
      · have hj5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        rcases hj5 with rfl | rfl | rfl | rfl | rfl
        · exact checkPrefixAll_sound sTree6_cov_pos1_n0 r' hr'
        · exact checkPrefixAll_sound sTree6_cov_pos1_n1 r' hr'
        · exact checkPrefixAll_sound sTree6_cov_pos1_n2 r' hr'
        · exact checkPrefixAll_sound sTree6_cov_pos1_n3 r' hr'
        · exact checkPrefixAll_sound sTree6_cov_pos1_n4 r' hr'
    · exact checkPrefixAll_sound sTree6_cov_pos1 r hr
    · exact checkPrefixAll_sound sTree6_cov_pos2 r hr
    · exact checkPrefixAll_sound sTree6_cov_pos3 r hr
    · exact checkPrefixAll_sound sTree6_cov_pos4 r hr
    · exact checkPrefixAll_sound sTree6_cov_pos5 r hr
  · have hi6 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases hi6 with rfl | rfl | rfl | rfl | rfl | rfl
    · revert r hr
      refine forall_mem_allSignedLists_succ _
        (fun j hj r' hr' ↦ ?_) (fun j hj r' hr' ↦ ?_)
      · have hj5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        rcases hj5 with rfl | rfl | rfl | rfl | rfl
        · exact checkPrefixAll_sound sTree6_cov_neg1_p0 r' hr'
        · exact checkPrefixAll_sound sTree6_cov_neg1_p1 r' hr'
        · exact checkPrefixAll_sound sTree6_cov_neg1_p2 r' hr'
        · exact checkPrefixAll_sound sTree6_cov_neg1_p3 r' hr'
        · exact checkPrefixAll_sound sTree6_cov_neg1_p4 r' hr'
      · have hj5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        rcases hj5 with rfl | rfl | rfl | rfl | rfl
        · exact checkPrefixAll_sound sTree6_cov_neg1_n0 r' hr'
        · exact checkPrefixAll_sound sTree6_cov_neg1_n1 r' hr'
        · exact checkPrefixAll_sound sTree6_cov_neg1_n2 r' hr'
        · exact checkPrefixAll_sound sTree6_cov_neg1_n3 r' hr'
        · exact checkPrefixAll_sound sTree6_cov_neg1_n4 r' hr'
    · exact checkPrefixAll_sound sTree6_cov_neg1 r hr
    · exact checkPrefixAll_sound sTree6_cov_neg2 r hr
    · exact checkPrefixAll_sound sTree6_cov_neg3 r hr
    · exact checkPrefixAll_sound sTree6_cov_neg4 r hr
    · exact checkPrefixAll_sound sTree6_cov_neg5 r hr
private lemma certSix_hlu_c0 :
    checkRangeChunk 486 32
      (checkLUIdx aTree6 uTree6 rankTree6 pivTree6 luTree6 9 256 486)
      0 = true := by
  decide
private lemma certSix_hlu_c1 :
    checkRangeChunk 486 32
      (checkLUIdx aTree6 uTree6 rankTree6 pivTree6 luTree6 9 256 486)
      32 = true := by
  decide
private lemma certSix_hlu_c2 :
    checkRangeChunk 486 32
      (checkLUIdx aTree6 uTree6 rankTree6 pivTree6 luTree6 9 256 486)
      64 = true := by
  decide
private lemma certSix_hlu_c3 :
    checkRangeChunk 486 32
      (checkLUIdx aTree6 uTree6 rankTree6 pivTree6 luTree6 9 256 486)
      96 = true := by
  decide
private lemma certSix_hlu_c4 :
    checkRangeChunk 486 32
      (checkLUIdx aTree6 uTree6 rankTree6 pivTree6 luTree6 9 256 486)
      128 = true := by
  decide
private lemma certSix_hlu_c5 :
    checkRangeChunk 486 32
      (checkLUIdx aTree6 uTree6 rankTree6 pivTree6 luTree6 9 256 486)
      160 = true := by
  decide
private lemma certSix_hlu_c6 :
    checkRangeChunk 486 32
      (checkLUIdx aTree6 uTree6 rankTree6 pivTree6 luTree6 9 256 486)
      192 = true := by
  decide
private lemma certSix_hlu_c7 :
    checkRangeChunk 486 32
      (checkLUIdx aTree6 uTree6 rankTree6 pivTree6 luTree6 9 256 486)
      224 = true := by
  decide
private lemma certSix_hlu_c8 :
    checkRangeChunk 486 32
      (checkLUIdx aTree6 uTree6 rankTree6 pivTree6 luTree6 9 256 486)
      256 = true := by
  decide
private lemma certSix_hlu_c9 :
    checkRangeChunk 486 32
      (checkLUIdx aTree6 uTree6 rankTree6 pivTree6 luTree6 9 256 486)
      288 = true := by
  decide
private lemma certSix_hlu_c10 :
    checkRangeChunk 486 32
      (checkLUIdx aTree6 uTree6 rankTree6 pivTree6 luTree6 9 256 486)
      320 = true := by
  decide
private lemma certSix_hlu_c11 :
    checkRangeChunk 486 32
      (checkLUIdx aTree6 uTree6 rankTree6 pivTree6 luTree6 9 256 486)
      352 = true := by
  decide
private lemma certSix_hlu_c12 :
    checkRangeChunk 486 32
      (checkLUIdx aTree6 uTree6 rankTree6 pivTree6 luTree6 9 256 486)
      384 = true := by
  decide
private lemma certSix_hlu_c13 :
    checkRangeChunk 486 32
      (checkLUIdx aTree6 uTree6 rankTree6 pivTree6 luTree6 9 256 486)
      416 = true := by
  decide
private lemma certSix_hlu_c14 :
    checkRangeChunk 486 32
      (checkLUIdx aTree6 uTree6 rankTree6 pivTree6 luTree6 9 256 486)
      448 = true := by
  decide
private lemma certSix_hlu_c15 :
    checkRangeChunk 486 32
      (checkLUIdx aTree6 uTree6 rankTree6 pivTree6 luTree6 9 256 486)
      480 = true := by
  decide
/-- Chunked range verification for `certSix_hlu`. -/
lemma certSix_hlu :
    ∀ s < 486, checkLUIdx aTree6 uTree6 rankTree6 pivTree6 luTree6 9 256 486 s = true := by
  refine forall_lt_of_chunks (m := 16) (B := 32) (by omega) ?_
  refine ⟨?_, by simpa using certSix_hlu_c15⟩
  refine ⟨?_, by simpa using certSix_hlu_c14⟩
  refine ⟨?_, by simpa using certSix_hlu_c13⟩
  refine ⟨?_, by simpa using certSix_hlu_c12⟩
  refine ⟨?_, by simpa using certSix_hlu_c11⟩
  refine ⟨?_, by simpa using certSix_hlu_c10⟩
  refine ⟨?_, by simpa using certSix_hlu_c9⟩
  refine ⟨?_, by simpa using certSix_hlu_c8⟩
  refine ⟨?_, by simpa using certSix_hlu_c7⟩
  refine ⟨?_, by simpa using certSix_hlu_c6⟩
  refine ⟨?_, by simpa using certSix_hlu_c5⟩
  refine ⟨?_, by simpa using certSix_hlu_c4⟩
  refine ⟨?_, by simpa using certSix_hlu_c3⟩
  refine ⟨?_, by simpa using certSix_hlu_c2⟩
  refine ⟨?_, by simpa using certSix_hlu_c1⟩
  refine ⟨?_, by simpa using certSix_hlu_c0⟩
  trivial
/-- Verified FES elimination certificate for weight 6. -/
def fesCertSix : FESWeightCert 6 9 256 486 8 23040 where
  sTree := sTree6
  cTree := cTree6
  aTree := aTree6
  uTree := uTree6
  xTree := xTree6
  rankTree := rankTree6
  pivTree := pivTree6
  eqTree := eqTree6
  luTree := luTree6
  hdAll := by decide
  hK := by simp [fesGens_def]
  hcov := sTree6_hcov
  heq := certSix_heq
  hax := certSix_hax
  hrk := certSix_hrk
  hlu := certSix_hlu
/-- FMTV target vectors for weight 6. -/
def fmtvTVecs6 : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -77760, -612000, 0, 0, 46080, 0],  [0, 0, -466560, 2217600, 0, 0, -368640, 0],
  [0, 0, 58320, -165600, 0, 0, 46080, 0],  [0, 0, 881280, -2880000, 0, 0, 552960, 0],
  [0, 0, -324000, 662400, 0, 0, -184320, 0],  [0, 0, 45360, 0, 0, 0, 0, 0],
  [0, 0, 58320, -612000, 0, 0, 46080, 0],  [0, 0, -648000, 1771200, 0, 0, -368640, 0],
  [0, 0, 758160, -993600, 0, 0, 276480, 0],  [0, 0, -272160, 0, 0, 0, 0, 0],
  [0, 0, -324000, 1555200, 0, 0, -184320, 0],  [0, 0, 45360, 0, 0, 0, 0, 0],
  [0, 0, 123120, -1886400, 0, 0, 276480, 0],  [0, 0, -375840, 1771200, 0, 0, -368640, 0],
  [0, 0, 103680, -165600, 0, 0, 46080, 0],  [0, 0, 103680, -165600, 0, 0, 46080, 0],
  [0, 0, -1010880, 1324800, 0, 0, -368640, 0],  [0, 0, 758160, -993600, 0, 0, 276480, 0],
  [0, 0, 45360, 0, 0, 0, 0, 0],  [0, 0, -324000, 662400, 0, 0, -184320, 0],
  [0, 0, 362880, 0, 0, 0, 0, 0],  [0, 0, 123120, -993600, 0, 0, 276480, 0],
  [0, 0, -648000, 1324800, 0, 0, -368640, 0],  [0, 0, 58320, -165600, 0, 0, 46080, 0],
  [0, 0, -136080, 0, 0, 0, 0, 0],  [0, 0, -142560, 662400, 0, 0, -184320, 0],
  [0, 0, 881280, -1987200, 0, 0, 552960, 0],  [0, 0, 58320, -165600, 0, 0, 46080, 0],
  [0, 0, -648000, 1324800, 0, 0, -368640, 0],  [0, 0, 103680, -165600, 0, 0, 46080, 0],
  [0, 0, 0, 0, 0, 0, 0, 0]]
/-- FMTV to-generator span witnesses for weight 6. -/
def fmtvWitTG6 : List (ℤ × List ℤ) := [(1, [0, 0, 0]),  (1, [-77760, -612000, 46080]),
  (1, [-466560, 2217600, -368640]),  (1, [58320, -165600, 46080]),
  (1, [881280, -2880000, 552960]),  (1, [-324000, 662400, -184320]),  (1, [45360, 0, 0]),
  (1, [58320, -612000, 46080]),  (1, [-648000, 1771200, -368640]),
  (1, [758160, -993600, 276480]),  (1, [-272160, 0, 0]),  (1, [-324000, 1555200, -184320]),
  (1, [45360, 0, 0]),  (1, [123120, -1886400, 276480]),  (1, [-375840, 1771200, -368640]),
  (1, [103680, -165600, 46080]),  (1, [103680, -165600, 46080]),
  (1, [-1010880, 1324800, -368640]),  (1, [758160, -993600, 276480]),  (1, [45360, 0, 0]),
  (1, [-324000, 662400, -184320]),  (1, [362880, 0, 0]),  (1, [123120, -993600, 276480]),
  (1, [-648000, 1324800, -368640]),  (1, [58320, -165600, 46080]),  (1, [-136080, 0, 0]),
  (1, [-142560, 662400, -184320]),  (1, [881280, -1987200, 552960]),
  (1, [58320, -165600, 46080]),  (1, [-648000, 1324800, -368640]),
  (1, [103680, -165600, 46080]),  (1, [0, 0, 0])]
/-- Generator to-FMTV span witnesses for weight 6. -/
def fmtvWitGT6 : List (ℤ × List ℤ) := [
  (272160, [0, -2, -1, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]),
  (892800, [0, 0, 1, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0]),
  (39997440, [0, 372, 347, 3272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0])
  ]
/-- Conjecture 3.11 basis vectors for weight 6. -/
def fesBasisBVecs6 : List (List ℤ) := [[64, 7680, 35865, 7740, -2880, 0, 8640, -11520],
  [0, 0, 0, 0, 0, 0, 0, 23040],  [0, -23040, -144720, 58050, 17280, -5760, -54720, 23040],
  [0, -8640, -92880, 131850, 5760, 17280, -8640, 23040],  [0, 0, 0, 0, 23040, 0, 0, 0],
  [0, 17280, 189270, -283950, -23040, -17280, 54720, -46080],  [0, 0, 0, 0, 0, 0, 23040, 0],
  [0, 0, 0, 0, 0, 23040, 0, 0]]
/-- FES generator to Conjecture 3.11 span witnesses for weight 6. -/
def fesBasisWitUB6 : List (ℤ × List ℤ) := [
  (99989760, [1562340, 644360, 751162, -3113596, -839302, -1249622, 2998386, 1585771]),
  (149984640, [0, -21544, -23342, 495574, 118957, 225344, -404789, -208508]),
  (28122120, [0, 900, 540, -17096, -3959, -7828, 13463, 7086]),
  (7210800, [0, 40, 24, -1472, -354, -704, 1177, 582]),  (23040, [0, 0, 0, 0, 1, 0, 0, 0]),
  (23040, [0, 0, 0, 0, 0, 0, 0, 1]),  (23040, [0, 0, 0, 0, 0, 0, 1, 0]),
  (23040, [0, 1, 0, 0, 0, 0, 0, 0])]

end WeightSixCertData

end Papers.arxiv_2403_18075
