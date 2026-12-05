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

public import Papers.arxiv_2403_18075.FESBasisCertEval

/-!
# Pure-Integer FES Certificates and FMTV Span Witnesses ($1 \le w \le 4$)

Balanced-tree elimination certificates (`fesCertOne`--`fesCertFour`) and integer span
witnesses for $\mathsf{FES}_w$, $\mathsf{FMTV}_w$, and Conjecture 3.11 in weights $1 \le w \le 4$.
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

section SmallWeightCertData

/-- Column composition tree for weight 1. -/
def sTree1 : BinTree (List SignedIndex) := BinTree.ofList ([]) 1 1 [[.pos 1], [.neg 1]]
/-- Sorted code lookup tree for weight 1. -/
def cTree1 : BinTree (ℕ × ℕ) := BinTree.ofList ((999999999, 0)) 1 1 [(2, 0), (3, 1)]
/-- Relation matrix `A` rows for weight 1. -/
def aTree1 : BinTree (IntRow) := BinTree.ofList ([]) 1 1 [[⟨1, -1⟩], [⟨0, 1⟩]]
/-- Upper-triangular Markowitz rows for weight 1. -/
def uTree1 : BinTree (IntRow) := BinTree.ofList ([]) 1 1 [[⟨1, -1⟩], [⟨0, 1⟩]]
/-- Scaled integer coordinate columns for weight 1. -/
def xTree1 : BinTree (List ℤ) := BinTree.ofList ([]) 1 1 [[0], [-2]]
/-- Column pivot rank map for weight 1. -/
def rankTree1 : BinTree (ℕ) := BinTree.ofList (0) 1 1 [1, 0]
/-- Step pivot column map for weight 1. -/
def pivTree1 : BinTree (ℕ) := BinTree.ofList (2) 1 1 [1, 0]
/-- Equation descriptors for weight 1. -/
def eqTree1 : BinTree (EqDesc) := BinTree.ofList (.gen 999) 1 1 [.gen 0,
  .rel (.base (.singlePos 1))]
/-- Markowitz `(L, U)` elimination steps for weight 1. -/
def luTree1 : BinTree (LUStep) := BinTree.ofList (LUStep.default) 1 1 [⟨1, 0, 1, 1, []⟩,
  ⟨0, 1, 1, 1, []⟩]
lemma certOne_hcov :
    ∀ s ∈ allSignedLists 1, ∃ j < 2, sTree1.get [] 1 1 j = s := by
  have hb : checkPrefixAll sTree1 cTree1 1 1 2 [] 1 = true := by
    decide
  intro s hs
  simpa using checkPrefixAll_sound hb s hs
private lemma certOne_heq_c0 :
    checkRangeChunk 2 2
      (checkEqIdx sTree1 cTree1 aTree1 eqTree1 1 1 2 1 1)
      0 = true := by
  decide
/-- Chunked range verification for `certOne_heq`. -/
lemma certOne_heq :
    ∀ r < 2, checkEqIdx sTree1 cTree1 aTree1 eqTree1 1 1 2 1 1 r = true := by
  refine forall_lt_of_chunks (m := 1) (B := 2) (by omega) ?_
  refine ⟨?_, by simpa using certOne_heq_c0⟩
  trivial
private lemma certOne_hax_c0 :
    checkRangeChunk 2 2
      (fun r ↦ checkAXIdx aTree1 xTree1 1 1 1 1 r 1)
      0 = true := by
  decide
/-- Chunked range verification for `certOne_hax`. -/
lemma certOne_hax :
    ∀ r < 2, checkAXIdx aTree1 xTree1 1 1 1 1 r 1 = true := by
  refine forall_lt_of_chunks (m := 1) (B := 2) (by omega) ?_
  refine ⟨?_, by simpa using certOne_hax_c0⟩
  trivial
private lemma certOne_hrk_c0 :
    checkRangeChunk 2 2
      (checkRankIdx rankTree1 pivTree1 xTree1 1 1 2 1)
      0 = true := by
  decide
/-- Chunked range verification for `certOne_hrk`. -/
lemma certOne_hrk :
    ∀ j < 2, checkRankIdx rankTree1 pivTree1 xTree1 1 1 2 1 j = true := by
  refine forall_lt_of_chunks (m := 1) (B := 2) (by omega) ?_
  refine ⟨?_, by simpa using certOne_hrk_c0⟩
  trivial
private lemma certOne_hlu_c0 :
    checkRangeChunk 2 2
      (checkLUIdx aTree1 uTree1 rankTree1 pivTree1 luTree1 1 1 2)
      0 = true := by
  decide
/-- Chunked range verification for `certOne_hlu`. -/
lemma certOne_hlu :
    ∀ s < 2, checkLUIdx aTree1 uTree1 rankTree1 pivTree1 luTree1 1 1 2 s = true := by
  refine forall_lt_of_chunks (m := 1) (B := 2) (by omega) ?_
  refine ⟨?_, by simpa using certOne_hlu_c0⟩
  trivial
/-- Verified FES elimination certificate for weight 1. -/
def fesCertOne : FESWeightCert 1 1 1 2 1 1 where
  sTree := sTree1
  cTree := cTree1
  aTree := aTree1
  uTree := uTree1
  xTree := xTree1
  rankTree := rankTree1
  pivTree := pivTree1
  eqTree := eqTree1
  luTree := luTree1
  hdAll := by decide
  hK := by simp [fesGens_def]
  hcov := certOne_hcov
  heq := certOne_heq
  hax := certOne_hax
  hrk := certOne_hrk
  hlu := certOne_hlu
/-- FMTV target vectors for weight 1. -/
def fmtvTVecs1 : List (List ℤ) := [[2]]
/-- FMTV to-generator span witnesses for weight 1. -/
def fmtvWitTG1 : List (ℤ × List ℤ) := [(1, [2])]
/-- Generator to-FMTV span witnesses for weight 1. -/
def fmtvWitGT1 : List (ℤ × List ℤ) := [(2, [1])]
/-- Conjecture 3.11 basis vectors for weight 1. -/
def fesBasisBVecs1 : List (List ℤ) := [[-2]]
/-- FES generator to Conjecture 3.11 span witnesses for weight 1. -/
def fesBasisWitUB1 : List (ℤ × List ℤ) := [(2, [-1])]

/-- Column composition tree for weight 2. -/
def sTree2 : BinTree (List SignedIndex) := BinTree.ofList ([]) 3 4 [[.pos 1, .pos 1],
  [.neg 1, .pos 1],  [.pos 1, .neg 1],  [.neg 1, .neg 1],  [.pos 2],  [.neg 2]]
/-- Sorted code lookup tree for weight 2. -/
def cTree2 : BinTree (ℕ × ℕ) := BinTree.ofList ((999999999, 0)) 3 4 [(4, 4),  (5, 5),  (34, 0),
  (35, 1),  (50, 2),  (51, 3)]
/-- Relation matrix `A` rows for weight 2. -/
def aTree2 : BinTree (IntRow) := BinTree.ofList ([]) 3 4 [[⟨3, 2⟩, ⟨4, 1⟩],  [⟨4, 1⟩],
  [⟨5, 1⟩],  [⟨0, 1⟩],  [⟨1, 1⟩, ⟨2, 1⟩],  [⟨2, 2⟩, ⟨3, 1⟩]]
/-- Upper-triangular Markowitz rows for weight 2. -/
def uTree2 : BinTree (IntRow) := BinTree.ofList ([]) 3 4 [[⟨4, 1⟩],  [⟨5, 1⟩],  [⟨0, 1⟩],
  [⟨3, 1⟩],  [⟨2, 1⟩],  [⟨1, 1⟩]]
/-- Scaled integer coordinate columns for weight 2. -/
def xTree2 : BinTree (List ℤ) := BinTree.ofList ([]) 3 4 [[0], [1], [-1], [2], [0], [0]]
/-- Column pivot rank map for weight 2. -/
def rankTree2 : BinTree (ℕ) := BinTree.ofList (0) 3 4 [2, 5, 4, 3, 0, 1]
/-- Step pivot column map for weight 2. -/
def pivTree2 : BinTree (ℕ) := BinTree.ofList (6) 3 4 [4, 5, 0, 3, 2, 1]
/-- Equation descriptors for weight 2. -/
def eqTree2 : BinTree (EqDesc) := BinTree.ofList (.gen 999) 3 4 [.gen 0,
  .rel (.base (.singlePos 2)),  .rel (.base (.singleNegEven 1)),
  .rel (.base (.depthTwoOne 2)),  .rel (.base (.rev [.neg 1, .pos 1])),
  .rel (.base (.linShuffle [.pos] [.neg]))]
/-- Markowitz `(L, U)` elimination steps for weight 2. -/
def luTree2 : BinTree (LUStep) := BinTree.ofList (LUStep.default) 3 4 [⟨4, 1, 1, 1, []⟩,
  ⟨5, 2, 1, 1, []⟩,  ⟨0, 3, 1, 1, []⟩,  ⟨3, 0, 2, 1, [⟨0, -1⟩]⟩,  ⟨2, 5, 2, 1, [⟨3, -1⟩]⟩,
  ⟨1, 4, 1, 1, [⟨4, -1⟩]⟩]
lemma certTwo_hcov :
    ∀ s ∈ allSignedLists 2, ∃ j < 6, sTree2.get [] 3 4 j = s := by
  have hb : checkPrefixAll sTree2 cTree2 3 4 6 [] 2 = true := by
    decide
  intro s hs
  simpa using checkPrefixAll_sound hb s hs
private lemma certTwo_heq_c0 :
    checkRangeChunk 6 6
      (checkEqIdx sTree2 cTree2 aTree2 eqTree2 3 4 6 2 1)
      0 = true := by
  decide
/-- Chunked range verification for `certTwo_heq`. -/
lemma certTwo_heq :
    ∀ r < 6, checkEqIdx sTree2 cTree2 aTree2 eqTree2 3 4 6 2 1 r = true := by
  refine forall_lt_of_chunks (m := 1) (B := 6) (by omega) ?_
  refine ⟨?_, by simpa using certTwo_heq_c0⟩
  trivial
private lemma certTwo_hax_c0 :
    checkRangeChunk 6 6
      (fun r ↦ checkAXIdx aTree2 xTree2 3 4 2 1 r 1)
      0 = true := by
  decide
/-- Chunked range verification for `certTwo_hax`. -/
lemma certTwo_hax :
    ∀ r < 6, checkAXIdx aTree2 xTree2 3 4 2 1 r 1 = true := by
  refine forall_lt_of_chunks (m := 1) (B := 6) (by omega) ?_
  refine ⟨?_, by simpa using certTwo_hax_c0⟩
  trivial
private lemma certTwo_hrk_c0 :
    checkRangeChunk 6 6
      (checkRankIdx rankTree2 pivTree2 xTree2 3 4 6 1)
      0 = true := by
  decide
/-- Chunked range verification for `certTwo_hrk`. -/
lemma certTwo_hrk :
    ∀ j < 6, checkRankIdx rankTree2 pivTree2 xTree2 3 4 6 1 j = true := by
  refine forall_lt_of_chunks (m := 1) (B := 6) (by omega) ?_
  refine ⟨?_, by simpa using certTwo_hrk_c0⟩
  trivial
private lemma certTwo_hlu_c0 :
    checkRangeChunk 6 6
      (checkLUIdx aTree2 uTree2 rankTree2 pivTree2 luTree2 3 4 6)
      0 = true := by
  decide
/-- Chunked range verification for `certTwo_hlu`. -/
lemma certTwo_hlu :
    ∀ s < 6, checkLUIdx aTree2 uTree2 rankTree2 pivTree2 luTree2 3 4 6 s = true := by
  refine forall_lt_of_chunks (m := 1) (B := 6) (by omega) ?_
  refine ⟨?_, by simpa using certTwo_hlu_c0⟩
  trivial
/-- Verified FES elimination certificate for weight 2. -/
def fesCertTwo : FESWeightCert 2 3 4 6 1 1 where
  sTree := sTree2
  cTree := cTree2
  aTree := aTree2
  uTree := uTree2
  xTree := xTree2
  rankTree := rankTree2
  pivTree := pivTree2
  eqTree := eqTree2
  luTree := luTree2
  hdAll := by decide
  hK := by simp [fesGens_def]
  hcov := certTwo_hcov
  heq := certTwo_heq
  hax := certTwo_hax
  hrk := certTwo_hrk
  hlu := certTwo_hlu
/-- FMTV target vectors for weight 2. -/
def fmtvTVecs2 : List (List ℤ) := [[0], [0]]
/-- FMTV to-generator span witnesses for weight 2. -/
def fmtvWitTG2 : List (ℤ × List ℤ) := [(1, []), (1, [])]
/-- Generator to-FMTV span witnesses for weight 2. -/
def fmtvWitGT2 : List (ℤ × List ℤ) := []
/-- Conjecture 3.11 basis vectors for weight 2. -/
def fesBasisBVecs2 : List (List ℤ) := [[1]]
/-- FES generator to Conjecture 3.11 span witnesses for weight 2. -/
def fesBasisWitUB2 : List (ℤ × List ℤ) := [(1, [1])]

/-- Column composition tree for weight 3. -/
def sTree3 : BinTree (List SignedIndex) := BinTree.ofList ([]) 5 16 [[.pos 1, .pos 1, .pos 1],
  [.neg 1, .pos 1, .pos 1],  [.pos 1, .neg 1, .pos 1],  [.neg 1, .neg 1, .pos 1],
  [.pos 1, .pos 1, .neg 1],  [.neg 1, .pos 1, .neg 1],  [.pos 1, .neg 1, .neg 1],
  [.neg 1, .neg 1, .neg 1],  [.pos 1, .pos 2],  [.neg 1, .pos 2],  [.pos 1, .neg 2],
  [.neg 1, .neg 2],  [.pos 2, .pos 1],  [.neg 2, .pos 1],  [.pos 2, .neg 1],  [.neg 2, .neg 1],
  [.pos 3],  [.neg 3]]
/-- Sorted code lookup tree for weight 3. -/
def cTree3 : BinTree (ℕ × ℕ) := BinTree.ofList ((999999999, 0)) 5 16 [(6, 16),  (7, 17),
  (36, 12),  (37, 13),  (52, 14),  (53, 15),  (66, 8),  (67, 9),  (82, 10),  (83, 11),
  (546, 0),  (547, 1),  (562, 2),  (563, 3),  (802, 4),  (803, 5),  (818, 6),  (819, 7)]
/-- Relation matrix `A` rows for weight 3. -/
def aTree3 : BinTree (IntRow) := BinTree.ofList ([]) 5 16 [
  [⟨7, -6⟩, ⟨9, -3⟩, ⟨14, -3⟩, ⟨17, -1⟩],  [⟨17, -2⟩],  [⟨16, 1⟩],  [⟨0, 2⟩],  [⟨5, 2⟩],
  [⟨12, 1⟩, ⟨17, 2⟩],  [⟨1, -1⟩, ⟨4, 1⟩],  [⟨3, 1⟩, ⟨6, 1⟩],  [⟨8, 1⟩, ⟨12, 1⟩],
  [⟨9, -1⟩, ⟨14, 1⟩],  [⟨10, -1⟩, ⟨13, 1⟩],  [⟨11, 1⟩, ⟨15, 1⟩],  [⟨4, 3⟩, ⟨6, 1⟩],
  [⟨10, 1⟩, ⟨13, 1⟩, ⟨17, 1⟩],  [⟨9, 1⟩, ⟨14, 1⟩, ⟨17, 1⟩],  [⟨2, 2⟩, ⟨5, 1⟩, ⟨7, 1⟩],
  [⟨10, 2⟩, ⟨14, 1⟩, ⟨15, 1⟩],  [⟨1, 2⟩, ⟨2, 1⟩, ⟨9, 1⟩, ⟨13, 1⟩]]
/-- Upper-triangular Markowitz rows for weight 3. -/
def uTree3 : BinTree (IntRow) := BinTree.ofList ([]) 5 16 [[⟨17, -1⟩],  [⟨16, 1⟩],  [⟨0, 1⟩],
  [⟨5, 1⟩],  [⟨12, 1⟩],  [⟨8, 1⟩],  [⟨3, 1⟩, ⟨6, 1⟩],  [⟨4, 3⟩, ⟨6, 1⟩],  [⟨1, -1⟩, ⟨4, 1⟩],
  [⟨11, 1⟩, ⟨15, 1⟩],  [⟨10, 2⟩, ⟨14, 1⟩, ⟨15, 1⟩],  [⟨1, 2⟩, ⟨2, 1⟩, ⟨9, 1⟩, ⟨13, 1⟩],
  [⟨2, 2⟩, ⟨7, 1⟩],  [⟨7, -2⟩, ⟨9, -1⟩, ⟨14, -1⟩],  [⟨9, -1⟩, ⟨14, 1⟩],  [⟨14, 1⟩],
  [⟨10, -1⟩, ⟨13, 1⟩],  [⟨10, 1⟩]]
/-- Scaled integer coordinate columns for weight 3. -/
def xTree3 : BinTree (List ℤ) := BinTree.ofList ([]) 5 16 [[0, 0],  [-8, -21],  [16, 6],
  [-24, -63],  [-8, -21],  [0, 0],  [24, 63],  [-32, -12],  [0, -72],  [0, 18],  [0, 18],
  [0, 54],  [0, 72],  [0, 18],  [0, 18],  [0, -54],  [0, 0],  [0, -36]]
/-- Column pivot rank map for weight 3. -/
def rankTree3 : BinTree (ℕ) := BinTree.ofList (0) 5 16 [2,  11,  12,  6,  8,  3,  7,  13,  5,
  14,  17,  9,  4,  16,  15,  10,  1,  0]
/-- Step pivot column map for weight 3. -/
def pivTree3 : BinTree (ℕ) := BinTree.ofList (18) 5 16 [17,  16,  0,  5,  12,  8,  3,  6,  4,
  11,  15,  1,  2,  7,  9,  14,  13,  10]
/-- Equation descriptors for weight 3. -/
def eqTree3 : BinTree (EqDesc) := BinTree.ofList (.gen 999) 5 16 [.gen 0,  .gen 1,
  .rel (.base (.singlePos 3)),  .rel (.base (.rev [.pos 1, .pos 1, .pos 1])),
  .rel (.base (.rev [.neg 1, .pos 1, .neg 1])),  .rel (.base (.depthTwoOne 3)),
  .rel (.base (.rev [.neg 1, .pos 1, .pos 1])),  .rel (.base (.rev [.neg 1, .neg 1, .pos 1])),
  .rel (.base (.rev [.pos 1, .pos 2])),  .rel (.base (.rev [.neg 1, .pos 2])),
  .rel (.base (.rev [.pos 1, .neg 2])),  .rel (.base (.rev [.neg 1, .neg 2])),
  .rel (.base (.linShuffle [.pos] [.pos, .neg])),  .rel (.base (.stufflePos 1 [.neg 2])),
  .rel (.base (.stufflePos 2 [.neg 1])),  .rel (.base (.linShuffle [.pos] [.neg, .neg])),
  .rel (.base (.linShuffle [.pos] [.zero, .neg])),
  .rel (.base (.stufflePos 1 [.neg 1, .pos 1]))]
/-- Markowitz `(L, U)` elimination steps for weight 3. -/
def luTree3 : BinTree (LUStep) := BinTree.ofList (LUStep.default) 5 16 [⟨17, 1, 2, 1, []⟩,
  ⟨16, 2, 1, 1, []⟩,  ⟨0, 3, 2, 1, []⟩,  ⟨5, 4, 2, 1, []⟩,  ⟨12, 5, 1, 1, [⟨0, 2⟩]⟩,
  ⟨8, 8, 1, 1, [⟨4, -1⟩]⟩,  ⟨3, 7, 1, 1, []⟩,  ⟨6, 12, 1, 1, []⟩,  ⟨4, 6, 1, 1, []⟩,
  ⟨11, 11, 1, 1, []⟩,  ⟨15, 16, 1, 1, []⟩,  ⟨1, 17, 1, 1, []⟩,  ⟨2, 15, 1, 1, [⟨3, -1⟩]⟩,
  ⟨7, 0, 3, 1, [⟨0, -1⟩]⟩,  ⟨9, 9, 1, 1, []⟩,  ⟨14, 14, 2, 1, [⟨0, 1⟩, ⟨14, 1⟩]⟩,
  ⟨13, 10, 1, 1, []⟩,  ⟨10, 13, 2, 1, [⟨0, 1⟩, ⟨16, -1⟩]⟩]
lemma certThree_hcov :
    ∀ s ∈ allSignedLists 3, ∃ j < 18, sTree3.get [] 5 16 j = s := by
  have hb : checkPrefixAll sTree3 cTree3 5 16 18 [] 3 = true := by
    decide
  intro s hs
  simpa using checkPrefixAll_sound hb s hs
private lemma certThree_heq_c0 :
    checkRangeChunk 18 18
      (checkEqIdx sTree3 cTree3 aTree3 eqTree3 5 16 18 3 2)
      0 = true := by
  decide
/-- Chunked range verification for `certThree_heq`. -/
lemma certThree_heq :
    ∀ r < 18, checkEqIdx sTree3 cTree3 aTree3 eqTree3 5 16 18 3 2 r = true := by
  refine forall_lt_of_chunks (m := 1) (B := 18) (by omega) ?_
  refine ⟨?_, by simpa using certThree_heq_c0⟩
  trivial
private lemma certThree_hax_c0 :
    checkRangeChunk 18 18
      (fun r ↦ checkAXIdx aTree3 xTree3 5 16 3 2 r 24)
      0 = true := by
  decide
/-- Chunked range verification for `certThree_hax`. -/
lemma certThree_hax :
    ∀ r < 18, checkAXIdx aTree3 xTree3 5 16 3 2 r 24 = true := by
  refine forall_lt_of_chunks (m := 1) (B := 18) (by omega) ?_
  refine ⟨?_, by simpa using certThree_hax_c0⟩
  trivial
private lemma certThree_hrk_c0 :
    checkRangeChunk 18 18
      (checkRankIdx rankTree3 pivTree3 xTree3 5 16 18 2)
      0 = true := by
  decide
/-- Chunked range verification for `certThree_hrk`. -/
lemma certThree_hrk :
    ∀ j < 18, checkRankIdx rankTree3 pivTree3 xTree3 5 16 18 2 j = true := by
  refine forall_lt_of_chunks (m := 1) (B := 18) (by omega) ?_
  refine ⟨?_, by simpa using certThree_hrk_c0⟩
  trivial
private lemma certThree_hlu_c0 :
    checkRangeChunk 18 18
      (checkLUIdx aTree3 uTree3 rankTree3 pivTree3 luTree3 5 16 18)
      0 = true := by
  decide
/-- Chunked range verification for `certThree_hlu`. -/
lemma certThree_hlu :
    ∀ s < 18, checkLUIdx aTree3 uTree3 rankTree3 pivTree3 luTree3 5 16 18 s = true := by
  refine forall_lt_of_chunks (m := 1) (B := 18) (by omega) ?_
  refine ⟨?_, by simpa using certThree_hlu_c0⟩
  trivial
/-- Verified FES elimination certificate for weight 3. -/
def fesCertThree : FESWeightCert 3 5 16 18 2 24 where
  sTree := sTree3
  cTree := cTree3
  aTree := aTree3
  uTree := uTree3
  xTree := xTree3
  rankTree := rankTree3
  pivTree := pivTree3
  eqTree := eqTree3
  luTree := luTree3
  hdAll := by decide
  hK := by simp [fesGens_def]
  hcov := certThree_hcov
  heq := certThree_heq
  hax := certThree_hax
  hrk := certThree_hrk
  hlu := certThree_hlu
/-- FMTV target vectors for weight 3. -/
def fmtvTVecs3 : List (List ℤ) := [[0, 36], [0, -126], [0, 126], [0, 36]]
/-- FMTV to-generator span witnesses for weight 3. -/
def fmtvWitTG3 : List (ℤ × List ℤ) := [(1, [36]), (1, [-126]), (1, [126]), (1, [36])]
/-- Generator to-FMTV span witnesses for weight 3. -/
def fmtvWitGT3 : List (ℤ × List ℤ) := [(36, [1, 0, 0, 0])]
/-- Conjecture 3.11 basis vectors for weight 3. -/
def fesBasisBVecs3 : List (List ℤ) := [[-8, -21], [0, 18]]
/-- FES generator to Conjecture 3.11 span witnesses for weight 3. -/
def fesBasisWitUB3 : List (ℤ × List ℤ) := [(48, [-6, -7]), (18, [0, 1])]

/-- Chunk `0` of `sTree4`. -/
def sTree4_c0 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 1, .pos 1, .pos 1, .pos 1],
    [.neg 1, .pos 1, .pos 1, .pos 1],  [.pos 1, .neg 1, .pos 1, .pos 1],
    [.neg 1, .neg 1, .pos 1, .pos 1],  [.pos 1, .pos 1, .neg 1, .pos 1],
    [.neg 1, .pos 1, .neg 1, .pos 1],  [.pos 1, .neg 1, .neg 1, .pos 1],
    [.neg 1, .neg 1, .neg 1, .pos 1],  [.pos 1, .pos 1, .pos 1, .neg 1],
    [.neg 1, .pos 1, .pos 1, .neg 1],  [.pos 1, .neg 1, .pos 1, .neg 1],
    [.neg 1, .neg 1, .pos 1, .neg 1],  [.pos 1, .pos 1, .neg 1, .neg 1],
    [.neg 1, .pos 1, .neg 1, .neg 1],  [.pos 1, .neg 1, .neg 1, .neg 1],
    [.neg 1, .neg 1, .neg 1, .neg 1],  [.pos 1, .pos 1, .pos 2],  [.neg 1, .pos 1, .pos 2],
    [.pos 1, .neg 1, .pos 2],  [.neg 1, .neg 1, .pos 2],  [.pos 1, .pos 1, .neg 2],
    [.neg 1, .pos 1, .neg 2],  [.pos 1, .neg 1, .neg 2],  [.neg 1, .neg 1, .neg 2],
    [.pos 1, .pos 2, .pos 1],  [.neg 1, .pos 2, .pos 1],  [.pos 1, .neg 2, .pos 1],
    [.neg 1, .neg 2, .pos 1],  [.pos 1, .pos 2, .neg 1],  [.neg 1, .pos 2, .neg 1],
    [.pos 1, .neg 2, .neg 1],  [.neg 1, .neg 2, .neg 1]]
/-- Chunk `1` of `sTree4`. -/
def sTree4_c1 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 1, .pos 3],  [.neg 1, .pos 3],  [.pos 1, .neg 3],
    [.neg 1, .neg 3],  [.pos 2, .pos 1, .pos 1],  [.neg 2, .pos 1, .pos 1],
    [.pos 2, .neg 1, .pos 1],  [.neg 2, .neg 1, .pos 1],  [.pos 2, .pos 1, .neg 1],
    [.neg 2, .pos 1, .neg 1],  [.pos 2, .neg 1, .neg 1],  [.neg 2, .neg 1, .neg 1],
    [.pos 2, .pos 2],  [.neg 2, .pos 2],  [.pos 2, .neg 2],  [.neg 2, .neg 2],
    [.pos 3, .pos 1],  [.neg 3, .pos 1],  [.pos 3, .neg 1],  [.neg 3, .neg 1],  [.pos 4],
    [.neg 4]]
/-- Column composition tree for weight 4. -/
def sTree4 : BinTree (List SignedIndex) := BinTree.node (sTree4_c0) (sTree4_c1)
/-- Chunk `0` of `cTree4`. -/
def cTree4_c0 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(8, 52),  (9, 53),  (38, 48),  (39, 49),  (54, 50),
    (55, 51),  (68, 44),  (69, 45),  (84, 46),  (85, 47),  (98, 32),  (99, 33),  (114, 34),
    (115, 35),  (548, 36),  (549, 37),  (564, 38),  (565, 39),  (578, 24),  (579, 25),
    (594, 26),  (595, 27),  (804, 40),  (805, 41),  (820, 42),  (821, 43),  (834, 28),
    (835, 29),  (850, 30),  (851, 31),  (1058, 16),  (1059, 17)]
/-- Chunk `1` of `cTree4`. -/
def cTree4_c1 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(1074, 18),  (1075, 19),  (1314, 20),  (1315, 21),
    (1330, 22),  (1331, 23),  (8738, 0),  (8739, 1),  (8754, 2),  (8755, 3),  (8994, 4),
    (8995, 5),  (9010, 6),  (9011, 7),  (12834, 8),  (12835, 9),  (12850, 10),  (12851, 11),
    (13090, 12),  (13091, 13),  (13106, 14),  (13107, 15)]
/-- Sorted code lookup tree for weight 4. -/
def cTree4 : BinTree (ℕ × ℕ) := BinTree.node (cTree4_c0) (cTree4_c1)
/-- Chunk `0` of `aTree4`. -/
def aTree4_c0 : BinTree (IntRow) :=
  BinTree.ofList ([]) 5 16 [
    [⟨15, 24⟩, ⟨19, 12⟩, ⟨29, 12⟩, ⟨35, 4⟩, ⟨42, 12⟩, ⟨44, 6⟩, ⟨51, 4⟩, ⟨52, 1⟩],
    [⟨35, 1⟩, ⟨51, 1⟩, ⟨52, 1⟩],  [⟨34, 1⟩],  [⟨52, 1⟩],  [⟨53, 1⟩],  [⟨48, 1⟩],  [⟨26, 2⟩],
    [⟨31, 2⟩],  [⟨0, 5⟩],  [⟨1, 1⟩, ⟨8, 1⟩],  [⟨2, 1⟩, ⟨4, 1⟩],  [⟨3, -1⟩, ⟨12, 1⟩],
    [⟨5, -1⟩, ⟨10, 1⟩],  [⟨7, 1⟩, ⟨14, 1⟩],  [⟨11, 1⟩, ⟨13, 1⟩],  [⟨16, -1⟩, ⟨36, 1⟩],
    [⟨17, 1⟩, ⟨40, 1⟩],  [⟨18, 1⟩, ⟨38, 1⟩],  [⟨19, -1⟩, ⟨42, 1⟩],  [⟨20, 1⟩, ⟨37, 1⟩],
    [⟨21, -1⟩, ⟨41, 1⟩],  [⟨22, -1⟩, ⟨39, 1⟩],  [⟨23, 1⟩, ⟨43, 1⟩],  [⟨25, 1⟩, ⟨28, 1⟩],
    [⟨27, -1⟩, ⟨30, 1⟩],  [⟨32, -1⟩, ⟨48, 1⟩],  [⟨33, 1⟩, ⟨50, 1⟩],  [⟨34, 1⟩, ⟨49, 1⟩],
    [⟨35, -1⟩, ⟨51, 1⟩],  [⟨45, 1⟩, ⟨46, 1⟩],  [⟨44, 2⟩, ⟨52, 1⟩],  [⟨3, 3⟩, ⟨6, 2⟩]]
/-- Chunk `1` of `aTree4`. -/
def aTree4_c1 : BinTree (IntRow) :=
  BinTree.ofList ([]) 5 16 [[⟨8, 4⟩, ⟨12, 1⟩],  [⟨16, 3⟩, ⟨24, 2⟩],  [⟨47, 2⟩, ⟨52, 1⟩],
    [⟨5, 2⟩, ⟨10, 2⟩, ⟨15, 1⟩],  [⟨11, 2⟩, ⟨14, 2⟩, ⟨15, 1⟩],  [⟨4, 3⟩, ⟨10, 1⟩, ⟨14, 1⟩],
    [⟨19, 1⟩, ⟨22, 2⟩, ⟨27, 2⟩],  [⟨20, 3⟩, ⟨28, 1⟩, ⟨30, 1⟩],  [⟨28, 2⟩, ⟨40, 2⟩, ⟨42, 1⟩],
    [⟨47, 1⟩, ⟨50, 2⟩, ⟨51, 2⟩],  [⟨0, 4⟩, ⟨16, 1⟩, ⟨24, 1⟩, ⟨36, 1⟩],
    [⟨20, 2⟩, ⟨26, 1⟩, ⟨34, 1⟩, ⟨46, 1⟩],  [⟨2, 2⟩, ⟨7, 1⟩, ⟨9, 1⟩, ⟨13, 1⟩],
    [⟨18, 2⟩, ⟨23, 1⟩, ⟨29, 1⟩, ⟨31, 1⟩],  [⟨26, 2⟩, ⟨38, 1⟩, ⟨41, 1⟩, ⟨43, 1⟩],
    [⟨34, 2⟩, ⟨46, 1⟩, ⟨50, 1⟩, ⟨51, 1⟩],  [⟨1, 3⟩, ⟨2, 1⟩, ⟨17, 1⟩, ⟨25, 1⟩, ⟨37, 1⟩],
    [⟨17, 1⟩, ⟨18, 1⟩, ⟨25, 1⟩, ⟨33, 1⟩, ⟨45, 1⟩],
    [⟨21, 1⟩, ⟨22, 1⟩, ⟨27, 1⟩, ⟨35, 1⟩, ⟨47, 1⟩],
    [⟨17, 1⟩, ⟨25, 1⟩, ⟨33, 1⟩, ⟨38, 1⟩, ⟨49, 1⟩],
    [⟨3, 2⟩, ⟨5, 1⟩, ⟨6, 1⟩, ⟨19, 1⟩, ⟨27, 1⟩, ⟨39, 1⟩],
    [⟨25, 1⟩, ⟨35, 2⟩, ⟨38, 1⟩, ⟨40, 1⟩, ⟨46, 1⟩, ⟨49, 1⟩, ⟨51, 2⟩, ⟨52, 2⟩]]
/-- Relation matrix `A` rows for weight 4. -/
def aTree4 : BinTree (IntRow) := BinTree.node (aTree4_c0) (aTree4_c1)
/-- Chunk `0` of `uTree4`. -/
def uTree4_c0 : BinTree (IntRow) :=
  BinTree.ofList ([]) 5 16 [[⟨52, 1⟩],  [⟨34, 1⟩],  [⟨53, 1⟩],  [⟨48, 1⟩],  [⟨26, 1⟩],
    [⟨31, 1⟩],  [⟨0, 1⟩],  [⟨44, 1⟩],  [⟨32, -1⟩],  [⟨49, 1⟩],  [⟨47, 1⟩],
    [⟨2, 2⟩, ⟨7, 1⟩, ⟨9, 1⟩, ⟨13, 1⟩],  [⟨7, 1⟩, ⟨14, 1⟩],  [⟨11, 1⟩, ⟨13, 1⟩],
    [⟨11, 2⟩, ⟨14, 2⟩, ⟨15, 1⟩],  [⟨4, 3⟩, ⟨10, 1⟩, ⟨14, 1⟩],  [⟨2, 1⟩, ⟨4, 1⟩],
    [⟨1, 3⟩, ⟨2, 1⟩, ⟨17, 1⟩, ⟨25, 1⟩, ⟨37, 1⟩],  [⟨1, 1⟩, ⟨8, 1⟩],  [⟨8, 4⟩, ⟨12, 1⟩],
    [⟨3, -1⟩, ⟨12, 1⟩],  [⟨20, 1⟩, ⟨37, 1⟩],  [⟨3, 3⟩, ⟨6, 2⟩],
    [⟨5, 3⟩, ⟨6, -1⟩, ⟨19, 3⟩, ⟨27, 3⟩, ⟨39, 3⟩],  [⟨22, -1⟩, ⟨39, 1⟩],  [⟨5, -1⟩, ⟨10, 1⟩],
    [⟨5, 4⟩, ⟨15, 1⟩],  [⟨15, 6⟩, ⟨19, 3⟩, ⟨29, 3⟩, ⟨35, 1⟩, ⟨42, 3⟩, ⟨51, 1⟩],
    [⟨18, 2⟩, ⟨23, 1⟩, ⟨29, 1⟩],  [⟨23, 1⟩, ⟨43, 1⟩],  [⟨38, 1⟩, ⟨41, 1⟩, ⟨43, 1⟩],
    [⟨21, -1⟩, ⟨41, 1⟩]]
/-- Chunk `1` of `uTree4`. -/
def uTree4_c1 : BinTree (IntRow) :=
  BinTree.ofList ([]) 5 16 [[⟨21, 1⟩, ⟨22, 1⟩, ⟨27, 1⟩, ⟨35, 1⟩],  [⟨19, 1⟩, ⟨22, 2⟩, ⟨27, 2⟩],
    [⟨19, -1⟩, ⟨42, 1⟩],  [⟨27, -1⟩, ⟨30, 1⟩],  [⟨28, 2⟩, ⟨40, 2⟩, ⟨42, 1⟩],
    [⟨20, 3⟩, ⟨28, 1⟩, ⟨30, 1⟩],  [⟨25, 1⟩, ⟨28, 1⟩],  [⟨20, 2⟩, ⟨46, 1⟩],
    [⟨16, -1⟩, ⟨36, 1⟩],  [⟨16, 3⟩, ⟨24, 2⟩],  [⟨24, -1⟩],  [⟨17, 1⟩, ⟨40, 1⟩],
    [⟨18, 1⟩, ⟨38, 1⟩],  [⟨45, 1⟩, ⟨46, 1⟩],  [⟨35, -1⟩, ⟨51, 1⟩],  [⟨51, 1⟩],  [⟨50, 1⟩],
    [⟨33, 1⟩],  [⟨46, 1⟩],  [⟨17, 1⟩, ⟨25, 1⟩, ⟨38, 1⟩],  [⟨25, 1⟩, ⟨38, 1⟩],  [⟨38, -1⟩]]
/-- Upper-triangular Markowitz rows for weight 4. -/
def uTree4 : BinTree (IntRow) := BinTree.node (uTree4_c0) (uTree4_c1)
/-- Chunk `0` of `xTree4`. -/
def xTree4_c0 : BinTree (List ℤ) :=
  BinTree.ofList ([]) 5 16 [[0, 0, 0],  [2, 21, 6],  [-6, -27, 6],  [8, 84, 24],  [6, 27, -6],
    [-4, -6, 0],  [-12, -126, -36],  [14, 75, -18],  [-2, -21, -6],  [4, 42, -12],
    [-4, -6, 0],  [6, 63, -18],  [8, 84, 24],  [-6, -63, 18],  [-14, -75, 18],  [16, 24, 0],
    [0, 0, 0],  [0, 54, -24],  [0, 0, -36],  [0, -72, -24],  [0, 0, 12],  [0, -72, -12],
    [0, 126, 36],  [0, -72, 24],  [0, 0, 0],  [0, -90, 12],  [0, 0, 0],  [0, -90, -24],
    [0, 90, -12],  [0, 72, 48],  [0, -90, -24],  [0, 0, 0]]
/-- Chunk `1` of `xTree4`. -/
def xTree4_c1 : BinTree (List ℤ) :=
  BinTree.ofList ([]) 5 16 [[0, 0, 0],  [0, 36, 0],  [0, 0, 24],  [0, 36, 0],  [0, 0, 0],
    [0, 0, -12],  [0, 0, 36],  [0, 126, 36],  [0, -54, 24],  [0, -72, -12],  [0, -72, -24],
    [0, 72, -24],  [0, 0, 0],  [0, 0, 48],  [0, 0, -48],  [0, 0, 0],  [0, 0, 0],  [0, 0, -24],
    [0, -36, 0],  [0, 36, 0],  [0, 0, 0],  [0, 0, 0]]
/-- Scaled integer coordinate columns for weight 4. -/
def xTree4 : BinTree (List ℤ) := BinTree.node (xTree4_c0) (xTree4_c1)
/-- Chunk `0` of `rankTree4`. -/
def rankTree4_c0 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [6,  18,  17,  22,  16,  26,  23,  12,  19,  11,  25,  14,  20,  13,
    15,  27,  41,  51,  44,  34,  39,  32,  33,  29,  42,  52,  4,  35,  38,  28,  37,  5]
/-- Chunk `1` of `rankTree4`. -/
def rankTree4_c1 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [8,  49,  1,  46,  40,  21,  53,  24,  43,  31,  36,  30,  7,  45,
    50,  10,  3,  9,  48,  47,  0,  2]
/-- Column pivot rank map for weight 4. -/
def rankTree4 : BinTree (ℕ) := BinTree.node (rankTree4_c0) (rankTree4_c1)
/-- Chunk `0` of `pivTree4`. -/
def pivTree4_c0 : BinTree (ℕ) :=
  BinTree.ofList (54) 5 16 [52,  34,  53,  48,  26,  31,  0,  44,  32,  49,  47,  9,  7,  13,
    11,  14,  4,  2,  1,  8,  12,  37,  3,  6,  39,  10,  5,  15,  29,  23,  43,  41]
/-- Chunk `1` of `pivTree4`. -/
def pivTree4_c1 : BinTree (ℕ) :=
  BinTree.ofList (54) 5 16 [21,  22,  19,  27,  42,  30,  28,  20,  36,  16,  24,  40,  18,
    45,  35,  51,  50,  33,  46,  17,  25,  38]
/-- Step pivot column map for weight 4. -/
def pivTree4 : BinTree (ℕ) := BinTree.node (pivTree4_c0) (pivTree4_c1)
/-- Chunk `0` of `eqTree4`. -/
def eqTree4_c0 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [.gen 0,  .gen 1,  .gen 2,  .rel (.base (.singlePos 4)),
    .rel (.base (.singleNegEven 2)),  .rel (.base (.depthTwoOne 4)),
    .rel (.base (.rev [.pos 1, .neg 2, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 2, .neg 1])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .pos])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .neg 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 2])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 2])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 2])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 2])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 2])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .pos 2, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 2, .pos 1])),  .rel (.base (.rev [.pos 1, .pos 3])),
    .rel (.base (.rev [.neg 1, .pos 3])),  .rel (.base (.rev [.pos 1, .neg 3])),
    .rel (.base (.rev [.neg 1, .neg 3])),  .rel (.base (.rev [.neg 2, .pos 2])),
    .rel (.base (.stufflePos 2 [.pos 2])),  .rel (.base (.linShuffle [.pos] [.neg, .pos, .pos]))
    ]
/-- Chunk `1` of `eqTree4`. -/
def eqTree4_c1 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [.rel (.base (.linShuffle [.pos] [.pos, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .zero, .pos])),
    .rel (.lift (.singleNegEven 1) [.neg 2]),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .pos])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .pos, .neg])),
    .rel (.base (.linShuffle [.zero, .pos] [.zero, .neg])),
    .rel (.base (.stufflePos 1 [.pos 1, .pos 1, .pos 1])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 2])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .zero, .neg])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 1, .pos 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 2])),
    .rel (.base (.stufflePos 1 [.neg 1, .neg 2])),
    .rel (.base (.stufflePos 2 [.neg 1, .pos 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .neg 1, .pos 1])),
    .rel (.lift (.depthTwoOne 3) [.neg 1])]
/-- Equation descriptors for weight 4. -/
def eqTree4 : BinTree (EqDesc) := BinTree.node (eqTree4_c0) (eqTree4_c1)
/-- Chunk `0` of `luTree4`. -/
def luTree4_c0 : BinTree (LUStep) :=
  BinTree.ofList (LUStep.default) 5 16 [⟨52, 3, 1, 1, []⟩,  ⟨34, 2, 1, 1, []⟩,
    ⟨53, 4, 1, 1, []⟩,  ⟨48, 5, 1, 1, []⟩,  ⟨26, 6, 2, 1, []⟩,  ⟨31, 7, 2, 1, []⟩,
    ⟨0, 8, 5, 1, []⟩,  ⟨44, 30, 2, 1, [⟨0, -1⟩]⟩,  ⟨32, 25, 1, 1, [⟨3, -1⟩]⟩,
    ⟨49, 27, 1, 1, [⟨1, -1⟩]⟩,  ⟨47, 34, 2, 1, [⟨0, -1⟩]⟩,  ⟨9, 44, 1, 1, []⟩,
    ⟨7, 13, 1, 1, []⟩,  ⟨13, 14, 1, 1, []⟩,  ⟨11, 36, 1, 1, []⟩,  ⟨14, 37, 1, 1, []⟩,
    ⟨4, 10, 1, 1, []⟩,  ⟨2, 48, 1, 1, []⟩,  ⟨1, 9, 1, 1, []⟩,  ⟨8, 32, 1, 1, []⟩,
    ⟨12, 11, 1, 1, []⟩,  ⟨37, 19, 1, 1, []⟩,  ⟨3, 31, 1, 1, []⟩,  ⟨6, 52, 1, 3, [⟨22, -2⟩]⟩,
    ⟨39, 21, 1, 1, []⟩,  ⟨10, 12, 1, 1, []⟩,  ⟨5, 35, 1, 1, [⟨25, -2⟩]⟩,
    ⟨15, 0, 4, 1, [⟨0, -1⟩, ⟨7, -6⟩]⟩,  ⟨29, 45, 1, 1, [⟨5, -1⟩]⟩,  ⟨23, 22, 1, 1, []⟩,
    ⟨43, 46, 1, 1, [⟨4, -2⟩]⟩,  ⟨41, 20, 1, 1, []⟩]
/-- Chunk `1` of `luTree4`. -/
def luTree4_c1 : BinTree (LUStep) :=
  BinTree.ofList (LUStep.default) 5 16 [⟨21, 50, 1, 1, [⟨10, -1⟩]⟩,  ⟨22, 38, 1, 1, []⟩,
    ⟨19, 18, 1, 1, []⟩,  ⟨27, 24, 1, 1, []⟩,  ⟨42, 40, 1, 1, []⟩,  ⟨30, 39, 1, 1, []⟩,
    ⟨28, 23, 1, 1, []⟩,  ⟨20, 43, 1, 1, [⟨1, -1⟩, ⟨4, -1⟩]⟩,  ⟨36, 15, 1, 1, []⟩,
    ⟨16, 33, 1, 1, []⟩,  ⟨24, 42, 1, 3, [⟨6, -12⟩, ⟨40, -3⟩, ⟨41, -2⟩]⟩,  ⟨40, 16, 1, 1, []⟩,
    ⟨18, 17, 1, 1, []⟩,  ⟨45, 29, 1, 1, []⟩,  ⟨35, 28, 1, 1, []⟩,
    ⟨51, 1, 2, 1, [⟨0, -1⟩, ⟨46, 1⟩]⟩,  ⟨50, 41, 2, 1, [⟨10, -1⟩, ⟨47, -2⟩]⟩,
    ⟨33, 26, 1, 1, [⟨48, -1⟩]⟩,  ⟨46, 47, 1, 1, [⟨1, -2⟩, ⟨47, -1⟩, ⟨48, -1⟩]⟩,
    ⟨17, 51, 1, 1, [⟨9, -1⟩, ⟨49, -1⟩]⟩,
    ⟨25, 53, 2, 1, [⟨0, -2⟩, ⟨9, -1⟩, ⟨43, -1⟩, ⟨46, 2⟩, ⟨47, -4⟩, ⟨50, -1⟩, ⟨51, 1⟩]⟩,
    ⟨38, 49, 2, 1, [⟨44, -1⟩, ⟨45, -1⟩, ⟨49, -1⟩, ⟨50, 1⟩, ⟨51, -1⟩]⟩]
/-- Markowitz `(L, U)` elimination steps for weight 4. -/
def luTree4 : BinTree (LUStep) := BinTree.node (luTree4_c0) (luTree4_c1)
lemma certFour_hcov :
    ∀ s ∈ allSignedLists 4, ∃ j < 54, sTree4.get [] 6 32 j = s := by
  have hb : checkPrefixAll sTree4 cTree4 6 32 54 [] 4 = true := by
    decide
  intro s hs
  simpa using checkPrefixAll_sound hb s hs
private lemma certFour_heq_c0 :
    checkRangeChunk 54 27
      (checkEqIdx sTree4 cTree4 aTree4 eqTree4 6 32 54 4 3)
      0 = true := by
  decide
private lemma certFour_heq_c1 :
    checkRangeChunk 54 27
      (checkEqIdx sTree4 cTree4 aTree4 eqTree4 6 32 54 4 3)
      27 = true := by
  decide
/-- Chunked range verification for `certFour_heq`. -/
lemma certFour_heq :
    ∀ r < 54, checkEqIdx sTree4 cTree4 aTree4 eqTree4 6 32 54 4 3 r = true := by
  refine forall_lt_of_chunks (m := 2) (B := 27) (by omega) ?_
  refine ⟨?_, by simpa using certFour_heq_c1⟩
  refine ⟨?_, by simpa using certFour_heq_c0⟩
  trivial
private lemma certFour_hax_c0 :
    checkRangeChunk 54 27
      (fun r ↦ checkAXIdx aTree4 xTree4 6 32 4 3 r 24)
      0 = true := by
  decide
private lemma certFour_hax_c1 :
    checkRangeChunk 54 27
      (fun r ↦ checkAXIdx aTree4 xTree4 6 32 4 3 r 24)
      27 = true := by
  decide
/-- Chunked range verification for `certFour_hax`. -/
lemma certFour_hax :
    ∀ r < 54, checkAXIdx aTree4 xTree4 6 32 4 3 r 24 = true := by
  refine forall_lt_of_chunks (m := 2) (B := 27) (by omega) ?_
  refine ⟨?_, by simpa using certFour_hax_c1⟩
  refine ⟨?_, by simpa using certFour_hax_c0⟩
  trivial
private lemma certFour_hrk_c0 :
    checkRangeChunk 54 27
      (checkRankIdx rankTree4 pivTree4 xTree4 6 32 54 3)
      0 = true := by
  decide
private lemma certFour_hrk_c1 :
    checkRangeChunk 54 27
      (checkRankIdx rankTree4 pivTree4 xTree4 6 32 54 3)
      27 = true := by
  decide
/-- Chunked range verification for `certFour_hrk`. -/
lemma certFour_hrk :
    ∀ j < 54, checkRankIdx rankTree4 pivTree4 xTree4 6 32 54 3 j = true := by
  refine forall_lt_of_chunks (m := 2) (B := 27) (by omega) ?_
  refine ⟨?_, by simpa using certFour_hrk_c1⟩
  refine ⟨?_, by simpa using certFour_hrk_c0⟩
  trivial
private lemma certFour_hlu_c0 :
    checkRangeChunk 54 27
      (checkLUIdx aTree4 uTree4 rankTree4 pivTree4 luTree4 6 32 54)
      0 = true := by
  decide
private lemma certFour_hlu_c1 :
    checkRangeChunk 54 27
      (checkLUIdx aTree4 uTree4 rankTree4 pivTree4 luTree4 6 32 54)
      27 = true := by
  decide
/-- Chunked range verification for `certFour_hlu`. -/
lemma certFour_hlu :
    ∀ s < 54, checkLUIdx aTree4 uTree4 rankTree4 pivTree4 luTree4 6 32 54 s = true := by
  refine forall_lt_of_chunks (m := 2) (B := 27) (by omega) ?_
  refine ⟨?_, by simpa using certFour_hlu_c1⟩
  refine ⟨?_, by simpa using certFour_hlu_c0⟩
  trivial
/-- Verified FES elimination certificate for weight 4. -/
def fesCertFour : FESWeightCert 4 6 32 54 3 24 where
  sTree := sTree4
  cTree := cTree4
  aTree := aTree4
  uTree := uTree4
  xTree := xTree4
  rankTree := rankTree4
  pivTree := pivTree4
  eqTree := eqTree4
  luTree := luTree4
  hdAll := by decide
  hK := by simp [fesGens_def]
  hcov := certFour_hcov
  heq := certFour_heq
  hax := certFour_hax
  hrk := certFour_hrk
  hlu := certFour_hlu
/-- FMTV target vectors for weight 4. -/
def fmtvTVecs4 : List (List ℤ) := [[0, 0, 0],  [0, -252, -24],  [0, 252, 96],  [0, 0, -24],
  [0, 0, -24],  [0, 0, 96],  [0, 0, -24],  [0, 0, 0]]
/-- FMTV to-generator span witnesses for weight 4. -/
def fmtvWitTG4 : List (ℤ × List ℤ) := [(1, [0, 0]),  (1, [-252, -24]),  (1, [252, 96]),
  (1, [0, -24]),  (1, [0, -24]),  (1, [0, 96]),  (1, [0, -24]),  (1, [0, 0])]
/-- Generator to-FMTV span witnesses for weight 4. -/
def fmtvWitGT4 : List (ℤ × List ℤ) := [(756, [0, -4, -1, 0, 0, 0, 0, 0]),
  (72, [0, 1, 1, 0, 0, 0, 0, 0])]
/-- Conjecture 3.11 basis vectors for weight 4. -/
def fesBasisBVecs4 : List (List ℤ) := [[2, 21, 6], [0, 54, -24], [0, -90, 12]]
/-- FES generator to Conjecture 3.11 span witnesses for weight 4. -/
def fesBasisWitUB4 : List (ℤ × List ℤ) := [(84, [42, 22, 23]),  (126, [0, -1, -2]),
  (84, [0, -5, -3])]


end SmallWeightCertData

end Papers.arxiv_2403_18075
