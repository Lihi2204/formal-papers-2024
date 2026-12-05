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
public import Papers.arxiv_2403_18075.FESBasisCertEval

/-!
# Weight-6 Equation Descriptors and Matrix Verification

Balanced descriptor tree `eqTree6` and chunked `checkEqIdx` proof for weight $6$.
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

section WeightSixEqData

/-- Chunk `0` of `eqTree6`. -/
def eqTree6_c0 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [.gen 0,  .gen 1,  .gen 2,  .gen 3,  .gen 4,  .gen 5,  .gen 6,
    .gen 7,  .rel (.base (.singlePos 6)),  .rel (.base (.singleNegEven 3)),
    .rel (.base (.depthTwoOne 6)),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 2, .pos 1, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 2, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 2, .pos 1, .neg 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 2, .neg 1, .neg 1])),
    .rel (.base (.rev [.pos 1, .neg 4, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 4, .neg 1])),
    .rel (.base (.rev [.pos 2, .neg 2, .pos 2])),
    .rel (.base (.rev [.neg 2, .neg 2, .neg 2])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .pos, .pos, .pos])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 1, .pos 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .pos 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 1, .pos 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .pos 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 1, .pos 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .pos 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .neg 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 1, .neg 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .neg 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .neg 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 1, .neg 1, .pos 1, .pos 1]))]
/-- Chunk `1` of `eqTree6`. -/
def eqTree6_c1 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .neg 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .pos 1, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .pos 1, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .pos 1, .neg 1, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 1, .pos 1, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .pos 1, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .neg 1, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .neg 1, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .neg 1, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .pos 1, .pos 1, .neg 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .pos 1, .pos 1, .neg 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .pos 1, .pos 1, .neg 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .neg 1, .pos 1, .neg 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .neg 1, .pos 1, .neg 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .pos 1, .neg 1, .neg 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 1, .pos 1, .pos 2])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .pos 1, .pos 2])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 1, .pos 1, .pos 2])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .pos 1, .pos 2])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 1, .pos 1, .pos 2])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .pos 1, .pos 2])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 1, .pos 1, .pos 2])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .pos 1, .pos 2])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 1, .neg 1, .pos 2])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .neg 1, .pos 2])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 1, .neg 1, .pos 2])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .neg 1, .pos 2])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 1, .neg 1, .pos 2])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .neg 1, .pos 2])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 1, .neg 1, .pos 2])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .neg 1, .pos 2]))]
/-- Chunk `2` of `eqTree6`. -/
def eqTree6_c2 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [.rel (.base (.rev [.pos 1, .pos 1, .pos 1, .pos 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .pos 1, .neg 2])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 1, .pos 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .pos 1, .neg 2])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 1, .pos 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .pos 1, .neg 2])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 1, .pos 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .pos 1, .neg 2])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 1, .neg 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .neg 1, .neg 2])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 1, .neg 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .neg 1, .neg 2])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 1, .neg 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .neg 1, .neg 2])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 1, .neg 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .neg 1, .neg 2])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 1, .pos 2, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .pos 2, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 1, .pos 2, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .pos 2, .pos 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 1, .pos 2, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .pos 2, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 1, .pos 2, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .pos 2, .pos 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 1, .neg 2, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .neg 2, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 1, .neg 2, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .neg 2, .pos 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 1, .neg 2, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .neg 2, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 1, .neg 2, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .neg 2, .pos 1]))]
/-- Chunk `3` of `eqTree6`. -/
def eqTree6_c3 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [.rel (.base (.rev [.pos 1, .pos 1, .pos 1, .pos 2, .neg 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .pos 2, .neg 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 1, .pos 2, .neg 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .pos 2, .neg 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 1, .pos 2, .neg 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .pos 2, .neg 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 1, .pos 2, .neg 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .pos 2, .neg 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 1, .neg 2, .neg 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .neg 2, .neg 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 1, .neg 2, .neg 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .neg 2, .neg 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 1, .neg 2, .neg 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .neg 2, .neg 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 1, .neg 2, .neg 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .neg 2, .neg 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 1, .pos 3])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .pos 3])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 1, .pos 3])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .pos 3])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 1, .pos 3])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .pos 3])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 1, .pos 3])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .pos 3])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 1, .neg 3])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .neg 3])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 1, .neg 3])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .neg 3])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 1, .neg 3])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .neg 3])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 1, .neg 3])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .neg 3]))]
/-- Chunk `4` of `eqTree6`. -/
def eqTree6_c4 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [.rel (.base (.rev [.neg 1, .pos 1, .pos 2, .pos 1, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 2, .pos 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 2, .pos 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 2, .pos 1, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 2, .pos 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 2, .pos 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 2, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 2, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 2, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 2, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 2, .pos 1, .neg 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 2, .pos 1, .neg 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 2, .pos 2])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 2, .pos 2])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 2, .pos 2])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 2, .pos 2])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 2, .pos 2])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 2, .pos 2])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 2, .pos 2])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 2, .pos 2])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 2, .neg 2])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 2, .neg 2])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 2, .neg 2])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 2, .neg 2])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 2, .neg 2])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 2, .neg 2])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 2, .neg 2])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 2, .neg 2])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 3, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 3, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 3, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 3, .pos 1]))]
/-- Chunk `5` of `eqTree6`. -/
def eqTree6_c5 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [.rel (.base (.rev [.pos 1, .pos 1, .neg 3, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 3, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 3, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 3, .pos 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 3, .neg 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 3, .neg 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 3, .neg 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 3, .neg 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 3, .neg 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 3, .neg 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 3, .neg 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 3, .neg 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 4])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 4])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 4])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 4])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 4])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 4])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 4])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 4])),
    .rel (.base (.rev [.pos 1, .pos 2, .pos 1, .pos 2])),
    .rel (.base (.rev [.neg 1, .pos 2, .pos 1, .pos 2])),
    .rel (.base (.rev [.pos 1, .neg 2, .pos 1, .pos 2])),
    .rel (.base (.rev [.neg 1, .neg 2, .pos 1, .pos 2])),
    .rel (.base (.rev [.pos 1, .pos 2, .neg 1, .pos 2])),
    .rel (.base (.rev [.neg 1, .pos 2, .neg 1, .pos 2])),
    .rel (.base (.rev [.pos 1, .neg 2, .neg 1, .pos 2])),
    .rel (.base (.rev [.neg 1, .neg 2, .neg 1, .pos 2])),
    .rel (.base (.rev [.pos 1, .pos 2, .pos 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .pos 2, .pos 1, .neg 2])),
    .rel (.base (.rev [.pos 1, .neg 2, .pos 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .neg 2, .pos 1, .neg 2]))]
/-- Chunk `6` of `eqTree6`. -/
def eqTree6_c6 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [.rel (.base (.rev [.pos 1, .pos 2, .neg 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .pos 2, .neg 1, .neg 2])),
    .rel (.base (.rev [.pos 1, .neg 2, .neg 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .neg 2, .neg 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .pos 2, .pos 2, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 2, .pos 2, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 2, .pos 2, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 2, .neg 2, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 2, .neg 2, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 2, .pos 2, .neg 1])),
    .rel (.base (.rev [.pos 1, .pos 2, .pos 3])),
    .rel (.base (.rev [.neg 1, .pos 2, .pos 3])),
    .rel (.base (.rev [.pos 1, .neg 2, .pos 3])),
    .rel (.base (.rev [.neg 1, .neg 2, .pos 3])),
    .rel (.base (.rev [.pos 1, .pos 2, .neg 3])),
    .rel (.base (.rev [.neg 1, .pos 2, .neg 3])),
    .rel (.base (.rev [.pos 1, .neg 2, .neg 3])),
    .rel (.base (.rev [.neg 1, .neg 2, .neg 3])),
    .rel (.base (.rev [.pos 1, .pos 3, .pos 2])),
    .rel (.base (.rev [.neg 1, .pos 3, .pos 2])),
    .rel (.base (.rev [.pos 1, .neg 3, .pos 2])),
    .rel (.base (.rev [.neg 1, .neg 3, .pos 2])),
    .rel (.base (.rev [.pos 1, .pos 3, .neg 2])),
    .rel (.base (.rev [.neg 1, .pos 3, .neg 2])),
    .rel (.base (.rev [.pos 1, .neg 3, .neg 2])),
    .rel (.base (.rev [.neg 1, .neg 3, .neg 2])),
    .rel (.base (.rev [.neg 1, .pos 4, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 4, .pos 1])),  .rel (.base (.rev [.pos 1, .pos 5])),
    .rel (.base (.rev [.neg 1, .pos 5])),  .rel (.base (.rev [.pos 1, .neg 5])),
    .rel (.base (.rev [.neg 1, .neg 5]))]
/-- Chunk `7` of `eqTree6`. -/
def eqTree6_c7 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [.rel (.base (.rev [.neg 2, .pos 1, .pos 1, .pos 2])),
    .rel (.base (.rev [.pos 2, .neg 1, .pos 1, .pos 2])),
    .rel (.base (.rev [.neg 2, .neg 1, .pos 1, .pos 2])),
    .rel (.base (.rev [.neg 2, .pos 1, .neg 1, .pos 2])),
    .rel (.base (.rev [.neg 2, .neg 1, .neg 1, .pos 2])),
    .rel (.base (.rev [.neg 2, .neg 1, .pos 1, .neg 2])),
    .rel (.base (.rev [.pos 2, .pos 1, .pos 3])),
    .rel (.base (.rev [.neg 2, .pos 1, .pos 3])),
    .rel (.base (.rev [.pos 2, .neg 1, .pos 3])),
    .rel (.base (.rev [.neg 2, .neg 1, .pos 3])),
    .rel (.base (.rev [.pos 2, .pos 1, .neg 3])),
    .rel (.base (.rev [.neg 2, .pos 1, .neg 3])),
    .rel (.base (.rev [.pos 2, .neg 1, .neg 3])),
    .rel (.base (.rev [.neg 2, .neg 1, .neg 3])),
    .rel (.base (.rev [.neg 2, .pos 2, .pos 2])),
    .rel (.base (.rev [.neg 2, .neg 2, .pos 2])),  .rel (.base (.rev [.pos 2, .pos 4])),
    .rel (.base (.rev [.neg 2, .pos 4])),  .rel (.base (.rev [.pos 2, .neg 4])),
    .rel (.base (.rev [.neg 2, .neg 4])),  .rel (.base (.rev [.neg 3, .pos 3])),
    .rel (.base (.stufflePos 3 [.pos 3])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .pos, .pos, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .pos, .pos, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .pos, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .pos, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .zero, .pos, .pos])),
    .rel (.base (.stufflePos 2 [.pos 2, .pos 2])),  .rel (.base (.stufflePos 2 [.pos 4])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .pos, .pos, .pos])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .neg, .pos, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .neg, .pos, .pos]))]
/-- Chunk `8` of `eqTree6`. -/
def eqTree6_c8 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .pos, .neg, .pos])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .pos, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .pos, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .neg, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .pos, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .pos, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .pos, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .neg, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .pos, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .zero, .pos, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .zero, .pos, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .zero, .neg, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .zero, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .zero, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .zero, .pos, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .zero, .pos, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .zero, .zero, .pos, .pos])),
    .rel (.base (.linShuffle [.pos] [.zero, .pos, .pos, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .pos, .pos, .zero, .pos])),
    .rel (.base (.linShuffle [.zero, .pos] [.zero, .zero, .pos, .pos])),
    .rel (.lift (.singleNegEven 1) [.neg 4]),  .rel (.base (.stufflePos 1 [.pos 1, .pos 4])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 4])),
    .rel (.base (.stufflePos 2 [.neg 2, .pos 2])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .neg, .pos, .pos])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .pos, .neg, .pos])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .pos, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .neg, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .neg, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .pos, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .pos, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .neg, .neg, .neg]))]
/-- Chunk `9` of `eqTree6`. -/
def eqTree6_c9 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .pos, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .neg, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .neg, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .pos, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .pos, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .neg, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .zero, .pos, .pos])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .zero, .neg, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .zero, .neg, .pos])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .zero, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .zero, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .zero, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .zero, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .zero, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .zero, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .pos, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .zero, .neg, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .zero, .pos, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .pos, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .zero, .neg, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .zero, .pos, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .zero, .pos, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .zero, .zero, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .zero, .zero, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.zero, .neg, .pos, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .pos, .neg, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .pos, .pos, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .neg, .pos, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.zero, .pos, .pos, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .pos, .zero, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .pos, .zero, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.zero, .zero, .pos, .pos, .neg]))]
/-- Chunk `10` of `eqTree6`. -/
def eqTree6_c10 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [.rel (.lift (.singleNegEven 1) [.neg 2, .pos 2]),
    .rel (.base (.stufflePos 1 [.pos 1, .pos 1, .pos 3])),
    .rel (.base (.stufflePos 1 [.pos 1, .pos 1, .neg 3])),
    .rel (.base (.stufflePos 1 [.pos 1, .pos 3, .pos 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 4])),
    .rel (.base (.stufflePos 1 [.neg 1, .neg 4])),
    .rel (.base (.stufflePos 1 [.neg 2, .pos 3])),
    .rel (.base (.stufflePos 1 [.pos 2, .neg 3])),
    .rel (.base (.stufflePos 1 [.neg 2, .neg 3])),
    .rel (.base (.stufflePos 2 [.neg 1, .pos 3])),
    .rel (.base (.stufflePos 2 [.pos 1, .neg 3])),
    .rel (.base (.stufflePos 2 [.neg 1, .neg 3])),
    .rel (.base (.stufflePos 3 [.neg 1, .pos 2])),
    .rel (.base (.stufflePos 3 [.pos 1, .neg 2])),
    .rel (.base (.stufflePos 3 [.neg 1, .neg 2])),
    .rel (.base (.stufflePos 4 [.neg 1, .pos 1])),
    .rel (.base (.stufflePos 4 [.neg 1, .neg 1])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .neg, .neg, .pos])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .neg, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .pos, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .neg, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .neg, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .neg, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .pos, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .neg, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .neg, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .zero, .neg, .pos])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .zero, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .zero, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .zero, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .zero, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .zero, .zero, .neg]))]
/-- Chunk `11` of `eqTree6`. -/
def eqTree6_c11 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .zero, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .neg, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .pos, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .zero, .neg, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .neg, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .pos, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .zero, .neg, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .zero, .neg, .pos])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .zero, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .zero, .zero, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .zero, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .zero, .zero, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .neg, .neg, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .neg, .pos, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .pos, .neg, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .neg, .neg, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.zero, .neg, .pos, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .pos, .neg, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .neg, .zero, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .pos, .zero, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .neg, .zero, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.zero, .pos, .zero, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .zero, .neg, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .zero, .pos, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .zero, .pos, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .zero, .zero, .pos, .neg])),
    .rel (.base (.linShuffle [.zero, .pos] [.neg, .zero, .pos, .pos])),
    .rel (.base (.linShuffle [.zero, .pos] [.zero, .neg, .pos, .pos])),
    .rel (.base (.linShuffle [.zero, .pos] [.zero, .zero, .neg, .pos])),
    .rel (.base (.linShuffle [.zero, .pos] [.zero, .zero, .pos, .neg])),
    .rel (.base (.linShuffle [.zero, .pos] [.zero, .zero, .zero, .neg])),
    .rel (.base (.linShuffle [.zero, .zero, .zero, .pos] [.zero, .neg]))]
/-- Chunk `12` of `eqTree6`. -/
def eqTree6_c12 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [.rel (.lift (.singleNegEven 1) [.pos 1, .pos 3]),
    .rel (.lift (.singleNegEven 1) [.neg 1, .neg 3]),
    .rel (.base (.stufflePos 1 [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1])),
    .rel (.base (.stufflePos 1 [.pos 1, .pos 1, .pos 1, .neg 2])),
    .rel (.base (.stufflePos 1 [.pos 1, .pos 1, .neg 2, .pos 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 1, .pos 3])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 1, .pos 3])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 1, .neg 3])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 1, .neg 3])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 2, .pos 2])),
    .rel (.base (.stufflePos 1 [.pos 1, .pos 2, .neg 2])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 2, .neg 2])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 3, .pos 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .neg 3, .pos 1])),
    .rel (.base (.stufflePos 1 [.neg 2, .pos 1, .pos 2])),
    .rel (.base (.stufflePos 1 [.neg 2, .pos 1, .neg 2])),
    .rel (.base (.stufflePos 2 [.neg 1, .pos 1, .pos 2])),
    .rel (.base (.stufflePos 2 [.pos 1, .neg 1, .pos 2])),
    .rel (.base (.stufflePos 2 [.neg 1, .neg 1, .pos 2])),
    .rel (.base (.stufflePos 2 [.neg 1, .pos 2, .pos 1])),
    .rel (.base (.stufflePos 2 [.neg 1, .pos 2, .neg 1])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .neg, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .neg, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .zero, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .zero, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .neg, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .neg, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .zero, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .zero, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .neg, .neg, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .neg, .neg, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .neg, .zero, .neg, .neg]))]
/-- Chunk `13` of `eqTree6`. -/
def eqTree6_c13 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [
    .rel (.base (.linShuffle [.pos] [.zero, .neg, .zero, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .zero, .neg, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .zero, .neg, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .zero, .zero, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .zero, .zero, .zero, .neg])),
    .rel (.base (.linShuffle [.pos, .zero, .zero, .pos, .pos] [.neg])),
    .rel (.base (.linShuffle [.zero, .pos, .pos, .zero, .pos] [.neg])),
    .rel (.lift (.singleNegEven 1) [.pos 1, .pos 1, .neg 2]),
    .rel (.lift (.singleNegEven 1) [.neg 1, .pos 1, .neg 2]),
    .rel (.lift (.singleNegEven 1) [.pos 1, .neg 1, .neg 2]),
    .rel (.lift (.singleNegEven 1) [.neg 1, .neg 1, .neg 2]),
    .rel (.lift (.singleNegEven 1) [.neg 1, .neg 2, .pos 1]),
    .rel (.lift (.singleNegEven 1) [.neg 1, .neg 2, .neg 1]),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 1, .pos 1, .pos 1, .pos 1])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 1, .pos 1, .pos 1, .pos 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 1, .pos 1, .pos 2])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 1, .pos 1, .pos 2])),
    .rel (.base (.stufflePos 1 [.pos 1, .pos 1, .neg 1, .pos 2])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 1, .pos 1, .neg 2])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 1, .pos 1, .neg 2])),
    .rel (.base (.stufflePos 1 [.pos 1, .pos 1, .neg 1, .neg 2])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 1, .pos 2, .pos 1])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 1, .pos 2, .pos 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 1, .neg 2, .pos 1])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 1, .neg 2, .pos 1])),
    .rel (.base (.stufflePos 1 [.pos 1, .pos 1, .pos 2, .neg 1])),
    .rel (.base (.stufflePos 1 [.pos 1, .pos 1, .neg 2, .neg 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .neg 1, .pos 3])),
    .rel (.base (.stufflePos 1 [.neg 1, .neg 1, .neg 3])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 2, .neg 2])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 3, .neg 1])),
    .rel (.base (.stufflePos 1 [.neg 2, .neg 1, .pos 2]))]
/-- Chunk `14` of `eqTree6`. -/
def eqTree6_c14 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [.rel (.base (.stufflePos 2 [.neg 1, .pos 1, .neg 2])),
    .rel (.base (.stufflePos 2 [.pos 1, .neg 1, .neg 2])),
    .rel (.base (.linShuffle [.zero, .pos] [.neg, .neg, .pos, .pos])),
    .rel (.base (.linShuffle [.zero, .pos] [.zero, .neg, .neg, .pos])),
    .rel (.base (.linShuffle [.zero, .pos] [.zero, .pos, .zero, .neg])),
    .rel (.lift (.singleNegEven 1) [.neg 1, .pos 1, .pos 2]),
    .rel (.lift (.singleNegEven 1) [.pos 1, .neg 1, .pos 2]),
    .rel (.lift (.singleNegEven 1) [.neg 1, .neg 1, .pos 2]),
    .rel (.lift (.depthTwoOne 3) [.neg 3]),
    .rel (.base (.stufflePos 1 [.neg 1, .neg 1, .pos 1, .pos 1, .pos 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 1, .neg 1, .pos 1, .pos 1])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 1, .neg 1, .pos 1, .pos 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 1, .pos 1, .neg 1, .pos 1])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 1, .pos 1, .neg 1, .pos 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 1, .pos 1, .pos 1, .neg 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .neg 1, .pos 1, .pos 2])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 1, .neg 1, .pos 2])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 1, .neg 1, .pos 2])),
    .rel (.base (.stufflePos 1 [.neg 1, .neg 1, .pos 1, .neg 2])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 1, .neg 2, .neg 1])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 1, .neg 2, .neg 1])),
    .rel (.base (.linShuffle [.zero, .pos] [.neg, .zero, .pos, .neg])),
    .rel (.base (.linShuffle [.zero, .pos] [.zero, .neg, .pos, .neg])),
    .rel (.lift (.depthTwoOne 5) [.neg 1]),
    .rel (.base (.stufflePos 1 [.neg 1, .neg 1, .neg 1, .pos 1, .pos 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .neg 1, .pos 1, .neg 1, .pos 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .neg 1, .pos 1, .pos 1, .neg 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .neg 1, .pos 2, .neg 1])),
    .rel (.base (.stufflePos 2 [.neg 1, .pos 1, .pos 1, .pos 1])),
    .rel (.base (.linShuffle [.zero, .pos] [.neg, .zero, .zero, .neg])),
    .rel (.lift (.singleNegEven 1) [.neg 1, .neg 1, .pos 1, .pos 1]),
    .rel (.lift (.singleNegEven 1) [.neg 1, .neg 1, .neg 1, .pos 1])]
/-- Chunk `15` of `eqTree6`. -/
def eqTree6_c15 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [
    .rel (.base (.linShuffle [.zero, .pos] [.neg, .neg, .pos, .neg])),
    .rel (.lift (.depthTwoOne 3) [.pos 2, .pos 1]),
    .rel (.base (.linShuffle [.zero, .pos, .pos] [.neg, .neg, .pos])),
    .rel (.lift (.linShuffle [.pos] [.neg, .pos, .pos, .pos]) [.neg 1]),
    .rel (.lift (.linShuffle [.pos] [.pos, .pos, .pos, .neg]) [.neg 1]),
    .rel (.lift (.linShuffle [.pos] [.neg, .pos, .zero, .pos]) [.neg 1])]
/-- Equation descriptors for weight 6. -/
def eqTree6 : BinTree (EqDesc) :=
  BinTree.node
    (
    BinTree.node
      (
      BinTree.node
        (BinTree.node (eqTree6_c0) (eqTree6_c1))
        (BinTree.node (eqTree6_c2) (eqTree6_c3)))
      (
      BinTree.node
        (BinTree.node (eqTree6_c4) (eqTree6_c5))
        (BinTree.node (eqTree6_c6) (eqTree6_c7))))
    (
    BinTree.node
      (
      BinTree.node
        (BinTree.node (eqTree6_c8) (eqTree6_c9))
        (BinTree.node (eqTree6_c10) (eqTree6_c11)))
      (
      BinTree.node
        (BinTree.node (eqTree6_c12) (eqTree6_c13))
        (BinTree.node (eqTree6_c14) (eqTree6_c15))))
private lemma certSix_heq_c0 :
    checkRangeChunk 486 32
      (checkEqIdx sTree6 cTree6 aTree6 eqTree6 9 256 486 6 8)
      0 = true := by
  decide
private lemma certSix_heq_c1 :
    checkRangeChunk 486 32
      (checkEqIdx sTree6 cTree6 aTree6 eqTree6 9 256 486 6 8)
      32 = true := by
  decide
private lemma certSix_heq_c2 :
    checkRangeChunk 486 32
      (checkEqIdx sTree6 cTree6 aTree6 eqTree6 9 256 486 6 8)
      64 = true := by
  decide
private lemma certSix_heq_c3 :
    checkRangeChunk 486 32
      (checkEqIdx sTree6 cTree6 aTree6 eqTree6 9 256 486 6 8)
      96 = true := by
  decide
private lemma certSix_heq_c4 :
    checkRangeChunk 486 32
      (checkEqIdx sTree6 cTree6 aTree6 eqTree6 9 256 486 6 8)
      128 = true := by
  decide
private lemma certSix_heq_c5 :
    checkRangeChunk 486 32
      (checkEqIdx sTree6 cTree6 aTree6 eqTree6 9 256 486 6 8)
      160 = true := by
  decide
private lemma certSix_heq_c6 :
    checkRangeChunk 486 32
      (checkEqIdx sTree6 cTree6 aTree6 eqTree6 9 256 486 6 8)
      192 = true := by
  decide
private lemma certSix_heq_c7 :
    checkRangeChunk 486 32
      (checkEqIdx sTree6 cTree6 aTree6 eqTree6 9 256 486 6 8)
      224 = true := by
  decide
private lemma certSix_heq_c8 :
    checkRangeChunk 486 32
      (checkEqIdx sTree6 cTree6 aTree6 eqTree6 9 256 486 6 8)
      256 = true := by
  decide
private lemma certSix_heq_c9 :
    checkRangeChunk 486 32
      (checkEqIdx sTree6 cTree6 aTree6 eqTree6 9 256 486 6 8)
      288 = true := by
  decide
private lemma certSix_heq_c10 :
    checkRangeChunk 486 32
      (checkEqIdx sTree6 cTree6 aTree6 eqTree6 9 256 486 6 8)
      320 = true := by
  decide
private lemma certSix_heq_c11 :
    checkRangeChunk 486 32
      (checkEqIdx sTree6 cTree6 aTree6 eqTree6 9 256 486 6 8)
      352 = true := by
  decide
private lemma certSix_heq_c12 :
    checkRangeChunk 486 32
      (checkEqIdx sTree6 cTree6 aTree6 eqTree6 9 256 486 6 8)
      384 = true := by
  decide
private lemma certSix_heq_c13 :
    checkRangeChunk 486 32
      (checkEqIdx sTree6 cTree6 aTree6 eqTree6 9 256 486 6 8)
      416 = true := by
  decide
private lemma certSix_heq_c14 :
    checkRangeChunk 486 32
      (checkEqIdx sTree6 cTree6 aTree6 eqTree6 9 256 486 6 8)
      448 = true := by
  decide
private lemma certSix_heq_c15 :
    checkRangeChunk 486 32
      (checkEqIdx sTree6 cTree6 aTree6 eqTree6 9 256 486 6 8)
      480 = true := by
  decide
/-- Chunked range verification for `certSix_heq`. -/
lemma certSix_heq :
    ∀ r < 486, checkEqIdx sTree6 cTree6 aTree6 eqTree6 9 256 486 6 8 r = true := by
  refine forall_lt_of_chunks (m := 16) (B := 32) (by omega) ?_
  refine ⟨?_, by simpa using certSix_heq_c15⟩
  refine ⟨?_, by simpa using certSix_heq_c14⟩
  refine ⟨?_, by simpa using certSix_heq_c13⟩
  refine ⟨?_, by simpa using certSix_heq_c12⟩
  refine ⟨?_, by simpa using certSix_heq_c11⟩
  refine ⟨?_, by simpa using certSix_heq_c10⟩
  refine ⟨?_, by simpa using certSix_heq_c9⟩
  refine ⟨?_, by simpa using certSix_heq_c8⟩
  refine ⟨?_, by simpa using certSix_heq_c7⟩
  refine ⟨?_, by simpa using certSix_heq_c6⟩
  refine ⟨?_, by simpa using certSix_heq_c5⟩
  refine ⟨?_, by simpa using certSix_heq_c4⟩
  refine ⟨?_, by simpa using certSix_heq_c3⟩
  refine ⟨?_, by simpa using certSix_heq_c2⟩
  refine ⟨?_, by simpa using certSix_heq_c1⟩
  refine ⟨?_, by simpa using certSix_heq_c0⟩
  trivial

end WeightSixEqData

end Papers.arxiv_2403_18075
