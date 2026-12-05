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

public import Papers.arxiv_2403_18075.FESBasisCert

/-!
# Weight-6 Index Trees

Balanced index trees (`sTree6`, `cTree6`, `rankTree6`, `pivTree6`) for weight $6$
($N = 486$).
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

section WeightSixIndexData

/-- Chunk `0` of `sTree6`. -/
def sTree6_c0 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1],
    [.neg 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1],
    [.pos 1, .neg 1, .pos 1, .pos 1, .pos 1, .pos 1],
    [.neg 1, .neg 1, .pos 1, .pos 1, .pos 1, .pos 1],
    [.pos 1, .pos 1, .neg 1, .pos 1, .pos 1, .pos 1],
    [.neg 1, .pos 1, .neg 1, .pos 1, .pos 1, .pos 1],
    [.pos 1, .neg 1, .neg 1, .pos 1, .pos 1, .pos 1],
    [.neg 1, .neg 1, .neg 1, .pos 1, .pos 1, .pos 1],
    [.pos 1, .pos 1, .pos 1, .neg 1, .pos 1, .pos 1],
    [.neg 1, .pos 1, .pos 1, .neg 1, .pos 1, .pos 1],
    [.pos 1, .neg 1, .pos 1, .neg 1, .pos 1, .pos 1],
    [.neg 1, .neg 1, .pos 1, .neg 1, .pos 1, .pos 1],
    [.pos 1, .pos 1, .neg 1, .neg 1, .pos 1, .pos 1],
    [.neg 1, .pos 1, .neg 1, .neg 1, .pos 1, .pos 1],
    [.pos 1, .neg 1, .neg 1, .neg 1, .pos 1, .pos 1],
    [.neg 1, .neg 1, .neg 1, .neg 1, .pos 1, .pos 1],
    [.pos 1, .pos 1, .pos 1, .pos 1, .neg 1, .pos 1],
    [.neg 1, .pos 1, .pos 1, .pos 1, .neg 1, .pos 1],
    [.pos 1, .neg 1, .pos 1, .pos 1, .neg 1, .pos 1],
    [.neg 1, .neg 1, .pos 1, .pos 1, .neg 1, .pos 1],
    [.pos 1, .pos 1, .neg 1, .pos 1, .neg 1, .pos 1],
    [.neg 1, .pos 1, .neg 1, .pos 1, .neg 1, .pos 1],
    [.pos 1, .neg 1, .neg 1, .pos 1, .neg 1, .pos 1],
    [.neg 1, .neg 1, .neg 1, .pos 1, .neg 1, .pos 1],
    [.pos 1, .pos 1, .pos 1, .neg 1, .neg 1, .pos 1],
    [.neg 1, .pos 1, .pos 1, .neg 1, .neg 1, .pos 1],
    [.pos 1, .neg 1, .pos 1, .neg 1, .neg 1, .pos 1],
    [.neg 1, .neg 1, .pos 1, .neg 1, .neg 1, .pos 1],
    [.pos 1, .pos 1, .neg 1, .neg 1, .neg 1, .pos 1],
    [.neg 1, .pos 1, .neg 1, .neg 1, .neg 1, .pos 1],
    [.pos 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 1],
    [.neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 1]]
/-- Chunk `1` of `sTree6`. -/
def sTree6_c1 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .neg 1],
    [.neg 1, .pos 1, .pos 1, .pos 1, .pos 1, .neg 1],
    [.pos 1, .neg 1, .pos 1, .pos 1, .pos 1, .neg 1],
    [.neg 1, .neg 1, .pos 1, .pos 1, .pos 1, .neg 1],
    [.pos 1, .pos 1, .neg 1, .pos 1, .pos 1, .neg 1],
    [.neg 1, .pos 1, .neg 1, .pos 1, .pos 1, .neg 1],
    [.pos 1, .neg 1, .neg 1, .pos 1, .pos 1, .neg 1],
    [.neg 1, .neg 1, .neg 1, .pos 1, .pos 1, .neg 1],
    [.pos 1, .pos 1, .pos 1, .neg 1, .pos 1, .neg 1],
    [.neg 1, .pos 1, .pos 1, .neg 1, .pos 1, .neg 1],
    [.pos 1, .neg 1, .pos 1, .neg 1, .pos 1, .neg 1],
    [.neg 1, .neg 1, .pos 1, .neg 1, .pos 1, .neg 1],
    [.pos 1, .pos 1, .neg 1, .neg 1, .pos 1, .neg 1],
    [.neg 1, .pos 1, .neg 1, .neg 1, .pos 1, .neg 1],
    [.pos 1, .neg 1, .neg 1, .neg 1, .pos 1, .neg 1],
    [.neg 1, .neg 1, .neg 1, .neg 1, .pos 1, .neg 1],
    [.pos 1, .pos 1, .pos 1, .pos 1, .neg 1, .neg 1],
    [.neg 1, .pos 1, .pos 1, .pos 1, .neg 1, .neg 1],
    [.pos 1, .neg 1, .pos 1, .pos 1, .neg 1, .neg 1],
    [.neg 1, .neg 1, .pos 1, .pos 1, .neg 1, .neg 1],
    [.pos 1, .pos 1, .neg 1, .pos 1, .neg 1, .neg 1],
    [.neg 1, .pos 1, .neg 1, .pos 1, .neg 1, .neg 1],
    [.pos 1, .neg 1, .neg 1, .pos 1, .neg 1, .neg 1],
    [.neg 1, .neg 1, .neg 1, .pos 1, .neg 1, .neg 1],
    [.pos 1, .pos 1, .pos 1, .neg 1, .neg 1, .neg 1],
    [.neg 1, .pos 1, .pos 1, .neg 1, .neg 1, .neg 1],
    [.pos 1, .neg 1, .pos 1, .neg 1, .neg 1, .neg 1],
    [.neg 1, .neg 1, .pos 1, .neg 1, .neg 1, .neg 1],
    [.pos 1, .pos 1, .neg 1, .neg 1, .neg 1, .neg 1],
    [.neg 1, .pos 1, .neg 1, .neg 1, .neg 1, .neg 1],
    [.pos 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1],
    [.neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1]]
/-- Chunk `2` of `sTree6`. -/
def sTree6_c2 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 1, .pos 1, .pos 1, .pos 1, .pos 2],
    [.neg 1, .pos 1, .pos 1, .pos 1, .pos 2],  [.pos 1, .neg 1, .pos 1, .pos 1, .pos 2],
    [.neg 1, .neg 1, .pos 1, .pos 1, .pos 2],  [.pos 1, .pos 1, .neg 1, .pos 1, .pos 2],
    [.neg 1, .pos 1, .neg 1, .pos 1, .pos 2],  [.pos 1, .neg 1, .neg 1, .pos 1, .pos 2],
    [.neg 1, .neg 1, .neg 1, .pos 1, .pos 2],  [.pos 1, .pos 1, .pos 1, .neg 1, .pos 2],
    [.neg 1, .pos 1, .pos 1, .neg 1, .pos 2],  [.pos 1, .neg 1, .pos 1, .neg 1, .pos 2],
    [.neg 1, .neg 1, .pos 1, .neg 1, .pos 2],  [.pos 1, .pos 1, .neg 1, .neg 1, .pos 2],
    [.neg 1, .pos 1, .neg 1, .neg 1, .pos 2],  [.pos 1, .neg 1, .neg 1, .neg 1, .pos 2],
    [.neg 1, .neg 1, .neg 1, .neg 1, .pos 2],  [.pos 1, .pos 1, .pos 1, .pos 1, .neg 2],
    [.neg 1, .pos 1, .pos 1, .pos 1, .neg 2],  [.pos 1, .neg 1, .pos 1, .pos 1, .neg 2],
    [.neg 1, .neg 1, .pos 1, .pos 1, .neg 2],  [.pos 1, .pos 1, .neg 1, .pos 1, .neg 2],
    [.neg 1, .pos 1, .neg 1, .pos 1, .neg 2],  [.pos 1, .neg 1, .neg 1, .pos 1, .neg 2],
    [.neg 1, .neg 1, .neg 1, .pos 1, .neg 2],  [.pos 1, .pos 1, .pos 1, .neg 1, .neg 2],
    [.neg 1, .pos 1, .pos 1, .neg 1, .neg 2],  [.pos 1, .neg 1, .pos 1, .neg 1, .neg 2],
    [.neg 1, .neg 1, .pos 1, .neg 1, .neg 2],  [.pos 1, .pos 1, .neg 1, .neg 1, .neg 2],
    [.neg 1, .pos 1, .neg 1, .neg 1, .neg 2],  [.pos 1, .neg 1, .neg 1, .neg 1, .neg 2],
    [.neg 1, .neg 1, .neg 1, .neg 1, .neg 2]]
/-- Chunk `3` of `sTree6`. -/
def sTree6_c3 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 1, .pos 1, .pos 1, .pos 2, .pos 1],
    [.neg 1, .pos 1, .pos 1, .pos 2, .pos 1],  [.pos 1, .neg 1, .pos 1, .pos 2, .pos 1],
    [.neg 1, .neg 1, .pos 1, .pos 2, .pos 1],  [.pos 1, .pos 1, .neg 1, .pos 2, .pos 1],
    [.neg 1, .pos 1, .neg 1, .pos 2, .pos 1],  [.pos 1, .neg 1, .neg 1, .pos 2, .pos 1],
    [.neg 1, .neg 1, .neg 1, .pos 2, .pos 1],  [.pos 1, .pos 1, .pos 1, .neg 2, .pos 1],
    [.neg 1, .pos 1, .pos 1, .neg 2, .pos 1],  [.pos 1, .neg 1, .pos 1, .neg 2, .pos 1],
    [.neg 1, .neg 1, .pos 1, .neg 2, .pos 1],  [.pos 1, .pos 1, .neg 1, .neg 2, .pos 1],
    [.neg 1, .pos 1, .neg 1, .neg 2, .pos 1],  [.pos 1, .neg 1, .neg 1, .neg 2, .pos 1],
    [.neg 1, .neg 1, .neg 1, .neg 2, .pos 1],  [.pos 1, .pos 1, .pos 1, .pos 2, .neg 1],
    [.neg 1, .pos 1, .pos 1, .pos 2, .neg 1],  [.pos 1, .neg 1, .pos 1, .pos 2, .neg 1],
    [.neg 1, .neg 1, .pos 1, .pos 2, .neg 1],  [.pos 1, .pos 1, .neg 1, .pos 2, .neg 1],
    [.neg 1, .pos 1, .neg 1, .pos 2, .neg 1],  [.pos 1, .neg 1, .neg 1, .pos 2, .neg 1],
    [.neg 1, .neg 1, .neg 1, .pos 2, .neg 1],  [.pos 1, .pos 1, .pos 1, .neg 2, .neg 1],
    [.neg 1, .pos 1, .pos 1, .neg 2, .neg 1],  [.pos 1, .neg 1, .pos 1, .neg 2, .neg 1],
    [.neg 1, .neg 1, .pos 1, .neg 2, .neg 1],  [.pos 1, .pos 1, .neg 1, .neg 2, .neg 1],
    [.neg 1, .pos 1, .neg 1, .neg 2, .neg 1],  [.pos 1, .neg 1, .neg 1, .neg 2, .neg 1],
    [.neg 1, .neg 1, .neg 1, .neg 2, .neg 1]]
/-- Chunk `4` of `sTree6`. -/
def sTree6_c4 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 1, .pos 1, .pos 1, .pos 3],
    [.neg 1, .pos 1, .pos 1, .pos 3],  [.pos 1, .neg 1, .pos 1, .pos 3],
    [.neg 1, .neg 1, .pos 1, .pos 3],  [.pos 1, .pos 1, .neg 1, .pos 3],
    [.neg 1, .pos 1, .neg 1, .pos 3],  [.pos 1, .neg 1, .neg 1, .pos 3],
    [.neg 1, .neg 1, .neg 1, .pos 3],  [.pos 1, .pos 1, .pos 1, .neg 3],
    [.neg 1, .pos 1, .pos 1, .neg 3],  [.pos 1, .neg 1, .pos 1, .neg 3],
    [.neg 1, .neg 1, .pos 1, .neg 3],  [.pos 1, .pos 1, .neg 1, .neg 3],
    [.neg 1, .pos 1, .neg 1, .neg 3],  [.pos 1, .neg 1, .neg 1, .neg 3],
    [.neg 1, .neg 1, .neg 1, .neg 3],  [.pos 1, .pos 1, .pos 2, .pos 1, .pos 1],
    [.neg 1, .pos 1, .pos 2, .pos 1, .pos 1],  [.pos 1, .neg 1, .pos 2, .pos 1, .pos 1],
    [.neg 1, .neg 1, .pos 2, .pos 1, .pos 1],  [.pos 1, .pos 1, .neg 2, .pos 1, .pos 1],
    [.neg 1, .pos 1, .neg 2, .pos 1, .pos 1],  [.pos 1, .neg 1, .neg 2, .pos 1, .pos 1],
    [.neg 1, .neg 1, .neg 2, .pos 1, .pos 1],  [.pos 1, .pos 1, .pos 2, .neg 1, .pos 1],
    [.neg 1, .pos 1, .pos 2, .neg 1, .pos 1],  [.pos 1, .neg 1, .pos 2, .neg 1, .pos 1],
    [.neg 1, .neg 1, .pos 2, .neg 1, .pos 1],  [.pos 1, .pos 1, .neg 2, .neg 1, .pos 1],
    [.neg 1, .pos 1, .neg 2, .neg 1, .pos 1],  [.pos 1, .neg 1, .neg 2, .neg 1, .pos 1],
    [.neg 1, .neg 1, .neg 2, .neg 1, .pos 1]]
/-- Chunk `5` of `sTree6`. -/
def sTree6_c5 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 1, .pos 1, .pos 2, .pos 1, .neg 1],
    [.neg 1, .pos 1, .pos 2, .pos 1, .neg 1],  [.pos 1, .neg 1, .pos 2, .pos 1, .neg 1],
    [.neg 1, .neg 1, .pos 2, .pos 1, .neg 1],  [.pos 1, .pos 1, .neg 2, .pos 1, .neg 1],
    [.neg 1, .pos 1, .neg 2, .pos 1, .neg 1],  [.pos 1, .neg 1, .neg 2, .pos 1, .neg 1],
    [.neg 1, .neg 1, .neg 2, .pos 1, .neg 1],  [.pos 1, .pos 1, .pos 2, .neg 1, .neg 1],
    [.neg 1, .pos 1, .pos 2, .neg 1, .neg 1],  [.pos 1, .neg 1, .pos 2, .neg 1, .neg 1],
    [.neg 1, .neg 1, .pos 2, .neg 1, .neg 1],  [.pos 1, .pos 1, .neg 2, .neg 1, .neg 1],
    [.neg 1, .pos 1, .neg 2, .neg 1, .neg 1],  [.pos 1, .neg 1, .neg 2, .neg 1, .neg 1],
    [.neg 1, .neg 1, .neg 2, .neg 1, .neg 1],  [.pos 1, .pos 1, .pos 2, .pos 2],
    [.neg 1, .pos 1, .pos 2, .pos 2],  [.pos 1, .neg 1, .pos 2, .pos 2],
    [.neg 1, .neg 1, .pos 2, .pos 2],  [.pos 1, .pos 1, .neg 2, .pos 2],
    [.neg 1, .pos 1, .neg 2, .pos 2],  [.pos 1, .neg 1, .neg 2, .pos 2],
    [.neg 1, .neg 1, .neg 2, .pos 2],  [.pos 1, .pos 1, .pos 2, .neg 2],
    [.neg 1, .pos 1, .pos 2, .neg 2],  [.pos 1, .neg 1, .pos 2, .neg 2],
    [.neg 1, .neg 1, .pos 2, .neg 2],  [.pos 1, .pos 1, .neg 2, .neg 2],
    [.neg 1, .pos 1, .neg 2, .neg 2],  [.pos 1, .neg 1, .neg 2, .neg 2],
    [.neg 1, .neg 1, .neg 2, .neg 2]]
/-- Chunk `6` of `sTree6`. -/
def sTree6_c6 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 1, .pos 1, .pos 3, .pos 1],
    [.neg 1, .pos 1, .pos 3, .pos 1],  [.pos 1, .neg 1, .pos 3, .pos 1],
    [.neg 1, .neg 1, .pos 3, .pos 1],  [.pos 1, .pos 1, .neg 3, .pos 1],
    [.neg 1, .pos 1, .neg 3, .pos 1],  [.pos 1, .neg 1, .neg 3, .pos 1],
    [.neg 1, .neg 1, .neg 3, .pos 1],  [.pos 1, .pos 1, .pos 3, .neg 1],
    [.neg 1, .pos 1, .pos 3, .neg 1],  [.pos 1, .neg 1, .pos 3, .neg 1],
    [.neg 1, .neg 1, .pos 3, .neg 1],  [.pos 1, .pos 1, .neg 3, .neg 1],
    [.neg 1, .pos 1, .neg 3, .neg 1],  [.pos 1, .neg 1, .neg 3, .neg 1],
    [.neg 1, .neg 1, .neg 3, .neg 1],  [.pos 1, .pos 1, .pos 4],  [.neg 1, .pos 1, .pos 4],
    [.pos 1, .neg 1, .pos 4],  [.neg 1, .neg 1, .pos 4],  [.pos 1, .pos 1, .neg 4],
    [.neg 1, .pos 1, .neg 4],  [.pos 1, .neg 1, .neg 4],  [.neg 1, .neg 1, .neg 4],
    [.pos 1, .pos 2, .pos 1, .pos 1, .pos 1],  [.neg 1, .pos 2, .pos 1, .pos 1, .pos 1],
    [.pos 1, .neg 2, .pos 1, .pos 1, .pos 1],  [.neg 1, .neg 2, .pos 1, .pos 1, .pos 1],
    [.pos 1, .pos 2, .neg 1, .pos 1, .pos 1],  [.neg 1, .pos 2, .neg 1, .pos 1, .pos 1],
    [.pos 1, .neg 2, .neg 1, .pos 1, .pos 1],  [.neg 1, .neg 2, .neg 1, .pos 1, .pos 1]]
/-- Chunk `7` of `sTree6`. -/
def sTree6_c7 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 1, .pos 2, .pos 1, .neg 1, .pos 1],
    [.neg 1, .pos 2, .pos 1, .neg 1, .pos 1],  [.pos 1, .neg 2, .pos 1, .neg 1, .pos 1],
    [.neg 1, .neg 2, .pos 1, .neg 1, .pos 1],  [.pos 1, .pos 2, .neg 1, .neg 1, .pos 1],
    [.neg 1, .pos 2, .neg 1, .neg 1, .pos 1],  [.pos 1, .neg 2, .neg 1, .neg 1, .pos 1],
    [.neg 1, .neg 2, .neg 1, .neg 1, .pos 1],  [.pos 1, .pos 2, .pos 1, .pos 1, .neg 1],
    [.neg 1, .pos 2, .pos 1, .pos 1, .neg 1],  [.pos 1, .neg 2, .pos 1, .pos 1, .neg 1],
    [.neg 1, .neg 2, .pos 1, .pos 1, .neg 1],  [.pos 1, .pos 2, .neg 1, .pos 1, .neg 1],
    [.neg 1, .pos 2, .neg 1, .pos 1, .neg 1],  [.pos 1, .neg 2, .neg 1, .pos 1, .neg 1],
    [.neg 1, .neg 2, .neg 1, .pos 1, .neg 1],  [.pos 1, .pos 2, .pos 1, .neg 1, .neg 1],
    [.neg 1, .pos 2, .pos 1, .neg 1, .neg 1],  [.pos 1, .neg 2, .pos 1, .neg 1, .neg 1],
    [.neg 1, .neg 2, .pos 1, .neg 1, .neg 1],  [.pos 1, .pos 2, .neg 1, .neg 1, .neg 1],
    [.neg 1, .pos 2, .neg 1, .neg 1, .neg 1],  [.pos 1, .neg 2, .neg 1, .neg 1, .neg 1],
    [.neg 1, .neg 2, .neg 1, .neg 1, .neg 1],  [.pos 1, .pos 2, .pos 1, .pos 2],
    [.neg 1, .pos 2, .pos 1, .pos 2],  [.pos 1, .neg 2, .pos 1, .pos 2],
    [.neg 1, .neg 2, .pos 1, .pos 2],  [.pos 1, .pos 2, .neg 1, .pos 2],
    [.neg 1, .pos 2, .neg 1, .pos 2],  [.pos 1, .neg 2, .neg 1, .pos 2],
    [.neg 1, .neg 2, .neg 1, .pos 2]]
/-- Chunk `8` of `sTree6`. -/
def sTree6_c8 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 1, .pos 2, .pos 1, .neg 2],
    [.neg 1, .pos 2, .pos 1, .neg 2],  [.pos 1, .neg 2, .pos 1, .neg 2],
    [.neg 1, .neg 2, .pos 1, .neg 2],  [.pos 1, .pos 2, .neg 1, .neg 2],
    [.neg 1, .pos 2, .neg 1, .neg 2],  [.pos 1, .neg 2, .neg 1, .neg 2],
    [.neg 1, .neg 2, .neg 1, .neg 2],  [.pos 1, .pos 2, .pos 2, .pos 1],
    [.neg 1, .pos 2, .pos 2, .pos 1],  [.pos 1, .neg 2, .pos 2, .pos 1],
    [.neg 1, .neg 2, .pos 2, .pos 1],  [.pos 1, .pos 2, .neg 2, .pos 1],
    [.neg 1, .pos 2, .neg 2, .pos 1],  [.pos 1, .neg 2, .neg 2, .pos 1],
    [.neg 1, .neg 2, .neg 2, .pos 1],  [.pos 1, .pos 2, .pos 2, .neg 1],
    [.neg 1, .pos 2, .pos 2, .neg 1],  [.pos 1, .neg 2, .pos 2, .neg 1],
    [.neg 1, .neg 2, .pos 2, .neg 1],  [.pos 1, .pos 2, .neg 2, .neg 1],
    [.neg 1, .pos 2, .neg 2, .neg 1],  [.pos 1, .neg 2, .neg 2, .neg 1],
    [.neg 1, .neg 2, .neg 2, .neg 1],  [.pos 1, .pos 2, .pos 3],  [.neg 1, .pos 2, .pos 3],
    [.pos 1, .neg 2, .pos 3],  [.neg 1, .neg 2, .pos 3],  [.pos 1, .pos 2, .neg 3],
    [.neg 1, .pos 2, .neg 3],  [.pos 1, .neg 2, .neg 3],  [.neg 1, .neg 2, .neg 3]]
/-- Chunk `9` of `sTree6`. -/
def sTree6_c9 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 1, .pos 3, .pos 1, .pos 1],
    [.neg 1, .pos 3, .pos 1, .pos 1],  [.pos 1, .neg 3, .pos 1, .pos 1],
    [.neg 1, .neg 3, .pos 1, .pos 1],  [.pos 1, .pos 3, .neg 1, .pos 1],
    [.neg 1, .pos 3, .neg 1, .pos 1],  [.pos 1, .neg 3, .neg 1, .pos 1],
    [.neg 1, .neg 3, .neg 1, .pos 1],  [.pos 1, .pos 3, .pos 1, .neg 1],
    [.neg 1, .pos 3, .pos 1, .neg 1],  [.pos 1, .neg 3, .pos 1, .neg 1],
    [.neg 1, .neg 3, .pos 1, .neg 1],  [.pos 1, .pos 3, .neg 1, .neg 1],
    [.neg 1, .pos 3, .neg 1, .neg 1],  [.pos 1, .neg 3, .neg 1, .neg 1],
    [.neg 1, .neg 3, .neg 1, .neg 1],  [.pos 1, .pos 3, .pos 2],  [.neg 1, .pos 3, .pos 2],
    [.pos 1, .neg 3, .pos 2],  [.neg 1, .neg 3, .pos 2],  [.pos 1, .pos 3, .neg 2],
    [.neg 1, .pos 3, .neg 2],  [.pos 1, .neg 3, .neg 2],  [.neg 1, .neg 3, .neg 2],
    [.pos 1, .pos 4, .pos 1],  [.neg 1, .pos 4, .pos 1],  [.pos 1, .neg 4, .pos 1],
    [.neg 1, .neg 4, .pos 1],  [.pos 1, .pos 4, .neg 1],  [.neg 1, .pos 4, .neg 1],
    [.pos 1, .neg 4, .neg 1],  [.neg 1, .neg 4, .neg 1]]
/-- Chunk `10` of `sTree6`. -/
def sTree6_c10 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 1, .pos 5],  [.neg 1, .pos 5],  [.pos 1, .neg 5],
    [.neg 1, .neg 5],  [.pos 2, .pos 1, .pos 1, .pos 1, .pos 1],
    [.neg 2, .pos 1, .pos 1, .pos 1, .pos 1],  [.pos 2, .neg 1, .pos 1, .pos 1, .pos 1],
    [.neg 2, .neg 1, .pos 1, .pos 1, .pos 1],  [.pos 2, .pos 1, .neg 1, .pos 1, .pos 1],
    [.neg 2, .pos 1, .neg 1, .pos 1, .pos 1],  [.pos 2, .neg 1, .neg 1, .pos 1, .pos 1],
    [.neg 2, .neg 1, .neg 1, .pos 1, .pos 1],  [.pos 2, .pos 1, .pos 1, .neg 1, .pos 1],
    [.neg 2, .pos 1, .pos 1, .neg 1, .pos 1],  [.pos 2, .neg 1, .pos 1, .neg 1, .pos 1],
    [.neg 2, .neg 1, .pos 1, .neg 1, .pos 1],  [.pos 2, .pos 1, .neg 1, .neg 1, .pos 1],
    [.neg 2, .pos 1, .neg 1, .neg 1, .pos 1],  [.pos 2, .neg 1, .neg 1, .neg 1, .pos 1],
    [.neg 2, .neg 1, .neg 1, .neg 1, .pos 1],  [.pos 2, .pos 1, .pos 1, .pos 1, .neg 1],
    [.neg 2, .pos 1, .pos 1, .pos 1, .neg 1],  [.pos 2, .neg 1, .pos 1, .pos 1, .neg 1],
    [.neg 2, .neg 1, .pos 1, .pos 1, .neg 1],  [.pos 2, .pos 1, .neg 1, .pos 1, .neg 1],
    [.neg 2, .pos 1, .neg 1, .pos 1, .neg 1],  [.pos 2, .neg 1, .neg 1, .pos 1, .neg 1],
    [.neg 2, .neg 1, .neg 1, .pos 1, .neg 1],  [.pos 2, .pos 1, .pos 1, .neg 1, .neg 1],
    [.neg 2, .pos 1, .pos 1, .neg 1, .neg 1],  [.pos 2, .neg 1, .pos 1, .neg 1, .neg 1],
    [.neg 2, .neg 1, .pos 1, .neg 1, .neg 1]]
/-- Chunk `11` of `sTree6`. -/
def sTree6_c11 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 2, .pos 1, .neg 1, .neg 1, .neg 1],
    [.neg 2, .pos 1, .neg 1, .neg 1, .neg 1],  [.pos 2, .neg 1, .neg 1, .neg 1, .neg 1],
    [.neg 2, .neg 1, .neg 1, .neg 1, .neg 1],  [.pos 2, .pos 1, .pos 1, .pos 2],
    [.neg 2, .pos 1, .pos 1, .pos 2],  [.pos 2, .neg 1, .pos 1, .pos 2],
    [.neg 2, .neg 1, .pos 1, .pos 2],  [.pos 2, .pos 1, .neg 1, .pos 2],
    [.neg 2, .pos 1, .neg 1, .pos 2],  [.pos 2, .neg 1, .neg 1, .pos 2],
    [.neg 2, .neg 1, .neg 1, .pos 2],  [.pos 2, .pos 1, .pos 1, .neg 2],
    [.neg 2, .pos 1, .pos 1, .neg 2],  [.pos 2, .neg 1, .pos 1, .neg 2],
    [.neg 2, .neg 1, .pos 1, .neg 2],  [.pos 2, .pos 1, .neg 1, .neg 2],
    [.neg 2, .pos 1, .neg 1, .neg 2],  [.pos 2, .neg 1, .neg 1, .neg 2],
    [.neg 2, .neg 1, .neg 1, .neg 2],  [.pos 2, .pos 1, .pos 2, .pos 1],
    [.neg 2, .pos 1, .pos 2, .pos 1],  [.pos 2, .neg 1, .pos 2, .pos 1],
    [.neg 2, .neg 1, .pos 2, .pos 1],  [.pos 2, .pos 1, .neg 2, .pos 1],
    [.neg 2, .pos 1, .neg 2, .pos 1],  [.pos 2, .neg 1, .neg 2, .pos 1],
    [.neg 2, .neg 1, .neg 2, .pos 1],  [.pos 2, .pos 1, .pos 2, .neg 1],
    [.neg 2, .pos 1, .pos 2, .neg 1],  [.pos 2, .neg 1, .pos 2, .neg 1],
    [.neg 2, .neg 1, .pos 2, .neg 1]]
/-- Chunk `12` of `sTree6`. -/
def sTree6_c12 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 2, .pos 1, .neg 2, .neg 1],
    [.neg 2, .pos 1, .neg 2, .neg 1],  [.pos 2, .neg 1, .neg 2, .neg 1],
    [.neg 2, .neg 1, .neg 2, .neg 1],  [.pos 2, .pos 1, .pos 3],  [.neg 2, .pos 1, .pos 3],
    [.pos 2, .neg 1, .pos 3],  [.neg 2, .neg 1, .pos 3],  [.pos 2, .pos 1, .neg 3],
    [.neg 2, .pos 1, .neg 3],  [.pos 2, .neg 1, .neg 3],  [.neg 2, .neg 1, .neg 3],
    [.pos 2, .pos 2, .pos 1, .pos 1],  [.neg 2, .pos 2, .pos 1, .pos 1],
    [.pos 2, .neg 2, .pos 1, .pos 1],  [.neg 2, .neg 2, .pos 1, .pos 1],
    [.pos 2, .pos 2, .neg 1, .pos 1],  [.neg 2, .pos 2, .neg 1, .pos 1],
    [.pos 2, .neg 2, .neg 1, .pos 1],  [.neg 2, .neg 2, .neg 1, .pos 1],
    [.pos 2, .pos 2, .pos 1, .neg 1],  [.neg 2, .pos 2, .pos 1, .neg 1],
    [.pos 2, .neg 2, .pos 1, .neg 1],  [.neg 2, .neg 2, .pos 1, .neg 1],
    [.pos 2, .pos 2, .neg 1, .neg 1],  [.neg 2, .pos 2, .neg 1, .neg 1],
    [.pos 2, .neg 2, .neg 1, .neg 1],  [.neg 2, .neg 2, .neg 1, .neg 1],
    [.pos 2, .pos 2, .pos 2],  [.neg 2, .pos 2, .pos 2],  [.pos 2, .neg 2, .pos 2],
    [.neg 2, .neg 2, .pos 2]]
/-- Chunk `13` of `sTree6`. -/
def sTree6_c13 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 2, .pos 2, .neg 2],  [.neg 2, .pos 2, .neg 2],
    [.pos 2, .neg 2, .neg 2],  [.neg 2, .neg 2, .neg 2],  [.pos 2, .pos 3, .pos 1],
    [.neg 2, .pos 3, .pos 1],  [.pos 2, .neg 3, .pos 1],  [.neg 2, .neg 3, .pos 1],
    [.pos 2, .pos 3, .neg 1],  [.neg 2, .pos 3, .neg 1],  [.pos 2, .neg 3, .neg 1],
    [.neg 2, .neg 3, .neg 1],  [.pos 2, .pos 4],  [.neg 2, .pos 4],  [.pos 2, .neg 4],
    [.neg 2, .neg 4],  [.pos 3, .pos 1, .pos 1, .pos 1],  [.neg 3, .pos 1, .pos 1, .pos 1],
    [.pos 3, .neg 1, .pos 1, .pos 1],  [.neg 3, .neg 1, .pos 1, .pos 1],
    [.pos 3, .pos 1, .neg 1, .pos 1],  [.neg 3, .pos 1, .neg 1, .pos 1],
    [.pos 3, .neg 1, .neg 1, .pos 1],  [.neg 3, .neg 1, .neg 1, .pos 1],
    [.pos 3, .pos 1, .pos 1, .neg 1],  [.neg 3, .pos 1, .pos 1, .neg 1],
    [.pos 3, .neg 1, .pos 1, .neg 1],  [.neg 3, .neg 1, .pos 1, .neg 1],
    [.pos 3, .pos 1, .neg 1, .neg 1],  [.neg 3, .pos 1, .neg 1, .neg 1],
    [.pos 3, .neg 1, .neg 1, .neg 1],  [.neg 3, .neg 1, .neg 1, .neg 1]]
/-- Chunk `14` of `sTree6`. -/
def sTree6_c14 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 3, .pos 1, .pos 2],  [.neg 3, .pos 1, .pos 2],
    [.pos 3, .neg 1, .pos 2],  [.neg 3, .neg 1, .pos 2],  [.pos 3, .pos 1, .neg 2],
    [.neg 3, .pos 1, .neg 2],  [.pos 3, .neg 1, .neg 2],  [.neg 3, .neg 1, .neg 2],
    [.pos 3, .pos 2, .pos 1],  [.neg 3, .pos 2, .pos 1],  [.pos 3, .neg 2, .pos 1],
    [.neg 3, .neg 2, .pos 1],  [.pos 3, .pos 2, .neg 1],  [.neg 3, .pos 2, .neg 1],
    [.pos 3, .neg 2, .neg 1],  [.neg 3, .neg 2, .neg 1],  [.pos 3, .pos 3],  [.neg 3, .pos 3],
    [.pos 3, .neg 3],  [.neg 3, .neg 3],  [.pos 4, .pos 1, .pos 1],  [.neg 4, .pos 1, .pos 1],
    [.pos 4, .neg 1, .pos 1],  [.neg 4, .neg 1, .pos 1],  [.pos 4, .pos 1, .neg 1],
    [.neg 4, .pos 1, .neg 1],  [.pos 4, .neg 1, .neg 1],  [.neg 4, .neg 1, .neg 1],
    [.pos 4, .pos 2],  [.neg 4, .pos 2],  [.pos 4, .neg 2],  [.neg 4, .neg 2]]
/-- Chunk `15` of `sTree6`. -/
def sTree6_c15 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 5, .pos 1],  [.neg 5, .pos 1],  [.pos 5, .neg 1],
    [.neg 5, .neg 1],  [.pos 6],  [.neg 6]]
/-- Column composition tree for weight 6. -/
def sTree6 : BinTree (List SignedIndex) :=
  BinTree.node
    (
    BinTree.node
      (
      BinTree.node (BinTree.node (sTree6_c0) (sTree6_c1)) (BinTree.node (sTree6_c2) (sTree6_c3)))
      (
      BinTree.node (BinTree.node (sTree6_c4) (sTree6_c5)) (BinTree.node (sTree6_c6) (sTree6_c7))))
    (
    BinTree.node
      (
      BinTree.node
        (BinTree.node (sTree6_c8) (sTree6_c9))
        (BinTree.node (sTree6_c10) (sTree6_c11)))
      (
      BinTree.node
        (BinTree.node (sTree6_c12) (sTree6_c13))
        (BinTree.node (sTree6_c14) (sTree6_c15))))
/-- Chunk `0` of `cTree6`. -/
def cTree6_c0 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(12, 484),  (13, 485),  (42, 480),  (43, 481),
    (58, 482),  (59, 483),  (72, 476),  (73, 477),  (88, 478),  (89, 479),  (102, 464),
    (103, 465),  (118, 466),  (119, 467),  (132, 428),  (133, 429),  (148, 430),  (149, 431),
    (162, 320),  (163, 321),  (178, 322),  (179, 323),  (552, 468),  (553, 469),  (568, 470),
    (569, 471),  (582, 456),  (583, 457),  (598, 458),  (599, 459),  (612, 420),  (613, 421)]
/-- Chunk `1` of `cTree6`. -/
def cTree6_c1 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(628, 422),  (629, 423),  (642, 312),  (643, 313),
    (658, 314),  (659, 315),  (808, 472),  (809, 473),  (824, 474),  (825, 475),  (838, 460),
    (839, 461),  (854, 462),  (855, 463),  (868, 424),  (869, 425),  (884, 426),  (885, 427),
    (898, 316),  (899, 317),  (914, 318),  (915, 319),  (1062, 448),  (1063, 449),
    (1078, 450),  (1079, 451),  (1092, 412),  (1093, 413),  (1108, 414),  (1109, 415),
    (1122, 304),  (1123, 305)]
/-- Chunk `2` of `cTree6`. -/
def cTree6_c2 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(1138, 306),  (1139, 307),  (1318, 452),  (1319, 453),
    (1334, 454),  (1335, 455),  (1348, 416),  (1349, 417),  (1364, 418),  (1365, 419),
    (1378, 308),  (1379, 309),  (1394, 310),  (1395, 311),  (1572, 388),  (1573, 389),
    (1588, 390),  (1589, 391),  (1602, 280),  (1603, 281),  (1618, 282),  (1619, 283),
    (1828, 392),  (1829, 393),  (1844, 394),  (1845, 395),  (1858, 284),  (1859, 285),
    (1874, 286),  (1875, 287),  (2082, 208),  (2083, 209)]
/-- Chunk `3` of `cTree6`. -/
def cTree6_c3 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(2098, 210),  (2099, 211),  (2338, 212),  (2339, 213),
    (2354, 214),  (2355, 215),  (8742, 432),  (8743, 433),  (8758, 434),  (8759, 435),
    (8772, 396),  (8773, 397),  (8788, 398),  (8789, 399),  (8802, 288),  (8803, 289),
    (8818, 290),  (8819, 291),  (8998, 436),  (8999, 437),  (9014, 438),  (9015, 439),
    (9028, 400),  (9029, 401),  (9044, 402),  (9045, 403),  (9058, 292),  (9059, 293),
    (9074, 294),  (9075, 295),  (9252, 372),  (9253, 373)]
/-- Chunk `4` of `cTree6`. -/
def cTree6_c4 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(9268, 374),  (9269, 375),  (9282, 264),  (9283, 265),
    (9298, 266),  (9299, 267),  (9508, 376),  (9509, 377),  (9524, 378),  (9525, 379),
    (9538, 268),  (9539, 269),  (9554, 270),  (9555, 271),  (9762, 192),  (9763, 193),
    (9778, 194),  (9779, 195),  (10018, 196),  (10019, 197),  (10034, 198),  (10035, 199),
    (12838, 440),  (12839, 441),  (12854, 442),  (12855, 443),  (12868, 404),  (12869, 405),
    (12884, 406),  (12885, 407),  (12898, 296),  (12899, 297)]
/-- Chunk `5` of `cTree6`. -/
def cTree6_c5 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(12914, 298),  (12915, 299),  (13094, 444),
    (13095, 445),  (13110, 446),  (13111, 447),  (13124, 408),  (13125, 409),  (13140, 410),
    (13141, 411),  (13154, 300),  (13155, 301),  (13170, 302),  (13171, 303),  (13348, 380),
    (13349, 381),  (13364, 382),  (13365, 383),  (13378, 272),  (13379, 273),  (13394, 274),
    (13395, 275),  (13604, 384),  (13605, 385),  (13620, 386),  (13621, 387),  (13634, 276),
    (13635, 277),  (13650, 278),  (13651, 279),  (13858, 200),  (13859, 201)]
/-- Chunk `6` of `cTree6`. -/
def cTree6_c6 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(13874, 202),  (13875, 203),  (14114, 204),
    (14115, 205),  (14130, 206),  (14131, 207),  (16932, 356),  (16933, 357),  (16948, 358),
    (16949, 359),  (16962, 248),  (16963, 249),  (16978, 250),  (16979, 251),  (17188, 360),
    (17189, 361),  (17204, 362),  (17205, 363),  (17218, 252),  (17219, 253),  (17234, 254),
    (17235, 255),  (17442, 176),  (17443, 177),  (17458, 178),  (17459, 179),  (17698, 180),
    (17699, 181),  (17714, 182),  (17715, 183),  (21028, 364),  (21029, 365)]
/-- Chunk `7` of `cTree6`. -/
def cTree6_c7 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(21044, 366),  (21045, 367),  (21058, 256),
    (21059, 257),  (21074, 258),  (21075, 259),  (21284, 368),  (21285, 369),  (21300, 370),
    (21301, 371),  (21314, 260),  (21315, 261),  (21330, 262),  (21331, 263),  (21538, 184),
    (21539, 185),  (21554, 186),  (21555, 187),  (21794, 188),  (21795, 189),  (21810, 190),
    (21811, 191),  (25122, 128),  (25123, 129),  (25138, 130),  (25139, 131),  (25378, 132),
    (25379, 133),  (25394, 134),  (25395, 135),  (29218, 136),  (29219, 137)]
/-- Chunk `8` of `cTree6`. -/
def cTree6_c8 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(29234, 138),  (29235, 139),  (29474, 140),
    (29475, 141),  (29490, 142),  (29491, 143),  (139812, 324),  (139813, 325),  (139828, 326),
    (139829, 327),  (139842, 216),  (139843, 217),  (139858, 218),  (139859, 219),
    (140068, 328),  (140069, 329),  (140084, 330),  (140085, 331),  (140098, 220),
    (140099, 221),  (140114, 222),  (140115, 223),  (140322, 144),  (140323, 145),
    (140338, 146),  (140339, 147),  (140578, 148),  (140579, 149),  (140594, 150),
    (140595, 151),  (143908, 332),  (143909, 333)]
/-- Chunk `9` of `cTree6`. -/
def cTree6_c9 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(143924, 334),  (143925, 335),  (143938, 224),
    (143939, 225),  (143954, 226),  (143955, 227),  (144164, 336),  (144165, 337),
    (144180, 338),  (144181, 339),  (144194, 228),  (144195, 229),  (144210, 230),
    (144211, 231),  (144418, 152),  (144419, 153),  (144434, 154),  (144435, 155),
    (144674, 156),  (144675, 157),  (144690, 158),  (144691, 159),  (148002, 96),
    (148003, 97),  (148018, 98),  (148019, 99),  (148258, 100),  (148259, 101),  (148274, 102),
    (148275, 103),  (152098, 104),  (152099, 105)]
/-- Chunk `10` of `cTree6`. -/
def cTree6_c10 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(152114, 106),  (152115, 107),  (152354, 108),
    (152355, 109),  (152370, 110),  (152371, 111),  (205348, 340),  (205349, 341),
    (205364, 342),  (205365, 343),  (205378, 232),  (205379, 233),  (205394, 234),
    (205395, 235),  (205604, 344),  (205605, 345),  (205620, 346),  (205621, 347),
    (205634, 236),  (205635, 237),  (205650, 238),  (205651, 239),  (205858, 160),
    (205859, 161),  (205874, 162),  (205875, 163),  (206114, 164),  (206115, 165),
    (206130, 166),  (206131, 167),  (209444, 348),  (209445, 349)]
/-- Chunk `11` of `cTree6`. -/
def cTree6_c11 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(209460, 350),  (209461, 351),  (209474, 240),
    (209475, 241),  (209490, 242),  (209491, 243),  (209700, 352),  (209701, 353),
    (209716, 354),  (209717, 355),  (209730, 244),  (209731, 245),  (209746, 246),
    (209747, 247),  (209954, 168),  (209955, 169),  (209970, 170),  (209971, 171),
    (210210, 172),  (210211, 173),  (210226, 174),  (210227, 175),  (213538, 112),
    (213539, 113),  (213554, 114),  (213555, 115),  (213794, 116),  (213795, 117),
    (213810, 118),  (213811, 119),  (217634, 120),  (217635, 121)]
/-- Chunk `12` of `cTree6`. -/
def cTree6_c12 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(217650, 122),  (217651, 123),  (217890, 124),
    (217891, 125),  (217906, 126),  (217907, 127),  (270882, 64),  (270883, 65),  (270898, 66),
    (270899, 67),  (271138, 68),  (271139, 69),  (271154, 70),  (271155, 71),  (274978, 72),
    (274979, 73),  (274994, 74),  (274995, 75),  (275234, 76),  (275235, 77),  (275250, 78),
    (275251, 79),  (336418, 80),  (336419, 81),  (336434, 82),  (336435, 83),  (336674, 84),
    (336675, 85),  (336690, 86),  (336691, 87),  (340514, 88),  (340515, 89)]
/-- Chunk `13` of `cTree6`. -/
def cTree6_c13 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(340530, 90),  (340531, 91),  (340770, 92),
    (340771, 93),  (340786, 94),  (340787, 95),  (2236962, 0),  (2236963, 1),  (2236978, 2),
    (2236979, 3),  (2237218, 4),  (2237219, 5),  (2237234, 6),  (2237235, 7),  (2241058, 8),
    (2241059, 9),  (2241074, 10),  (2241075, 11),  (2241314, 12),  (2241315, 13),
    (2241330, 14),  (2241331, 15),  (2302498, 16),  (2302499, 17),  (2302514, 18),
    (2302515, 19),  (2302754, 20),  (2302755, 21),  (2302770, 22),  (2302771, 23),
    (2306594, 24),  (2306595, 25)]
/-- Chunk `14` of `cTree6`. -/
def cTree6_c14 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(2306610, 26),  (2306611, 27),  (2306850, 28),
    (2306851, 29),  (2306866, 30),  (2306867, 31),  (3285538, 32),  (3285539, 33),
    (3285554, 34),  (3285555, 35),  (3285794, 36),  (3285795, 37),  (3285810, 38),
    (3285811, 39),  (3289634, 40),  (3289635, 41),  (3289650, 42),  (3289651, 43),
    (3289890, 44),  (3289891, 45),  (3289906, 46),  (3289907, 47),  (3351074, 48),
    (3351075, 49),  (3351090, 50),  (3351091, 51),  (3351330, 52),  (3351331, 53),
    (3351346, 54),  (3351347, 55),  (3355170, 56),  (3355171, 57)]
/-- Chunk `15` of `cTree6`. -/
def cTree6_c15 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(3355186, 58),  (3355187, 59),  (3355426, 60),
    (3355427, 61),  (3355442, 62),  (3355443, 63)]
/-- Sorted code lookup tree for weight 6. -/
def cTree6 : BinTree (ℕ × ℕ) :=
  BinTree.node
    (
    BinTree.node
      (
      BinTree.node (BinTree.node (cTree6_c0) (cTree6_c1)) (BinTree.node (cTree6_c2) (cTree6_c3)))
      (
      BinTree.node (BinTree.node (cTree6_c4) (cTree6_c5)) (BinTree.node (cTree6_c6) (cTree6_c7))))
    (
    BinTree.node
      (
      BinTree.node
        (BinTree.node (cTree6_c8) (cTree6_c9))
        (BinTree.node (cTree6_c10) (cTree6_c11)))
      (
      BinTree.node
        (BinTree.node (cTree6_c12) (cTree6_c13))
        (BinTree.node (cTree6_c14) (cTree6_c15))))
/-- Chunk `0` of `rankTree6`. -/
def rankTree6_c0 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [15,  107,  284,  320,  287,  397,  110,  410,  35,  374,  477,  480,
    103,  304,  481,  256,  34,  202,  278,  482,  112,  329,  475,  37,  23,  38,  117,  259,
    115,  330,  113,  120]
/-- Chunk `1` of `rankTree6`. -/
def rankTree6_c1 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [33,  305,  365,  346,  111,  276,  356,  301,  109,  40,  116,  41,
    114,  203,  39,  350,  108,  121,  204,  119,  201,  357,  118,  302,  200,  122,  351,
    124,  36,  123,  352,  273]
/-- Chunk `2` of `rankTree6`. -/
def rankTree6_c2 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [106,  4,  341,  242,  364,  407,  296,  406,  205,  435,  408,  426,
    470,  316,  427,  197,  257,  131,  381,  472,  452,  386,  473,  306,  258,  52,  391,
    53,  136,  298,  137,  138]
/-- Chunk `3` of `rankTree6`. -/
def rankTree6_c3 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [105,  344,  447,  483,  390,  476,  484,  354,  334,  449,  438,
    398,  297,  59,  355,  308,  345,  322,  299,  404,  146,  455,  439,  198,  385,  348,
    453,  309,  478,  317,  343,  151]
/-- Chunk `4` of `rankTree6`. -/
def rankTree6_c4 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [195,  319,  387,  275,  459,  336,  441,  69,  311,  324,  467,
    461,  310,  338,  460,  243,  104,  321,  442,  272,  7,  471,  318,  450,  214,  286,
    241,  456,  157,  159,  8,  312]
/-- Chunk `5` of `rankTree6`. -/
def rankTree6_c5 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [213,  266,  76,  403,  215,  9,  463,  78,  156,  77,  158,  274,
    216,  314,  160,  10,  263,  1,  417,  32,  371,  375,  464,  462,  347,  409,  443,  432,
    465,  423,  359,  164]
/-- Chunk `6` of `rankTree6`. -/
def rankTree6_c6 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [264,  332,  433,  468,  362,  428,  380,  451,  389,  307,  279,
    327,  171,  399,  372,  244,  315,  377,  412,  419,  260,  366,  373,  363,  55,  210,
    142,  64,  207,  335,  58,  211]
/-- Chunk `7` of `rankTree6`. -/
def rankTree6_c7 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [140,  61,  57,  149,  25,  63,  144,  212,  139,  145,  143,  148,
    141,  147,  353,  65,  56,  62,  209,  150,  208,  333,  60,  454,  196,  3,  448,  485,
    369,  402,  325,  175]
/-- Chunk `8` of `rankTree6`. -/
def rankTree6_c8 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [388,  349,  401,  446,  224,  97,  361,  444,  166,  2,  226,  300,
    466,  328,  313,  180,  20,  283,  98,  434,  179,  181,  424,  384,  280,  395,  394,
    250,  413,  339,  430,  396]
/-- Chunk `9` of `rankTree6`. -/
def rankTree6_c9 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [165,  219,  86,  479,  167,  220,  88,  90,  218,  170,  87,  172,
    168,  89,  169,  411,  282,  405,  414,  422,  378,  342,  431,  331,  261,  418,  11,
    294,  185,  295,  102,  12]
/-- Chunk `10` of `rankTree6`. -/
def rankTree6_c10 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [21,  290,  367,  292,  42,  48,  469,  51,  45,  206,  47,  474,
    43,  49,  127,  135,  24,  50,  130,  326,  17,  379,  46,  277,  125,  133,  129,  54,
    44,  132,  128,  370]
/-- Chunk `11` of `rankTree6`. -/
def rankTree6_c11 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [126,  134,  358,  376,  30,  285,  416,  393,  233,  457,  303,
    436,  186,  288,  235,  445,  234,  188,  187,  265,  94,  176,  247,  382,  174,  248,
    95,  178,  19,  96,  199,  429]
/-- Chunk `12` of `rankTree6`. -/
def rankTree6_c12 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [223,  177,  360,  225,  281,  383,  236,  237,  415,  289,  267,
    400,  79,  28,  80,  163,  161,  83,  27,  85,  18,  82,  81,  217,  31,  84,  162,  440,
    271,  192,  13,  392]
/-- Chunk `13` of `rankTree6`. -/
def rankTree6_c13 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [323,  262,  193,  14,  228,  183,  251,  231,  229,  230,  245,
    184,  269,  239,  437,  255,  26,  70,  152,  74,  67,  72,  154,  75,  66,  71,  153,
    155,  68,  73,  337,  340]
/-- Chunk `14` of `rankTree6`. -/
def rankTree6_c14 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [189,  190,  368,  425,  253,  238,  420,  191,  99,  227,  182,
    100,  249,  246,  421,  101,  22,  240,  458,  16,  173,  29,  222,  92,  221,  91,  268,
    93,  270,  194,  291,  254]
/-- Chunk `15` of `rankTree6`. -/
def rankTree6_c15 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [6, 252, 232, 293, 0, 5]
/-- Column pivot rank map for weight 6. -/
def rankTree6 : BinTree (ℕ) :=
  BinTree.node
    (
    BinTree.node
      (
      BinTree.node
        (BinTree.node (rankTree6_c0) (rankTree6_c1))
        (BinTree.node (rankTree6_c2) (rankTree6_c3)))
      (
      BinTree.node
        (BinTree.node (rankTree6_c4) (rankTree6_c5))
        (BinTree.node (rankTree6_c6) (rankTree6_c7))))
    (
    BinTree.node
      (
      BinTree.node
        (BinTree.node (rankTree6_c8) (rankTree6_c9))
        (BinTree.node (rankTree6_c10) (rankTree6_c11)))
      (
      BinTree.node
        (BinTree.node (rankTree6_c12) (rankTree6_c13))
        (BinTree.node (rankTree6_c14) (rankTree6_c15))))
/-- Chunk `0` of `pivTree6`. -/
def pivTree6_c0 : BinTree (ℕ) :=
  BinTree.ofList (486) 5 16 [484,  177,  265,  249,  65,  485,  480,  148,  158,  165,  175,
    314,  319,  414,  419,  0,  467,  340,  404,  380,  272,  320,  464,  24,  336,  228,  432,
    402,  397,  469,  356,  408]
/-- Chunk `1` of `pivTree6`. -/
def pivTree6_c1 : BinTree (ℕ) :=
  BinTree.ofList (486) 5 16 [179,  32,  16,  8,  60,  23,  25,  46,  41,  43,  324,  332,  348,
    328,  342,  330,  325,  333,  337,  327,  89,  91,  347,  216,  240,  226,  222,  109,
    246,  225,  241,  229]
/-- Chunk `2` of `pivTree6`. -/
def pivTree6_c2 : BinTree (ℕ) :=
  BinTree.ofList (486) 5 16 [219,  239,  440,  436,  444,  135,  433,  441,  437,  445,  435,
    439,  162,  169,  167,  396,  398,  406,  405,  401,  409,  403,  290,  298,  294,  301,
    295,  473,  471,  475,  372,  378]
/-- Chunk `3` of `pivTree6`. -/
def pivTree6_c3 : BinTree (ℕ) :=
  BinTree.ofList (486) 5 16 [381,  261,  274,  456,  459,  463,  318,  12,  144,  96,  64,  1,
    48,  40,  6,  36,  20,  30,  44,  28,  42,  26,  54,  51,  31,  49,  57,  61,  59,  344,
    352,  334]
/-- Chunk `4` of `pivTree6`. -/
def pivTree6_c4 : BinTree (ℕ) :=
  BinTree.ofList (486) 5 16 [350,  346,  338,  81,  349,  345,  353,  335,  92,  94,  95,  232,
    224,  236,  218,  234,  230,  233,  116,  237,  235,  227,  243,  127,  434,  442,  438,
    443,  168,  156,  170,  157]
/-- Chunk `5` of `pivTree6`. -/
def pivTree6_c5 : BinTree (ℕ) :=
  BinTree.ofList (486) 5 16 [174,  400,  410,  399,  191,  288,  264,  292,  300,  302,  297,
    204,  299,  468,  376,  255,  373,  385,  379,  276,  271,  277,  458,  421,  427,  316,
    364,  370,  369,  448,  449,  455]
/-- Chunk `6` of `pivTree6`. -/
def pivTree6_c6 : BinTree (ℕ) :=
  BinTree.ofList (486) 5 16 [413,  418,  477,  128,  248,  79,  119,  382,  56,  52,  17,  45,
    50,  72,  329,  220,  244,  242,  217,  223,  231,  160,  152,  164,  172,  407,  296,
    289,  293,  472,  470,  384]
/-- Chunk `7` of `pivTree6`. -/
def pivTree6_c7 : BinTree (ℕ) :=
  BinTree.ofList (486) 5 16 [260,  387,  266,  457,  420,  424,  425,  423,  482,  360,  368,
    366,  390,  391,  453,  429,  465,  154,  67,  143,  207,  426,  461,  374,  377,  460,
    283,  422,  481,  452,  479,  431]
/-- Chunk `8` of `pivTree6`. -/
def pivTree6_c8 : BinTree (ℕ) :=
  BinTree.ofList (486) 5 16 [15,  80,  88,  27,  212,  312,  417,  176,  192,  371,  161,  394,
    474,  428,  476,  412,  147,  63,  171,  131,  37,  343,  18,  202,  280,  388,  304,  273,
    2,  357,  153,  4]
/-- Chunk `9` of `pivTree6`. -/
def pivTree6_c9 : BinTree (ℕ) :=
  BinTree.ofList (486) 5 16 [365,  393,  321,  478,  323,  483,  315,  317,  70,  108,  93,
    114,  267,  39,  55,  362,  13,  33,  87,  201,  111,  123,  140,  136,  159,  270,  173,
    208,  77,  125,  150,  129]
/-- Chunk `10` of `pivTree6`. -/
def pivTree6_c10 : BinTree (ℕ) :=
  BinTree.ofList (486) 5 16 [3,  145,  113,  416,  137,  254,  339,  203,  269,  21,  29,  311,
    193,  245,  104,  221,  133,  446,  141,  285,  447,  66,  309,  126,  97,  112,  35,  184,
    121,  257,  47,  58]
/-- Chunk `11` of `pivTree6`. -/
def pivTree6_c11 : BinTree (ℕ) :=
  BinTree.ofList (486) 5 16 [62,  238,  103,  110,  38,  53,  354,  190,  386,  262,  196,
    215,  68,  34,  213,  322,  450,  252,  351,  180,  206,  214,  9,  181,  355,  209,  308,
    341,  198,  82,  375,  389]
/-- Chunk `12` of `pivTree6`. -/
def pivTree6_c12 : BinTree (ℕ) :=
  BinTree.ofList (486) 5 16 [279,  120,  85,  130,  256,  200,  100,  90,  415,  359,  282,
    281,  287,  5,  107,  205,  395,  258,  253,  163,  115,  305,  71,  69,  74,  185,  7,
    303,  210,  284,  306,  392]
/-- Chunk `13` of `pivTree6`. -/
def pivTree6_c13 : BinTree (ℕ) :=
  BinTree.ofList (486) 5 16 [358,  178,  313,  211,  454,  462,  307,  189,  278,  451,  75,
    78,  197,  383,  286,  310,  187,  194,  275,  73,  363,  430,  106,  118,  411,  134,
    146,  186,  263,  367,  259,  98]
/-- Chunk `14` of `pivTree6`. -/
def pivTree6_c14 : BinTree (ℕ) :=
  BinTree.ofList (486) 5 16 [250,  105,  151,  199,  84,  122,  247,  117,  155,  361,  466,
    132,  142,  139,  183,  166,  182,  188,  268,  138,  195,  326,  76,  149,  83,  86,  331,
    22,  101,  10,  124,  291]
/-- Chunk `15` of `pivTree6`. -/
def pivTree6_c15 : BinTree (ℕ) :=
  BinTree.ofList (486) 5 16 [11, 14, 19, 99, 102, 251]
/-- Step pivot column map for weight 6. -/
def pivTree6 : BinTree (ℕ) :=
  BinTree.node
    (
    BinTree.node
      (
      BinTree.node
        (BinTree.node (pivTree6_c0) (pivTree6_c1))
        (BinTree.node (pivTree6_c2) (pivTree6_c3)))
      (
      BinTree.node
        (BinTree.node (pivTree6_c4) (pivTree6_c5))
        (BinTree.node (pivTree6_c6) (pivTree6_c7))))
    (
    BinTree.node
      (
      BinTree.node
        (BinTree.node (pivTree6_c8) (pivTree6_c9))
        (BinTree.node (pivTree6_c10) (pivTree6_c11)))
      (
      BinTree.node
        (BinTree.node (pivTree6_c12) (pivTree6_c13))
        (BinTree.node (pivTree6_c14) (pivTree6_c15))))

end WeightSixIndexData

end Papers.arxiv_2403_18075
