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

public import Papers.arxiv_2403_18075.FESBasisDataFiveA
public import Papers.arxiv_2403_18075.FESBasisCertEval

/-!
# Verified FES Certificate and Span Witnesses for Weight 5

Balanced `(L, U)` trees, chunked verification (`fesCertFive`), and FMTV/Conjecture 3.11
integer span witnesses for weight $5$.
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

section WeightFiveCertData

/-- Chunk `0` of `uTree5`. -/
def uTree5_c0 : BinTree (IntRow) :=
  BinTree.ofList ([]) 5 16 [[⟨89, 1⟩],  [⟨161, -1⟩],  [⟨91, 1⟩],  [⟨160, 1⟩],  [⟨0, 1⟩],
    [⟨10, 1⟩],  [⟨17, 1⟩],  [⟨27, 1⟩],  [⟨96, 1⟩],  [⟨101, 1⟩],  [⟨124, 1⟩],  [⟨129, 1⟩],
    [⟨136, 1⟩],  [⟨156, 1⟩],  [⟨138, 1⟩],  [⟨104, 1⟩],  [⟨152, 1⟩],  [⟨140, 1⟩],
    [⟨6, 1⟩, ⟨12, 1⟩],  [⟨19, -1⟩, ⟨25, 1⟩],  [⟨32, 1⟩, ⟨108, 1⟩],  [⟨48, 1⟩, ⟨72, 1⟩],
    [⟨54, 1⟩, ⟨78, 1⟩],  [⟨64, 1⟩],  [⟨144, 1⟩],  [⟨132, 1⟩],  [⟨88, 1⟩],  [⟨16, 5⟩, ⟨24, 1⟩],
    [⟨2, -1⟩, ⟨8, 1⟩],  [⟨3, 1⟩, ⟨24, 1⟩],  [⟨5, 1⟩, ⟨20, 1⟩],  [⟨3, 2⟩, ⟨6, 1⟩]]
/-- Chunk `1` of `uTree5`. -/
def uTree5_c1 : BinTree (IntRow) :=
  BinTree.ofList ([]) 5 16 [[⟨7, -1⟩, ⟨28, 1⟩],  [⟨9, 1⟩, ⟨18, 1⟩],  [⟨13, -1⟩, ⟨22, 1⟩],
    [⟨15, 1⟩, ⟨30, 1⟩],  [⟨23, 1⟩, ⟨29, 1⟩],  [⟨32, 2⟩, ⟨48, 1⟩],  [⟨48, -1⟩],
    [⟨33, -1⟩, ⟨116, 1⟩],  [⟨35, 1⟩, ⟨120, 1⟩],  [⟨37, 1⟩, ⟨118, 1⟩],  [⟨38, 1⟩, ⟨114, 1⟩],
    [⟨40, -1⟩, ⟨109, 1⟩],  [⟨41, 1⟩, ⟨117, 1⟩],  [⟨43, -1⟩, ⟨121, 1⟩],  [⟨44, 1⟩, ⟨111, 1⟩],
    [⟨45, -1⟩, ⟨119, 1⟩],  [⟨51, 1⟩, ⟨84, 1⟩],  [⟨53, 1⟩, ⟨82, 1⟩],  [⟨57, 1⟩, ⟨81, 1⟩],
    [⟨58, 1⟩, ⟨77, 1⟩],  [⟨60, 1⟩, ⟨75, 1⟩],  [⟨94, 1⟩, ⟨135, 1⟩],  [⟨99, 1⟩, ⟨102, 1⟩],
    [⟨106, -1⟩, ⟨157, 1⟩],  [⟨106, 1⟩],  [⟨143, 1⟩, ⟨155, 1⟩],  [⟨5, 3⟩, ⟨15, 1⟩],
    [⟨1, -5⟩, ⟨3, 1⟩],  [⟨39, -1⟩, ⟨122, 1⟩],  [⟨59, -1⟩, ⟨85, 1⟩],  [⟨11, -1⟩, ⟨26, 1⟩],
    [⟨34, -1⟩, ⟨112, 1⟩]]
/-- Chunk `2` of `uTree5`. -/
def uTree5_c2 : BinTree (IntRow) :=
  BinTree.ofList ([]) 5 16 [[⟨36, -1⟩, ⟨110, 1⟩],  [⟨42, 1⟩, ⟨113, 1⟩],  [⟨46, -1⟩, ⟨115, 1⟩],
    [⟨47, 1⟩, ⟨123, 1⟩],  [⟨49, -1⟩, ⟨80, 1⟩],  [⟨55, -1⟩, ⟨86, 1⟩],  [⟨56, -1⟩, ⟨73, 1⟩],
    [⟨61, -1⟩, ⟨83, 1⟩],  [⟨62, -1⟩, ⟨79, 1⟩],  [⟨63, 1⟩, ⟨87, 1⟩],  [⟨65, -1⟩, ⟨148, 1⟩],
    [⟨66, -1⟩, ⟨146, 1⟩],  [⟨67, 1⟩, ⟨150, 1⟩],  [⟨68, -1⟩, ⟨145, 1⟩],  [⟨69, 1⟩, ⟨149, 1⟩],
    [⟨70, 1⟩, ⟨147, 1⟩],  [⟨92, -1⟩, ⟨133, 1⟩],  [⟨93, 1⟩, ⟨137, 1⟩],  [⟨97, -1⟩, ⟨100, 1⟩],
    [⟨107, 1⟩, ⟨159, 1⟩],  [⟨125, -1⟩, ⟨128, 1⟩],  [⟨19, 3⟩, ⟨22, 2⟩],  [⟨94, 2⟩, ⟨155, 1⟩],
    [⟨71, -1⟩, ⟨151, 1⟩],  [⟨50, -1⟩, ⟨76, 1⟩],  [⟨52, -1⟩, ⟨74, 1⟩],  [⟨90, -1⟩, ⟨134, 1⟩],
    [⟨95, -1⟩, ⟨139, 1⟩],  [⟨127, 1⟩, ⟨130, 1⟩],  [⟨141, -1⟩, ⟨154, 1⟩],  [⟨154, 1⟩],
    [⟨95, 2⟩, ⟨105, 1⟩, ⟨131, 1⟩]]
/-- Chunk `3` of `uTree5`. -/
def uTree5_c3 : BinTree (IntRow) :=
  BinTree.ofList ([]) 5 16 [[⟨11, 2⟩, ⟨14, 2⟩, ⟨23, 1⟩, ⟨31, 1⟩],
    [⟨4, 3⟩, ⟨9, -1⟩, ⟨11, 1⟩, ⟨14, 1⟩],  [⟨92, 1⟩, ⟨125, 1⟩],
    [⟨11, 2⟩, ⟨14, 1⟩, ⟨21, 1⟩, ⟨31, 1⟩],  [⟨38, 1⟩, ⟨44, 3⟩, ⟨54, 2⟩],
    [⟨51, 1⟩, ⟨54, 2⟩, ⟨75, 3⟩],  [⟨40, 4⟩, ⟨73, 1⟩, ⟨75, -1⟩],  [⟨68, 2⟩, ⟨98, 1⟩, ⟨142, 1⟩],
    [⟨41, 2⟩, ⟨42, 1⟩, ⟨53, 1⟩, ⟨69, 1⟩, ⟨93, 1⟩],  [⟨2, 4⟩, ⟨5, -1⟩, ⟨28, 1⟩],
    [⟨5, 3⟩, ⟨22, 2⟩, ⟨28, 3⟩],  [⟨40, 3⟩, ⟨52, 1⟩, ⟨68, 1⟩],
    [⟨34, 2⟩, ⟨57, 1⟩, ⟨83, 1⟩, ⟨119, 1⟩, ⟨122, 1⟩],
    [⟨3, 3⟩, ⟨5, 3⟩, ⟨35, 3⟩, ⟨38, 1⟩, ⟨51, 2⟩],  [⟨105, -1⟩, ⟨158, 1⟩],  [⟨105, 1⟩],
    [⟨126, 1⟩, ⟨153, 1⟩],  [⟨107, -3⟩, ⟨155, 1⟩],  [⟨90, 1⟩, ⟨153, 1⟩],  [⟨142, -1⟩, ⟨153, 1⟩],
    [⟨153, 1⟩],  [⟨107, -1⟩],  [⟨103, -1⟩, ⟨151, -2⟩],  [⟨93, -1⟩, ⟨95, -1⟩],
    [⟨11, 2⟩, ⟨14, 1⟩, ⟨21, 1⟩, ⟨59, -1⟩, ⟨122, -1⟩],  [⟨93, 1⟩, ⟨127, 1⟩],  [⟨127, -1⟩],
    [⟨99, 1⟩],  [⟨66, 2⟩, ⟨151, -1⟩],  [⟨67, 1⟩, ⟨70, 2⟩],  [⟨68, 3⟩, ⟨92, 1⟩, ⟨97, 1⟩],
    [⟨69, 1⟩, ⟨70, 1⟩]]
/-- Chunk `4` of `uTree5`. -/
def uTree5_c4 : BinTree (IntRow) :=
  BinTree.ofList ([]) 5 16 [[⟨65, 1⟩, ⟨70, 1⟩],  [⟨97, 1⟩],  [⟨66, 1⟩, ⟨70, -1⟩],  [⟨70, 1⟩],
    [⟨68, -1⟩],  [⟨52, 1⟩],  [⟨62, 1⟩, ⟨83, 1⟩],  [⟨59, 1⟩, ⟨87, 1⟩],
    [⟨59, 1⟩, ⟨83, 2⟩, ⟨119, 2⟩],  [⟨4, 8⟩, ⟨5, 3⟩, ⟨28, -3⟩, ⟨34, 4⟩, ⟨50, 4⟩, ⟨110, 4⟩],
    [⟨55, 2⟩, ⟨119, 2⟩, ⟨122, 1⟩, ⟨123, 1⟩],  [⟨50, 1⟩, ⟨53, -1⟩, ⟨55, 1⟩],
    [⟨43, 1⟩, ⟨46, 1⟩, ⟨59, 1⟩],  [⟨33, 3⟩, ⟨35, -1⟩, ⟨49, 2⟩],  [⟨35, 1⟩, ⟨38, 1⟩, ⟨51, 1⟩],
    [⟨37, 1⟩],  [⟨42, 2⟩, ⟨53, 2⟩, ⟨123, -1⟩],  [⟨49, 2⟩, ⟨51, -1⟩, ⟨73, 3⟩],
    [⟨34, 2⟩, ⟨50, 2⟩, ⟨122, 1⟩],  [⟨53, 4⟩, ⟨59, -1⟩, ⟨77, 2⟩],  [⟨34, 3⟩, ⟨35, 2⟩, ⟨49, -1⟩],
    [⟨34, 1⟩, ⟨42, -1⟩, ⟨46, 1⟩, ⟨50, 2⟩, ⟨110, 3⟩],  [⟨49, 1⟩, ⟨50, 1⟩, ⟨73, 2⟩],
    [⟨42, 1⟩, ⟨53, 1⟩, ⟨59, -2⟩, ⟨110, 2⟩],  [⟨34, -1⟩, ⟨42, 1⟩, ⟨49, 2⟩, ⟨73, 3⟩],
    [⟨34, -2⟩, ⟨49, 2⟩, ⟨59, -7⟩, ⟨110, 8⟩],  [⟨5, -11⟩, ⟨28, -5⟩, ⟨34, 6⟩, ⟨49, -6⟩, ⟨73, 4⟩],
    [⟨11, -77⟩, ⟨14, -77⟩, ⟨28, 21⟩, ⟨34, -144⟩, ⟨49, 144⟩, ⟨73, 245⟩, ⟨110, 275⟩],
    [⟨11, 64⟩, ⟨14, 64⟩, ⟨34, 81⟩, ⟨49, -81⟩, ⟨73, -130⟩, ⟨110, -202⟩],
    [⟨14, 96⟩, ⟨34, 225⟩, ⟨49, -161⟩, ⟨73, -482⟩, ⟨110, -138⟩],
    [⟨34, 1⟩, ⟨49, -1⟩, ⟨73, -2⟩, ⟨110, 2⟩],  [⟨49, 1⟩, ⟨73, 2⟩]]
/-- Chunk `5` of `uTree5`. -/
def uTree5_c5 : BinTree (IntRow) :=
  BinTree.ofList ([]) 5 16 [[⟨73, 1⟩, ⟨110, -3⟩], [⟨110, 1⟩]]
/-- Padding subtree for `uTree5`. -/
def uTree5_pad : BinTree (IntRow) :=
  BinTree.ofList ([]) 5 16 []
/-- Upper-triangular Markowitz rows for weight 5. -/
def uTree5 : BinTree (IntRow) :=
  BinTree.node
    (BinTree.node (BinTree.node (uTree5_c0) (uTree5_c1)) (BinTree.node (uTree5_c2) (uTree5_c3)))
    (
    BinTree.node (BinTree.node (uTree5_c4) (uTree5_c5)) (BinTree.node (uTree5_pad) (uTree5_pad)))
/-- Chunk `0` of `luTree5`. -/
def luTree5_c0 : BinTree (LUStep) :=
  BinTree.ofList (LUStep.default) 5 16 [⟨89, 3, 1, 1, []⟩,  ⟨161, 2, 8, 1, []⟩,
    ⟨91, 4, 1, 1, []⟩,  ⟨160, 5, 1, 1, []⟩,  ⟨0, 6, 2, 1, []⟩,  ⟨10, 7, 2, 1, []⟩,
    ⟨17, 8, 2, 1, []⟩,  ⟨27, 9, 2, 1, []⟩,  ⟨96, 10, 2, 1, []⟩,  ⟨101, 11, 2, 1, []⟩,
    ⟨124, 12, 2, 1, []⟩,  ⟨129, 13, 2, 1, []⟩,  ⟨136, 68, 1, 1, [⟨0, 1⟩]⟩,
    ⟨156, 14, 3, 1, [⟨1, 8⟩]⟩,  ⟨138, 70, 1, 1, [⟨2, -1⟩]⟩,  ⟨104, 77, 1, 1, [⟨13, -1⟩]⟩,
    ⟨152, 90, 3, 1, [⟨13, -6⟩]⟩,  ⟨140, 83, 1, 1, [⟨16, -1⟩]⟩,  ⟨12, 19, 1, 1, []⟩,
    ⟨25, 25, 1, 1, []⟩,  ⟨108, 27, 1, 1, []⟩,  ⟨72, 43, 1, 1, []⟩,  ⟨78, 49, 1, 1, []⟩,
    ⟨64, 106, 2, 1, [⟨8, -1⟩, ⟨15, -1⟩, ⟨17, -1⟩]⟩,  ⟨144, 59, 1, 1, [⟨23, -1⟩]⟩,
    ⟨132, 91, 1, 1, [⟨24, -3⟩]⟩,  ⟨88, 67, 1, 1, [⟨25, -1⟩]⟩,  ⟨16, 88, 1, 1, []⟩,
    ⟨8, 16, 1, 1, []⟩,  ⟨24, 17, 1, 1, []⟩,  ⟨20, 18, 1, 1, []⟩,  ⟨6, 87, 2, 1, []⟩]
/-- Chunk `1` of `luTree5`. -/
def luTree5_c1 : BinTree (LUStep) :=
  BinTree.ofList (LUStep.default) 5 16 [⟨7, 20, 1, 1, []⟩,  ⟨18, 21, 1, 1, []⟩,
    ⟨13, 23, 1, 1, []⟩,  ⟨30, 24, 1, 1, []⟩,  ⟨29, 26, 1, 1, []⟩,  ⟨32, 89, 2, 1, []⟩,
    ⟨48, 127, 1, 2, [⟨10, -2⟩, ⟨23, -2⟩, ⟨26, -2⟩, ⟨37, -3⟩]⟩,  ⟨116, 28, 1, 1, []⟩,
    ⟨120, 30, 1, 1, []⟩,  ⟨118, 32, 1, 1, []⟩,  ⟨114, 33, 1, 1, []⟩,  ⟨109, 35, 1, 1, []⟩,
    ⟨117, 36, 1, 1, []⟩,  ⟨121, 38, 1, 1, []⟩,  ⟨111, 39, 1, 1, []⟩,  ⟨45, 40, 1, 1, []⟩,
    ⟨84, 46, 1, 1, []⟩,  ⟨82, 48, 1, 1, []⟩,  ⟨81, 52, 1, 1, []⟩,  ⟨58, 53, 1, 1, []⟩,
    ⟨60, 55, 1, 1, []⟩,  ⟨135, 73, 1, 1, []⟩,  ⟨102, 76, 1, 1, []⟩,  ⟨157, 79, 1, 1, []⟩,
    ⟨106, 92, 2, 1, [⟨1, 1⟩, ⟨55, -1⟩]⟩,  ⟨143, 86, 1, 1, []⟩,  ⟨15, 96, 1, 1, [⟨5, -2⟩]⟩,
    ⟨1, 15, 1, 5, [⟨27, -1⟩, ⟨29, 1⟩]⟩,  ⟨39, 34, 1, 1, []⟩,  ⟨85, 54, 1, 1, []⟩,
    ⟨26, 22, 1, 1, []⟩,  ⟨112, 29, 1, 1, []⟩]
/-- Chunk `2` of `luTree5`. -/
def luTree5_c2 : BinTree (LUStep) :=
  BinTree.ofList (LUStep.default) 5 16 [⟨36, 31, 1, 1, []⟩,  ⟨113, 37, 1, 1, []⟩,
    ⟨115, 41, 1, 1, []⟩,  ⟨47, 42, 1, 1, []⟩,  ⟨80, 44, 1, 1, []⟩,  ⟨86, 50, 1, 1, []⟩,
    ⟨56, 51, 1, 1, []⟩,  ⟨61, 56, 1, 1, []⟩,  ⟨79, 57, 1, 1, []⟩,  ⟨63, 58, 1, 1, []⟩,
    ⟨148, 60, 1, 1, []⟩,  ⟨146, 61, 1, 1, []⟩,  ⟨150, 62, 1, 1, []⟩,  ⟨145, 63, 1, 1, []⟩,
    ⟨149, 64, 1, 1, []⟩,  ⟨147, 65, 1, 1, []⟩,  ⟨133, 71, 1, 1, []⟩,  ⟨137, 72, 1, 1, []⟩,
    ⟨100, 75, 1, 1, []⟩,  ⟨159, 80, 1, 1, []⟩,  ⟨128, 81, 1, 1, []⟩,
    ⟨19, 97, 1, 1, [⟨7, -1⟩]⟩,  ⟨94, 125, 1, 1, [⟨11, -1⟩, ⟨15, -1⟩]⟩,  ⟨71, 66, 1, 1, []⟩,
    ⟨76, 45, 1, 1, []⟩,  ⟨74, 47, 1, 1, []⟩,  ⟨134, 69, 1, 1, []⟩,  ⟨139, 74, 1, 1, []⟩,
    ⟨130, 82, 1, 1, []⟩,  ⟨141, 84, 1, 1, []⟩,  ⟨154, 94, 2, 1, [⟨1, 1⟩, ⟨93, 1⟩]⟩,
    ⟨131, 126, 1, 1, [⟨94, -1⟩]⟩]
/-- Chunk `3` of `luTree5`. -/
def luTree5_c3 : BinTree (LUStep) :=
  BinTree.ofList (LUStep.default) 5 16 [⟨23, 110, 1, 1, []⟩,
    ⟨9, 111, 1, 1, [⟨33, -1⟩, ⟨62, -1⟩]⟩,  ⟨125, 121, 2, 1, [⟨12, -1⟩, ⟨14, -1⟩, ⟨84, -2⟩]⟩,
    ⟨31, 109, 2, 1, [⟨36, -1⟩, ⟨62, -2⟩, ⟨96, 1⟩]⟩,  ⟨44, 101, 1, 1, []⟩,  ⟨54, 103, 1, 1, []⟩,
    ⟨75, 102, 1, 1, [⟨52, -1⟩, ⟨70, 1⟩]⟩,  ⟨98, 107, 1, 1, [⟨56, -1⟩]⟩,
    ⟨41, 147, 1, 1, [⟨11, -1⟩]⟩,  ⟨2, 99, 1, 1, [⟨28, -4⟩, ⟨30, -1⟩]⟩,
    ⟨22, 98, 1, 1, [⟨35, -1⟩, ⟨58, 1⟩]⟩,  ⟨40, 128, 1, 1, [⟨84, -1⟩, ⟨98, -1⟩]⟩,
    ⟨57, 134, 1, 1, [⟨47, 1⟩, ⟨60, 1⟩, ⟨71, 1⟩]⟩,
    ⟨3, 152, 1, 3, [⟨31, -3⟩, ⟨46, -3⟩, ⟨100, 1⟩, ⟨101, -1⟩]⟩,  ⟨158, 78, 1, 1, []⟩,
    ⟨105, 95, 2, 1, [⟨1, 1⟩, ⟨110, -1⟩]⟩,  ⟨126, 108, 1, 1, [⟨0, -2⟩, ⟨111, -1⟩]⟩,
    ⟨155, 124, 1, 1, [⟨83, -3⟩, ⟨94, -2⟩, ⟨110, -3⟩, ⟨111, -3⟩]⟩,
    ⟨90, 132, 1, 1, [⟨80, -1⟩, ⟨93, 1⟩, ⟨94, -1⟩, ⟨98, -1⟩]⟩,  ⟨142, 85, 1, 1, []⟩,
    ⟨153, 93, 2, 1, [⟨1, 1⟩, ⟨115, 1⟩]⟩,
    ⟨107, 140, 1, 1, [⟨56, -2⟩, ⟨83, -1⟩, ⟨94, -1⟩, ⟨110, -1⟩, ⟨111, -1⟩, ⟨115, 1⟩, ⟨116, -1⟩]⟩,
    ⟨103, 1, 2, 1, [⟨1, -1⟩, ⟨87, -2⟩, ⟨110, 2⟩, ⟨111, 4⟩, ⟨115, -1⟩, ⟨116, 2⟩]⟩,
    ⟨95, 138, 1, 1, [⟨81, -1⟩, ⟨91, -1⟩, ⟨95, -1⟩, ⟨111, 1⟩, ⟨112, -1⟩, ⟨114, -2⟩, ⟨116, 3⟩]⟩,
    ⟨21, 0, 120, 1, [⟨0, 30⟩, ⟨1, -1⟩, ⟨12, 30⟩, ⟨60, -60⟩, ⟨61, 60⟩, ⟨87, -20⟩, ⟨99, 120⟩, ⟨110,
      5⟩, ⟨111, 10⟩, ⟨112, 30⟩, ⟨115, -10⟩, ⟨116, -10⟩, ⟨118, -20⟩]⟩,
    ⟨93, 142, 1, 1, [⟨2, -1⟩, ⟨16, -1⟩, ⟨117, 1⟩]⟩,
    ⟨127, 133, 2, 1, [⟨2, -1⟩, ⟨92, -1⟩, ⟨113, -1⟩, ⟨117, 4⟩, ⟨121, -1⟩]⟩,
    ⟨99, 123, 4, 1, [⟨2, -2⟩, ⟨53, -2⟩, ⟨86, 1⟩, ⟨113, -1⟩, ⟨117, 3⟩, ⟨122, 1⟩]⟩,
    ⟨151, 136, 1, 1, [⟨9, -1⟩, ⟨87, 1⟩, ⟨118, 1⟩, ⟨119, 1⟩, ⟨121, 1⟩, ⟨122, 1⟩]⟩,
    ⟨67, 117, 1, 1, [⟨2, -1⟩, ⟨123, -2⟩]⟩,  ⟨92, 118, 1, 1, [⟨54, -1⟩, ⟨82, -1⟩, ⟨123, 1⟩]⟩,
    ⟨69, 131, 1, 1, [⟨57, -1⟩, ⟨113, 1⟩, ⟨117, -2⟩, ⟨123, -1⟩]⟩]
/-- Chunk `4` of `luTree5`. -/
def luTree5_c4 : BinTree (LUStep) :=
  BinTree.ofList (LUStep.default) 5 16 [
    ⟨65, 141, 4, 1, [⟨12, -1⟩, ⟨14, -1⟩, ⟨74, -4⟩, ⟨76, -2⟩, ⟨92, -1⟩, ⟨122, -1⟩, ⟨125, 2⟩]⟩,
    ⟨97, 122, 2, 1, [⟨12, -1⟩, ⟨74, -2⟩, ⟨76, -1⟩, ⟨82, -2⟩, ⟨125, 1⟩, ⟨128, -2⟩]⟩,
    ⟨66, 130, 1, 1, [⟨93, 1⟩, ⟨94, -1⟩, ⟨111, -1⟩, ⟨128, -1⟩, ⟨129, -1⟩]⟩,
    ⟨70, 151, 8, 1, [⟨11, -1⟩, ⟨75, -2⟩, ⟨78, -2⟩, ⟨81, -1⟩, ⟨91, -1⟩, ⟨119, 1⟩, ⟨121, 2⟩, ⟨122,
      2⟩, ⟨124, 2⟩, ⟨127, 2⟩, ⟨130, -6⟩]⟩,
    ⟨68, 139, 4, 1, [⟨75, -1⟩, ⟨78, -1⟩, ⟨90, -1⟩, ⟨103, -2⟩, ⟨114, -1⟩, ⟨115, -2⟩, ⟨116, 3⟩,
      ⟨124, 1⟩, ⟨127, 1⟩, ⟨130, -3⟩, ⟨131, -4⟩]⟩,
    ⟨52, 129, 4, 1, [⟨89, -2⟩, ⟨90, -1⟩, ⟨103, -1⟩, ⟨114, -2⟩, ⟨115, -1⟩, ⟨116, 3⟩, ⟨132, -2⟩]⟩,
    ⟨62, 155, 2, 1, [⟨71, 1⟩, ⟨72, -1⟩, ⟨91, -1⟩, ⟨118, 1⟩, ⟨119, 2⟩, ⟨121, 2⟩, ⟨122, 2⟩, ⟨124,
      -2⟩, ⟨130, 4⟩, ⟨131, 4⟩]⟩,
    ⟨87, 115, 1, 1, [⟨134, -2⟩]⟩,  ⟨83, 158, 1, 1, [⟨67, -1⟩, ⟨73, -1⟩]⟩,
    ⟨4, 144, 1, 4, [⟨89, -4⟩, ⟨105, -3⟩, ⟨133, -4⟩]⟩,  ⟨119, 119, 1, 1, [⟨69, -2⟩]⟩,
    ⟨55, 116, 1, 1, [⟨49, -1⟩, ⟨69, -1⟩, ⟨88, -1⟩, ⟨133, -3⟩]⟩,
    ⟨43, 113, 2, 1, [⟨73, -1⟩, ⟨135, 1⟩]⟩,  ⟨33, 105, 1, 1, [⟨39, -3⟩, ⟨40, -1⟩, ⟨68, -2⟩]⟩,
    ⟨38, 100, 2, 1, []⟩,  ⟨37, 154, 1, 1, [⟨2, -1⟩, ⟨122, 1⟩, ⟨125, -1⟩, ⟨131, 2⟩, ⟨142, -1⟩]⟩,
    ⟨123, 112, 1, 1, [⟨67, -1⟩, ⟨143, -1⟩]⟩,  ⟨51, 104, 1, 1, [⟨48, -1⟩, ⟨68, -2⟩, ⟨70, 3⟩]⟩,
    ⟨122, 120, 1, 1, [⟨41, -1⟩, ⟨63, -2⟩, ⟨88, -2⟩, ⟨143, 1⟩]⟩,
    ⟨77, 150, 1, 1, [⟨65, -2⟩, ⟨135, -1⟩, ⟨143, -1⟩, ⟨144, 1⟩]⟩,
    ⟨35, 145, 1, 3, [⟨0, -3⟩, ⟨98, -3⟩, ⟨126, 3⟩, ⟨128, -3⟩, ⟨129, -3⟩, ⟨131, 3⟩, ⟨132, 9⟩, ⟨141,
      -2⟩]⟩,
    ⟨46, 114, 2, 2, [⟨51, -2⟩, ⟨64, 6⟩, ⟨134, -2⟩, ⟨136, 1⟩, ⟨138, -1⟩, ⟨139, 2⟩, ⟨144, -1⟩,
      ⟨146, 1⟩, ⟨147, 1⟩]⟩,
    ⟨50, 149, 1, 1, [⟨0, -1⟩, ⟨80, -1⟩, ⟨126, -1⟩, ⟨132, -3⟩]⟩,
    ⟨53, 137, 1, 2, [⟨44, -2⟩, ⟨45, -2⟩, ⟨66, -2⟩, ⟨89, -4⟩, ⟨104, 1⟩, ⟨121, -1⟩, ⟨122, -1⟩,
      ⟨127, -1⟩, ⟨131, 1⟩, ⟨133, -4⟩, ⟨140, -2⟩]⟩,
    ⟨42, 148, 6, 6, [⟨86, -3⟩, ⟨92, -6⟩, ⟨100, -4⟩, ⟨101, 1⟩, ⟨102, 3⟩, ⟨107, -4⟩, ⟨113, 3⟩,
      ⟨117, -9⟩, ⟨122, -6⟩, ⟨131, -6⟩, ⟨132, -4⟩, ⟨133, 4⟩, ⟨142, 4⟩, ⟨145, 5⟩, ⟨148, -2⟩]⟩,
    ⟨59, 157, 1, 2, [⟨42, -2⟩, ⟨79, -2⟩, ⟨123, -2⟩, ⟨125, -2⟩, ⟨131, 6⟩, ⟨142, 2⟩, ⟨145, 4⟩,
      ⟨147, -1⟩, ⟨148, -2⟩, ⟨151, 4⟩, ⟨152, -4⟩]⟩,
    ⟨5, 143, 3, 60, [⟨43, -60⟩, ⟨59, 48⟩, ⟨105, -15⟩, ⟨107, -20⟩, ⟨109, -16⟩, ⟨132, -20⟩, ⟨133,
      20⟩, ⟨141, -20⟩, ⟨142, 16⟩, ⟨145, -16⟩, ⟨148, 6⟩]⟩,
    ⟨28, 159, 6, 462, [⟨85, -308⟩, ⟨106, 77⟩, ⟨120, -462⟩, ⟨136, -231⟩, ⟨140, -462⟩, ⟨146, -462⟩,
      ⟨149, 462⟩, ⟨152, 462⟩, ⟨153, 33⟩, ⟨154, 21⟩]⟩,
    ⟨11, 153, 154, 924, [⟨5, -924⟩, ⟨65, -924⟩, ⟨97, 1848⟩, ⟨137, -693⟩, ⟨143, -924⟩, ⟨147,
      -462⟩, ⟨150, 2772⟩, ⟨151, 924⟩, ⟨153, -198⟩, ⟨154, -21⟩, ⟨155, -104⟩]⟩,
    ⟨14, 160, 77, 2464, [⟨32, 22176⟩, ⟨34, 4928⟩, ⟨66, -4928⟩, ⟨85, -2464⟩, ⟨88, -4928⟩, ⟨106,
      -2464⟩, ⟨139, -7392⟩, ⟨140, -7392⟩, ⟨149, -2464⟩, ⟨150, 2464⟩, ⟨151, -7392⟩, ⟨152, 4928⟩,
      ⟨153, 1056⟩, ⟨154, -672⟩, ⟨155, -864⟩, ⟨156, -1155⟩]⟩,
    ⟨34, 146, 1, 1, [⟨64, 2⟩, ⟨112, -1⟩, ⟨114, -1⟩, ⟨116, 2⟩, ⟨130, -1⟩, ⟨131, -1⟩, ⟨150, -1⟩]⟩,
    ⟨49, 161, 2, 1, [⟨0, -1⟩, ⟨13, -2⟩, ⟨63, -1⟩, ⟨77, -2⟩, ⟨79, -2⟩, ⟨90, -1⟩, ⟨112, -1⟩, ⟨114,
      -1⟩, ⟨116, 1⟩, ⟨117, 2⟩, ⟨123, -2⟩, ⟨127, -2⟩, ⟨129, -1⟩, ⟨131, 4⟩, ⟨132, 2⟩, ⟨158, -1⟩]⟩
    ]
/-- Chunk `5` of `luTree5`. -/
def luTree5_c5 : BinTree (LUStep) :=
  BinTree.ofList (LUStep.default) 5 16 [
    ⟨73, 135, 8, 14, [⟨50, -14⟩, ⟨61, -14⟩, ⟨72, -14⟩, ⟨108, 14⟩, ⟨134, -14⟩, ⟨138, -7⟩, ⟨144,
      -7⟩, ⟨146, -7⟩, ⟨150, -14⟩, ⟨151, 14⟩, ⟨153, -2⟩, ⟨158, -18⟩]⟩,
    ⟨110, 156, 12, 6, [⟨77, -6⟩, ⟨128, -6⟩, ⟨129, -6⟩, ⟨131, 6⟩, ⟨132, 6⟩, ⟨141, -2⟩, ⟨148, -1⟩,
      ⟨158, 3⟩]⟩
    ]
/-- Padding subtree for `luTree5`. -/
def luTree5_pad : BinTree (LUStep) :=
  BinTree.ofList (LUStep.default) 5 16 []
/-- Markowitz `(L, U)` elimination steps for weight 5. -/
def luTree5 : BinTree (LUStep) :=
  BinTree.node
    (
    BinTree.node
      (BinTree.node (luTree5_c0) (luTree5_c1))
      (BinTree.node (luTree5_c2) (luTree5_c3)))
    (
    BinTree.node
      (BinTree.node (luTree5_c4) (luTree5_c5))
      (BinTree.node (luTree5_pad) (luTree5_pad)))
private lemma certFive_hcov_pos0 :
    checkPrefixAll sTree5 cTree5 8 128 162 [.pos 1] 4 = true := by
  decide
private lemma certFive_hcov_neg0 :
    checkPrefixAll sTree5 cTree5 8 128 162 [.neg 1] 4 = true := by
  decide
private lemma certFive_hcov_pos1 :
    checkPrefixAll sTree5 cTree5 8 128 162 [.pos 2] 3 = true := by
  decide
private lemma certFive_hcov_neg1 :
    checkPrefixAll sTree5 cTree5 8 128 162 [.neg 2] 3 = true := by
  decide
private lemma certFive_hcov_pos2 :
    checkPrefixAll sTree5 cTree5 8 128 162 [.pos 3] 2 = true := by
  decide
private lemma certFive_hcov_neg2 :
    checkPrefixAll sTree5 cTree5 8 128 162 [.neg 3] 2 = true := by
  decide
private lemma certFive_hcov_pos3 :
    checkPrefixAll sTree5 cTree5 8 128 162 [.pos 4] 1 = true := by
  decide
private lemma certFive_hcov_neg3 :
    checkPrefixAll sTree5 cTree5 8 128 162 [.neg 4] 1 = true := by
  decide
private lemma certFive_hcov_pos4 :
    checkPrefixAll sTree5 cTree5 8 128 162 [.pos 5] 0 = true := by
  decide
private lemma certFive_hcov_neg4 :
    checkPrefixAll sTree5 cTree5 8 128 162 [.neg 5] 0 = true := by
  decide
lemma certFive_hcov :
    ∀ s ∈ allSignedLists 5, ∃ j < 162, sTree5.get [] 8 128 j = s := by
  refine forall_mem_allSignedLists_succ _ (fun i hi r hr ↦ ?_) (fun i hi r hr ↦ ?_)
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · exact checkPrefixAll_sound certFive_hcov_pos0 r hr
    · exact checkPrefixAll_sound certFive_hcov_pos1 r hr
    · exact checkPrefixAll_sound certFive_hcov_pos2 r hr
    · exact checkPrefixAll_sound certFive_hcov_pos3 r hr
    · exact checkPrefixAll_sound certFive_hcov_pos4 r hr
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · exact checkPrefixAll_sound certFive_hcov_neg0 r hr
    · exact checkPrefixAll_sound certFive_hcov_neg1 r hr
    · exact checkPrefixAll_sound certFive_hcov_neg2 r hr
    · exact checkPrefixAll_sound certFive_hcov_neg3 r hr
    · exact checkPrefixAll_sound certFive_hcov_neg4 r hr
private lemma certFive_heq_c0 :
    checkRangeChunk 162 27
      (checkEqIdx sTree5 cTree5 aTree5 eqTree5 8 128 162 5 5)
      0 = true := by
  decide
private lemma certFive_heq_c1 :
    checkRangeChunk 162 27
      (checkEqIdx sTree5 cTree5 aTree5 eqTree5 8 128 162 5 5)
      27 = true := by
  decide
private lemma certFive_heq_c2 :
    checkRangeChunk 162 27
      (checkEqIdx sTree5 cTree5 aTree5 eqTree5 8 128 162 5 5)
      54 = true := by
  decide
private lemma certFive_heq_c3 :
    checkRangeChunk 162 27
      (checkEqIdx sTree5 cTree5 aTree5 eqTree5 8 128 162 5 5)
      81 = true := by
  decide
private lemma certFive_heq_c4 :
    checkRangeChunk 162 27
      (checkEqIdx sTree5 cTree5 aTree5 eqTree5 8 128 162 5 5)
      108 = true := by
  decide
private lemma certFive_heq_c5 :
    checkRangeChunk 162 27
      (checkEqIdx sTree5 cTree5 aTree5 eqTree5 8 128 162 5 5)
      135 = true := by
  decide
/-- Chunked range verification for `certFive_heq`. -/
lemma certFive_heq :
    ∀ r < 162, checkEqIdx sTree5 cTree5 aTree5 eqTree5 8 128 162 5 5 r = true := by
  refine forall_lt_of_chunks (m := 6) (B := 27) (by omega) ?_
  refine ⟨?_, by simpa using certFive_heq_c5⟩
  refine ⟨?_, by simpa using certFive_heq_c4⟩
  refine ⟨?_, by simpa using certFive_heq_c3⟩
  refine ⟨?_, by simpa using certFive_heq_c2⟩
  refine ⟨?_, by simpa using certFive_heq_c1⟩
  refine ⟨?_, by simpa using certFive_heq_c0⟩
  trivial
private lemma certFive_hax_c0 :
    checkRangeChunk 162 27
      (fun r ↦ checkAXIdx aTree5 xTree5 8 128 5 5 r 3840)
      0 = true := by
  decide
private lemma certFive_hax_c1 :
    checkRangeChunk 162 27
      (fun r ↦ checkAXIdx aTree5 xTree5 8 128 5 5 r 3840)
      27 = true := by
  decide
private lemma certFive_hax_c2 :
    checkRangeChunk 162 27
      (fun r ↦ checkAXIdx aTree5 xTree5 8 128 5 5 r 3840)
      54 = true := by
  decide
private lemma certFive_hax_c3 :
    checkRangeChunk 162 27
      (fun r ↦ checkAXIdx aTree5 xTree5 8 128 5 5 r 3840)
      81 = true := by
  decide
private lemma certFive_hax_c4 :
    checkRangeChunk 162 27
      (fun r ↦ checkAXIdx aTree5 xTree5 8 128 5 5 r 3840)
      108 = true := by
  decide
private lemma certFive_hax_c5 :
    checkRangeChunk 162 27
      (fun r ↦ checkAXIdx aTree5 xTree5 8 128 5 5 r 3840)
      135 = true := by
  decide
/-- Chunked range verification for `certFive_hax`. -/
lemma certFive_hax :
    ∀ r < 162, checkAXIdx aTree5 xTree5 8 128 5 5 r 3840 = true := by
  refine forall_lt_of_chunks (m := 6) (B := 27) (by omega) ?_
  refine ⟨?_, by simpa using certFive_hax_c5⟩
  refine ⟨?_, by simpa using certFive_hax_c4⟩
  refine ⟨?_, by simpa using certFive_hax_c3⟩
  refine ⟨?_, by simpa using certFive_hax_c2⟩
  refine ⟨?_, by simpa using certFive_hax_c1⟩
  refine ⟨?_, by simpa using certFive_hax_c0⟩
  trivial
private lemma certFive_hrk_c0 :
    checkRangeChunk 162 54
      (checkRankIdx rankTree5 pivTree5 xTree5 8 128 162 5)
      0 = true := by
  decide
private lemma certFive_hrk_c1 :
    checkRangeChunk 162 54
      (checkRankIdx rankTree5 pivTree5 xTree5 8 128 162 5)
      54 = true := by
  decide
private lemma certFive_hrk_c2 :
    checkRangeChunk 162 54
      (checkRankIdx rankTree5 pivTree5 xTree5 8 128 162 5)
      108 = true := by
  decide
/-- Chunked range verification for `certFive_hrk`. -/
lemma certFive_hrk :
    ∀ j < 162, checkRankIdx rankTree5 pivTree5 xTree5 8 128 162 5 j = true := by
  refine forall_lt_of_chunks (m := 3) (B := 54) (by omega) ?_
  refine ⟨?_, by simpa using certFive_hrk_c2⟩
  refine ⟨?_, by simpa using certFive_hrk_c1⟩
  refine ⟨?_, by simpa using certFive_hrk_c0⟩
  trivial
private lemma certFive_hlu_c0 :
    checkRangeChunk 162 27
      (checkLUIdx aTree5 uTree5 rankTree5 pivTree5 luTree5 8 128 162)
      0 = true := by
  decide
private lemma certFive_hlu_c1 :
    checkRangeChunk 162 27
      (checkLUIdx aTree5 uTree5 rankTree5 pivTree5 luTree5 8 128 162)
      27 = true := by
  decide
private lemma certFive_hlu_c2 :
    checkRangeChunk 162 27
      (checkLUIdx aTree5 uTree5 rankTree5 pivTree5 luTree5 8 128 162)
      54 = true := by
  decide
private lemma certFive_hlu_c3 :
    checkRangeChunk 162 27
      (checkLUIdx aTree5 uTree5 rankTree5 pivTree5 luTree5 8 128 162)
      81 = true := by
  decide
private lemma certFive_hlu_c4 :
    checkRangeChunk 162 27
      (checkLUIdx aTree5 uTree5 rankTree5 pivTree5 luTree5 8 128 162)
      108 = true := by
  decide
private lemma certFive_hlu_c5 :
    checkRangeChunk 162 27
      (checkLUIdx aTree5 uTree5 rankTree5 pivTree5 luTree5 8 128 162)
      135 = true := by
  decide
/-- Chunked range verification for `certFive_hlu`. -/
lemma certFive_hlu :
    ∀ s < 162, checkLUIdx aTree5 uTree5 rankTree5 pivTree5 luTree5 8 128 162 s = true := by
  refine forall_lt_of_chunks (m := 6) (B := 27) (by omega) ?_
  refine ⟨?_, by simpa using certFive_hlu_c5⟩
  refine ⟨?_, by simpa using certFive_hlu_c4⟩
  refine ⟨?_, by simpa using certFive_hlu_c3⟩
  refine ⟨?_, by simpa using certFive_hlu_c2⟩
  refine ⟨?_, by simpa using certFive_hlu_c1⟩
  refine ⟨?_, by simpa using certFive_hlu_c0⟩
  trivial
/-- Verified FES elimination certificate for weight 5. -/
def fesCertFive : FESWeightCert 5 8 128 162 5 3840 where
  sTree := sTree5
  cTree := cTree5
  aTree := aTree5
  uTree := uTree5
  xTree := xTree5
  rankTree := rankTree5
  pivTree := pivTree5
  eqTree := eqTree5
  luTree := luTree5
  hdAll := by decide
  hK := by simp [fesGens_def]
  hcov := certFive_hcov
  heq := certFive_heq
  hax := certFive_hax
  hrk := certFive_hrk
  hlu := certFive_hlu
/-- FMTV target vectors for weight 5. -/
def fmtvTVecs5 : List (List ℤ) := [[0, 0, 7200, 0, 0],  [0, 0, -37200, 0, 0],
  [0, 0, 74400, 0, 0],  [0, 0, 7200, 1920, 1920],  [0, 0, -74400, 0, 0],
  [0, 0, -12600, -3840, -11520],  [0, 0, 27000, 0, 3840],  [0, 0, -37200, 0, 0],
  [0, 0, 37200, 0, 0],  [0, 0, 37200, 0, 0],  [0, 0, -53400, -3840, 3840],
  [0, 0, 74400, 0, 0],  [0, 0, 17400, 1920, -1920],  [0, 0, -74400, 0, 0],
  [0, 0, 37200, 0, 0],  [0, 0, 7200, 0, 0]]
/-- FMTV to-generator span witnesses for weight 5. -/
def fmtvWitTG5 : List (ℤ × List ℤ) := [(1, [7200, 0, 0]),  (1, [-37200, 0, 0]),
  (1, [74400, 0, 0]),  (1, [7200, 1920, 1920]),  (1, [-74400, 0, 0]),
  (1, [-12600, -3840, -11520]),  (1, [27000, 0, 3840]),  (1, [-37200, 0, 0]),
  (1, [37200, 0, 0]),  (1, [37200, 0, 0]),  (1, [-53400, -3840, 3840]),  (1, [74400, 0, 0]),
  (1, [17400, 1920, -1920]),  (1, [-74400, 0, 0]),  (1, [37200, 0, 0]),  (1, [7200, 0, 0])]
/-- Generator to-FMTV span witnesses for weight 5. -/
def fmtvWitGT5 : List (ℤ × List ℤ) := [
  (7200, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (30720, [-17, 0, 0, 24, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (30720, [1, 0, 0, -8, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]
/-- Conjecture 3.11 basis vectors for weight 5. -/
def fesBasisBVecs5 : List (List ℤ) := [[-64, -1680, -4215, 240, 240],
  [0, -4320, 7500, -1440, -480],  [0, 7200, -1650, 1920, -960],  [0, 0, 5850, -1920, 960],
  [0, 0, 0, 3840, 0]]
/-- FES generator to Conjecture 3.11 span witnesses for weight 5. -/
def fesBasisWitUB5 : List (ℤ × List ℤ) := [(3313920, [-51780, -18790, -23356, -19806, -2035]),
  (1242720, [0, -56, 139, 111, -35]),  (517800, [0, 40, 24, 44, 25]),  (3840, [0, 0, 0, 0, 1]),
  (3313920, [0, -1560, -936, 1736, 751])]

end WeightFiveCertData

end Papers.arxiv_2403_18075
