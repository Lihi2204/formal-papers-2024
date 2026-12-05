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

public import Papers.arxiv_2403_18075.FESBasisCertRel

/-!
# Pure-Integer Balanced-Tree Data for Weight 5

Balanced-tree data structures (`sTree5`, `cTree5`, `aTree5`, `xTree5`, `rankTree5`,
`pivTree5`, `eqTree5`) for weight $5$ ($N = 162$, $K = 5$).
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

section WeightFiveTreeData

/-- Chunk `0` of `sTree5`. -/
def sTree5_c0 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 1, .pos 1, .pos 1, .pos 1, .pos 1],
    [.neg 1, .pos 1, .pos 1, .pos 1, .pos 1],  [.pos 1, .neg 1, .pos 1, .pos 1, .pos 1],
    [.neg 1, .neg 1, .pos 1, .pos 1, .pos 1],  [.pos 1, .pos 1, .neg 1, .pos 1, .pos 1],
    [.neg 1, .pos 1, .neg 1, .pos 1, .pos 1],  [.pos 1, .neg 1, .neg 1, .pos 1, .pos 1],
    [.neg 1, .neg 1, .neg 1, .pos 1, .pos 1],  [.pos 1, .pos 1, .pos 1, .neg 1, .pos 1],
    [.neg 1, .pos 1, .pos 1, .neg 1, .pos 1],  [.pos 1, .neg 1, .pos 1, .neg 1, .pos 1],
    [.neg 1, .neg 1, .pos 1, .neg 1, .pos 1],  [.pos 1, .pos 1, .neg 1, .neg 1, .pos 1],
    [.neg 1, .pos 1, .neg 1, .neg 1, .pos 1],  [.pos 1, .neg 1, .neg 1, .neg 1, .pos 1],
    [.neg 1, .neg 1, .neg 1, .neg 1, .pos 1],  [.pos 1, .pos 1, .pos 1, .pos 1, .neg 1],
    [.neg 1, .pos 1, .pos 1, .pos 1, .neg 1],  [.pos 1, .neg 1, .pos 1, .pos 1, .neg 1],
    [.neg 1, .neg 1, .pos 1, .pos 1, .neg 1],  [.pos 1, .pos 1, .neg 1, .pos 1, .neg 1],
    [.neg 1, .pos 1, .neg 1, .pos 1, .neg 1],  [.pos 1, .neg 1, .neg 1, .pos 1, .neg 1],
    [.neg 1, .neg 1, .neg 1, .pos 1, .neg 1],  [.pos 1, .pos 1, .pos 1, .neg 1, .neg 1],
    [.neg 1, .pos 1, .pos 1, .neg 1, .neg 1],  [.pos 1, .neg 1, .pos 1, .neg 1, .neg 1],
    [.neg 1, .neg 1, .pos 1, .neg 1, .neg 1],  [.pos 1, .pos 1, .neg 1, .neg 1, .neg 1],
    [.neg 1, .pos 1, .neg 1, .neg 1, .neg 1],  [.pos 1, .neg 1, .neg 1, .neg 1, .neg 1],
    [.neg 1, .neg 1, .neg 1, .neg 1, .neg 1]]
/-- Chunk `1` of `sTree5`. -/
def sTree5_c1 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 1, .pos 1, .pos 1, .pos 2],
    [.neg 1, .pos 1, .pos 1, .pos 2],  [.pos 1, .neg 1, .pos 1, .pos 2],
    [.neg 1, .neg 1, .pos 1, .pos 2],  [.pos 1, .pos 1, .neg 1, .pos 2],
    [.neg 1, .pos 1, .neg 1, .pos 2],  [.pos 1, .neg 1, .neg 1, .pos 2],
    [.neg 1, .neg 1, .neg 1, .pos 2],  [.pos 1, .pos 1, .pos 1, .neg 2],
    [.neg 1, .pos 1, .pos 1, .neg 2],  [.pos 1, .neg 1, .pos 1, .neg 2],
    [.neg 1, .neg 1, .pos 1, .neg 2],  [.pos 1, .pos 1, .neg 1, .neg 2],
    [.neg 1, .pos 1, .neg 1, .neg 2],  [.pos 1, .neg 1, .neg 1, .neg 2],
    [.neg 1, .neg 1, .neg 1, .neg 2],  [.pos 1, .pos 1, .pos 2, .pos 1],
    [.neg 1, .pos 1, .pos 2, .pos 1],  [.pos 1, .neg 1, .pos 2, .pos 1],
    [.neg 1, .neg 1, .pos 2, .pos 1],  [.pos 1, .pos 1, .neg 2, .pos 1],
    [.neg 1, .pos 1, .neg 2, .pos 1],  [.pos 1, .neg 1, .neg 2, .pos 1],
    [.neg 1, .neg 1, .neg 2, .pos 1],  [.pos 1, .pos 1, .pos 2, .neg 1],
    [.neg 1, .pos 1, .pos 2, .neg 1],  [.pos 1, .neg 1, .pos 2, .neg 1],
    [.neg 1, .neg 1, .pos 2, .neg 1],  [.pos 1, .pos 1, .neg 2, .neg 1],
    [.neg 1, .pos 1, .neg 2, .neg 1],  [.pos 1, .neg 1, .neg 2, .neg 1],
    [.neg 1, .neg 1, .neg 2, .neg 1]]
/-- Chunk `2` of `sTree5`. -/
def sTree5_c2 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 1, .pos 1, .pos 3],  [.neg 1, .pos 1, .pos 3],
    [.pos 1, .neg 1, .pos 3],  [.neg 1, .neg 1, .pos 3],  [.pos 1, .pos 1, .neg 3],
    [.neg 1, .pos 1, .neg 3],  [.pos 1, .neg 1, .neg 3],  [.neg 1, .neg 1, .neg 3],
    [.pos 1, .pos 2, .pos 1, .pos 1],  [.neg 1, .pos 2, .pos 1, .pos 1],
    [.pos 1, .neg 2, .pos 1, .pos 1],  [.neg 1, .neg 2, .pos 1, .pos 1],
    [.pos 1, .pos 2, .neg 1, .pos 1],  [.neg 1, .pos 2, .neg 1, .pos 1],
    [.pos 1, .neg 2, .neg 1, .pos 1],  [.neg 1, .neg 2, .neg 1, .pos 1],
    [.pos 1, .pos 2, .pos 1, .neg 1],  [.neg 1, .pos 2, .pos 1, .neg 1],
    [.pos 1, .neg 2, .pos 1, .neg 1],  [.neg 1, .neg 2, .pos 1, .neg 1],
    [.pos 1, .pos 2, .neg 1, .neg 1],  [.neg 1, .pos 2, .neg 1, .neg 1],
    [.pos 1, .neg 2, .neg 1, .neg 1],  [.neg 1, .neg 2, .neg 1, .neg 1],
    [.pos 1, .pos 2, .pos 2],  [.neg 1, .pos 2, .pos 2],  [.pos 1, .neg 2, .pos 2],
    [.neg 1, .neg 2, .pos 2],  [.pos 1, .pos 2, .neg 2],  [.neg 1, .pos 2, .neg 2],
    [.pos 1, .neg 2, .neg 2],  [.neg 1, .neg 2, .neg 2]]
/-- Chunk `3` of `sTree5`. -/
def sTree5_c3 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 1, .pos 3, .pos 1],  [.neg 1, .pos 3, .pos 1],
    [.pos 1, .neg 3, .pos 1],  [.neg 1, .neg 3, .pos 1],  [.pos 1, .pos 3, .neg 1],
    [.neg 1, .pos 3, .neg 1],  [.pos 1, .neg 3, .neg 1],  [.neg 1, .neg 3, .neg 1],
    [.pos 1, .pos 4],  [.neg 1, .pos 4],  [.pos 1, .neg 4],  [.neg 1, .neg 4],
    [.pos 2, .pos 1, .pos 1, .pos 1],  [.neg 2, .pos 1, .pos 1, .pos 1],
    [.pos 2, .neg 1, .pos 1, .pos 1],  [.neg 2, .neg 1, .pos 1, .pos 1],
    [.pos 2, .pos 1, .neg 1, .pos 1],  [.neg 2, .pos 1, .neg 1, .pos 1],
    [.pos 2, .neg 1, .neg 1, .pos 1],  [.neg 2, .neg 1, .neg 1, .pos 1],
    [.pos 2, .pos 1, .pos 1, .neg 1],  [.neg 2, .pos 1, .pos 1, .neg 1],
    [.pos 2, .neg 1, .pos 1, .neg 1],  [.neg 2, .neg 1, .pos 1, .neg 1],
    [.pos 2, .pos 1, .neg 1, .neg 1],  [.neg 2, .pos 1, .neg 1, .neg 1],
    [.pos 2, .neg 1, .neg 1, .neg 1],  [.neg 2, .neg 1, .neg 1, .neg 1],
    [.pos 2, .pos 1, .pos 2],  [.neg 2, .pos 1, .pos 2],  [.pos 2, .neg 1, .pos 2],
    [.neg 2, .neg 1, .pos 2]]
/-- Chunk `4` of `sTree5`. -/
def sTree5_c4 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 2, .pos 1, .neg 2],  [.neg 2, .pos 1, .neg 2],
    [.pos 2, .neg 1, .neg 2],  [.neg 2, .neg 1, .neg 2],  [.pos 2, .pos 2, .pos 1],
    [.neg 2, .pos 2, .pos 1],  [.pos 2, .neg 2, .pos 1],  [.neg 2, .neg 2, .pos 1],
    [.pos 2, .pos 2, .neg 1],  [.neg 2, .pos 2, .neg 1],  [.pos 2, .neg 2, .neg 1],
    [.neg 2, .neg 2, .neg 1],  [.pos 2, .pos 3],  [.neg 2, .pos 3],  [.pos 2, .neg 3],
    [.neg 2, .neg 3],  [.pos 3, .pos 1, .pos 1],  [.neg 3, .pos 1, .pos 1],
    [.pos 3, .neg 1, .pos 1],  [.neg 3, .neg 1, .pos 1],  [.pos 3, .pos 1, .neg 1],
    [.neg 3, .pos 1, .neg 1],  [.pos 3, .neg 1, .neg 1],  [.neg 3, .neg 1, .neg 1],
    [.pos 3, .pos 2],  [.neg 3, .pos 2],  [.pos 3, .neg 2],  [.neg 3, .neg 2],
    [.pos 4, .pos 1],  [.neg 4, .pos 1],  [.pos 4, .neg 1],  [.neg 4, .neg 1]]
/-- Chunk `5` of `sTree5`. -/
def sTree5_c5 : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 [[.pos 5], [.neg 5]]
/-- Padding subtree for `sTree5`. -/
def sTree5_pad : BinTree (List SignedIndex) :=
  BinTree.ofList ([]) 5 16 []
/-- Column composition tree for weight 5. -/
def sTree5 : BinTree (List SignedIndex) :=
  BinTree.node
    (BinTree.node (BinTree.node (sTree5_c0) (sTree5_c1)) (BinTree.node (sTree5_c2) (sTree5_c3)))
    (
    BinTree.node (BinTree.node (sTree5_c4) (sTree5_c5)) (BinTree.node (sTree5_pad) (sTree5_pad)))
/-- Chunk `0` of `cTree5`. -/
def cTree5_c0 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(10, 160),  (11, 161),  (40, 156),  (41, 157),
    (56, 158),  (57, 159),  (70, 152),  (71, 153),  (86, 154),  (87, 155),  (100, 140),
    (101, 141),  (116, 142),  (117, 143),  (130, 104),  (131, 105),  (146, 106),  (147, 107),
    (550, 144),  (551, 145),  (566, 146),  (567, 147),  (580, 132),  (581, 133),  (596, 134),
    (597, 135),  (610, 96),  (611, 97),  (626, 98),  (627, 99),  (806, 148),  (807, 149)]
/-- Chunk `1` of `cTree5`. -/
def cTree5_c1 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(822, 150),  (823, 151),  (836, 136),  (837, 137),
    (852, 138),  (853, 139),  (866, 100),  (867, 101),  (882, 102),  (883, 103),  (1060, 124),
    (1061, 125),  (1076, 126),  (1077, 127),  (1090, 88),  (1091, 89),  (1106, 90),
    (1107, 91),  (1316, 128),  (1317, 129),  (1332, 130),  (1333, 131),  (1346, 92),
    (1347, 93),  (1362, 94),  (1363, 95),  (1570, 64),  (1571, 65),  (1586, 66),  (1587, 67),
    (1826, 68),  (1827, 69)]
/-- Chunk `2` of `cTree5`. -/
def cTree5_c2 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(1842, 70),  (1843, 71),  (8740, 108),  (8741, 109),
    (8756, 110),  (8757, 111),  (8770, 72),  (8771, 73),  (8786, 74),  (8787, 75),
    (8996, 112),  (8997, 113),  (9012, 114),  (9013, 115),  (9026, 76),  (9027, 77),
    (9042, 78),  (9043, 79),  (9250, 48),  (9251, 49),  (9266, 50),  (9267, 51),  (9506, 52),
    (9507, 53),  (9522, 54),  (9523, 55),  (12836, 116),  (12837, 117),  (12852, 118),
    (12853, 119),  (12866, 80),  (12867, 81)]
/-- Chunk `3` of `cTree5`. -/
def cTree5_c3 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(12882, 82),  (12883, 83),  (13092, 120),
    (13093, 121),  (13108, 122),  (13109, 123),  (13122, 84),  (13123, 85),  (13138, 86),
    (13139, 87),  (13346, 56),  (13347, 57),  (13362, 58),  (13363, 59),  (13602, 60),
    (13603, 61),  (13618, 62),  (13619, 63),  (16930, 32),  (16931, 33),  (16946, 34),
    (16947, 35),  (17186, 36),  (17187, 37),  (17202, 38),  (17203, 39),  (21026, 40),
    (21027, 41),  (21042, 42),  (21043, 43),  (21282, 44),  (21283, 45)]
/-- Chunk `4` of `cTree5`. -/
def cTree5_c4 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(21298, 46),  (21299, 47),  (139810, 0),  (139811, 1),
    (139826, 2),  (139827, 3),  (140066, 4),  (140067, 5),  (140082, 6),  (140083, 7),
    (143906, 8),  (143907, 9),  (143922, 10),  (143923, 11),  (144162, 12),  (144163, 13),
    (144178, 14),  (144179, 15),  (205346, 16),  (205347, 17),  (205362, 18),  (205363, 19),
    (205602, 20),  (205603, 21),  (205618, 22),  (205619, 23),  (209442, 24),  (209443, 25),
    (209458, 26),  (209459, 27),  (209698, 28),  (209699, 29)]
/-- Chunk `5` of `cTree5`. -/
def cTree5_c5 : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 [(209714, 30), (209715, 31)]
/-- Padding subtree for `cTree5`. -/
def cTree5_pad : BinTree (ℕ × ℕ) :=
  BinTree.ofList ((999999999, 0)) 5 16 []
/-- Sorted code lookup tree for weight 5. -/
def cTree5 : BinTree (ℕ × ℕ) :=
  BinTree.node
    (BinTree.node (BinTree.node (cTree5_c0) (cTree5_c1)) (BinTree.node (cTree5_c2) (cTree5_c3)))
    (
    BinTree.node (BinTree.node (cTree5_c4) (cTree5_c5)) (BinTree.node (cTree5_pad) (cTree5_pad)))
/-- Chunk `0` of `aTree5`. -/
def aTree5_c0 : BinTree (IntRow) :=
  BinTree.ofList ([]) 5 16 [
    [⟨31, -120⟩, ⟨39, -60⟩, ⟨59, -60⟩, ⟨71, -20⟩, ⟨85, -60⟩, ⟨89, -30⟩, ⟨103, -20⟩, ⟨105, -5⟩,
      ⟨122, -60⟩, ⟨126, -30⟩, ⟨136, -30⟩, ⟨142, -10⟩, ⟨151, -20⟩, ⟨153, -10⟩, ⟨158, -5⟩, ⟨161,
      -1⟩],
    [⟨71, -2⟩, ⟨103, -2⟩, ⟨105, -2⟩, ⟨142, -1⟩, ⟨151, -2⟩, ⟨153, -1⟩, ⟨158, -2⟩, ⟨161, -1⟩],
    [⟨161, -8⟩],  [⟨89, 1⟩],  [⟨91, 1⟩],  [⟨160, 1⟩],  [⟨0, 2⟩],  [⟨10, 2⟩],  [⟨17, 2⟩],
    [⟨27, 2⟩],  [⟨96, 2⟩],  [⟨101, 2⟩],  [⟨124, 2⟩],  [⟨129, 2⟩],  [⟨156, 3⟩, ⟨161, 8⟩],
    [⟨1, -1⟩, ⟨16, 1⟩],  [⟨2, -1⟩, ⟨8, 1⟩],  [⟨3, 1⟩, ⟨24, 1⟩],  [⟨5, 1⟩, ⟨20, 1⟩],
    [⟨6, 1⟩, ⟨12, 1⟩],  [⟨7, -1⟩, ⟨28, 1⟩],  [⟨9, 1⟩, ⟨18, 1⟩],  [⟨11, -1⟩, ⟨26, 1⟩],
    [⟨13, -1⟩, ⟨22, 1⟩],  [⟨15, 1⟩, ⟨30, 1⟩],  [⟨19, -1⟩, ⟨25, 1⟩],  [⟨23, 1⟩, ⟨29, 1⟩],
    [⟨32, 1⟩, ⟨108, 1⟩],  [⟨33, -1⟩, ⟨116, 1⟩],  [⟨34, -1⟩, ⟨112, 1⟩],  [⟨35, 1⟩, ⟨120, 1⟩],
    [⟨36, -1⟩, ⟨110, 1⟩]]
/-- Chunk `1` of `aTree5`. -/
def aTree5_c1 : BinTree (IntRow) :=
  BinTree.ofList ([]) 5 16 [[⟨37, 1⟩, ⟨118, 1⟩],  [⟨38, 1⟩, ⟨114, 1⟩],  [⟨39, -1⟩, ⟨122, 1⟩],
    [⟨40, -1⟩, ⟨109, 1⟩],  [⟨41, 1⟩, ⟨117, 1⟩],  [⟨42, 1⟩, ⟨113, 1⟩],  [⟨43, -1⟩, ⟨121, 1⟩],
    [⟨44, 1⟩, ⟨111, 1⟩],  [⟨45, -1⟩, ⟨119, 1⟩],  [⟨46, -1⟩, ⟨115, 1⟩],  [⟨47, 1⟩, ⟨123, 1⟩],
    [⟨48, 1⟩, ⟨72, 1⟩],  [⟨49, -1⟩, ⟨80, 1⟩],  [⟨50, -1⟩, ⟨76, 1⟩],  [⟨51, 1⟩, ⟨84, 1⟩],
    [⟨52, -1⟩, ⟨74, 1⟩],  [⟨53, 1⟩, ⟨82, 1⟩],  [⟨54, 1⟩, ⟨78, 1⟩],  [⟨55, -1⟩, ⟨86, 1⟩],
    [⟨56, -1⟩, ⟨73, 1⟩],  [⟨57, 1⟩, ⟨81, 1⟩],  [⟨58, 1⟩, ⟨77, 1⟩],  [⟨59, -1⟩, ⟨85, 1⟩],
    [⟨60, 1⟩, ⟨75, 1⟩],  [⟨61, -1⟩, ⟨83, 1⟩],  [⟨62, -1⟩, ⟨79, 1⟩],  [⟨63, 1⟩, ⟨87, 1⟩],
    [⟨64, 1⟩, ⟨144, 1⟩],  [⟨65, -1⟩, ⟨148, 1⟩],  [⟨66, -1⟩, ⟨146, 1⟩],  [⟨67, 1⟩, ⟨150, 1⟩],
    [⟨68, -1⟩, ⟨145, 1⟩]]
/-- Chunk `2` of `aTree5`. -/
def aTree5_c2 : BinTree (IntRow) :=
  BinTree.ofList ([]) 5 16 [[⟨69, 1⟩, ⟨149, 1⟩],  [⟨70, 1⟩, ⟨147, 1⟩],  [⟨71, -1⟩, ⟨151, 1⟩],
    [⟨88, 1⟩, ⟨132, 1⟩],  [⟨89, -1⟩, ⟨136, 1⟩],  [⟨90, -1⟩, ⟨134, 1⟩],  [⟨91, 1⟩, ⟨138, 1⟩],
    [⟨92, -1⟩, ⟨133, 1⟩],  [⟨93, 1⟩, ⟨137, 1⟩],  [⟨94, 1⟩, ⟨135, 1⟩],  [⟨95, -1⟩, ⟨139, 1⟩],
    [⟨97, -1⟩, ⟨100, 1⟩],  [⟨99, 1⟩, ⟨102, 1⟩],  [⟨104, 1⟩, ⟨156, 1⟩],  [⟨105, -1⟩, ⟨158, 1⟩],
    [⟨106, -1⟩, ⟨157, 1⟩],  [⟨107, 1⟩, ⟨159, 1⟩],  [⟨125, -1⟩, ⟨128, 1⟩],
    [⟨127, 1⟩, ⟨130, 1⟩],  [⟨140, 1⟩, ⟨152, 1⟩],  [⟨141, -1⟩, ⟨154, 1⟩],
    [⟨142, -1⟩, ⟨153, 1⟩],  [⟨143, 1⟩, ⟨155, 1⟩],  [⟨3, 4⟩, ⟨6, 2⟩],  [⟨16, 5⟩, ⟨24, 1⟩],
    [⟨32, 4⟩, ⟨48, 2⟩],  [⟨152, 3⟩, ⟨156, 6⟩],  [⟨132, 1⟩, ⟨144, 3⟩],
    [⟨106, 1⟩, ⟨157, 1⟩, ⟨161, 1⟩],  [⟨142, 1⟩, ⟨153, 1⟩, ⟨161, 1⟩],
    [⟨141, 1⟩, ⟨154, 1⟩, ⟨161, 1⟩],  [⟨105, 1⟩, ⟨158, 1⟩, ⟨161, 1⟩]]
/-- Chunk `3` of `aTree5`. -/
def aTree5_c3 : BinTree (IntRow) :=
  BinTree.ofList ([]) 5 16 [[⟨5, 3⟩, ⟨10, 2⟩, ⟨15, 1⟩],  [⟨19, 3⟩, ⟨22, 2⟩, ⟨27, 1⟩],
    [⟨22, 2⟩, ⟨28, 3⟩, ⟨30, 1⟩],  [⟨8, 4⟩, ⟨20, 1⟩, ⟨28, 1⟩],  [⟨35, 2⟩, ⟨38, 2⟩, ⟨51, 2⟩],
    [⟨38, 1⟩, ⟨44, 3⟩, ⟨54, 2⟩],  [⟨40, 4⟩, ⟨56, 1⟩, ⟨60, 1⟩],  [⟨51, 1⟩, ⟨54, 2⟩, ⟨75, 3⟩],
    [⟨56, 3⟩, ⟨80, 2⟩, ⟨84, 1⟩],  [⟨80, 2⟩, ⟨116, 3⟩, ⟨120, 1⟩],
    [⟨64, 2⟩, ⟨96, 1⟩, ⟨104, 1⟩, ⟨140, 1⟩],  [⟨68, 2⟩, ⟨98, 1⟩, ⟨106, 1⟩, ⟨142, 1⟩],
    [⟨89, 2⟩, ⟨105, 1⟩, ⟨126, 1⟩, ⟨153, 1⟩],  [⟨21, 2⟩, ⟨26, 2⟩, ⟨29, 1⟩, ⟨31, 1⟩],
    [⟨11, 2⟩, ⟨14, 2⟩, ⟨23, 1⟩, ⟨31, 1⟩],  [⟨4, 3⟩, ⟨14, 1⟩, ⟨18, 1⟩, ⟨26, 1⟩],
    [⟨37, 1⟩, ⟨42, 2⟩, ⟨47, 1⟩, ⟨53, 2⟩],  [⟨43, 2⟩, ⟨46, 2⟩, ⟨59, 1⟩, ⟨63, 1⟩],
    [⟨36, 3⟩, ⟨46, 1⟩, ⟨58, 1⟩, ⟨62, 1⟩],  [⟨59, 1⟩, ⟨62, 2⟩, ⟨83, 2⟩, ⟨87, 1⟩],
    [⟨52, 3⟩, ⟨76, 1⟩, ⟨82, 1⟩, ⟨86, 1⟩],  [⟨67, 1⟩, ⟨70, 2⟩, ⟨91, 1⟩, ⟨99, 2⟩],
    [⟨68, 3⟩, ⟨92, 1⟩, ⟨100, 1⟩, ⟨102, 1⟩],  [⟨86, 2⟩, ⟨119, 2⟩, ⟨122, 1⟩, ⟨123, 1⟩],
    [⟨76, 2⟩, ⟨112, 2⟩, ⟨118, 1⟩, ⟨122, 1⟩],  [⟨92, 2⟩, ⟨128, 2⟩, ⟨136, 1⟩, ⟨138, 1⟩],
    [⟨100, 2⟩, ⟨136, 1⟩, ⟨148, 2⟩, ⟨150, 1⟩],  [⟨91, 2⟩, ⟨99, 4⟩, ⟨127, 1⟩, ⟨135, 2⟩],
    [⟨154, 2⟩, ⟨155, 1⟩, ⟨158, 3⟩, ⟨159, 3⟩],  [⟨94, 2⟩, ⟨104, 1⟩, ⟨129, 1⟩, ⟨155, 1⟩],
    [⟨95, 2⟩, ⟨105, 1⟩, ⟨131, 1⟩, ⟨154, 1⟩],  [⟨32, 3⟩, ⟨48, 1⟩, ⟨64, 1⟩, ⟨88, 1⟩, ⟨124, 1⟩]]
/-- Chunk `4` of `aTree5`. -/
def aTree5_c4 : BinTree (IntRow) :=
  BinTree.ofList ([]) 5 16 [[⟨40, 3⟩, ⟨52, 1⟩, ⟨68, 1⟩, ⟨92, 1⟩, ⟨128, 1⟩],
    [⟨52, 2⟩, ⟨74, 2⟩, ⟨90, 1⟩, ⟨98, 1⟩, ⟨134, 1⟩],
    [⟨65, 1⟩, ⟨66, 1⟩, ⟨97, 1⟩, ⟨105, 1⟩, ⟨141, 1⟩],
    [⟨69, 1⟩, ⟨70, 1⟩, ⟨99, 1⟩, ⟨107, 1⟩, ⟨143, 1⟩],
    [⟨90, 1⟩, ⟨125, 1⟩, ⟨133, 1⟩, ⟨141, 1⟩, ⟨153, 1⟩],
    [⟨91, 1⟩, ⟨93, 1⟩, ⟨107, 1⟩, ⟨130, 1⟩, ⟨155, 1⟩],
    [⟨34, 2⟩, ⟨39, 1⟩, ⟨45, 1⟩, ⟨57, 1⟩, ⟨61, 1⟩],
    [⟨50, 2⟩, ⟨55, 1⟩, ⟨79, 1⟩, ⟨81, 1⟩, ⟨85, 1⟩],
    [⟨66, 2⟩, ⟨71, 1⟩, ⟨95, 1⟩, ⟨101, 1⟩, ⟨103, 1⟩],
    [⟨74, 2⟩, ⟨110, 1⟩, ⟨115, 1⟩, ⟨117, 1⟩, ⟨121, 1⟩],
    [⟨90, 2⟩, ⟨126, 1⟩, ⟨131, 1⟩, ⟨137, 1⟩, ⟨139, 1⟩],
    [⟨98, 2⟩, ⟨134, 1⟩, ⟨146, 1⟩, ⟨149, 1⟩, ⟨151, 1⟩],
    [⟨106, 2⟩, ⟨142, 1⟩, ⟨154, 1⟩, ⟨158, 1⟩, ⟨159, 1⟩],
    [⟨130, 1⟩, ⟨136, 1⟩, ⟨138, 1⟩, ⟨148, 4⟩, ⟨150, 2⟩],
    [⟨91, 1⟩, ⟨93, 1⟩, ⟨107, 1⟩, ⟨127, 1⟩, ⟨152, 1⟩],
    [⟨1, 4⟩, ⟨2, 1⟩, ⟨33, 1⟩, ⟨49, 1⟩, ⟨73, 1⟩, ⟨109, 1⟩],
    [⟨2, 3⟩, ⟨4, 2⟩, ⟨34, 1⟩, ⟨50, 1⟩, ⟨74, 1⟩, ⟨110, 1⟩],
    [⟨33, 2⟩, ⟨34, 1⟩, ⟨49, 1⟩, ⟨65, 1⟩, ⟨89, 1⟩, ⟨125, 1⟩],
    [⟨34, 1⟩, ⟨36, 2⟩, ⟨50, 1⟩, ⟨66, 1⟩, ⟨90, 1⟩, ⟨126, 1⟩],
    [⟨41, 2⟩, ⟨42, 1⟩, ⟨53, 1⟩, ⟨69, 1⟩, ⟨93, 1⟩, ⟨129, 1⟩],
    [⟨42, 1⟩, ⟨44, 2⟩, ⟨54, 1⟩, ⟨70, 1⟩, ⟨94, 1⟩, ⟨130, 1⟩],
    [⟨49, 1⟩, ⟨50, 1⟩, ⟨73, 2⟩, ⟨89, 1⟩, ⟨97, 1⟩, ⟨133, 1⟩],
    [⟨37, 1⟩, ⟨53, 2⟩, ⟨77, 2⟩, ⟨87, 1⟩, ⟨113, 2⟩, ⟨123, 1⟩],
    [⟨129, 1⟩, ⟨137, 1⟩, ⟨139, 1⟩, ⟨146, 2⟩, ⟨149, 2⟩, ⟨151, 2⟩],
    [⟨3, 3⟩, ⟨5, 1⟩, ⟨6, 1⟩, ⟨35, 1⟩, ⟨51, 1⟩, ⟨75, 1⟩, ⟨111, 1⟩],
    [⟨5, 2⟩, ⟨9, 2⟩, ⟨10, 1⟩, ⟨37, 1⟩, ⟨53, 1⟩, ⟨77, 1⟩, ⟨113, 1⟩],
    [⟨35, 1⟩, ⟨37, 1⟩, ⟨38, 1⟩, ⟨51, 1⟩, ⟨67, 1⟩, ⟨91, 1⟩, ⟨127, 1⟩],
    [⟨61, 1⟩, ⟨62, 1⟩, ⟨79, 1⟩, ⟨83, 1⟩, ⟨95, 1⟩, ⟨103, 1⟩, ⟨139, 1⟩],
    [⟨33, 1⟩, ⟨49, 1⟩, ⟨65, 1⟩, ⟨73, 1⟩, ⟨97, 1⟩, ⟨110, 1⟩, ⟨145, 1⟩],
    [⟨35, 1⟩, ⟨51, 1⟩, ⟨67, 1⟩, ⟨77, 1⟩, ⟨99, 1⟩, ⟨114, 1⟩, ⟨147, 1⟩],
    [⟨47, 1⟩, ⟨59, 1⟩, ⟨63, 1⟩, ⟨83, 2⟩, ⟨87, 1⟩, ⟨119, 2⟩, ⟨123, 1⟩],
    [⟨11, 1⟩, ⟨19, 2⟩, ⟨21, 1⟩, ⟨22, 1⟩, ⟨43, 1⟩, ⟨59, 1⟩, ⟨83, 1⟩, ⟨119, 1⟩]]
/-- Chunk `5` of `aTree5`. -/
def aTree5_c5 : BinTree (IntRow) :=
  BinTree.ofList ([]) 5 16 [
    [⟨7, 9⟩, ⟨11, 3⟩, ⟨13, 2⟩, ⟨14, 6⟩, ⟨19, 3⟩, ⟨22, 2⟩, ⟨43, 3⟩, ⟨46, 2⟩, ⟨50, 2⟩, ⟨55, 3⟩,
      ⟨73, 3⟩, ⟨76, 2⟩, ⟨110, 3⟩, ⟨115, 2⟩],
    [⟨49, 1⟩, ⟨69, 2⟩, ⟨73, 2⟩, ⟨89, 1⟩, ⟨97, 1⟩, ⟨99, 2⟩, ⟨107, 2⟩, ⟨110, 2⟩, ⟨112, 1⟩, ⟨126,
      1⟩, ⟨134, 1⟩, ⟨145, 2⟩, ⟨147, 2⟩, ⟨153, 1⟩, ⟨156, 2⟩]
    ]
/-- Padding subtree for `aTree5`. -/
def aTree5_pad : BinTree (IntRow) :=
  BinTree.ofList ([]) 5 16 []
/-- Relation matrix `A` rows for weight 5. -/
def aTree5 : BinTree (IntRow) :=
  BinTree.node
    (BinTree.node (BinTree.node (aTree5_c0) (aTree5_c1)) (BinTree.node (aTree5_c2) (aTree5_c3)))
    (
    BinTree.node (BinTree.node (aTree5_c4) (aTree5_c5)) (BinTree.node (aTree5_pad) (aTree5_pad)))
/-- Chunk `0` of `xTree5`. -/
def xTree5_c0 : BinTree (List ℤ) :=
  BinTree.ofList ([]) 5 16 [[0, 0, 0, 0, 0],  [-64, -1680, -4215, 240, 240],
    [256, 3840, 3960, 0, 0],  [-320, -8400, -21075, 1200, 1200],
    [-384, -4320, -6690, -480, -480],  [320, 2640, 3525, -240, 720],
    [640, 16800, 42150, -2400, -2400],  [-704, -12720, -12315, -240, 720],
    [256, 3840, 3960, 0, 0],  [-320, -5520, -9675, -720, -720],  [0, 0, 0, 0, 0],
    [-64, -4560, -9315, -720, -720],  [-640, -16800, -42150, 2400, 2400],
    [576, 15120, 13185, 720, -2160],  [896, 12000, 19710, 1440, 1440],
    [-960, -7920, -10575, 720, -2160],  [-64, -1680, -4215, 240, 240],  [0, 0, 0, 0, 0],
    [320, 5520, 9675, 720, 720],  [-384, -10080, -8790, -480, 1440],
    [-320, -2640, -3525, 240, -720],  [256, 960, 360, 0, 0],  [576, 15120, 13185, 720, -2160],
    [-640, -11040, -19350, -1440, -1440],  [320, 8400, 21075, -1200, -1200],
    [-384, -10080, -8790, -480, 1440],  [-64, -4560, -9315, -720, -720],  [0, 0, 0, 0, 0],
    [-704, -12720, -12315, -240, 720],  [640, 11040, 19350, 1440, 1440],
    [960, 7920, 10575, -720, 2160],  [-1024, -3840, -1440, 0, 0]]
/-- Chunk `1` of `xTree5`. -/
def xTree5_c1 : BinTree (List ℤ) :=
  BinTree.ofList ([]) 5 16 [[0, 0, -19200, 0, 0],  [0, -4320, 7500, -1440, -480],
    [0, 4320, 5250, -1920, 960],  [0, 1440, 19200, -480, -3360],  [0, 0, 8400, 2400, 1440],
    [0, 5760, -9000, 0, -3840],  [0, -15840, -33450, 2400, 2400],
    [0, 11520, 9600, 1920, -1920],  [0, 0, 1200, 480, -480],  [0, 5760, 9000, -480, 480],
    [0, -15840, -12000, 1920, 1920],  [0, 11520, 16350, 1920, -960],
    [0, 10080, 26550, -1440, -1440],  [0, -14400, -9450, -1440, 2400],
    [0, -5760, -20550, -3840, -960],  [0, 11520, 19200, -1920, 1920],  [0, 0, 38400, 0, 0],
    [0, 7200, -1650, 1920, -960],  [0, -7200, -14550, 960, -1920],
    [0, 14400, 14250, -1920, 960],  [0, 0, 2400, -480, 480],  [0, 7200, 6900, -960, -960],
    [0, -7200, -23100, 960, 960],  [0, 14400, 14250, -480, -480],  [0, 0, 5850, -1920, 960],
    [0, -23040, -23100, 960, 960],  [0, 23040, -2400, -4800, -6720],
    [0, -5760, -6000, -1920, 1920],  [0, 0, -10650, 0, 960],  [0, 17280, 12450, 2400, -3360],
    [0, -17280, -2250, 1440, 3360],  [0, -5760, 14400, 5760, 1920]]
/-- Chunk `2` of `xTree5`. -/
def xTree5_c2 : BinTree (List ℤ) :=
  BinTree.ofList ([]) 5 16 [[0, 0, -9600, 0, 0],  [0, -2880, -4800, -960, 960],
    [0, 2880, 6900, 1920, 0],  [0, -5760, -28200, 0, 0],  [0, 0, -6000, 960, -960],
    [0, -2880, 3900, 0, 1920],  [0, 2880, 27600, 0, 0],  [0, -5760, -5400, 0, 0],
    [0, 0, -38400, 0, 0],  [0, 0, 5850, -1920, 960],  [0, 0, 2400, -480, 480],
    [0, 0, 10650, 0, -960],  [0, -7200, -14550, 960, -1920],  [0, -23040, 2400, 4800, 6720],
    [0, 7200, 23100, -960, -960],  [0, -17280, -2250, 1440, 3360],
    [0, 7200, -1650, 1920, -960],  [0, 23040, 23100, -960, -960],  [0, -7200, -6900, 960, 960],
    [0, 17280, 12450, 2400, -3360],  [0, -14400, -14250, 1920, -960],
    [0, -5760, -6000, -1920, 1920],  [0, 14400, 14250, -480, -480],
    [0, 5760, -14400, -5760, -1920],  [0, 0, 28800, 0, 0],  [0, 0, 0, 3840, 0],
    [0, 0, -7200, 1920, -1920],  [0, 0, 0, 0, 3840],  [0, 0, 13800, -1920, 1920],
    [0, 0, -16800, 0, -3840],  [0, 0, -8400, 0, 0],  [0, 0, -12000, -3840, 0]]
/-- Chunk `3` of `xTree5`. -/
def xTree5_c3 : BinTree (List ℤ) :=
  BinTree.ofList ([]) 5 16 [[0, 0, 0, 0, 0],  [0, 0, -9300, -960, -960],
    [0, 0, 4800, -1920, 1920],  [0, 0, -13500, 0, -1920],  [0, 0, -9300, -960, -960],
    [0, 0, 0, 0, 0],  [0, 0, 13500, 0, 1920],  [0, 0, 3600, 0, 0],  [0, 0, -19200, 0, 0],
    [0, 0, 3600, 0, 0],  [0, 0, 3600, 0, 0],  [0, 0, 18000, 0, 0],  [0, 0, 19200, 0, 0],
    [0, 0, 1200, 480, -480],  [0, 0, 8400, 2400, 1440],  [0, -10080, -26550, 1440, 1440],
    [0, 4320, 5250, -1920, 960],  [0, 15840, 12000, -1920, -1920],
    [0, 15840, 33450, -2400, -2400],  [0, -5760, -20550, -3840, -960],
    [0, -4320, 7500, -1440, -480],  [0, -5760, -9000, 480, -480],  [0, -5760, 9000, 0, 3840],
    [0, -14400, -9450, -1440, 2400],  [0, -1440, -19200, 480, 3360],
    [0, 11520, 16350, 1920, -960],  [0, 11520, 9600, 1920, -1920],
    [0, -11520, -19200, 1920, -1920],  [0, 0, 0, 0, 0],  [0, 0, -13800, 0, 0],
    [0, 0, -7200, -7680, 0],  [0, 0, 37200, 0, 0]]
/-- Chunk `4` of `xTree5`. -/
def xTree5_c4 : BinTree (List ℤ) :=
  BinTree.ofList ([]) 5 16 [[0, 0, -13800, 0, 0],  [0, 0, 0, 0, 0],  [0, 0, -37200, 0, 0],
    [0, 0, 16800, 7680, 0],  [0, 0, -28800, 0, 0],  [0, 0, 13800, -1920, 1920],
    [0, 0, -7200, 1920, -1920],  [0, 0, 8400, 0, 0],  [0, 0, 0, 3840, 0],
    [0, 0, 16800, 0, 3840],  [0, 0, 0, 0, -3840],  [0, 0, -12000, -3840, 0],
    [0, 0, 38400, 0, 0],  [0, 0, 3600, 0, 0],  [0, 0, 3600, 0, 0],  [0, 0, -36000, 0, 0],
    [0, 0, 9600, 0, 0],  [0, 0, -6000, 960, -960],  [0, 2880, 6900, 1920, 0],
    [0, -2880, -27600, 0, 0],  [0, -2880, -4800, -960, 960],  [0, 2880, -3900, 0, -1920],
    [0, 5760, 28200, 0, 0],  [0, -5760, -5400, 0, 0],  [0, 0, -38400, 0, 0],
    [0, 0, 3600, 0, 0],  [0, 0, 3600, 0, 0],  [0, 0, 36000, 0, 0],  [0, 0, 19200, 0, 0],
    [0, 0, 3600, 0, 0],  [0, 0, 3600, 0, 0],  [0, 0, -18000, 0, 0]]
/-- Chunk `5` of `xTree5`. -/
def xTree5_c5 : BinTree (List ℤ) :=
  BinTree.ofList ([]) 5 16 [[0, 0, 0, 0, 0], [0, 0, -7200, 0, 0]]
/-- Padding subtree for `xTree5`. -/
def xTree5_pad : BinTree (List ℤ) :=
  BinTree.ofList ([]) 5 16 []
/-- Scaled integer coordinate columns for weight 5. -/
def xTree5 : BinTree (List ℤ) :=
  BinTree.node
    (BinTree.node (BinTree.node (xTree5_c0) (xTree5_c1)) (BinTree.node (xTree5_c2) (xTree5_c3)))
    (
    BinTree.node (BinTree.node (xTree5_c4) (xTree5_c5)) (BinTree.node (xTree5_pad) (xTree5_pad)))
/-- Chunk `0` of `rankTree5`. -/
def rankTree5_c0 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [4,  59,  105,  109,  137,  154,  31,  32,  28,  97,  5,  156,  18,
    34,  157,  58,  27,  6,  33,  85,  30,  120,  106,  96,  29,  19,  62,  7,  155,  36,  35,
    99]
/-- Chunk `1` of `rankTree5`. -/
def rankTree5_c1 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [37,  141,  158,  148,  64,  143,  142,  60,  107,  104,  152,  140,
    100,  47,  149,  67,  38,  159,  150,  145,  133,  151,  101,  139,  70,  108,  51,  153,
    52,  71,  134,  73]
/-- Chunk `2` of `rankTree5`. -/
def rankTree5_c2 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [23,  128,  130,  125,  132,  127,  131,  87,  21,  160,  89,  102,
    88,  147,  22,  72,  68,  50,  49,  136,  48,  61,  69,  135,  26,  0,  114,  2,  126,
    121,  86,  119]
/-- Chunk `3` of `rankTree5`. -/
def rankTree5_c3 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [8,  129,  103,  123,  82,  9,  54,  118,  15,  111,  56,  117,  20,
    43,  161,  46,  63,  65,  42,  66,  39,  44,  41,  138,  40,  45,  146,  144,  10,  98,
    112,  122]
/-- Chunk `4` of `rankTree5`. -/
def rankTree5_c4 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [84,  11,  92,  95,  25,  80,  90,  53,  12,  81,  14,  91,  17,  93,
    115,  57,  24,  77,  75,  79,  74,  78,  76,  124,  16,  116,  94,  113,  13,  55,  110,  83
    ]
/-- Chunk `5` of `rankTree5`. -/
def rankTree5_c5 : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 [3, 1]
/-- Padding subtree for `rankTree5`. -/
def rankTree5_pad : BinTree (ℕ) :=
  BinTree.ofList (0) 5 16 []
/-- Column pivot rank map for weight 5. -/
def rankTree5 : BinTree (ℕ) :=
  BinTree.node
    (
    BinTree.node
      (BinTree.node (rankTree5_c0) (rankTree5_c1))
      (BinTree.node (rankTree5_c2) (rankTree5_c3)))
    (
    BinTree.node
      (BinTree.node (rankTree5_c4) (rankTree5_c5))
      (BinTree.node (rankTree5_pad) (rankTree5_pad)))
/-- Chunk `0` of `pivTree5`. -/
def pivTree5_c0 : BinTree (ℕ) :=
  BinTree.ofList (162) 5 16 [89,  161,  91,  160,  0,  10,  17,  27,  96,  101,  124,  129,
    136,  156,  138,  104,  152,  140,  12,  25,  108,  72,  78,  64,  144,  132,  88,  16,  8,
    24,  20,  6]
/-- Chunk `1` of `pivTree5`. -/
def pivTree5_c1 : BinTree (ℕ) :=
  BinTree.ofList (162) 5 16 [7,  18,  13,  30,  29,  32,  48,  116,  120,  118,  114,  109,
    117,  121,  111,  45,  84,  82,  81,  58,  60,  135,  102,  157,  106,  143,  15,  1,  39,
    85,  26,  112]
/-- Chunk `2` of `pivTree5`. -/
def pivTree5_c2 : BinTree (ℕ) :=
  BinTree.ofList (162) 5 16 [36,  113,  115,  47,  80,  86,  56,  61,  79,  63,  148,  146,
    150,  145,  149,  147,  133,  137,  100,  159,  128,  19,  94,  71,  76,  74,  134,  139,
    130,  141,  154,  131]
/-- Chunk `3` of `pivTree5`. -/
def pivTree5_c3 : BinTree (ℕ) :=
  BinTree.ofList (162) 5 16 [23,  9,  125,  31,  44,  54,  75,  98,  41,  2,  22,  40,  57,  3,
    158,  105,  126,  155,  90,  142,  153,  107,  103,  95,  21,  93,  127,  99,  151,  67,
    92,  69]
/-- Chunk `4` of `pivTree5`. -/
def pivTree5_c4 : BinTree (ℕ) :=
  BinTree.ofList (162) 5 16 [65,  97,  66,  70,  68,  52,  62,  87,  83,  4,  119,  55,  43,
    33,  38,  37,  123,  51,  122,  77,  35,  46,  50,  53,  42,  59,  5,  28,  11,  14,  34,
    49]
/-- Chunk `5` of `pivTree5`. -/
def pivTree5_c5 : BinTree (ℕ) :=
  BinTree.ofList (162) 5 16 [73, 110]
/-- Padding subtree for `pivTree5`. -/
def pivTree5_pad : BinTree (ℕ) :=
  BinTree.ofList (162) 5 16 []
/-- Step pivot column map for weight 5. -/
def pivTree5 : BinTree (ℕ) :=
  BinTree.node
    (
    BinTree.node
      (BinTree.node (pivTree5_c0) (pivTree5_c1))
      (BinTree.node (pivTree5_c2) (pivTree5_c3)))
    (
    BinTree.node
      (BinTree.node (pivTree5_c4) (pivTree5_c5))
      (BinTree.node (pivTree5_pad) (pivTree5_pad)))
/-- Chunk `0` of `eqTree5`. -/
def eqTree5_c0 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [.gen 0,  .gen 1,  .gen 2,  .gen 3,  .gen 4,
    .rel (.base (.singlePos 5)),  .rel (.base (.rev [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 1, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .pos 1, .neg 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .neg 1, .neg 1])),
    .rel (.base (.rev [.pos 1, .pos 3, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 3, .neg 1])),
    .rel (.base (.rev [.pos 2, .pos 1, .pos 2])),
    .rel (.base (.rev [.neg 2, .pos 1, .neg 2])),  .rel (.base (.depthTwoOne 5)),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .pos 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .neg 1, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .pos 1, .neg 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .pos 1, .neg 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 1, .pos 2])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .pos 2])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 1, .pos 2])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .pos 2])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 1, .pos 2]))]
/-- Chunk `1` of `eqTree5`. -/
def eqTree5_c1 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [.rel (.base (.rev [.neg 1, .pos 1, .neg 1, .pos 2])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 1, .pos 2])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .pos 2])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 1, .neg 2])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 1, .neg 2])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 1, .neg 2])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 1, .neg 2])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 1, .neg 2])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 2, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 2, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 2, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 2, .pos 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 2, .pos 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 2, .pos 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 2, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 2, .pos 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 2, .neg 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 2, .neg 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 2, .neg 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 2, .neg 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .neg 2, .neg 1])),
    .rel (.base (.rev [.neg 1, .pos 1, .neg 2, .neg 1])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 2, .neg 1])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 2, .neg 1])),
    .rel (.base (.rev [.pos 1, .pos 1, .pos 3])),
    .rel (.base (.rev [.neg 1, .pos 1, .pos 3])),
    .rel (.base (.rev [.pos 1, .neg 1, .pos 3])),
    .rel (.base (.rev [.neg 1, .neg 1, .pos 3])),  .rel (.base (.rev [.pos 1, .pos 1, .neg 3]))]
/-- Chunk `2` of `eqTree5`. -/
def eqTree5_c2 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [.rel (.base (.rev [.neg 1, .pos 1, .neg 3])),
    .rel (.base (.rev [.pos 1, .neg 1, .neg 3])),
    .rel (.base (.rev [.neg 1, .neg 1, .neg 3])),
    .rel (.base (.rev [.pos 1, .pos 2, .pos 2])),
    .rel (.base (.rev [.neg 1, .pos 2, .pos 2])),
    .rel (.base (.rev [.pos 1, .neg 2, .pos 2])),
    .rel (.base (.rev [.neg 1, .neg 2, .pos 2])),
    .rel (.base (.rev [.pos 1, .pos 2, .neg 2])),
    .rel (.base (.rev [.neg 1, .pos 2, .neg 2])),
    .rel (.base (.rev [.pos 1, .neg 2, .neg 2])),
    .rel (.base (.rev [.neg 1, .neg 2, .neg 2])),
    .rel (.base (.rev [.neg 1, .pos 3, .pos 1])),
    .rel (.base (.rev [.neg 1, .neg 3, .pos 1])),  .rel (.base (.rev [.pos 1, .pos 4])),
    .rel (.base (.rev [.neg 1, .pos 4])),  .rel (.base (.rev [.pos 1, .neg 4])),
    .rel (.base (.rev [.neg 1, .neg 4])),  .rel (.base (.rev [.neg 2, .pos 1, .pos 2])),
    .rel (.base (.rev [.neg 2, .neg 1, .pos 2])),  .rel (.base (.rev [.pos 2, .pos 3])),
    .rel (.base (.rev [.neg 2, .pos 3])),  .rel (.base (.rev [.pos 2, .neg 3])),
    .rel (.base (.rev [.neg 2, .neg 3])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .pos, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .zero, .pos])),
    .rel (.base (.linShuffle [.zero, .pos] [.zero, .zero, .pos])),
    .rel (.base (.linShuffle [.zero, .zero, .pos, .pos] [.pos])),
    .rel (.base (.stufflePos 1 [.neg 4])),  .rel (.base (.stufflePos 2 [.neg 3])),
    .rel (.base (.stufflePos 3 [.neg 2])),  .rel (.base (.stufflePos 4 [.neg 1]))]
/-- Chunk `3` of `eqTree5`. -/
def eqTree5_c3 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [.rel (.base (.linShuffle [.pos] [.neg, .neg, .pos, .pos])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .pos, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .pos, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .zero, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .pos, .pos, .neg])),
    .rel (.base (.stufflePos 1 [.pos 1, .pos 3])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 3])),
    .rel (.base (.stufflePos 2 [.neg 1, .pos 2])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.neg, .pos, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .neg, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.pos, .zero, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .zero, .pos])),
    .rel (.base (.linShuffle [.pos] [.pos, .zero, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .neg, .pos, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .pos, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .pos, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .zero, .pos, .neg])),
    .rel (.base (.linShuffle [.zero, .pos] [.neg, .zero, .pos])),
    .rel (.base (.linShuffle [.zero, .pos] [.zero, .zero, .neg])),
    .rel (.lift (.singleNegEven 1) [.pos 1, .neg 2]),
    .rel (.lift (.singleNegEven 1) [.neg 1, .neg 2]),
    .rel (.base (.stufflePos 1 [.pos 1, .pos 1, .pos 2]))]
/-- Chunk `4` of `eqTree5`. -/
def eqTree5_c4 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [.rel (.base (.stufflePos 1 [.pos 1, .pos 1, .neg 2])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 2, .pos 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 3])),
    .rel (.base (.stufflePos 1 [.neg 1, .neg 3])),
    .rel (.base (.stufflePos 1 [.neg 2, .pos 2])),
    .rel (.base (.stufflePos 2 [.neg 1, .neg 2])),
    .rel (.base (.linShuffle [.pos] [.neg, .neg, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.neg, .zero, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .neg, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .neg, .zero, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .zero, .neg, .neg])),
    .rel (.base (.linShuffle [.pos] [.zero, .zero, .zero, .neg])),
    .rel (.base (.linShuffle [.zero, .pos] [.zero, .pos, .neg])),
    .rel (.lift (.singleNegEven 1) [.neg 1, .pos 2]),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 1, .pos 1, .pos 1])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 1, .pos 1, .pos 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 1, .pos 2])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 1, .pos 2])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 1, .neg 2])),
    .rel (.base (.stufflePos 1 [.pos 1, .neg 1, .neg 2])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 2, .pos 1])),
    .rel (.base (.linShuffle [.zero, .pos] [.neg, .neg, .pos])),
    .rel (.base (.linShuffle [.zero, .pos] [.zero, .neg, .neg])),
    .rel (.base (.stufflePos 1 [.neg 1, .neg 1, .pos 1, .pos 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .pos 1, .neg 1, .pos 1])),
    .rel (.base (.stufflePos 1 [.neg 1, .neg 1, .pos 2])),
    .rel (.base (.stufflePos 1 [.neg 1, .neg 2, .neg 1])),
    .rel (.base (.stufflePos 2 [.neg 1, .pos 1, .pos 1])),
    .rel (.base (.stufflePos 2 [.neg 1, .neg 1, .pos 1])),
    .rel (.base (.linShuffle [.zero, .pos] [.neg, .pos, .neg])),
    .rel (.base (.stufflePos 1 [.neg 1, .neg 1, .pos 1, .neg 1]))]
/-- Chunk `5` of `eqTree5`. -/
def eqTree5_c5 : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 [
    .rel (.lift (.linShuffle [.pos] [.neg, .pos, .pos]) [.neg 1]),
    .rel (.lift (.depthTwoOne 3) [.neg 1, .pos 1])]
/-- Padding subtree for `eqTree5`. -/
def eqTree5_pad : BinTree (EqDesc) :=
  BinTree.ofList (.gen 999) 5 16 []
/-- Equation descriptors for weight 5. -/
def eqTree5 : BinTree (EqDesc) :=
  BinTree.node
    (
    BinTree.node
      (BinTree.node (eqTree5_c0) (eqTree5_c1))
      (BinTree.node (eqTree5_c2) (eqTree5_c3)))
    (
    BinTree.node
      (BinTree.node (eqTree5_c4) (eqTree5_c5))
      (BinTree.node (eqTree5_pad) (eqTree5_pad)))

end WeightFiveTreeData

end Papers.arxiv_2403_18075
