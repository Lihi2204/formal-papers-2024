module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marc Sac-Épée, "Small degree Salem
   numbers with trace -3", arXiv:2404.03288, https://arxiv.org/abs/2404.03288. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03288.Theory

/-!
# Certified Trace `-3` Salem Polynomials of Degree `40` (Rows `1`–`23`)

Formal verification of rows `1`–`23` of the 45 matched degree-`20` totally positive
polynomials and degree-`40` trace-`-3` Salem numbers, proved unconditionally under standard
Lean axioms.

## Main declarations

For each tabled row `deg<d>Row<k>`:
- `deg<d>Row<k>QCoeffs` (`@[expose]`): lowest-to-highest integer coefficient list of `Q`.
- `deg<d>Row<k>PHalfCoeffs` (`@[expose]`): descending top-half coefficient list
  `[a_{2d}, ..., a_d]` of the reciprocal lift `P`.
- `deg<d>Row<k>QCoeffs_def`, `deg<d>Row<k>PHalfCoeffs_def`: definitional expansion theorems.
- `deg<d>_row<k>_isSalem`: certified `IsTraceNegThreeSalemPair` proof under standard Lean axioms.

## Source correspondence

Formalizes rows `1`–`23` of `tab:totallyPositive20` and `tab:SalemDegree40` in
`main.tex` (`arXiv:2404.03288`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03288

open Polynomial

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `1` (Table 3). -/
@[expose] def deg20Row1QCoeffs : List ℤ :=
  [1, -58, 1309, -15800, 116474, -565429, 1899487, -4574262, 8104198, -10768511, 10881501,
    -8439635, 5048500, -2329872, 825522, -222060, 44446, -6399, 625, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `1` (Table 7). -/
@[expose] def deg20Row1PHalfCoeffs : List ℤ :=
  [1, 3, -1, -30, -112, -274, -527, -857, -1227, -1587, -1883, -2068, -2110, -1998, -1744, -1382,
    -960, -535, -168, 82, 171]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `2` (Table 3). -/
@[expose] def deg20Row2QCoeffs : List ℤ :=
  [1, -55, 1213, -14551, 107731, -528252, 1796212, -4377327, 7837311, -10505421, 10690269,
    -8336641, 5007562, -2318036, 823105, -221730, 44419, -6398, 625, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `2` (Table 7). -/
@[expose] def deg20Row2PHalfCoeffs : List ℤ :=
  [1, 3, -1, -29, -105, -247, -452, -691, -919, -1095, -1198, -1234, -1229, -1217, -1226, -1268,
    -1335, -1408, -1468, -1505, -1517]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `3` (Table 3). -/
@[expose] def deg20Row3QCoeffs : List ℤ :=
  [1, -60, 1354, -16168, 117745, -566002, 1888945, -4532351, 8018803, -10656896, 10781149,
    -8375790, 5019522, -2320556, 823452, -221758, 44420, -6398, 625, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `3` (Table 7). -/
@[expose] def deg20Row3PHalfCoeffs : List ℤ :=
  [1, 3, -1, -29, -104, -243, -449, -715, -1033, -1396, -1787, -2172, -2507, -2759, -2920, -3003,
    -3025, -3001, -2949, -2897, -2875]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `4` (Table 3). -/
@[expose] def deg20Row4QCoeffs : List ℤ :=
  [1, -56, 1252, -15112, 111840, -545867, 1844094, -4464268, 7946553, -10602585, 10752164,
    -8364912, 5016723, -2320087, 823406, -221756, 44420, -6398, 625, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `4` (Table 7). -/
@[expose] def deg20Row4PHalfCoeffs : List ℤ :=
  [1, 3, -1, -29, -104, -241, -435, -664, -906, -1155, -1418, -1699, -1983, -2239, -2440, -2584,
    -2693, -2794, -2894, -2974, -3005]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `5` (Table 3). -/
@[expose] def deg20Row5QCoeffs : List ℤ :=
  [1, -54, 1197, -14511, 108311, -533222, 1814480, -4417035, 7893952, -10561142, 10729005,
    -8355817, 5014275, -2319658, 823362, -221754, 44420, -6398, 625, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `5` (Table 7). -/
@[expose] def deg20Row5PHalfCoeffs : List ℤ :=
  [1, 3, -1, -29, -104, -239, -419, -597, -712, -721, -623, -463, -308, -210, -177, -172, -138,
    -40, 107, 242, 297]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `6` (Table 3). -/
@[expose] def deg20Row6QCoeffs : List ℤ :=
  [1, -53, 1168, -14129, 105277, -517945, 1764264, -4305574, 7721682, -10371401, 10577853,
    -8268158, 4977350, -2308505, 821013, -221427, 44393, -6397, 625, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `6` (Table 7). -/
@[expose] def deg20Row6PHalfCoeffs : List ℤ :=
  [1, 3, -1, -28, -97, -215, -366, -515, -625, -674, -658, -586, -474, -346, -232, -157, -125,
    -120, -121, -119, -117]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `7` (Table 3). -/
@[expose] def deg20Row7QCoeffs : List ℤ :=
  [1, -70, 1695, -20708, 150019, -706514, 2294145, -5345760, 9193589, -11904755, 11769570,
    -8963730, 5282259, -2408155, 844888, -225492, 44858, -6429, 626, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `7` (Table 7). -/
@[expose] def deg20Row7PHalfCoeffs : List ℤ :=
  [1, 3, 0, -24, -90, -212, -384, -580, -766, -913, -998, -999, -891, -655, -293, 163, 658, 1127,
    1510, 1760, 1847]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `8` (Table 3). -/
@[expose] def deg20Row8QCoeffs : List ℤ :=
  [1, -62, 1443, -17632, 130099, -628026, 2090616, -4980804, 8726271, -11468627, 11469514,
    -8811017, 5225038, -2392603, 841911, -225112, 44829, -6428, 626, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `8` (Table 7). -/
@[expose] def deg20Row8PHalfCoeffs : List ℤ :=
  [1, 3, 0, -23, -85, -199, -361, -548, -725, -856, -911, -872, -735, -512, -229, 80, 383, 653,
    868, 1008, 1057]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `9` (Table 3). -/
@[expose] def deg20Row9QCoeffs : List ℤ :=
  [1, -66, 1549, -18750, 136508, -650788, 2144406, -5069161, 8829982, -11557030, 11524592,
    -8836024, 5233198, -2394462, 842191, -225137, 44830, -6428, 626, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `9` (Table 7). -/
@[expose] def deg20Row9PHalfCoeffs : List ℤ :=
  [1, 3, 0, -23, -84, -192, -335, -482, -599, -667, -685, -661, -598, -492, -343, -168, 2, 136,
    220, 260, 271]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `10` (Table 3). -/
@[expose] def deg20Row10QCoeffs : List ℤ :=
  [1, -62, 1457, -17881, 132034, -636621, 2114896, -5027014, 8787629, -11526662, 11509007,
    -8830351, 5231770, -2394226, 842168, -225136, 44830, -6428, 626, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `10` (Table 7). -/
@[expose] def deg20Row10PHalfCoeffs : List ℤ :=
  [1, 3, 0, -23, -84, -191, -328, -455, -525, -509, -411, -267, -125, -21, 37, 68, 104, 166, 249,
    323, 353]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `11` (Table 3). -/
@[expose] def deg20Row11QCoeffs : List ℤ :=
  [1, -64, 1494, -18153, 133075, -638940, 2118095, -5029844, 8789257, -11527266, 11509146,
    -8830369, 5231771, -2394226, 842168, -225136, 44830, -6428, 626, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `11` (Table 7). -/
@[expose] def deg20Row11PHalfCoeffs : List ℤ :=
  [1, 3, 0, -23, -84, -191, -328, -455, -524, -503, -392, -225, -53, 79, 151, 173, 176, 189, 221,
    257, 273]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `12` (Table 3). -/
@[expose] def deg20Row12QCoeffs : List ℤ :=
  [1, -74, 1765, -21004, 149148, -694391, 2243942, -5226294, 9006274, -11699839, 11608670,
    -8871910, 5244157, -2396790, 842517, -225164, 44831, -6428, 626, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `12` (Table 7). -/
@[expose] def deg20Row12PHalfCoeffs : List ℤ :=
  [1, 3, 0, -23, -83, -187, -323, -467, -600, -720, -835, -949, -1054, -1139, -1203, -1257,
    -1311, -1365, -1410, -1438, -1447]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `13` (Table 3). -/
@[expose] def deg20Row13QCoeffs : List ℤ :=
  [1, -62, 1503, -18798, 139149, -666355, 2191598, -5158379, 8943510, -11658031, 11588579,
    -8865020, 5242515, -2396532, 842493, -225163, 44831, -6428, 626, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `13` (Table 7). -/
@[expose] def deg20Row13PHalfCoeffs : List ℤ :=
  [1, 3, 0, -23, -83, -186, -317, -446, -546, -607, -632, -624, -576, -477, -326, -141, 48, 211,
    330, 400, 423]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `14` (Table 3). -/
@[expose] def deg20Row14QCoeffs : List ℤ :=
  [1, -62, 1487, -18486, 136857, -657381, 2170088, -5124480, 8906932, -11630406, 11573861,
    -8859521, 5241107, -2396297, 842470, -225162, 44831, -6428, 626, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `14` (Table 7). -/
@[expose] def deg20Row14PHalfCoeffs : List ℤ :=
  [1, 3, 0, -23, -83, -185, -310, -420, -478, -468, -399, -297, -192, -113, -87, -135, -260,
    -440, -629, -772, -825]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `15` (Table 3). -/
@[expose] def deg20Row15QCoeffs : List ℤ :=
  [1, -59, 1359, -16607, 123099, -598222, 2006263, -4815249, 8494427, -11232573, 11292862,
    -8713504, 5185507, -2381002, 839517, -224783, 44802, -6427, 626, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `15` (Table 7). -/
@[expose] def deg20Row15PHalfCoeffs : List ℤ :=
  [1, 3, 0, -22, -78, -173, -293, -408, -486, -509, -477, -402, -297, -173, -42, 80, 178, 243,
    277, 290, 293]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `16` (Table 3). -/
@[expose] def deg20Row16QCoeffs : List ℤ :=
  [1, -56, 1270, -15583, 116949, -576212, 1955761, -4737543, 8411920, -11171114, 11260573,
    -8701623, 5182516, -2380512, 839470, -224781, 44802, -6427, 626, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `16` (Table 7). -/
@[expose] def deg20Row16PHalfCoeffs : List ℤ :=
  [1, 3, 0, -22, -78, -171, -280, -364, -383, -324, -213, -106, -58, -91, -178, -255, -255, -151,
    23, 185, 251]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `17` (Table 3). -/
@[expose] def deg20Row17QCoeffs : List ℤ :=
  [1, -68, 1568, -18639, 134120, -635760, 2092024, -4952078, 8650639, -11361866, 11370755,
    -8747502, 5196099, -2383289, 839841, -224810, 44803, -6427, 626, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `17` (Table 7). -/
@[expose] def deg20Row17PHalfCoeffs : List ℤ :=
  [1, 3, 0, -22, -77, -168, -283, -408, -544, -709, -918, -1164, -1417, -1646, -1840, -2009,
    -2165, -2308, -2425, -2501, -2527]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `18` (Table 3). -/
@[expose] def deg20Row18QCoeffs : List ℤ :=
  [1, -58, 1353, -16782, 125384, -610360, 2043125, -4887098, 8589526, -11320664, 11350803,
    -8740630, 5194458, -2383031, 839817, -224809, 44803, -6427, 626, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `18` (Table 7). -/
@[expose] def deg20Row18PHalfCoeffs : List ℤ :=
  [1, 3, 0, -22, -77, -167, -277, -387, -489, -590, -696, -799, -880, -927, -945, -948, -942,
    -924, -893, -861, -847]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `19` (Table 3). -/
@[expose] def deg20Row19QCoeffs : List ℤ :=
  [1, -58, 1357, -16912, 126566, -615459, 2055705, -4906517, 8609206, -11334072, 11356972,
    -8742517, 5194825, -2383072, 839819, -224809, 44803, -6427, 626, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `19` (Table 7). -/
@[expose] def deg20Row19PHalfCoeffs : List ℤ :=
  [1, 3, 0, -22, -77, -167, -275, -372, -432, -442, -399, -306, -172, -17, 130, 242, 309, 339,
    349, 352, 353]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `20` (Table 3). -/
@[expose] def deg20Row20QCoeffs : List ℤ :=
  [1, -58, 1341, -16512, 123098, -600243, 2016215, -4840735, 8535488, -11277021, 11326157,
    -8730949, 5191872, -2382584, 839772, -224807, 44803, -6427, 626, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `20` (Table 7). -/
@[expose] def deg20Row20PHalfCoeffs : List ℤ :=
  [1, 3, 0, -22, -77, -165, -262, -330, -343, -308, -259, -229, -220, -202, -142, -38, 76, 155,
    180, 170, 161]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `21` (Table 3). -/
@[expose] def deg20Row21QCoeffs : List ℤ :=
  [1, -66, 1589, -19678, 145282, -696834, 2297027, -5412124, 9375898, -12190247, 12069406,
    -9187016, 5402809, -2455549, 858322, -228165, 45212, -6457, 627, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `21` (Table 7). -/
@[expose] def deg20Row21PHalfCoeffs : List ℤ :=
  [1, 3, 1, -16, -58, -125, -203, -273, -324, -358, -382, -400, -410, -410, -403, -396, -393,
    -394, -396, -397, -397]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `22` (Table 3). -/
@[expose] def deg20Row22QCoeffs : List ℤ :=
  [1, -78, 1879, -22574, 161153, -750527, 2416972, -5596843, 9577625, -12349205, 12160520,
    -9224963, 5414155, -2457919, 858650, -228192, 45213, -6457, 627, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `22` (Table 7). -/
@[expose] def deg20Row22PHalfCoeffs : List ℤ :=
  [1, 3, 1, -16, -57, -120, -189, -244, -274, -282, -276, -260, -231, -187, -134, -84, -44, -13,
    13, 33, 41]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `23` (Table 3). -/
@[expose] def deg20Row23QCoeffs : List ℤ :=
  [1, -66, 1621, -20390, 151042, -721344, 2360827, -5522069, 9507190, -12301797, 12137715,
    -9217208, 5412339, -2457641, 858625, -228191, 45213, -6457, 627, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `23` (Table 7). -/
@[expose] def deg20Row23PHalfCoeffs : List ℤ :=
  [1, 3, 1, -16, -57, -119, -184, -231, -252, -256, -256, -256, -248, -223, -181, -131, -81, -35,
    5, 34, 45]

end Papers.arxiv_2404_03288

end

public section

namespace Papers.arxiv_2404_03288

open Polynomial

/-- Definitional expansion of `deg20Row1QCoeffs`. -/
theorem deg20Row1QCoeffs_def :
    deg20Row1QCoeffs =
      [1, -58, 1309, -15800, 116474, -565429, 1899487, -4574262, 8104198, -10768511, 10881501,
        -8439635, 5048500, -2329872, 825522, -222060, 44446, -6399, 625, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row1PHalfCoeffs`. -/
theorem deg20Row1PHalfCoeffs_def :
    deg20Row1PHalfCoeffs =
      [1, 3, -1, -30, -112, -274, -527, -857, -1227, -1587, -1883, -2068, -2110, -1998, -1744,
        -1382, -960, -535, -168, 82, 171] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `1`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.8007708538`. -/
theorem deg20_row1_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row1QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row1PHalfCoeffs))
      (7.86 : ℝ) (3.8007708538 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (3, 16), (1, 4), (1, 2), (9, 16), (5, 8), (3, 4), (3, 2), (7, 4),
      (29, 16), (15, 8), (19, 8), (5, 2), (3, 1), (13, 4), (7, 2), (15, 4), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg20Row1QCoeffs seps
      deg20Row1PHalfCoeffs 786 100 38007708538 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row2QCoeffs`. -/
theorem deg20Row2QCoeffs_def :
    deg20Row2QCoeffs =
      [1, -55, 1213, -14551, 107731, -528252, 1796212, -4377327, 7837311, -10505421, 10690269,
        -8336641, 5007562, -2318036, 823105, -221730, 44419, -6398, 625, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row2PHalfCoeffs`. -/
theorem deg20Row2PHalfCoeffs_def :
    deg20Row2PHalfCoeffs =
      [1, 3, -1, -29, -105, -247, -452, -691, -919, -1095, -1198, -1234, -1229, -1217, -1226,
        -1268, -1335, -1408, -1468, -1505, -1517] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `2`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.7206401214`. -/
theorem deg20_row2_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row2QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row2PHalfCoeffs))
      (7.86 : ℝ) (3.7206401214 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (3, 16), (1, 4), (3, 8), (1, 2), (3, 4), (1, 1), (11, 8), (3, 2),
      (2, 1), (17, 8), (9, 4), (5, 2), (3, 1), (13, 4), (7, 2), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 19 deg20Row2QCoeffs seps
      deg20Row2PHalfCoeffs 786 100 37206401214 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row3QCoeffs`. -/
theorem deg20Row3QCoeffs_def :
    deg20Row3QCoeffs =
      [1, -60, 1354, -16168, 117745, -566002, 1888945, -4532351, 8018803, -10656896, 10781149,
        -8375790, 5019522, -2320556, 823452, -221758, 44420, -6398, 625, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row3PHalfCoeffs`. -/
theorem deg20Row3PHalfCoeffs_def :
    deg20Row3PHalfCoeffs =
      [1, 3, -1, -29, -104, -243, -449, -715, -1033, -1396, -1787, -2172, -2507, -2759, -2920,
        -3003, -3025, -3001, -2949, -2897, -2875] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `3`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.7193813271`. -/
theorem deg20_row3_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row3QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row3PHalfCoeffs))
      (7.86 : ℝ) (3.7193813271 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (5, 16), (3, 8), (1, 2), (11, 16), (3, 4), (21, 16),
      (11, 8), (7, 4), (2, 1), (9, 4), (5, 2), (13, 4), (27, 8), (7, 2), (15, 4), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 3 deg20Row3QCoeffs seps
      deg20Row3PHalfCoeffs 786 100 37193813271 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row4QCoeffs`. -/
theorem deg20Row4QCoeffs_def :
    deg20Row4QCoeffs =
      [1, -56, 1252, -15112, 111840, -545867, 1844094, -4464268, 7946553, -10602585, 10752164,
        -8364912, 5016723, -2320087, 823406, -221756, 44420, -6398, 625, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row4PHalfCoeffs`. -/
theorem deg20Row4PHalfCoeffs_def :
    deg20Row4PHalfCoeffs =
      [1, 3, -1, -29, -104, -241, -435, -664, -906, -1155, -1418, -1699, -1983, -2239, -2440,
        -2584, -2693, -2794, -2894, -2974, -3005] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `4`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.7085516704`. -/
theorem deg20_row4_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row4QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row4PHalfCoeffs))
      (7.86 : ℝ) (3.7085516704 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (3, 16), (1, 4), (3, 8), (1, 2), (11, 16), (3, 4), (3, 2), (7, 4),
      (117, 64), (59, 32), (9, 4), (5, 2), (3, 1), (7, 2), (29, 8), (15, 4), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 5 deg20Row4QCoeffs seps
      deg20Row4PHalfCoeffs 786 100 37085516704 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row5QCoeffs`. -/
theorem deg20Row5QCoeffs_def :
    deg20Row5QCoeffs =
      [1, -54, 1197, -14511, 108311, -533222, 1814480, -4417035, 7893952, -10561142, 10729005,
        -8355817, 5014275, -2319658, 823362, -221754, 44420, -6398, 625, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row5PHalfCoeffs`. -/
theorem deg20Row5PHalfCoeffs_def :
    deg20Row5PHalfCoeffs =
      [1, 3, -1, -29, -104, -239, -419, -597, -712, -721, -623, -463, -308, -210, -177, -172,
        -138, -40, 107, 242, 297] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `5`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.6933302502`. -/
theorem deg20_row5_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row5QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row5PHalfCoeffs))
      (7.86 : ℝ) (3.6933302502 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (7, 64), (1, 8), (1, 4), (3, 8), (1, 2), (3, 4), (1, 1), (3, 2), (7, 4),
      (29, 16), (15, 8), (19, 8), (5, 2), (47, 16), (3, 1), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 13 deg20Row5QCoeffs seps
      deg20Row5PHalfCoeffs 786 100 36933302502 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row6QCoeffs`. -/
theorem deg20Row6QCoeffs_def :
    deg20Row6QCoeffs =
      [1, -53, 1168, -14129, 105277, -517945, 1764264, -4305574, 7721682, -10371401, 10577853,
        -8268158, 4977350, -2308505, 821013, -221427, 44393, -6397, 625, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row6PHalfCoeffs`. -/
theorem deg20Row6PHalfCoeffs_def :
    deg20Row6PHalfCoeffs =
      [1, 3, -1, -28, -97, -215, -366, -515, -625, -674, -658, -586, -474, -346, -232, -157,
        -125, -120, -121, -119, -117] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `6`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.6222259269`. -/
theorem deg20_row6_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row6QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row6PHalfCoeffs))
      (7.86 : ℝ) (3.6222259269 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (5, 64), (3, 32), (1, 8), (9, 32), (5, 16), (1, 2), (3, 4), (1, 1), (5, 4), (3, 2),
      (2, 1), (17, 8), (9, 4), (5, 2), (25, 8), (13, 4), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg20Row6QCoeffs seps
      deg20Row6PHalfCoeffs 786 100 36222259269 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row7QCoeffs`. -/
theorem deg20Row7QCoeffs_def :
    deg20Row7QCoeffs =
      [1, -70, 1695, -20708, 150019, -706514, 2294145, -5345760, 9193589, -11904755, 11769570,
        -8963730, 5282259, -2408155, 844888, -225492, 44858, -6429, 626, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row7PHalfCoeffs`. -/
theorem deg20Row7PHalfCoeffs_def :
    deg20Row7PHalfCoeffs =
      [1, 3, 0, -24, -90, -212, -384, -580, -766, -913, -998, -999, -891, -655, -293, 163, 658,
        1127, 1510, 1760, 1847] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `7`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.5263915198`. -/
theorem deg20_row7_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row7QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row7PHalfCoeffs))
      (7.86 : ℝ) (3.5263915198 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (3, 8), (1, 2), (9, 16), (5, 8), (1, 1), (23, 16), (3, 2),
      (29, 16), (15, 8), (9, 4), (5, 2), (3, 1), (7, 2), (29, 8), (15, 4), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 3 deg20Row7QCoeffs seps
      deg20Row7PHalfCoeffs 786 100 35263915198 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row8QCoeffs`. -/
theorem deg20Row8QCoeffs_def :
    deg20Row8QCoeffs =
      [1, -62, 1443, -17632, 130099, -628026, 2090616, -4980804, 8726271, -11468627, 11469514,
        -8811017, 5225038, -2392603, 841911, -225112, 44829, -6428, 626, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row8PHalfCoeffs`. -/
theorem deg20Row8PHalfCoeffs_def :
    deg20Row8PHalfCoeffs =
      [1, 3, 0, -23, -85, -199, -361, -548, -725, -856, -911, -872, -735, -512, -229, 80, 383,
        653, 868, 1008, 1057] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `8`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.4775939743`. -/
theorem deg20_row8_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row8QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row8PHalfCoeffs))
      (7.86 : ℝ) (3.4775939743 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (5, 16), (3, 8), (9, 16), (5, 8), (1, 1), (11, 8), (3, 2),
      (15, 8), (2, 1), (19, 8), (5, 2), (3, 1), (13, 4), (7, 2), (15, 4), (4, 1), (7, 1)]
  let l1 : List (List ℕ) :=
    [[1, 0, 0, 1, 1], [1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1]]
  let l2 : List (List ℕ) :=
    [[1, 2, 0, 1], [2, 0, 0, 2, 2, 1], [2, 1, 1, 1, 1, 0, 2, 1, 2, 0, 1, 0, 1]]
  have hb : salemRowPairBool 2 3 deg20Row8QCoeffs seps
      deg20Row8PHalfCoeffs l1 l2 786 100 34775939743 = true := by
    decide
  exact certify_salem_row_pair (by norm_num) (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row9QCoeffs`. -/
theorem deg20Row9QCoeffs_def :
    deg20Row9QCoeffs =
      [1, -66, 1549, -18750, 136508, -650788, 2144406, -5069161, 8829982, -11557030, 11524592,
        -8836024, 5233198, -2394462, 842191, -225137, 44830, -6428, 626, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row9PHalfCoeffs`. -/
theorem deg20Row9PHalfCoeffs_def :
    deg20Row9PHalfCoeffs =
      [1, 3, 0, -23, -84, -192, -335, -482, -599, -667, -685, -661, -598, -492, -343, -168, 2,
        136, 220, 260, 271] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `9`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.4505894081`. -/
theorem deg20_row9_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row9QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row9PHalfCoeffs))
      (7.86 : ℝ) (3.4505894081 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (9, 32), (5, 16), (9, 16), (5, 8), (1, 1), (3, 2), (13, 8),
      (7, 4), (2, 1), (37, 16), (19, 8), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg20Row9QCoeffs seps
      deg20Row9PHalfCoeffs 786 100 34505894081 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row10QCoeffs`. -/
theorem deg20Row10QCoeffs_def :
    deg20Row10QCoeffs =
      [1, -62, 1457, -17881, 132034, -636621, 2114896, -5027014, 8787629, -11526662, 11509007,
        -8830351, 5231770, -2394226, 842168, -225136, 44830, -6428, 626, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row10PHalfCoeffs`. -/
theorem deg20Row10PHalfCoeffs_def :
    deg20Row10PHalfCoeffs =
      [1, 3, 0, -23, -84, -191, -328, -455, -525, -509, -411, -267, -125, -21, 37, 68, 104, 166,
        249, 323, 353] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `10`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.4416559110`. -/
theorem deg20_row10_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row10QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row10PHalfCoeffs))
      (7.86 : ℝ) (3.4416559110 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (3, 16), (1, 4), (1, 2), (5, 8), (3, 4), (1, 1), (3, 2), (7, 4),
      (29, 16), (15, 8), (19, 8), (5, 2), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg20Row10QCoeffs seps
      deg20Row10PHalfCoeffs 786 100 34416559110 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row11QCoeffs`. -/
theorem deg20Row11QCoeffs_def :
    deg20Row11QCoeffs =
      [1, -64, 1494, -18153, 133075, -638940, 2118095, -5029844, 8789257, -11527266, 11509146,
        -8830369, 5231771, -2394226, 842168, -225136, 44830, -6428, 626, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row11PHalfCoeffs`. -/
theorem deg20Row11PHalfCoeffs_def :
    deg20Row11PHalfCoeffs =
      [1, 3, 0, -23, -84, -191, -328, -455, -524, -503, -392, -225, -53, 79, 151, 173, 176, 189,
        221, 257, 273] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `11`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.4415063642`. -/
theorem deg20_row11_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row11QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row11PHalfCoeffs))
      (7.86 : ℝ) (3.4415063642 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (9, 32), (5, 16), (5, 8), (3, 4), (1, 1), (11, 8), (3, 2),
      (7, 4), (2, 1), (9, 4), (5, 2), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  let l1 : List (List ℕ) :=
    [[1, 1, 0, 1], [1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1]]
  let l2 : List (List ℕ) :=
    [[1, 0, 2, 0, 1, 2, 2, 1, 1], [1, 2, 1, 2, 1, 1, 2, 2, 2, 1, 2, 1, 1]]
  have hb : salemRowPairBool 2 3 deg20Row11QCoeffs seps
      deg20Row11PHalfCoeffs l1 l2 786 100 34415063642 = true := by
    decide
  exact certify_salem_row_pair (by norm_num) (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row12QCoeffs`. -/
theorem deg20Row12QCoeffs_def :
    deg20Row12QCoeffs =
      [1, -74, 1765, -21004, 149148, -694391, 2243942, -5226294, 9006274, -11699839, 11608670,
        -8871910, 5244157, -2396790, 842517, -225164, 44831, -6428, 626, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row12PHalfCoeffs`. -/
theorem deg20Row12PHalfCoeffs_def :
    deg20Row12PHalfCoeffs =
      [1, 3, 0, -23, -83, -187, -323, -467, -600, -720, -835, -949, -1054, -1139, -1203, -1257,
        -1311, -1365, -1410, -1438, -1447] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `12`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.4387135979`. -/
theorem deg20_row12_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row12QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row12PHalfCoeffs))
      (7.86 : ℝ) (3.4387135979 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (5, 16), (3, 8), (9, 16), (5, 8), (3, 4), (11, 8), (3, 2),
      (15, 8), (2, 1), (9, 4), (5, 2), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 5 deg20Row12QCoeffs seps
      deg20Row12PHalfCoeffs 786 100 34387135979 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row13QCoeffs`. -/
theorem deg20Row13QCoeffs_def :
    deg20Row13QCoeffs =
      [1, -62, 1503, -18798, 139149, -666355, 2191598, -5158379, 8943510, -11658031, 11588579,
        -8865020, 5242515, -2396532, 842493, -225163, 44831, -6428, 626, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row13PHalfCoeffs`. -/
theorem deg20Row13PHalfCoeffs_def :
    deg20Row13PHalfCoeffs =
      [1, 3, 0, -23, -83, -186, -317, -446, -546, -607, -632, -624, -576, -477, -326, -141, 48,
        211, 330, 400, 423] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `13`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.4313736405`. -/
theorem deg20_row13_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row13QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row13PHalfCoeffs))
      (7.86 : ℝ) (3.4313736405 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (13, 256), (7, 128), (1, 4), (3, 8), (1, 2), (5, 8), (11, 16), (3, 4), (11, 8),
      (3, 2), (29, 16), (15, 8), (9, 4), (5, 2), (3, 1), (7, 2), (29, 8), (15, 4), (4, 1), (7, 1)]
  let l1 : List (List ℕ) :=
    [[1, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1]]
  let l2 : List (List ℕ) :=
    [[2, 1], [2, 0, 1, 3, 1], [4, 0, 0, 1, 3, 2, 4, 2, 2, 0, 1, 0, 4, 4, 3, 1]]
  have hb : salemRowPairBool 2 5 deg20Row13QCoeffs seps
      deg20Row13PHalfCoeffs l1 l2 786 100 34313736405 = true := by
    decide
  exact certify_salem_row_pair (by norm_num) (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row14QCoeffs`. -/
theorem deg20Row14QCoeffs_def :
    deg20Row14QCoeffs =
      [1, -62, 1487, -18486, 136857, -657381, 2170088, -5124480, 8906932, -11630406, 11573861,
        -8859521, 5241107, -2396297, 842470, -225162, 44831, -6428, 626, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row14PHalfCoeffs`. -/
theorem deg20Row14PHalfCoeffs_def :
    deg20Row14PHalfCoeffs =
      [1, 3, 0, -23, -83, -185, -310, -420, -478, -468, -399, -297, -192, -113, -87, -135, -260,
        -440, -629, -772, -825] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `14`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.4226176184`. -/
theorem deg20_row14_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row14QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row14PHalfCoeffs))
      (7.86 : ℝ) (3.4226176184 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (3, 8), (1, 2), (9, 16), (5, 8), (1, 1), (11, 8), (3, 2),
      (7, 4), (2, 1), (9, 4), (5, 2), (3, 1), (27, 8), (7, 2), (63, 16), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg20Row14QCoeffs seps
      deg20Row14PHalfCoeffs 786 100 34226176184 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row15QCoeffs`. -/
theorem deg20Row15QCoeffs_def :
    deg20Row15QCoeffs =
      [1, -59, 1359, -16607, 123099, -598222, 2006263, -4815249, 8494427, -11232573, 11292862,
        -8713504, 5185507, -2381002, 839517, -224783, 44802, -6427, 626, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row15PHalfCoeffs`. -/
theorem deg20Row15PHalfCoeffs_def :
    deg20Row15PHalfCoeffs =
      [1, 3, 0, -22, -78, -173, -293, -408, -486, -509, -477, -402, -297, -173, -42, 80, 178,
        243, 277, 290, 293] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `15`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.3753589936`. -/
theorem deg20_row15_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row15QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row15PHalfCoeffs))
      (7.86 : ℝ) (3.3753589936 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (3, 16), (1, 4), (1, 2), (5, 8), (3, 4), (1, 1), (11, 8), (3, 2),
      (2, 1), (9, 4), (19, 8), (5, 2), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 5 deg20Row15QCoeffs seps
      deg20Row15PHalfCoeffs 786 100 33753589936 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row16QCoeffs`. -/
theorem deg20Row16QCoeffs_def :
    deg20Row16QCoeffs =
      [1, -56, 1270, -15583, 116949, -576212, 1955761, -4737543, 8411920, -11171114, 11260573,
        -8701623, 5182516, -2380512, 839470, -224781, 44802, -6427, 626, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row16PHalfCoeffs`. -/
theorem deg20Row16PHalfCoeffs_def :
    deg20Row16PHalfCoeffs =
      [1, 3, 0, -22, -78, -171, -280, -364, -383, -324, -213, -106, -58, -91, -178, -255, -255,
        -151, 23, 185, 251] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `16`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.3596154717`. -/
theorem deg20_row16_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row16QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row16PHalfCoeffs))
      (7.86 : ℝ) (3.3596154717 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (5, 32), (3, 16), (3, 8), (1, 2), (3, 4), (1, 1), (11, 8), (3, 2),
      (15, 8), (2, 1), (19, 8), (5, 2), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 7 deg20Row16QCoeffs seps
      deg20Row16PHalfCoeffs 786 100 33596154717 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row17QCoeffs`. -/
theorem deg20Row17QCoeffs_def :
    deg20Row17QCoeffs =
      [1, -68, 1568, -18639, 134120, -635760, 2092024, -4952078, 8650639, -11361866, 11370755,
        -8747502, 5196099, -2383289, 839841, -224810, 44803, -6427, 626, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row17PHalfCoeffs`. -/
theorem deg20Row17PHalfCoeffs_def :
    deg20Row17PHalfCoeffs =
      [1, 3, 0, -22, -77, -168, -283, -408, -544, -709, -918, -1164, -1417, -1646, -1840, -2009,
        -2165, -2308, -2425, -2501, -2527] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `17`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.3686279815`. -/
theorem deg20_row17_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row17QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row17PHalfCoeffs))
      (7.86 : ℝ) (3.3686279815 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 8), (9, 64), (5, 32), (1, 4), (3, 8), (1, 2), (3, 4), (1, 1), (11, 8), (3, 2),
      (7, 4), (2, 1), (9, 4), (5, 2), (3, 1), (57, 16), (29, 8), (15, 4), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 7 deg20Row17QCoeffs seps
      deg20Row17PHalfCoeffs 786 100 33686279815 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row18QCoeffs`. -/
theorem deg20Row18QCoeffs_def :
    deg20Row18QCoeffs =
      [1, -58, 1353, -16782, 125384, -610360, 2043125, -4887098, 8589526, -11320664, 11350803,
        -8740630, 5194458, -2383031, 839817, -224809, 44803, -6427, 626, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row18PHalfCoeffs`. -/
theorem deg20Row18PHalfCoeffs_def :
    deg20Row18PHalfCoeffs =
      [1, 3, 0, -22, -77, -167, -277, -387, -489, -590, -696, -799, -880, -927, -945, -948, -942,
        -924, -893, -861, -847] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `18`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.3601726633`. -/
theorem deg20_row18_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row18QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row18PHalfCoeffs))
      (7.86 : ℝ) (3.3601726633 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (3, 32), (1, 8), (5, 16), (3, 8), (9, 16), (5, 8), (1, 1), (11, 8), (3, 2),
      (7, 4), (2, 1), (9, 4), (5, 2), (13, 4), (7, 2), (29, 8), (15, 4), (4, 1), (7, 1)]
  let l1 : List (List ℕ) :=
    [[1, 1, 0, 1], [1, 1, 1, 0, 1, 1, 1, 1], [1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1]]
  let l2 : List (List ℕ) :=
    [[2, 0, 0, 0, 0, 2, 1], [2, 1, 0, 0, 1, 2, 2, 0, 2, 1, 2, 1, 2, 0, 1]]
  have hb : salemRowPairBool 2 3 deg20Row18QCoeffs seps
      deg20Row18PHalfCoeffs l1 l2 786 100 33601726633 = true := by
    decide
  exact certify_salem_row_pair (by norm_num) (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row19QCoeffs`. -/
theorem deg20Row19QCoeffs_def :
    deg20Row19QCoeffs =
      [1, -58, 1357, -16912, 126566, -615459, 2055705, -4906517, 8609206, -11334072, 11356972,
        -8742517, 5194825, -2383072, 839819, -224809, 44803, -6427, 626, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row19PHalfCoeffs`. -/
theorem deg20Row19PHalfCoeffs_def :
    deg20Row19PHalfCoeffs =
      [1, 3, 0, -22, -77, -167, -275, -372, -432, -442, -399, -306, -172, -17, 130, 242, 309,
        339, 349, 352, 353] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `19`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.3538404471`. -/
theorem deg20_row19_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row19QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row19PHalfCoeffs))
      (7.86 : ℝ) (3.3538404471 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (3, 32), (1, 8), (3, 8), (1, 2), (5, 8), (11, 16), (3, 4), (5, 4), (3, 2),
      (15, 8), (2, 1), (9, 4), (5, 2), (13, 4), (27, 8), (7, 2), (31, 8), (4, 1), (7, 1)]
  let l1 : List (List ℕ) :=
    [[1, 1, 0, 1, 1, 1], [1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1]]
  let l2 : List (List ℕ) :=
    [[1, 0, 1, 2, 1], [2, 0, 1, 0, 2, 0, 1, 1], [2, 1, 2, 0, 0, 2, 2, 2, 2, 1]]
  have hb : salemRowPairBool 2 3 deg20Row19QCoeffs seps
      deg20Row19PHalfCoeffs l1 l2 786 100 33538404471 = true := by
    decide
  exact certify_salem_row_pair (by norm_num) (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row20QCoeffs`. -/
theorem deg20Row20QCoeffs_def :
    deg20Row20QCoeffs =
      [1, -58, 1341, -16512, 123098, -600243, 2016215, -4840735, 8535488, -11277021, 11326157,
        -8730949, 5191872, -2382584, 839772, -224807, 44803, -6427, 626, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row20PHalfCoeffs`. -/
theorem deg20Row20PHalfCoeffs_def :
    deg20Row20PHalfCoeffs =
      [1, 3, 0, -22, -77, -165, -262, -330, -343, -308, -259, -229, -220, -202, -142, -38, 76,
        155, 180, 170, 161] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `20`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.3390688183`. -/
theorem deg20_row20_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row20QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row20PHalfCoeffs))
      (7.86 : ℝ) (3.3390688183 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (9, 32), (5, 16), (9, 16), (5, 8), (1, 1), (3, 2), (13, 8),
      (7, 4), (2, 1), (9, 4), (5, 2), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 3 deg20Row20QCoeffs seps
      deg20Row20PHalfCoeffs 786 100 33390688183 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row21QCoeffs`. -/
theorem deg20Row21QCoeffs_def :
    deg20Row21QCoeffs =
      [1, -66, 1589, -19678, 145282, -696834, 2297027, -5412124, 9375898, -12190247, 12069406,
        -9187016, 5402809, -2455549, 858322, -228165, 45212, -6457, 627, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row21PHalfCoeffs`. -/
theorem deg20Row21PHalfCoeffs_def :
    deg20Row21PHalfCoeffs =
      [1, 3, 1, -16, -58, -125, -203, -273, -324, -358, -382, -400, -410, -410, -403, -396, -393,
        -394, -396, -397, -397] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `21`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.0674618430`. -/
theorem deg20_row21_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row21QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row21PHalfCoeffs))
      (7.86 : ℝ) (3.0674618430 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (5, 16), (3, 8), (19, 32), (5, 8), (1, 1), (11, 8), (3, 2),
      (7, 4), (2, 1), (5, 2), (11, 4), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg20Row21QCoeffs seps
      deg20Row21PHalfCoeffs 786 100 30674618430 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row22QCoeffs`. -/
theorem deg20Row22QCoeffs_def :
    deg20Row22QCoeffs =
      [1, -78, 1879, -22574, 161153, -750527, 2416972, -5596843, 9577625, -12349205, 12160520,
        -9224963, 5414155, -2457919, 858650, -228192, 45213, -6457, 627, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row22PHalfCoeffs`. -/
theorem deg20Row22PHalfCoeffs_def :
    deg20Row22PHalfCoeffs =
      [1, 3, 1, -16, -57, -120, -189, -244, -274, -282, -276, -260, -231, -187, -134, -84, -44,
        -13, 13, 33, 41] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `22`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.0404935832`. -/
theorem deg20_row22_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row22QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row22PHalfCoeffs))
      (7.86 : ℝ) (3.0404935832 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 8), (33, 256), (17, 128), (3, 8), (1, 2), (5, 8), (11, 16), (3, 4), (11, 8),
      (3, 2), (7, 4), (2, 1), (19, 8), (5, 2), (13, 4), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  let l1 : List (List ℕ) :=
    [[1, 0, 0, 0, 1, 0, 0, 0, 0, 1], [1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1]]
  let l2 : List (List ℕ) :=
    [[2, 2, 2, 1, 1, 1, 1, 1], [2, 1, 2, 1, 1, 2, 2, 1, 2, 1, 2, 1, 1, 1]]
  have hb : salemRowPairBool 2 3 deg20Row22QCoeffs seps
      deg20Row22PHalfCoeffs l1 l2 786 100 30404935832 = true := by
    decide
  exact certify_salem_row_pair (by norm_num) (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row23QCoeffs`. -/
theorem deg20Row23QCoeffs_def :
    deg20Row23QCoeffs =
      [1, -66, 1621, -20390, 151042, -721344, 2360827, -5522069, 9507190, -12301797, 12137715,
        -9217208, 5412339, -2457641, 858625, -228191, 45213, -6457, 627, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row23PHalfCoeffs`. -/
theorem deg20Row23PHalfCoeffs_def :
    deg20Row23PHalfCoeffs =
      [1, 3, 1, -16, -57, -119, -184, -231, -252, -256, -256, -256, -248, -223, -181, -131, -81,
        -35, 5, 34, 45] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `23`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.0329139322`. -/
theorem deg20_row23_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row23QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row23PHalfCoeffs))
      (7.86 : ℝ) (3.0329139322 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (3, 32), (1, 8), (3, 8), (1, 2), (9, 16), (5, 8), (1, 1), (3, 2), (25, 16),
      (13, 8), (2, 1), (9, 4), (5, 2), (13, 4), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 11 deg20Row23QCoeffs seps
      deg20Row23PHalfCoeffs 786 100 30329139322 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

end Papers.arxiv_2404_03288

end
