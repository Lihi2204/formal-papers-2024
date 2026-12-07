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
# Certified Trace `-3` Salem Polynomials of Degrees `34`, `36`, and `38`

Formal verification of all 20 matched totally positive polynomials and trace-`-3` Salem
numbers of degrees `2d = 34` (2 rows), `36` (4 rows), and `38` (14 rows), proved
unconditionally under standard Lean axioms.

## Main declarations

For each tabled row `deg<d>Row<k>`:
- `deg<d>Row<k>QCoeffs` (`@[expose]`): lowest-to-highest integer coefficient list of `Q`.
- `deg<d>Row<k>PHalfCoeffs` (`@[expose]`): descending top-half coefficient list
  `[a_{2d}, ..., a_d]` of the reciprocal lift `P`.
- `deg<d>Row<k>QCoeffs_def`, `deg<d>Row<k>PHalfCoeffs_def`: definitional expansion theorems.
- `deg<d>_row<k>_isSalem`: certified `IsTraceNegThreeSalemPair` proof under standard Lean axioms.

## Source correspondence

Formalizes every row of `tab:totallyPositive17a19`, `tab:SalemDegree34`,
`tab:SalemDegree36`, and `tab:SalemDegree38` in `main.tex`
(`arXiv:2404.03288`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03288

open Polynomial

/-- Lowest-to-highest integer coefficients of degree-`17` polynomial `1` (Table 2). -/
@[expose] def deg17Row1QCoeffs : List ℤ :=
  [-1, 44, -772, 7179, -40022, 143998, -351222, 600855, -738327, 662123, -437297, 213173, -76285,
    19736, -3583, 432, -31, 1]

/-- Descending top-half coefficients of degree-`34` Salem polynomial `1` (Table 4). -/
@[expose] def deg17Row1PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -52, -107, -167, -220, -266, -317, -383, -462, -540, -603, -646, -673, -688,
    -693]

/-- Lowest-to-highest integer coefficients of degree-`17` polynomial `2` (Table 2). -/
@[expose] def deg17Row2QCoeffs : List ℤ :=
  [-1, 46, -837, 7979, -44982, 161786, -391294, 660596, -799257, 705459, -458940, 220717, -78079,
    20013, -3608, 433, -31, 1]

/-- Descending top-half coefficients of degree-`34` Salem polynomial `2` (Table 4). -/
@[expose] def deg17Row2PHalfCoeffs : List ℤ :=
  [1, 3, 2, -10, -40, -89, -149, -208, -257, -293, -315, -322, -311, -281, -237, -191, -156, -143]

/-- Lowest-to-highest integer coefficients of degree-`18` polynomial `1` (Table 2). -/
@[expose] def deg18Row1QCoeffs : List ℤ :=
  [1, -49, 946, -9713, 60150, -241606, 661168, -1276751, 1784606, -1838442, 1412249, -813619,
    351385, -112896, 26527, -4418, 493, -33, 1]

/-- Descending top-half coefficients of degree-`36` Salem polynomial `1` (Table 5). -/
@[expose] def deg18Row1PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -52, -106, -161, -201, -224, -245, -282, -340, -404, -452, -473, -474, -469,
    -467, -467]

/-- Lowest-to-highest integer coefficients of degree-`18` polynomial `2` (Table 2). -/
@[expose] def deg18Row2QCoeffs : List ℤ :=
  [1, -46, 871, -8974, 56361, -230279, 639916, -1250469, 1762537, -1825688, 1407186, -812266,
    351153, -112873, 26526, -4418, 493, -33, 1]

/-- Descending top-half coefficients of degree-`36` Salem polynomial `2` (Table 5). -/
@[expose] def deg18Row2PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -53, -111, -173, -217, -228, -206, -161, -103, -34, 47, 136, 221, 289, 331, 345]

/-- Lowest-to-highest integer coefficients of degree-`18` polynomial `3` (Table 2). -/
@[expose] def deg18Row3QCoeffs : List ℤ :=
  [1, -53, 1074, -11292, 70262, -280049, 754969, -1431230, 1962162, -1983921, 1498144, -850194,
    362498, -115243, 26854, -4445, 494, -33, 1]

/-- Descending top-half coefficients of degree-`36` Salem polynomial `3` (Table 5). -/
@[expose] def deg18Row3PHalfCoeffs : List ℤ :=
  [1, 3, 2, -10, -39, -82, -124, -146, -136, -96, -40, 12, 45, 55, 50, 43, 43, 48, 51]

/-- Lowest-to-highest integer coefficients of degree-`18` polynomial `4` (Table 2). -/
@[expose] def deg18Row4QCoeffs : List ℤ :=
  [1, -54, 1095, -11468, 71023, -281916, 757739, -1433817, 1963710, -1984511, 1498282, -850212,
    362499, -115243, 26854, -4445, 494, -33, 1]

/-- Descending top-half coefficients of degree-`36` Salem polynomial `4` (Table 5). -/
@[expose] def deg18Row4PHalfCoeffs : List ℤ :=
  [1, 3, 2, -10, -39, -82, -123, -140, -118, -60, 14, 77, 111, 113, 92, 61, 32, 12, 5]

/-- Lowest-to-highest integer coefficients of degree-`19` polynomial `1` (Table 2). -/
@[expose] def deg19Row1QCoeffs : List ℤ :=
  [-1, 52, -1083, 12063, -81407, 359274, -1091721, 2367533, -3758294, 4445822, -3966530, 2687875,
    -1386300, 542423, -159439, 34553, -5344, 557, -35, 1]

/-- Descending top-half coefficients of degree-`38` Salem polynomial `1` (Table 6). -/
@[expose] def deg19Row1PHalfCoeffs : List ℤ :=
  [1, 3, 0, -20, -63, -118, -161, -176, -173, -183, -228, -298, -357, -376, -360, -345, -364,
    -419, -479, -505]

/-- Lowest-to-highest integer coefficients of degree-`19` polynomial `2` (Table 2). -/
@[expose] def deg19Row2QCoeffs : List ℤ :=
  [-1, 49, -984, 10832, -73678, 331107, -1027046, 2268985, -3655340, 4370711, -3928030, 2674104,
    -1382942, 541892, -159390, 34551, -5344, 557, -35, 1]

/-- Descending top-half coefficients of degree-`38` Salem polynomial `2` (Table 6). -/
@[expose] def deg19Row2PHalfCoeffs : List ℤ :=
  [1, 3, 0, -20, -65, -129, -190, -222, -213, -174, -128, -94, -77, -70, -61, -42, -11, 26, 57,
    69]

/-- Lowest-to-highest integer coefficients of degree-`19` polynomial `3` (Table 2). -/
@[expose] def deg19Row3QCoeffs : List ℤ :=
  [-1, 51, -1031, 11283, -76006, 338312, -1041244, 2287527, -3671796, 4380750, -3932228, 2675283,
    -1383154, 541914, -159391, 34551, -5344, 557, -35, 1]

/-- Descending top-half coefficients of degree-`38` Salem polynomial `3` (Table 6). -/
@[expose] def deg19Row3PHalfCoeffs : List ℤ :=
  [1, 3, 0, -20, -65, -130, -196, -240, -248, -221, -168, -100, -27, 43, 107, 166, 223, 276, 316,
    331]

/-- Lowest-to-highest integer coefficients of degree-`19` polynomial `4` (Table 2). -/
@[expose] def deg19Row4QCoeffs : List ℤ :=
  [-1, 59, -1283, 14439, -97142, 424300, -1270169, 2705933, -4213778, 4888760, -4280967, 2851355,
    -1448266, 559300, -162647, 34956, -5374, 558, -35, 1]

/-- Descending top-half coefficients of degree-`38` Salem polynomial `4` (Table 6). -/
@[expose] def deg19Row4PHalfCoeffs : List ℤ :=
  [1, 3, 1, -16, -59, -132, -227, -328, -421, -502, -575, -648, -726, -807, -882, -940, -972,
    -979, -973, -969]

/-- Lowest-to-highest integer coefficients of degree-`19` polynomial `5` (Table 2). -/
@[expose] def deg19Row5QCoeffs : List ℤ :=
  [-1, 57, -1240, 14054, -95176, 417842, -1255726, 2683303, -4188594, 4868764, -4269675, 2846876,
    -1447051, 559086, -162625, 34955, -5374, 558, -35, 1]

/-- Descending top-half coefficients of degree-`38` Salem polynomial `5` (Table 6). -/
@[expose] def deg19Row5PHalfCoeffs : List ℤ :=
  [1, 3, 1, -16, -60, -140, -260, -421, -623, -864, -1135, -1422, -1710, -1986, -2238, -2455,
    -2626, -2745, -2813, -2835]

/-- Lowest-to-highest integer coefficients of degree-`19` polynomial `6` (Table 2). -/
@[expose] def deg19Row6QCoeffs : List ℤ :=
  [-1, 53, -1130, 12870, -88329, 393469, -1198202, 2589161, -4078746, 4775880, -4212363, 2821126,
    -1438734, 557208, -162344, 34930, -5373, 558, -35, 1]

/-- Descending top-half coefficients of degree-`38` Salem polynomial `6` (Table 6). -/
@[expose] def deg19Row6PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -53, -113, -185, -254, -308, -343, -360, -364, -363, -367, -384, -417, -460,
    -502, -532, -543]

/-- Lowest-to-highest integer coefficients of degree-`19` polynomial `7` (Table 2). -/
@[expose] def deg19Row7QCoeffs : List ℤ :=
  [-1, 57, -1248, 14134, -95214, 415716, -1244549, 2654512, -4142921, 4820423, -4234284, 2828706,
    -1440530, 557485, -162369, 34931, -5373, 558, -35, 1]

/-- Descending top-half coefficients of degree-`38` Salem polynomial `7` (Table 6). -/
@[expose] def deg19Row7PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -52, -108, -173, -238, -302, -369, -436, -491, -522, -528, -518, -502, -482,
    -458, -436, -427]

/-- Lowest-to-highest integer coefficients of degree-`19` polynomial `8` (Table 2). -/
@[expose] def deg19Row8QCoeffs : List ℤ :=
  [-1, 51, -1053, 11790, -80862, 363890, -1124387, 2465780, -3935052, 4656415, -4140583, 2789911,
    -1429011, 555095, -162040, 34904, -5372, 558, -35, 1]

/-- Descending top-half coefficients of degree-`38` Salem polynomial `8` (Table 6). -/
@[expose] def deg19Row8PHalfCoeffs : List ℤ :=
  [1, 3, 1, -14, -47, -93, -136, -157, -146, -109, -62, -22, 2, 12, 18, 29, 49, 74, 95, 103]

/-- Lowest-to-highest integer coefficients of degree-`19` polynomial `9` (Table 2). -/
@[expose] def deg19Row9QCoeffs : List ℤ :=
  [-1, 53, -1098, 12212, -83028, 370645, -1137903, 2483725, -3951199, 4666361, -4144766, 2791089,
    -1429223, 555117, -162041, 34904, -5372, 558, -35, 1]

/-- Descending top-half coefficients of degree-`38` Salem polynomial `9` (Table 6). -/
@[expose] def deg19Row9PHalfCoeffs : List ℤ :=
  [1, 3, 1, -14, -47, -94, -142, -175, -182, -163, -126, -83, -45, -18, 0, 15, 33, 54, 72, 79]

/-- Lowest-to-highest integer coefficients of degree-`19` polynomial `10` (Table 2). -/
@[expose] def deg19Row10QCoeffs : List ℤ :=
  [-1, 52, -1086, 12197, -83387, 372869, -1144106, 2493842, -3961718, 4673591, -4148084, 2792093,
    -1429415, 555138, -162042, 34904, -5372, 558, -35, 1]

/-- Descending top-half coefficients of degree-`38` Salem polynomial `10` (Table 6). -/
@[expose] def deg19Row10PHalfCoeffs : List ℤ :=
  [1, 3, 1, -14, -47, -95, -149, -199, -237, -260, -270, -274, -280, -294, -318, -350, -382,
    -406, -419, -423]

/-- Lowest-to-highest integer coefficients of degree-`19` polynomial `11` (Table 2). -/
@[expose] def deg19Row11QCoeffs : List ℤ :=
  [-1, 53, -1112, 12453, -84729, 377281, -1154167, 2510414, -3981464, 4690409, -4158182, 2796295,
    -1430594, 555350, -162064, 34905, -5372, 558, -35, 1]

/-- Descending top-half coefficients of degree-`38` Salem polynomial `11` (Table 6). -/
@[expose] def deg19Row11PHalfCoeffs : List ℤ :=
  [1, 3, 1, -14, -46, -87, -118, -122, -98, -62, -31, -10, 9, 35, 67, 93, 103, 97, 85, 79]

/-- Lowest-to-highest integer coefficients of degree-`19` polynomial `12` (Table 2). -/
@[expose] def deg19Row12QCoeffs : List ℤ :=
  [-1, 61, -1340, 15211, -103264, 454403, -1365213, 2905886, -4503873, 5187028, -4502372,
    2971138, -1495491, 572714, -165319, 35310, -5402, 559, -35, 1]

/-- Descending top-half coefficients of degree-`38` Salem polynomial `12` (Table 6). -/
@[expose] def deg19Row12PHalfCoeffs : List ℤ :=
  [1, 3, 2, -10, -40, -88, -143, -189, -214, -217, -208, -203, -214, -244, -285, -323, -346,
    -352, -348, -345]

/-- Lowest-to-highest integer coefficients of degree-`19` polynomial `13` (Table 2). -/
@[expose] def deg19Row13QCoeffs : List ℤ :=
  [-1, 69, -1616, 18777, -126895, 547583, -1603764, 3325004, -5027914, 5664341, -4823342,
    3131239, -1554487, 588542, -168321, 35691, -5431, 560, -35, 1]

/-- Descending top-half coefficients of degree-`38` Salem polynomial `13` (Table 6). -/
@[expose] def deg19Row13PHalfCoeffs : List ℤ :=
  [1, 3, 3, -5, -26, -60, -100, -137, -164, -177, -173, -150, -107, -47, 25, 104, 185, 259, 313,
    333]

/-- Lowest-to-highest integer coefficients of degree-`19` polynomial `14` (Table 2). -/
@[expose] def deg19Row14QCoeffs : List ℤ :=
  [-1, 69, -1574, 17968, -120639, 520824, -1532318, 3198484, -4873839, 5532312, -4742710,
    3096048, -1543608, 586218, -167995, 35664, -5430, 560, -35, 1]

/-- Descending top-half coefficients of degree-`38` Salem polynomial `14` (Table 6). -/
@[expose] def deg19Row14PHalfCoeffs : List ℤ :=
  [1, 3, 3, -4, -21, -48, -81, -114, -142, -163, -176, -183, -188, -195, -206, -221, -236, -247,
    -253, -255]

end Papers.arxiv_2404_03288

end

public section

namespace Papers.arxiv_2404_03288

open Polynomial

/-- Definitional expansion of `deg17Row1QCoeffs`. -/
theorem deg17Row1QCoeffs_def :
    deg17Row1QCoeffs =
      [-1, 44, -772, 7179, -40022, 143998, -351222, 600855, -738327, 662123, -437297, 213173,
        -76285, 19736, -3583, 432, -31, 1] := by rfl

/-- Definitional expansion of `deg17Row1PHalfCoeffs`. -/
theorem deg17Row1PHalfCoeffs_def :
    deg17Row1PHalfCoeffs =
      [1, 3, 1, -15, -52, -107, -167, -220, -266, -317, -383, -462, -540, -603, -646, -673, -688,
        -693] := by rfl

/-- Certified degree-`17` totally positive and degree-`34` trace-`-3` Salem pair for row `1`
(Table 2, Table 4), with Salem number within `10 ^ (-10 : ℤ)` of `2.9718375039`. -/
theorem deg17_row1_isSalem :
    IsTraceNegThreeSalemPair 17 (intListToPoly deg17Row1QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg17Row1PHalfCoeffs))
      (6.69 : ℝ) (2.9718375039 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (3, 32), (1, 8), (1, 4), (3, 8), (1, 2), (5, 8), (3, 4), (3, 2), (7, 4), (2, 1),
      (9, 4), (5, 2), (7, 2), (29, 8), (15, 4), (4, 1), (6, 1)]
  have hb : salemRowSingleBool 2 deg17Row1QCoeffs seps
      deg17Row1PHalfCoeffs 669 100 29718375039 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg17Row2QCoeffs`. -/
theorem deg17Row2QCoeffs_def :
    deg17Row2QCoeffs =
      [-1, 46, -837, 7979, -44982, 161786, -391294, 660596, -799257, 705459, -458940, 220717,
        -78079, 20013, -3608, 433, -31, 1] := by rfl

/-- Definitional expansion of `deg17Row2PHalfCoeffs`. -/
theorem deg17Row2PHalfCoeffs_def :
    deg17Row2PHalfCoeffs =
      [1, 3, 2, -10, -40, -89, -149, -208, -257, -293, -315, -322, -311, -281, -237, -191, -156,
        -143] := by rfl

/-- Certified degree-`17` totally positive and degree-`34` trace-`-3` Salem pair for row `2`
(Table 2, Table 4), with Salem number within `10 ^ (-10 : ℤ)` of `2.7616448085`. -/
theorem deg17_row2_isSalem :
    IsTraceNegThreeSalemPair 17 (intListToPoly deg17Row2QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg17Row2PHalfCoeffs))
      (6.69 : ℝ) (2.7616448085 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (3, 8), (1, 2), (3, 4), (1, 1), (3, 2), (7, 4), (2, 1),
      (9, 4), (5, 2), (3, 1), (7, 2), (15, 4), (4, 1), (6, 1)]
  have hb : salemRowSingleBool 2 deg17Row2QCoeffs seps
      deg17Row2PHalfCoeffs 669 100 27616448085 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg18Row1QCoeffs`. -/
theorem deg18Row1QCoeffs_def :
    deg18Row1QCoeffs =
      [1, -49, 946, -9713, 60150, -241606, 661168, -1276751, 1784606, -1838442, 1412249, -813619,
        351385, -112896, 26527, -4418, 493, -33, 1] := by rfl

/-- Definitional expansion of `deg18Row1PHalfCoeffs`. -/
theorem deg18Row1PHalfCoeffs_def :
    deg18Row1PHalfCoeffs =
      [1, 3, 1, -15, -52, -106, -161, -201, -224, -245, -282, -340, -404, -452, -473, -474, -469,
        -467, -467] := by rfl

/-- Certified degree-`18` totally positive and degree-`36` trace-`-3` Salem pair for row `1`
(Table 2, Table 5), with Salem number within `10 ^ (-10 : ℤ)` of `2.9585975515`. -/
theorem deg18_row1_isSalem :
    IsTraceNegThreeSalemPair 18 (intListToPoly deg18Row1QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg18Row1PHalfCoeffs))
      (7.11 : ℝ) (2.9585975515 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (3, 16), (1, 4), (1, 2), (5, 8), (3, 4), (5, 4), (3, 2), (7, 4),
      (2, 1), (39, 16), (5, 2), (7, 2), (59, 16), (15, 4), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 5 deg18Row1QCoeffs seps
      deg18Row1PHalfCoeffs 711 100 29585975515 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg18Row2QCoeffs`. -/
theorem deg18Row2QCoeffs_def :
    deg18Row2QCoeffs =
      [1, -46, 871, -8974, 56361, -230279, 639916, -1250469, 1762537, -1825688, 1407186, -812266,
        351153, -112873, 26526, -4418, 493, -33, 1] := by rfl

/-- Definitional expansion of `deg18Row2PHalfCoeffs`. -/
theorem deg18Row2PHalfCoeffs_def :
    deg18Row2PHalfCoeffs =
      [1, 3, 1, -15, -53, -111, -173, -217, -228, -206, -161, -103, -34, 47, 136, 221, 289, 331,
        345] := by rfl

/-- Certified degree-`18` totally positive and degree-`36` trace-`-3` Salem pair for row `2`
(Table 2, Table 5), with Salem number within `10 ^ (-10 : ℤ)` of `2.9778824718`. -/
theorem deg18_row2_isSalem :
    IsTraceNegThreeSalemPair 18 (intListToPoly deg18Row2QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg18Row2PHalfCoeffs))
      (7.11 : ℝ) (2.9778824718 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (3, 32), (1, 8), (3, 16), (1, 4), (1, 2), (5, 8), (3, 4), (5, 4), (3, 2), (2, 1),
      (17, 8), (9, 4), (3, 1), (13, 4), (7, 2), (15, 4), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 19 deg18Row2QCoeffs seps
      deg18Row2PHalfCoeffs 711 100 29778824718 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg18Row3QCoeffs`. -/
theorem deg18Row3QCoeffs_def :
    deg18Row3QCoeffs =
      [1, -53, 1074, -11292, 70262, -280049, 754969, -1431230, 1962162, -1983921, 1498144,
        -850194, 362498, -115243, 26854, -4445, 494, -33, 1] := by rfl

/-- Definitional expansion of `deg18Row3PHalfCoeffs`. -/
theorem deg18Row3PHalfCoeffs_def :
    deg18Row3PHalfCoeffs =
      [1, 3, 2, -10, -39, -82, -124, -146, -136, -96, -40, 12, 45, 55, 50, 43, 43, 48,
        51] := by rfl

/-- Certified degree-`18` totally positive and degree-`36` trace-`-3` Salem pair for row `3`
(Table 2, Table 5), with Salem number within `10 ^ (-10 : ℤ)` of `2.6852347917`. -/
theorem deg18_row3_isSalem :
    IsTraceNegThreeSalemPair 18 (intListToPoly deg18Row3QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg18Row3PHalfCoeffs))
      (7.11 : ℝ) (2.6852347917 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (3, 8), (1, 2), (5, 8), (3, 4), (11, 8), (3, 2), (7, 4),
      (2, 1), (5, 2), (23, 8), (3, 1), (7, 2), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg18Row3QCoeffs seps
      deg18Row3PHalfCoeffs 711 100 26852347917 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg18Row4QCoeffs`. -/
theorem deg18Row4QCoeffs_def :
    deg18Row4QCoeffs =
      [1, -54, 1095, -11468, 71023, -281916, 757739, -1433817, 1963710, -1984511, 1498282,
        -850212, 362499, -115243, 26854, -4445, 494, -33, 1] := by rfl

/-- Definitional expansion of `deg18Row4PHalfCoeffs`. -/
theorem deg18Row4PHalfCoeffs_def :
    deg18Row4PHalfCoeffs =
      [1, 3, 2, -10, -39, -82, -123, -140, -118, -60, 14, 77, 111, 113, 92, 61, 32, 12,
        5] := by rfl

/-- Certified degree-`18` totally positive and degree-`36` trace-`-3` Salem pair for row `4`
(Table 2, Table 5), with Salem number within `10 ^ (-10 : ℤ)` of `2.6779781031`. -/
theorem deg18_row4_isSalem :
    IsTraceNegThreeSalemPair 18 (intListToPoly deg18Row4QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg18Row4PHalfCoeffs))
      (7.11 : ℝ) (2.6779781031 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (1, 2), (9, 16), (5, 8), (3, 4), (11, 8), (3, 2), (2, 1),
      (9, 4), (5, 2), (11, 4), (3, 1), (7, 2), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg18Row4QCoeffs seps
      deg18Row4PHalfCoeffs 711 100 26779781031 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg19Row1QCoeffs`. -/
theorem deg19Row1QCoeffs_def :
    deg19Row1QCoeffs =
      [-1, 52, -1083, 12063, -81407, 359274, -1091721, 2367533, -3758294, 4445822, -3966530,
        2687875, -1386300, 542423, -159439, 34553, -5344, 557, -35, 1] := by rfl

/-- Definitional expansion of `deg19Row1PHalfCoeffs`. -/
theorem deg19Row1PHalfCoeffs_def :
    deg19Row1PHalfCoeffs =
      [1, 3, 0, -20, -63, -118, -161, -176, -173, -183, -228, -298, -357, -376, -360, -345, -364,
        -419, -479, -505] := by rfl

/-- Certified degree-`19` totally positive and degree-`38` trace-`-3` Salem pair for row `1`
(Table 2, Table 6), with Salem number within `10 ^ (-10 : ℤ)` of `3.1314069583`. -/
theorem deg19_row1_isSalem :
    IsTraceNegThreeSalemPair 19 (intListToPoly deg19Row1QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg19Row1PHalfCoeffs))
      (7.50 : ℝ) (3.1314069583 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (3, 8), (1, 2), (5, 8), (3, 4), (1, 1), (11, 8), (3, 2),
      (2, 1), (9, 4), (5, 2), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg19Row1QCoeffs seps
      deg19Row1PHalfCoeffs 750 100 31314069583 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg19Row2QCoeffs`. -/
theorem deg19Row2QCoeffs_def :
    deg19Row2QCoeffs =
      [-1, 49, -984, 10832, -73678, 331107, -1027046, 2268985, -3655340, 4370711, -3928030,
        2674104, -1382942, 541892, -159390, 34551, -5344, 557, -35, 1] := by rfl

/-- Definitional expansion of `deg19Row2PHalfCoeffs`. -/
theorem deg19Row2PHalfCoeffs_def :
    deg19Row2PHalfCoeffs =
      [1, 3, 0, -20, -65, -129, -190, -222, -213, -174, -128, -94, -77, -70, -61, -42, -11, 26,
        57, 69] := by rfl

/-- Certified degree-`19` totally positive and degree-`38` trace-`-3` Salem pair for row `2`
(Table 2, Table 6), with Salem number within `10 ^ (-10 : ℤ)` of `3.1753281563`. -/
theorem deg19_row2_isSalem :
    IsTraceNegThreeSalemPair 19 (intListToPoly deg19Row2QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg19Row2PHalfCoeffs))
      (7.50 : ℝ) (3.1753281563 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (3, 16), (1, 4), (3, 8), (1, 2), (3, 4), (1, 1), (3, 2), (7, 4),
      (2, 1), (9, 4), (5, 2), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 5 deg19Row2QCoeffs seps
      deg19Row2PHalfCoeffs 750 100 31753281563 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg19Row3QCoeffs`. -/
theorem deg19Row3QCoeffs_def :
    deg19Row3QCoeffs =
      [-1, 51, -1031, 11283, -76006, 338312, -1041244, 2287527, -3671796, 4380750, -3932228,
        2675283, -1383154, 541914, -159391, 34551, -5344, 557, -35, 1] := by rfl

/-- Definitional expansion of `deg19Row3PHalfCoeffs`. -/
theorem deg19Row3PHalfCoeffs_def :
    deg19Row3PHalfCoeffs =
      [1, 3, 0, -20, -65, -130, -196, -240, -248, -221, -168, -100, -27, 43, 107, 166, 223, 276,
        316, 331] := by rfl

/-- Certified degree-`19` totally positive and degree-`38` trace-`-3` Salem pair for row `3`
(Table 2, Table 6), with Salem number within `10 ^ (-10 : ℤ)` of `3.1837638764`. -/
theorem deg19_row3_isSalem :
    IsTraceNegThreeSalemPair 19 (intListToPoly deg19Row3QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg19Row3PHalfCoeffs))
      (7.50 : ℝ) (3.1837638764 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 8), (9, 64), (5, 32), (9, 32), (5, 16), (9, 16), (5, 8), (1, 1), (3, 2), (7, 4),
      (2, 1), (9, 4), (5, 2), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg19Row3QCoeffs seps
      deg19Row3PHalfCoeffs 750 100 31837638764 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg19Row4QCoeffs`. -/
theorem deg19Row4QCoeffs_def :
    deg19Row4QCoeffs =
      [-1, 59, -1283, 14439, -97142, 424300, -1270169, 2705933, -4213778, 4888760, -4280967,
        2851355, -1448266, 559300, -162647, 34956, -5374, 558, -35, 1] := by rfl

/-- Definitional expansion of `deg19Row4PHalfCoeffs`. -/
theorem deg19Row4PHalfCoeffs_def :
    deg19Row4PHalfCoeffs =
      [1, 3, 1, -16, -59, -132, -227, -328, -421, -502, -575, -648, -726, -807, -882, -940, -972,
        -979, -973, -969] := by rfl

/-- Certified degree-`19` totally positive and degree-`38` trace-`-3` Salem pair for row `4`
(Table 2, Table 6), with Salem number within `10 ^ (-10 : ℤ)` of `3.1073115409`. -/
theorem deg19_row4_isSalem :
    IsTraceNegThreeSalemPair 19 (intListToPoly deg19Row4QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg19Row4PHalfCoeffs))
      (7.50 : ℝ) (3.1073115409 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (3, 16), (1, 4), (1, 2), (19, 32), (5, 8), (1, 1), (3, 2), (7, 4),
      (2, 1), (9, 4), (5, 2), (3, 1), (7, 2), (29, 8), (15, 4), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg19Row4QCoeffs seps
      deg19Row4PHalfCoeffs 750 100 31073115409 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg19Row5QCoeffs`. -/
theorem deg19Row5QCoeffs_def :
    deg19Row5QCoeffs =
      [-1, 57, -1240, 14054, -95176, 417842, -1255726, 2683303, -4188594, 4868764, -4269675,
        2846876, -1447051, 559086, -162625, 34955, -5374, 558, -35, 1] := by rfl

/-- Definitional expansion of `deg19Row5PHalfCoeffs`. -/
theorem deg19Row5PHalfCoeffs_def :
    deg19Row5PHalfCoeffs =
      [1, 3, 1, -16, -60, -140, -260, -421, -623, -864, -1135, -1422, -1710, -1986, -2238, -2455,
        -2626, -2745, -2813, -2835] := by rfl

/-- Certified degree-`19` totally positive and degree-`38` trace-`-3` Salem pair for row `5`
(Table 2, Table 6), with Salem number within `10 ^ (-10 : ℤ)` of `3.1627585984`. -/
theorem deg19_row5_isSalem :
    IsTraceNegThreeSalemPair 19 (intListToPoly deg19Row5QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg19Row5PHalfCoeffs))
      (7.50 : ℝ) (3.1627585984 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (3, 8), (1, 2), (5, 8), (3, 4), (1, 1), (3, 2), (7, 4),
      (2, 1), (9, 4), (5, 2), (3, 1), (7, 2), (57, 16), (29, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 7 deg19Row5QCoeffs seps
      deg19Row5PHalfCoeffs 750 100 31627585984 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg19Row6QCoeffs`. -/
theorem deg19Row6QCoeffs_def :
    deg19Row6QCoeffs =
      [-1, 53, -1130, 12870, -88329, 393469, -1198202, 2589161, -4078746, 4775880, -4212363,
        2821126, -1438734, 557208, -162344, 34930, -5373, 558, -35, 1] := by rfl

/-- Definitional expansion of `deg19Row6PHalfCoeffs`. -/
theorem deg19Row6PHalfCoeffs_def :
    deg19Row6PHalfCoeffs =
      [1, 3, 1, -15, -53, -113, -185, -254, -308, -343, -360, -364, -363, -367, -384, -417, -460,
        -502, -532, -543] := by rfl

/-- Certified degree-`19` totally positive and degree-`38` trace-`-3` Salem pair for row `6`
(Table 2, Table 6), with Salem number within `10 ^ (-10 : ℤ)` of `3.0026153431`. -/
theorem deg19_row6_isSalem :
    IsTraceNegThreeSalemPair 19 (intListToPoly deg19Row6QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg19Row6PHalfCoeffs))
      (7.50 : ℝ) (3.0026153431 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (3, 32), (1, 8), (1, 4), (1, 2), (5, 8), (3, 4), (1, 1), (3, 2), (7, 4),
      (2, 1), (9, 4), (5, 2), (3, 1), (13, 4), (7, 2), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg19Row6QCoeffs seps
      deg19Row6PHalfCoeffs 750 100 30026153431 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg19Row7QCoeffs`. -/
theorem deg19Row7QCoeffs_def :
    deg19Row7QCoeffs =
      [-1, 57, -1248, 14134, -95214, 415716, -1244549, 2654512, -4142921, 4820423, -4234284,
        2828706, -1440530, 557485, -162369, 34931, -5373, 558, -35, 1] := by rfl

/-- Definitional expansion of `deg19Row7PHalfCoeffs`. -/
theorem deg19Row7PHalfCoeffs_def :
    deg19Row7PHalfCoeffs =
      [1, 3, 1, -15, -52, -108, -173, -238, -302, -369, -436, -491, -522, -528, -518, -502, -482,
        -458, -436, -427] := by rfl

/-- Certified degree-`19` totally positive and degree-`38` trace-`-3` Salem pair for row `7`
(Table 2, Table 6), with Salem number within `10 ^ (-10 : ℤ)` of `2.9830177489`. -/
theorem deg19_row7_isSalem :
    IsTraceNegThreeSalemPair 19 (intListToPoly deg19Row7QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg19Row7PHalfCoeffs))
      (7.50 : ℝ) (2.9830177489 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (3, 8), (15, 32), (1, 2), (3, 4), (1, 1), (3, 2), (7, 4),
      (2, 1), (9, 4), (5, 2), (3, 1), (7, 2), (29, 8), (15, 4), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg19Row7QCoeffs seps
      deg19Row7PHalfCoeffs 750 100 29830177489 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg19Row8QCoeffs`. -/
theorem deg19Row8QCoeffs_def :
    deg19Row8QCoeffs =
      [-1, 51, -1053, 11790, -80862, 363890, -1124387, 2465780, -3935052, 4656415, -4140583,
        2789911, -1429011, 555095, -162040, 34904, -5372, 558, -35, 1] := by rfl

/-- Definitional expansion of `deg19Row8PHalfCoeffs`. -/
theorem deg19Row8PHalfCoeffs_def :
    deg19Row8PHalfCoeffs =
      [1, 3, 1, -14, -47, -93, -136, -157, -146, -109, -62, -22, 2, 12, 18, 29, 49, 74, 95,
        103] := by rfl

/-- Certified degree-`19` totally positive and degree-`38` trace-`-3` Salem pair for row `8`
(Table 2, Table 6), with Salem number within `10 ^ (-10 : ℤ)` of `2.8626146783`. -/
theorem deg19_row8_isSalem :
    IsTraceNegThreeSalemPair 19 (intListToPoly deg19Row8QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg19Row8PHalfCoeffs))
      (7.50 : ℝ) (2.8626146783 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (3, 16), (1, 4), (1, 2), (5, 8), (3, 4), (1, 1), (3, 2), (7, 4),
      (2, 1), (9, 4), (5, 2), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  let l1 : List (List ℕ) :=
    [[1, 1, 0, 1], [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1]]
  let l2 : List (List ℕ) :=
    [[2, 2, 1, 2, 1, 2, 1, 1, 1], [1, 2, 2, 2, 2, 0, 0, 2, 0, 2, 0, 1]]
  have hb : salemRowPairBool 2 3 deg19Row8QCoeffs seps
      deg19Row8PHalfCoeffs l1 l2 750 100 28626146783 = true := by
    decide
  exact certify_salem_row_pair (by norm_num) (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg19Row9QCoeffs`. -/
theorem deg19Row9QCoeffs_def :
    deg19Row9QCoeffs =
      [-1, 53, -1098, 12212, -83028, 370645, -1137903, 2483725, -3951199, 4666361, -4144766,
        2791089, -1429223, 555117, -162041, 34904, -5372, 558, -35, 1] := by rfl

/-- Definitional expansion of `deg19Row9PHalfCoeffs`. -/
theorem deg19Row9PHalfCoeffs_def :
    deg19Row9PHalfCoeffs =
      [1, 3, 1, -14, -47, -94, -142, -175, -182, -163, -126, -83, -45, -18, 0, 15, 33, 54, 72,
        79] := by rfl

/-- Certified degree-`19` totally positive and degree-`38` trace-`-3` Salem pair for row `9`
(Table 2, Table 6), with Salem number within `10 ^ (-10 : ℤ)` of `2.8769732691`. -/
theorem deg19_row9_isSalem :
    IsTraceNegThreeSalemPair 19 (intListToPoly deg19Row9QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg19Row9PHalfCoeffs))
      (7.50 : ℝ) (2.8769732691 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 8), (9, 64), (5, 32), (1, 4), (1, 2), (3, 4), (25, 32), (13, 16), (3, 2),
      (7, 4), (2, 1), (9, 4), (5, 2), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg19Row9QCoeffs seps
      deg19Row9PHalfCoeffs 750 100 28769732691 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg19Row10QCoeffs`. -/
theorem deg19Row10QCoeffs_def :
    deg19Row10QCoeffs =
      [-1, 52, -1086, 12197, -83387, 372869, -1144106, 2493842, -3961718, 4673591, -4148084,
        2792093, -1429415, 555138, -162042, 34904, -5372, 558, -35, 1] := by rfl

/-- Definitional expansion of `deg19Row10PHalfCoeffs`. -/
theorem deg19Row10PHalfCoeffs_def :
    deg19Row10PHalfCoeffs =
      [1, 3, 1, -14, -47, -95, -149, -199, -237, -260, -270, -274, -280, -294, -318, -350, -382,
        -406, -419, -423] := by rfl

/-- Certified degree-`19` totally positive and degree-`38` trace-`-3` Salem pair for row `10`
(Table 2, Table 6), with Salem number within `10 ^ (-10 : ℤ)` of `2.8963426610`. -/
theorem deg19_row10_isSalem :
    IsTraceNegThreeSalemPair 19 (intListToPoly deg19Row10QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg19Row10PHalfCoeffs))
      (7.50 : ℝ) (2.8963426610 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (9, 32), (5, 16), (5, 8), (3, 4), (1, 1), (11, 8), (3, 2),
      (2, 1), (19, 8), (5, 2), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 3 deg19Row10QCoeffs seps
      deg19Row10PHalfCoeffs 750 100 28963426610 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg19Row11QCoeffs`. -/
theorem deg19Row11QCoeffs_def :
    deg19Row11QCoeffs =
      [-1, 53, -1112, 12453, -84729, 377281, -1154167, 2510414, -3981464, 4690409, -4158182,
        2796295, -1430594, 555350, -162064, 34905, -5372, 558, -35, 1] := by rfl

/-- Definitional expansion of `deg19Row11PHalfCoeffs`. -/
theorem deg19Row11PHalfCoeffs_def :
    deg19Row11PHalfCoeffs =
      [1, 3, 1, -14, -46, -87, -118, -122, -98, -62, -31, -10, 9, 35, 67, 93, 103, 97, 85,
        79] := by rfl

/-- Certified degree-`19` totally positive and degree-`38` trace-`-3` Salem pair for row `11`
(Table 2, Table 6), with Salem number within `10 ^ (-10 : ℤ)` of `2.8205243729`. -/
theorem deg19_row11_isSalem :
    IsTraceNegThreeSalemPair 19 (intListToPoly deg19Row11QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg19Row11PHalfCoeffs))
      (7.50 : ℝ) (2.8205243729 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (5, 16), (3, 8), (1, 2), (3, 4), (1, 1), (3, 2), (7, 4),
      (2, 1), (9, 4), (5, 2), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 3 deg19Row11QCoeffs seps
      deg19Row11PHalfCoeffs 750 100 28205243729 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg19Row12QCoeffs`. -/
theorem deg19Row12QCoeffs_def :
    deg19Row12QCoeffs =
      [-1, 61, -1340, 15211, -103264, 454403, -1365213, 2905886, -4503873, 5187028, -4502372,
        2971138, -1495491, 572714, -165319, 35310, -5402, 559, -35, 1] := by rfl

/-- Definitional expansion of `deg19Row12PHalfCoeffs`. -/
theorem deg19Row12PHalfCoeffs_def :
    deg19Row12PHalfCoeffs =
      [1, 3, 2, -10, -40, -88, -143, -189, -214, -217, -208, -203, -214, -244, -285, -323, -346,
        -352, -348, -345] := by rfl

/-- Certified degree-`19` totally positive and degree-`38` trace-`-3` Salem pair for row `12`
(Table 2, Table 6), with Salem number within `10 ^ (-10 : ℤ)` of `2.7432751935`. -/
theorem deg19_row12_isSalem :
    IsTraceNegThreeSalemPair 19 (intListToPoly deg19Row12QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg19Row12PHalfCoeffs))
      (7.50 : ℝ) (2.7432751935 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (9, 32), (5, 16), (5, 8), (3, 4), (5, 4), (3, 2), (7, 4),
      (2, 1), (9, 4), (5, 2), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg19Row12QCoeffs seps
      deg19Row12PHalfCoeffs 750 100 27432751935 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg19Row13QCoeffs`. -/
theorem deg19Row13QCoeffs_def :
    deg19Row13QCoeffs =
      [-1, 69, -1616, 18777, -126895, 547583, -1603764, 3325004, -5027914, 5664341, -4823342,
        3131239, -1554487, 588542, -168321, 35691, -5431, 560, -35, 1] := by rfl

/-- Definitional expansion of `deg19Row13PHalfCoeffs`. -/
theorem deg19Row13PHalfCoeffs_def :
    deg19Row13PHalfCoeffs =
      [1, 3, 3, -5, -26, -60, -100, -137, -164, -177, -173, -150, -107, -47, 25, 104, 185, 259,
        313, 333] := by rfl

/-- Certified degree-`19` totally positive and degree-`38` trace-`-3` Salem pair for row `13`
(Table 2, Table 6), with Salem number within `10 ^ (-10 : ℤ)` of `2.4399913855`. -/
theorem deg19_row13_isSalem :
    IsTraceNegThreeSalemPair 19 (intListToPoly deg19Row13QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg19Row13PHalfCoeffs))
      (7.50 : ℝ) (2.4399913855 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (3, 8), (1, 2), (5, 8), (3, 4), (5, 4), (3, 2), (7, 4),
      (2, 1), (9, 4), (5, 2), (3, 1), (7, 2), (29, 8), (15, 4), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg19Row13QCoeffs seps
      deg19Row13PHalfCoeffs 750 100 24399913855 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg19Row14QCoeffs`. -/
theorem deg19Row14QCoeffs_def :
    deg19Row14QCoeffs =
      [-1, 69, -1574, 17968, -120639, 520824, -1532318, 3198484, -4873839, 5532312, -4742710,
        3096048, -1543608, 586218, -167995, 35664, -5430, 560, -35, 1] := by rfl

/-- Definitional expansion of `deg19Row14PHalfCoeffs`. -/
theorem deg19Row14PHalfCoeffs_def :
    deg19Row14PHalfCoeffs =
      [1, 3, 3, -4, -21, -48, -81, -114, -142, -163, -176, -183, -188, -195, -206, -221, -236,
        -247, -253, -255] := by rfl

/-- Certified degree-`19` totally positive and degree-`38` trace-`-3` Salem pair for row `14`
(Table 2, Table 6), with Salem number within `10 ^ (-10 : ℤ)` of `2.3319842011`. -/
theorem deg19_row14_isSalem :
    IsTraceNegThreeSalemPair 19 (intListToPoly deg19Row14QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg19Row14PHalfCoeffs))
      (7.50 : ℝ) (2.3319842011 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (3, 16), (1, 4), (1, 2), (5, 8), (3, 4), (1, 1), (3, 2), (7, 4),
      (2, 1), (19, 8), (5, 2), (3, 1), (13, 4), (7, 2), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg19Row14QCoeffs seps
      deg19Row14PHalfCoeffs 750 100 23319842011 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

end Papers.arxiv_2404_03288

end
