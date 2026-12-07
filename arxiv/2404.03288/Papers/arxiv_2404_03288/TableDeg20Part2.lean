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
# Certified Trace `-3` Salem Polynomials of Degree `40` (Rows `24`–`45`)

Formal verification of rows `24`–`45` of the 45 matched degree-`20` totally positive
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

Formalizes rows `24`–`45` of `tab:totallyPositive20` and `tab:SalemDegree40` in
`main.tex` (`arXiv:2404.03288`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03288

open Polynomial

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `24` (Table 3). -/
@[expose] def deg20Row24QCoeffs : List ℤ :=
  [1, -70, 1695, -20868, 152619, -724426, 2364663, -5525218, 9508912, -12302416, 12137855,
    -9217226, 5412340, -2457641, 858625, -228191, 45213, -6457, 627, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `24` (Table 7). -/
@[expose] def deg20Row24PHalfCoeffs : List ℤ :=
  [1, 3, 1, -16, -57, -119, -184, -231, -251, -250, -236, -209, -162, -93, -11, 70, 143, 208,
    265, 307, 323]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `25` (Table 3). -/
@[expose] def deg20Row25QCoeffs : List ℤ :=
  [1, -62, 1455, -17884, 132678, -643778, 2152040, -5140987, 9016474, -11844671, 11825157,
    -9059466, 5353767, -2441857, 855625, -227810, 45184, -6456, 627, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `25` (Table 7). -/
@[expose] def deg20Row25PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -52, -105, -154, -176, -164, -137, -128, -161, -232, -312, -368, -386, -375,
    -356, -344, -341, -341]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `26` (Table 3). -/
@[expose] def deg20Row26QCoeffs : List ℤ :=
  [1, -62, 1447, -17762, 131945, -641477, 2147726, -5135825, 9012408, -11842546, 11824430,
    -9059310, 5353748, -2441856, 855625, -227810, 45184, -6456, 627, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `26` (Table 7). -/
@[expose] def deg20Row26PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -52, -105, -154, -175, -157, -112, -67, -46, -52, -67, -69, -52, -29, -20, -32,
    -53, -63]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `27` (Table 3). -/
@[expose] def deg20Row27QCoeffs : List ℤ :=
  [1, -60, 1408, -17503, 131115, -639982, 2146096, -5134715, 9011936, -11842425, 11824413,
    -9059309, 5353748, -2441856, 855625, -227810, 45184, -6456, 627, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `27` (Table 7). -/
@[expose] def deg20Row27PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -52, -105, -154, -175, -157, -111, -62, -34, -36, -61, -94, -122, -137, -138,
    -129, -118, -113]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `28` (Table 3). -/
@[expose] def deg20Row28QCoeffs : List ℤ :=
  [1, -60, 1414, -17554, 131289, -640293, 2146416, -5134910, 9012005, -11842438, 11824414,
    -9059309, 5353748, -2441856, 855625, -227810, 45184, -6456, 627, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `28` (Table 7). -/
@[expose] def deg20Row28PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -52, -105, -154, -175, -157, -111, -61, -27, -11, -1, 13, 26, 23, -7, -57, -104,
    -123]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `29` (Table 3). -/
@[expose] def deg20Row29QCoeffs : List ℤ :=
  [1, -60, 1412, -17543, 131268, -640275, 2146409, -5134909, 9012005, -11842438, 11824414,
    -9059309, 5353748, -2441856, 855625, -227810, 45184, -6456, 627, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `29` (Table 7). -/
@[expose] def deg20Row29PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -52, -105, -154, -175, -157, -111, -61, -27, -11, 0, 20, 51, 84, 107, 116, 116,
    115]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `30` (Table 3). -/
@[expose] def deg20Row30QCoeffs : List ℤ :=
  [1, -62, 1455, -17940, 133322, -646788, 2159643, -5152669, 9028084, -11852371, 11828596,
    -9060487, 5353960, -2441878, 855626, -227810, 45184, -6456, 627, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `30` (Table 7). -/
@[expose] def deg20Row30PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -52, -105, -153, -169, -139, -75, -8, 30, 26, -7, -39, -42, -2, 75, 166, 239,
    267]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `31` (Table 3). -/
@[expose] def deg20Row31QCoeffs : List ℤ :=
  [1, -66, 1585, -19552, 143642, -686103, 2256284, -5313756, 9215903, -12008396, 11921723,
    -9100380, 5366077, -2444417, 855974, -227838, 45185, -6456, 627, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `31` (Table 7). -/
@[expose] def deg20Row31PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -51, -101, -149, -184, -212, -251, -311, -384, -453, -512, -571, -640, -709,
    -754, -761, -744, -733]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `32` (Table 3). -/
@[expose] def deg20Row32QCoeffs : List ℤ :=
  [1, -68, 1654, -20212, 146725, -694588, 2271354, -5331914, 9231150, -12017410, 11925456,
    -9101438, 5366272, -2444438, 855975, -227838, 45185, -6456, 627, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `32` (Table 7). -/
@[expose] def deg20Row32PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -51, -101, -148, -177, -185, -178, -159, -126, -78, -20, 41, 100, 153, 192, 211,
    214, 213]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `33` (Table 3). -/
@[expose] def deg20Row33QCoeffs : List ℤ :=
  [1, -66, 1573, -19318, 141878, -678944, 2238431, -5284481, 9183119, -11982813, 11907718,
    -9095036, 5364688, -2444183, 855951, -227837, 45185, -6456, 627, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `33` (Table 7). -/
@[expose] def deg20Row33PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -51, -100, -142, -159, -151, -136, -131, -138, -147, -153, -164, -191, -230,
    -263, -275, -270, -265]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `34` (Table 3). -/
@[expose] def deg20Row34QCoeffs : List ℤ :=
  [1, -62, 1487, -18606, 138825, -671175, 2225814, -5270879, 9173209, -11977932, 11906123,
    -9094706, 5364649, -2444181, 855951, -227837, 45185, -6456, 627, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `34` (Table 7). -/
@[expose] def deg20Row34PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -51, -100, -142, -157, -138, -92, -30, 37, 97, 136, 144, 120, 72, 10, -54, -104,
    -123]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `35` (Table 3). -/
@[expose] def deg20Row35QCoeffs : List ℤ :=
  [1, -76, 1772, -20895, 148578, -696202, 2267276, -5317092, 9208666, -11996815, 11913062,
    -9096425, 5364922, -2444206, 855952, -227837, 45185, -6456, 627, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `35` (Table 7). -/
@[expose] def deg20Row35PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -51, -100, -141, -154, -137, -108, -86, -73, -52, -7, 58, 120, 158, 168, 162,
    154, 151]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `36` (Table 3). -/
@[expose] def deg20Row36QCoeffs : List ℤ :=
  [1, -66, 1577, -19400, 142556, -681799, 2245421, -5295224, 9193950, -11990136, 11911051,
    -9096041, 5364880, -2444204, 855952, -227837, 45185, -6456, 627, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `36` (Table 7). -/
@[expose] def deg20Row36PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -51, -100, -141, -152, -127, -82, -41, -18, -8, 4, 28, 61, 94, 120, 138, 149,
    153]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `37` (Table 3). -/
@[expose] def deg20Row37QCoeffs : List ℤ :=
  [1, -62, 1481, -18369, 136344, -659041, 2192000, -5211706, 9104529, -11923421, 11876144,
    -9083310, 5361716, -2443694, 855904, -227835, 45185, -6456, 627, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `37` (Table 7). -/
@[expose] def deg20Row37PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -51, -98, -129, -116, -55, 25, 82, 92, 67, 40, 34, 44, 48, 29, -9, -46, -61]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `38` (Table 3). -/
@[expose] def deg20Row38QCoeffs : List ℤ :=
  [1, -60, 1420, -17773, 133485, -651191, 2178655, -5196994, 9093749, -11918141, 11874441,
    -9082964, 5361676, -2443692, 855904, -227835, 45185, -6456, 627, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `38` (Table 7). -/
@[expose] def deg20Row38PHalfCoeffs : List ℤ :=
  [1, 3, 1, -15, -51, -98, -129, -114, -43, 61, 151, 178, 117, -18, -174, -278, -269, -135, 73,
    260, 335]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `39` (Table 3). -/
@[expose] def deg20Row39QCoeffs : List ℤ :=
  [1, -68, 1638, -20224, 149359, -718438, 2376431, -5614086, 9737224, -12654056, 12503537,
    -9486362, 5555367, -2512751, 873873, -231142, 45592, -6486, 628, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `39` (Table 7). -/
@[expose] def deg20Row39PHalfCoeffs : List ℤ :=
  [1, 3, 2, -9, -34, -71, -113, -154, -192, -227, -256, -274, -276, -260, -227, -181, -128, -77,
    -36, -10, -1]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `40` (Table 3). -/
@[expose] def deg20Row40QCoeffs : List ℤ :=
  [1, -64, 1556, -19562, 146576, -711572, 2365794, -5603303, 9729912, -12650724, 12502532,
    -9486170, 5555346, -2512750, 873873, -231142, 45592, -6486, 628, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `40` (Table 7). -/
@[expose] def deg20Row40PHalfCoeffs : List ℤ :=
  [1, 3, 2, -9, -34, -71, -113, -153, -187, -214, -233, -244, -248, -247, -243, -239, -238, -243,
    -253, -263, -267]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `41` (Table 3). -/
@[expose] def deg20Row41QCoeffs : List ℤ :=
  [1, -66, 1609, -20128, 149612, -720881, 2383541, -5625507, 9748752, -12661742, 12506975,
    -9487383, 5555560, -2512772, 873874, -231142, 45592, -6486, 628, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `41` (Table 7). -/
@[expose] def deg20Row41PHalfCoeffs : List ℤ :=
  [1, 3, 2, -9, -34, -71, -112, -147, -167, -165, -137, -89, -38, -4, 2, -19, -58, -106, -154,
    -191, -205]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `42` (Table 3). -/
@[expose] def deg20Row42QCoeffs : List ℤ :=
  [1, -66, 1669, -21258, 158148, -755964, 2472712, -5775760, 9923750, -12806213, 12592623,
    -9523924, 5566671, -2515119, 874201, -231169, 45593, -6486, 628, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `42` (Table 7). -/
@[expose] def deg20Row42PHalfCoeffs : List ℤ :=
  [1, 3, 2, -9, -33, -66, -99, -123, -132, -124, -100, -66, -32, -8, 2, 0, -9, -22, -36, -47, -51]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `43` (Table 3). -/
@[expose] def deg20Row43QCoeffs : List ℤ :=
  [1, -66, 1625, -20528, 153272, -738161, 2432511, -5715893, 9862764, -12762865, 12570979,
    -9516380, 5564877, -2514842, 874176, -231168, 45593, -6486, 628, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `43` (Table 7). -/
@[expose] def deg20Row43PHalfCoeffs : List ℤ :=
  [1, 3, 2, -9, -33, -65, -94, -111, -114, -106, -89, -65, -38, -14, 4, 18, 33, 50, 66, 77, 81]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `44` (Table 3). -/
@[expose] def deg20Row44QCoeffs : List ℤ :=
  [1, -66, 1615, -20263, 150950, -728125, 2407163, -5674984, 9818381, -12729583, 12553535,
    -9510015, 5563295, -2514587, 874152, -231167, 45593, -6486, 628, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `44` (Table 7). -/
@[expose] def deg20Row44PHalfCoeffs : List ℤ :=
  [1, 3, 2, -9, -33, -64, -88, -93, -78, -53, -29, -11, 3, 15, 22, 18, 3, -16, -30, -36, -37]

/-- Lowest-to-highest integer coefficients of degree-`20` polynomial `45` (Table 3). -/
@[expose] def deg20Row45QCoeffs : List ℤ :=
  [1, -60, 1430, -18026, 136173, -667539, 2242486, -5365891, 9406401, -12332084, 12272639,
    -9364014, 5507696, -2499292, 871199, -230788, 45564, -6485, 628, -37, 1]

/-- Descending top-half coefficients of degree-`40` Salem polynomial `45` (Table 7). -/
@[expose] def deg20Row45PHalfCoeffs : List ℤ :=
  [1, 3, 2, -8, -28, -52, -71, -81, -85, -86, -80, -62, -33, -1, 26, 46, 63, 78, 89, 95, 97]

end Papers.arxiv_2404_03288

end

public section

namespace Papers.arxiv_2404_03288

open Polynomial

/-- Definitional expansion of `deg20Row24QCoeffs`. -/
theorem deg20Row24QCoeffs_def :
    deg20Row24QCoeffs =
      [1, -70, 1695, -20868, 152619, -724426, 2364663, -5525218, 9508912, -12302416, 12137855,
        -9217226, 5412340, -2457641, 858625, -228191, 45213, -6457, 627, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row24PHalfCoeffs`. -/
theorem deg20Row24PHalfCoeffs_def :
    deg20Row24PHalfCoeffs =
      [1, 3, 1, -16, -57, -119, -184, -231, -251, -250, -236, -209, -162, -93, -11, 70, 143, 208,
        265, 307, 323] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `24`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `3.0324565729`. -/
theorem deg20_row24_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row24QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row24PHalfCoeffs))
      (7.86 : ℝ) (3.0324565729 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (3, 16), (1, 4), (1, 2), (5, 8), (11, 16), (3, 4), (23, 16),
      (3, 2), (7, 4), (2, 1), (5, 2), (3, 1), (13, 4), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 13 deg20Row24QCoeffs seps
      deg20Row24PHalfCoeffs 786 100 30324565729 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row25QCoeffs`. -/
theorem deg20Row25QCoeffs_def :
    deg20Row25QCoeffs =
      [1, -62, 1455, -17884, 132678, -643778, 2152040, -5140987, 9016474, -11844671, 11825157,
        -9059466, 5353767, -2441857, 855625, -227810, 45184, -6456, 627, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row25PHalfCoeffs`. -/
theorem deg20Row25PHalfCoeffs_def :
    deg20Row25PHalfCoeffs =
      [1, 3, 1, -15, -52, -105, -154, -176, -164, -137, -128, -161, -232, -312, -368, -386, -375,
        -356, -344, -341, -341] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `25`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.9406722181`. -/
theorem deg20_row25_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row25QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row25PHalfCoeffs))
      (7.86 : ℝ) (2.9406722181 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (3, 16), (1, 4), (3, 8), (1, 2), (3, 4), (1, 1), (3, 2), (7, 4),
      (15, 8), (2, 1), (19, 8), (5, 2), (3, 1), (7, 2), (61, 16), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 5 deg20Row25QCoeffs seps
      deg20Row25PHalfCoeffs 786 100 29406722181 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row26QCoeffs`. -/
theorem deg20Row26QCoeffs_def :
    deg20Row26QCoeffs =
      [1, -62, 1447, -17762, 131945, -641477, 2147726, -5135825, 9012408, -11842546, 11824430,
        -9059310, 5353748, -2441856, 855625, -227810, 45184, -6456, 627, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row26PHalfCoeffs`. -/
theorem deg20Row26PHalfCoeffs_def :
    deg20Row26PHalfCoeffs =
      [1, 3, 1, -15, -52, -105, -154, -175, -157, -112, -67, -46, -52, -67, -69, -52, -29, -20,
        -32, -53, -63] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `26`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.9384433127`. -/
theorem deg20_row26_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row26QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row26PHalfCoeffs))
      (7.86 : ℝ) (2.9384433127 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (3, 16), (1, 4), (1, 2), (19, 32), (5, 8), (1, 1), (11, 8), (3, 2),
      (7, 4), (2, 1), (5, 2), (11, 4), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 19 deg20Row26QCoeffs seps
      deg20Row26PHalfCoeffs 786 100 29384433127 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row27QCoeffs`. -/
theorem deg20Row27QCoeffs_def :
    deg20Row27QCoeffs =
      [1, -60, 1408, -17503, 131115, -639982, 2146096, -5134715, 9011936, -11842425, 11824413,
        -9059309, 5353748, -2441856, 855625, -227810, 45184, -6456, 627, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row27PHalfCoeffs`. -/
theorem deg20Row27PHalfCoeffs_def :
    deg20Row27PHalfCoeffs =
      [1, 3, 1, -15, -52, -105, -154, -175, -157, -111, -62, -34, -36, -61, -94, -122, -137,
        -138, -129, -118, -113] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `27`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.9383434641`. -/
theorem deg20_row27_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row27QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row27PHalfCoeffs))
      (7.86 : ℝ) (2.9383434641 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (13, 128), (7, 64), (9, 32), (5, 16), (9, 16), (5, 8), (1, 1), (3, 2),
      (13, 8), (7, 4), (2, 1), (19, 8), (5, 2), (3, 1), (7, 2), (15, 4), (63, 16), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg20Row27QCoeffs seps
      deg20Row27PHalfCoeffs 786 100 29383434641 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row28QCoeffs`. -/
theorem deg20Row28QCoeffs_def :
    deg20Row28QCoeffs =
      [1, -60, 1414, -17554, 131289, -640293, 2146416, -5134910, 9012005, -11842438, 11824414,
        -9059309, 5353748, -2441856, 855625, -227810, 45184, -6456, 627, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row28PHalfCoeffs`. -/
theorem deg20Row28PHalfCoeffs_def :
    deg20Row28PHalfCoeffs =
      [1, 3, 1, -15, -52, -105, -154, -175, -157, -111, -61, -27, -11, -1, 13, 26, 23, -7, -57,
        -104, -123] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `28`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.9382595870`. -/
theorem deg20_row28_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row28QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row28PHalfCoeffs))
      (7.86 : ℝ) (2.9382595870 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (3, 16), (1, 4), (1, 2), (5, 8), (3, 4), (1, 1), (11, 8), (3, 2),
      (7, 4), (2, 1), (19, 8), (5, 2), (3, 1), (7, 2), (15, 4), (63, 16), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg20Row28QCoeffs seps
      deg20Row28PHalfCoeffs 786 100 29382595870 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row29QCoeffs`. -/
theorem deg20Row29QCoeffs_def :
    deg20Row29QCoeffs =
      [1, -60, 1412, -17543, 131268, -640275, 2146409, -5134909, 9012005, -11842438, 11824414,
        -9059309, 5353748, -2441856, 855625, -227810, 45184, -6456, 627, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row29PHalfCoeffs`. -/
theorem deg20Row29PHalfCoeffs_def :
    deg20Row29PHalfCoeffs =
      [1, 3, 1, -15, -52, -105, -154, -175, -157, -111, -61, -27, -11, 0, 20, 51, 84, 107, 116,
        116, 115] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `29`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.9382561494`. -/
theorem deg20_row29_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row29QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row29PHalfCoeffs))
      (7.86 : ℝ) (2.9382561494 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (9, 32), (5, 16), (1, 2), (3, 4), (1, 1), (11, 8), (3, 2),
      (15, 8), (2, 1), (19, 8), (5, 2), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  let l1 : List (List ℕ) :=
    [[1, 1, 0, 1], [1, 0, 1, 1, 0, 1, 0, 0, 1], [1, 1, 0, 1, 1, 0, 1, 0, 1, 1]]
  let l2 : List (List ℕ) :=
    [[1, 0, 0, 2, 0, 1, 1], [1, 0, 2, 2, 0, 1, 0, 0, 2, 0, 0, 2, 2, 1, 1]]
  have hb : salemRowPairBool 2 3 deg20Row29QCoeffs seps
      deg20Row29PHalfCoeffs l1 l2 786 100 29382561494 = true := by
    decide
  exact certify_salem_row_pair (by norm_num) (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row30QCoeffs`. -/
theorem deg20Row30QCoeffs_def :
    deg20Row30QCoeffs =
      [1, -62, 1455, -17940, 133322, -646788, 2159643, -5152669, 9028084, -11852371, 11828596,
        -9060487, 5353960, -2441878, 855626, -227810, 45184, -6456, 627, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row30PHalfCoeffs`. -/
theorem deg20Row30PHalfCoeffs_def :
    deg20Row30PHalfCoeffs =
      [1, 3, 1, -15, -52, -105, -153, -169, -139, -75, -8, 30, 26, -7, -39, -42, -2, 75, 166,
        239, 267] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `30`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.9339655654`. -/
theorem deg20_row30_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row30QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row30PHalfCoeffs))
      (7.86 : ℝ) (2.9339655654 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (7, 64), (1, 8), (5, 16), (3, 8), (5, 8), (3, 4), (1, 1), (3, 2), (7, 4),
      (15, 8), (2, 1), (19, 8), (5, 2), (3, 1), (7, 2), (61, 16), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 3 deg20Row30QCoeffs seps
      deg20Row30PHalfCoeffs 786 100 29339655654 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row31QCoeffs`. -/
theorem deg20Row31QCoeffs_def :
    deg20Row31QCoeffs =
      [1, -66, 1585, -19552, 143642, -686103, 2256284, -5313756, 9215903, -12008396, 11921723,
        -9100380, 5366077, -2444417, 855974, -227838, 45185, -6456, 627, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row31PHalfCoeffs`. -/
theorem deg20Row31PHalfCoeffs_def :
    deg20Row31PHalfCoeffs =
      [1, 3, 1, -15, -51, -101, -149, -184, -212, -251, -311, -384, -453, -512, -571, -640, -709,
        -754, -761, -744, -733] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `31`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.9358570973`. -/
theorem deg20_row31_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row31QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row31PHalfCoeffs))
      (7.86 : ℝ) (2.9358570973 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (5, 16), (3, 8), (5, 8), (11, 16), (3, 4), (11, 8), (3, 2),
      (7, 4), (2, 1), (9, 4), (5, 2), (13, 4), (7, 2), (15, 4), (61, 16), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg20Row31QCoeffs seps
      deg20Row31PHalfCoeffs 786 100 29358570973 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row32QCoeffs`. -/
theorem deg20Row32QCoeffs_def :
    deg20Row32QCoeffs =
      [1, -68, 1654, -20212, 146725, -694588, 2271354, -5331914, 9231150, -12017410, 11925456,
        -9101438, 5366272, -2444438, 855975, -227838, 45185, -6456, 627, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row32PHalfCoeffs`. -/
theorem deg20Row32PHalfCoeffs_def :
    deg20Row32PHalfCoeffs =
      [1, 3, 1, -15, -51, -101, -148, -177, -185, -178, -159, -126, -78, -20, 41, 100, 153, 192,
        211, 214, 213] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `32`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.9281342716`. -/
theorem deg20_row32_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row32QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row32PHalfCoeffs))
      (7.86 : ℝ) (2.9281342716 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (19, 64), (5, 16), (5, 8), (11, 16), (3, 4), (11, 8),
      (3, 2), (7, 4), (2, 1), (5, 2), (11, 4), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg20Row32QCoeffs seps
      deg20Row32PHalfCoeffs 786 100 29281342716 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row33QCoeffs`. -/
theorem deg20Row33QCoeffs_def :
    deg20Row33QCoeffs =
      [1, -66, 1573, -19318, 141878, -678944, 2238431, -5284481, 9183119, -11982813, 11907718,
        -9095036, 5364688, -2444183, 855951, -227837, 45185, -6456, 627, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row33PHalfCoeffs`. -/
theorem deg20Row33PHalfCoeffs_def :
    deg20Row33PHalfCoeffs =
      [1, 3, 1, -15, -51, -100, -142, -159, -151, -136, -131, -138, -147, -153, -164, -191, -230,
        -263, -275, -270, -265] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `33`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.9161201862`. -/
theorem deg20_row33_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row33QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row33PHalfCoeffs))
      (7.86 : ℝ) (2.9161201862 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (5, 16), (3, 8), (9, 16), (5, 8), (1, 1), (3, 2), (7, 4),
      (15, 8), (2, 1), (9, 4), (5, 2), (13, 4), (7, 2), (15, 4), (125, 32), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 3 deg20Row33QCoeffs seps
      deg20Row33PHalfCoeffs 786 100 29161201862 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row34QCoeffs`. -/
theorem deg20Row34QCoeffs_def :
    deg20Row34QCoeffs =
      [1, -62, 1487, -18606, 138825, -671175, 2225814, -5270879, 9173209, -11977932, 11906123,
        -9094706, 5364649, -2444181, 855951, -227837, 45185, -6456, 627, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row34PHalfCoeffs`. -/
theorem deg20Row34PHalfCoeffs_def :
    deg20Row34PHalfCoeffs =
      [1, 3, 1, -15, -51, -100, -142, -157, -138, -92, -30, 37, 97, 136, 144, 120, 72, 10, -54,
        -104, -123] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `34`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.9120722906`. -/
theorem deg20_row34_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row34QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row34PHalfCoeffs))
      (7.86 : ℝ) (2.9120722906 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (3, 32), (1, 8), (1, 4), (1, 2), (9, 16), (5, 8), (3, 4), (11, 8), (3, 2),
      (7, 4), (2, 1), (5, 2), (11, 4), (3, 1), (7, 2), (15, 4), (63, 16), (4, 1), (7, 1)]
  let l1 : List (List ℕ) :=
    [[1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1]]
  let l2 : List (List ℕ) :=
    [[2, 1, 1, 1, 1, 0, 2, 1, 1], [2, 1, 1, 1, 2, 2, 1, 0, 0, 1, 0, 1, 1]]
  have hb : salemRowPairBool 2 3 deg20Row34QCoeffs seps
      deg20Row34PHalfCoeffs l1 l2 786 100 29120722906 = true := by
    decide
  exact certify_salem_row_pair (by norm_num) (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row35QCoeffs`. -/
theorem deg20Row35QCoeffs_def :
    deg20Row35QCoeffs =
      [1, -76, 1772, -20895, 148578, -696202, 2267276, -5317092, 9208666, -11996815, 11913062,
        -9096425, 5364922, -2444206, 855952, -227837, 45185, -6456, 627, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row35PHalfCoeffs`. -/
theorem deg20Row35PHalfCoeffs_def :
    deg20Row35PHalfCoeffs =
      [1, 3, 1, -15, -51, -100, -141, -154, -137, -108, -86, -73, -52, -7, 58, 120, 158, 168,
        162, 154, 151] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `35`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.9121557127`. -/
theorem deg20_row35_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row35QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row35PHalfCoeffs))
      (7.86 : ℝ) (2.9121557127 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 8), (5, 32), (3, 16), (19, 64), (5, 16), (1, 2), (3, 4), (1, 1), (11, 8),
      (3, 2), (7, 4), (2, 1), (19, 8), (5, 2), (13, 4), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  let l1 : List (List ℕ) :=
    [[1, 0, 1, 1, 0, 1, 1, 0, 1, 1], [1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1]]
  let l2 : List (List ℕ) :=
    [[2, 4, 2, 1], [3, 1, 1, 3, 4, 0, 0, 2, 4, 0, 1, 1, 3, 2, 1, 1, 1, 1]]
  have hb : salemRowPairBool 2 5 deg20Row35QCoeffs seps
      deg20Row35PHalfCoeffs l1 l2 786 100 29121557127 = true := by
    decide
  exact certify_salem_row_pair (by norm_num) (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row36QCoeffs`. -/
theorem deg20Row36QCoeffs_def :
    deg20Row36QCoeffs =
      [1, -66, 1577, -19400, 142556, -681799, 2245421, -5295224, 9193950, -11990136, 11911051,
        -9096041, 5364880, -2444204, 855952, -227837, 45185, -6456, 627, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row36PHalfCoeffs`. -/
theorem deg20Row36PHalfCoeffs_def :
    deg20Row36PHalfCoeffs =
      [1, 3, 1, -15, -51, -100, -141, -152, -127, -82, -41, -18, -8, 4, 28, 61, 94, 120, 138,
        149, 153] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `36`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.9098558542`. -/
theorem deg20_row36_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row36QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row36PHalfCoeffs))
      (7.86 : ℝ) (2.9098558542 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (3, 16), (1, 4), (1, 2), (5, 8), (11, 16), (3, 4), (5, 4), (3, 2),
      (15, 8), (2, 1), (19, 8), (5, 2), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 31 deg20Row36QCoeffs seps
      deg20Row36PHalfCoeffs 786 100 29098558542 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row37QCoeffs`. -/
theorem deg20Row37QCoeffs_def :
    deg20Row37QCoeffs =
      [1, -62, 1481, -18369, 136344, -659041, 2192000, -5211706, 9104529, -11923421, 11876144,
        -9083310, 5361716, -2443694, 855904, -227835, 45185, -6456, 627, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row37PHalfCoeffs`. -/
theorem deg20Row37PHalfCoeffs_def :
    deg20Row37PHalfCoeffs =
      [1, 3, 1, -15, -51, -98, -129, -116, -55, 25, 82, 92, 67, 40, 34, 44, 48, 29, -9, -46,
        -61] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `37`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.8817787817`. -/
theorem deg20_row37_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row37QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row37PHalfCoeffs))
      (7.86 : ℝ) (2.8817787817 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (5, 16), (3, 8), (1, 2), (3, 4), (1, 1), (3, 2), (13, 8),
      (7, 4), (2, 1), (9, 4), (5, 2), (3, 1), (7, 2), (15, 4), (63, 16), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg20Row37QCoeffs seps
      deg20Row37PHalfCoeffs 786 100 28817787817 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row38QCoeffs`. -/
theorem deg20Row38QCoeffs_def :
    deg20Row38QCoeffs =
      [1, -60, 1420, -17773, 133485, -651191, 2178655, -5196994, 9093749, -11918141, 11874441,
        -9082964, 5361676, -2443692, 855904, -227835, 45185, -6456, 627, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row38PHalfCoeffs`. -/
theorem deg20Row38PHalfCoeffs_def :
    deg20Row38PHalfCoeffs =
      [1, 3, 1, -15, -51, -98, -129, -114, -43, 61, 151, 178, 117, -18, -174, -278, -269, -135,
        73, 260, 335] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `38`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.8785434334`. -/
theorem deg20_row38_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row38QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row38PHalfCoeffs))
      (7.86 : ℝ) (2.8785434334 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (3, 32), (1, 8), (19, 64), (5, 16), (5, 8), (3, 4), (1, 1), (11, 8),
      (3, 2), (15, 8), (2, 1), (5, 2), (3, 1), (49, 16), (25, 8), (31, 8), (63, 16), (4, 1),
      (7, 1)]
  have hb : salemRowSingleBool 2 deg20Row38QCoeffs seps
      deg20Row38PHalfCoeffs 786 100 28785434334 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row39QCoeffs`. -/
theorem deg20Row39QCoeffs_def :
    deg20Row39QCoeffs =
      [1, -68, 1638, -20224, 149359, -718438, 2376431, -5614086, 9737224, -12654056, 12503537,
        -9486362, 5555367, -2512751, 873873, -231142, 45592, -6486, 628, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row39PHalfCoeffs`. -/
theorem deg20Row39PHalfCoeffs_def :
    deg20Row39PHalfCoeffs =
      [1, 3, 2, -9, -34, -71, -113, -154, -192, -227, -256, -274, -276, -260, -227, -181, -128,
        -77, -36, -10, -1] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `39`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.6316862080`. -/
theorem deg20_row39_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row39QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row39PHalfCoeffs))
      (7.86 : ℝ) (2.6316862080 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (3, 16), (1, 4), (1, 2), (5, 8), (3, 4), (1, 1), (11, 8), (3, 2),
      (15, 8), (2, 1), (5, 2), (3, 1), (13, 4), (7, 2), (29, 8), (15, 4), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 5 deg20Row39QCoeffs seps
      deg20Row39PHalfCoeffs 786 100 26316862080 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row40QCoeffs`. -/
theorem deg20Row40QCoeffs_def :
    deg20Row40QCoeffs =
      [1, -64, 1556, -19562, 146576, -711572, 2365794, -5603303, 9729912, -12650724, 12502532,
        -9486170, 5555346, -2512750, 873873, -231142, 45592, -6486, 628, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row40PHalfCoeffs`. -/
theorem deg20Row40PHalfCoeffs_def :
    deg20Row40PHalfCoeffs =
      [1, 3, 2, -9, -34, -71, -113, -153, -187, -214, -233, -244, -248, -247, -243, -239, -238,
        -243, -253, -263, -267] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `40`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.6296111462`. -/
theorem deg20_row40_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row40QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row40PHalfCoeffs))
      (7.86 : ℝ) (2.6296111462 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (3, 16), (1, 4), (1, 2), (5, 8), (3, 4), (1, 1), (11, 8), (3, 2),
      (15, 8), (2, 1), (5, 2), (11, 4), (3, 1), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 7 deg20Row40QCoeffs seps
      deg20Row40PHalfCoeffs 786 100 26296111462 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row41QCoeffs`. -/
theorem deg20Row41QCoeffs_def :
    deg20Row41QCoeffs =
      [1, -66, 1609, -20128, 149612, -720881, 2383541, -5625507, 9748752, -12661742, 12506975,
        -9487383, 5555560, -2512772, 873874, -231142, 45592, -6486, 628, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row41PHalfCoeffs`. -/
theorem deg20Row41PHalfCoeffs_def :
    deg20Row41PHalfCoeffs =
      [1, 3, 2, -9, -34, -71, -112, -147, -167, -165, -137, -89, -38, -4, 2, -19, -58, -106,
        -154, -191, -205] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `41`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.6188371017`. -/
theorem deg20_row41_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row41QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row41PHalfCoeffs))
      (7.86 : ℝ) (2.6188371017 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (5, 16), (3, 8), (9, 16), (5, 8), (1, 1), (3, 2), (7, 4),
      (15, 8), (2, 1), (5, 2), (3, 1), (49, 16), (25, 8), (15, 4), (63, 16), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 17 deg20Row41QCoeffs seps
      deg20Row41PHalfCoeffs 786 100 26188371017 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row42QCoeffs`. -/
theorem deg20Row42QCoeffs_def :
    deg20Row42QCoeffs =
      [1, -66, 1669, -21258, 158148, -755964, 2472712, -5775760, 9923750, -12806213, 12592623,
        -9523924, 5566671, -2515119, 874201, -231169, 45593, -6486, 628, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row42PHalfCoeffs`. -/
theorem deg20Row42PHalfCoeffs_def :
    deg20Row42PHalfCoeffs =
      [1, 3, 2, -9, -33, -66, -99, -123, -132, -124, -100, -66, -32, -8, 2, 0, -9, -22, -36, -47,
        -51] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `42`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.5752377703`. -/
theorem deg20_row42_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row42QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row42PHalfCoeffs))
      (7.86 : ℝ) (2.5752377703 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (47, 1024), (3, 64), (1, 4), (3, 8), (1, 2), (5, 8), (11, 16), (3, 4), (5, 4),
      (3, 2), (15, 8), (2, 1), (5, 2), (3, 1), (13, 4), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 2 deg20Row42QCoeffs seps
      deg20Row42PHalfCoeffs 786 100 25752377703 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row43QCoeffs`. -/
theorem deg20Row43QCoeffs_def :
    deg20Row43QCoeffs =
      [1, -66, 1625, -20528, 153272, -738161, 2432511, -5715893, 9862764, -12762865, 12570979,
        -9516380, 5564877, -2514842, 874176, -231168, 45593, -6486, 628, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row43PHalfCoeffs`. -/
theorem deg20Row43PHalfCoeffs_def :
    deg20Row43PHalfCoeffs =
      [1, 3, 2, -9, -33, -65, -94, -111, -114, -106, -89, -65, -38, -14, 4, 18, 33, 50, 66, 77,
        81] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `43`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.5602938026`. -/
theorem deg20_row43_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row43QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row43PHalfCoeffs))
      (7.86 : ℝ) (2.5602938026 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (3, 32), (1, 8), (3, 8), (1, 2), (9, 16), (5, 8), (1, 1), (11, 8), (3, 2),
      (15, 8), (2, 1), (5, 2), (3, 1), (13, 4), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 5 deg20Row43QCoeffs seps
      deg20Row43PHalfCoeffs 786 100 25602938026 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row44QCoeffs`. -/
theorem deg20Row44QCoeffs_def :
    deg20Row44QCoeffs =
      [1, -66, 1615, -20263, 150950, -728125, 2407163, -5674984, 9818381, -12729583, 12553535,
        -9510015, 5563295, -2514587, 874152, -231167, 45593, -6486, 628, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row44PHalfCoeffs`. -/
theorem deg20Row44PHalfCoeffs_def :
    deg20Row44PHalfCoeffs =
      [1, 3, 2, -9, -33, -64, -88, -93, -78, -53, -29, -11, 3, 15, 22, 18, 3, -16, -30, -36,
        -37] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `44`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.5347241894`. -/
theorem deg20_row44_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row44QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row44PHalfCoeffs))
      (7.86 : ℝ) (2.5347241894 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (1, 8), (1, 4), (5, 16), (3, 8), (1, 2), (3, 4), (1, 1), (3, 2), (13, 8),
      (7, 4), (2, 1), (19, 8), (5, 2), (13, 4), (7, 2), (15, 4), (63, 16), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 7 deg20Row44QCoeffs seps
      deg20Row44PHalfCoeffs 786 100 25347241894 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

/-- Definitional expansion of `deg20Row45QCoeffs`. -/
theorem deg20Row45QCoeffs_def :
    deg20Row45QCoeffs =
      [1, -60, 1430, -18026, 136173, -667539, 2242486, -5365891, 9406401, -12332084, 12272639,
        -9364014, 5507696, -2499292, 871199, -230788, 45564, -6485, 628, -37, 1] := by rfl

/-- Definitional expansion of `deg20Row45PHalfCoeffs`. -/
theorem deg20Row45PHalfCoeffs_def :
    deg20Row45PHalfCoeffs =
      [1, 3, 2, -8, -28, -52, -71, -81, -85, -86, -80, -62, -33, -1, 26, 46, 63, 78, 89, 95,
        97] := by rfl

/-- Certified degree-`20` totally positive and degree-`40` trace-`-3` Salem pair for row `45`
(Table 3, Table 7), with Salem number within `10 ^ (-10 : ℤ)` of `2.4352709937`. -/
theorem deg20_row45_isSalem :
    IsTraceNegThreeSalemPair 20 (intListToPoly deg20Row45QCoeffs)
      (intListToPoly (selfRecipFromDescHalf deg20Row45PHalfCoeffs))
      (7.86 : ℝ) (2.4352709937 : ℝ) := by
  let seps : List (ℤ × ℤ) :=
    [(0, 1), (1, 16), (3, 32), (1, 8), (5, 16), (3, 8), (1, 2), (3, 4), (1, 1), (23, 16), (3, 2),
      (15, 8), (2, 1), (5, 2), (3, 1), (13, 4), (7, 2), (15, 4), (31, 8), (4, 1), (7, 1)]
  have hb : salemRowSingleBool 3 deg20Row45QCoeffs seps
      deg20Row45PHalfCoeffs 786 100 24352709937 = true := by
    decide
  exact certify_salem_row_single (by norm_num) hb (by norm_num) (by norm_num)

end Papers.arxiv_2404_03288

end
