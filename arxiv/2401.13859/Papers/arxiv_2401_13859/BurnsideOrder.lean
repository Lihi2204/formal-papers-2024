module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Ramsay, "Proving the 5-Engel identity
   in the 2-generator group of exponent four", arXiv:2401.13859,
   https://arxiv.org/abs/2401.13859. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13859.BurnsideModel
public import Papers.arxiv_2401_13859.CRProofWord

import TauCeti.GroupTheory.Coset.Enumeration

/-!
# Exact Order $2^{12}$ of $B(2, 4)$ and Full Section 1 Summary (`arxiv-2401.13859`)

Formalization of the exact finiteness and order theorem "$B(2,4)$ is finite, with order $2^{12}$,
and satisfies the 5-Engel identity" from Section 1 of Colin Ramsay, *Proving the 5-Engel identity
in the 2-generator group of exponent four* (`main.tex`,
`arXiv:2401.13859`, lines 64–65), together with Havas's nine-relator presentation for $B(2, 4)$
(`main.tex:226-230`) and the sharpness separation against the $4$-Engel identity.

Combining:
1. the upper bound `Nat.card b24NinePresentation.Group ≤ 2 ^ 12` from kernel-verified
   Todd--Coxeter coset enumeration (`TauCeti.CosetEnumeration.run`) with `1024` cosets over the
   order-`4` cyclic subgroup $\langle a \rangle$,
2. the canonical surjection `b24NinePresentation.Group ↠ FreeBurnsideGroup 2 4` (sending
   generators to generators, since every relator of `b24NinePresentation` is a fourth power), and
3. the lower-bound permutation model `FreeBurnsideGroup.b24PermModel` of exact order `2 ^ 12`
   and exponent dividing `4` (`BurnsideModel`),

yields `Finite (FreeBurnsideGroup 2 4)`, `Nat.card (FreeBurnsideGroup 2 4) = 2 ^ 12`,
explicit multiplicative equivalences between `b24NinePresentation.Group`, `FreeBurnsideGroup 2 4`,
and `b24PermModel`, and the complete Section 1 summary
(`FreeBurnsideGroup.freeBurnsideGroup_two_four_summary`).

## Main declarations

- **Havas 9-relator presentation (`FreeBurnsideGroup`)**: `b24NineBases`, `b24NineRelators`,
  `b24NineTranscribed`, `b24NinePresentation`, `b24NinePresentation_matchesMetadata`,
  `b24NinePresentation_relatorsCyclicallyReduced`, `b24NinePresentation_relatorSet`.
- **Coset-enumeration upper bound (`FreeBurnsideGroup`)**: `finite_b24NinePresentation`,
  `natCard_b24NinePresentation_le`.
- **Order squeeze and isomorphisms (`FreeBurnsideGroup`)**: `b24NineToFreeBurnside`,
  `b24NineToFreeBurnside_surjective`, `finite_freeBurnsideGroup_two_four`,
  `natCard_freeBurnsideGroup_two_four`, `natCard_b24NinePresentation`,
  `b24NinePresentationEquivFreeBurnsideGroup`, `freeBurnsideGroupTwoFourEquivB24PermModel`.
- **Headline $B(2, 4)$ 5-Engel summary (`FreeBurnsideGroup`)**:
  `isNEngel_freeBurnsideGroup_two_four_five`, `freeBurnsideGroup_two_four_summary`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.13859`):
- Section 1 (`lines 64-65`, "$B(2,4)$ is finite, with order $2^{12}$, and satisfies the 5-Engel
  identity"): `FreeBurnsideGroup.finite_freeBurnsideGroup_two_four`,
  `FreeBurnsideGroup.natCard_freeBurnsideGroup_two_four`,
  `FreeBurnsideGroup.isNEngel_freeBurnsideGroup_two_four_five`,
  `FreeBurnsideGroup.freeBurnsideGroup_two_four_summary`.
- Section 3 (`lines 226-230`, Havas's "nine relator presentation for $B(2,4)$"):
  `FreeBurnsideGroup.b24NineBases`, `FreeBurnsideGroup.b24NineRelators`,
  `FreeBurnsideGroup.b24NineTranscribed`, `FreeBurnsideGroup.b24NinePresentation`,
  `FreeBurnsideGroup.b24NinePresentation_matchesMetadata`,
  `FreeBurnsideGroup.b24NinePresentation_relatorsCyclicallyReduced`,
  `FreeBurnsideGroup.b24NinePresentation_relatorSet`,
  `FreeBurnsideGroup.b24NinePresentationEquivFreeBurnsideGroup`.
-/

@[expose] public section

namespace Papers.arxiv_2401_13859

namespace FreeBurnsideGroup

open _root_.FreeBurnsideGroup

/-! ### Havas Nine-Relator Presentation for $B(2, 4)$ -/

/-- The 9 base words `A, B, AB, Ab, AAb, Abb, ABaB, ABab, aabb` (with `0 = a`, `1 = b`,
`true = +1`, `false = -1`) whose fourth powers form Havas's nine-relator presentation for
$B(2, 4)$. -/
def b24NineBases : List (List (Fin 2 × Bool)) :=
  [ [(0, false)],
    [(1, false)],
    [(0, false), (1, false)],
    [(0, false), (1, true)],
    [(0, false), (0, false), (1, true)],
    [(0, false), (1, true), (1, true)],
    [(0, false), (1, false), (0, true), (1, false)],
    [(0, false), (1, false), (0, true), (1, true)],
    [(0, true), (0, true), (1, true), (1, true)] ]

/-- Unfolding identity for `FreeBurnsideGroup.b24NineBases`. -/
theorem b24NineBases_def :
    b24NineBases =
      [ [(0, false)],
        [(1, false)],
        [(0, false), (1, false)],
        [(0, false), (1, true)],
        [(0, false), (0, false), (1, true)],
        [(0, false), (1, true), (1, true)],
        [(0, false), (1, false), (0, true), (1, false)],
        [(0, false), (1, false), (0, true), (1, true)],
        [(0, true), (0, true), (1, true), (1, true)] ] := (rfl)

/-- The 9 fourth-power relators `{ (FreeGroup.mk b) ^ 4 | b ∈ b24NineBases }` in
`FreeGroup (Fin 2)`. -/
def b24NineRelators : Set (FreeGroup (Fin 2)) :=
  {r : FreeGroup (Fin 2) | ∃ b ∈ b24NineBases, FreeGroup.mk b ^ 4 = r}

/-- Unfolding identity for `FreeBurnsideGroup.b24NineRelators`. -/
theorem b24NineRelators_def :
    b24NineRelators = {r : FreeGroup (Fin 2) | ∃ b ∈ b24NineBases, FreeGroup.mk b ^ 4 = r} := (rfl)

/-- Membership characterization for `FreeBurnsideGroup.b24NineRelators`. -/
@[simp, grind =]
theorem mem_b24NineRelators_iff {r : FreeGroup (Fin 2)} :
    r ∈ b24NineRelators ↔ ∃ b ∈ b24NineBases, FreeGroup.mk b ^ 4 = r := Iff.rfl

/-- The 9 fourth-power relator expressions for Havas's nine-relator presentation of $B(2, 4)$. -/
def b24NineTranscribed : List (TauCeti.Relator (Fin 2)) :=
  [ .pow (.inv (.gen 0)) 4,
    .pow (.inv (.gen 1)) 4,
    .pow (.mul (.inv (.gen 0)) (.inv (.gen 1))) 4,
    .pow (.mul (.inv (.gen 0)) (.gen 1)) 4,
    .pow (.mul (.pow (.inv (.gen 0)) 2) (.gen 1)) 4,
    .pow (.mul (.inv (.gen 0)) (.pow (.gen 1) 2)) 4,
    .pow (.mul (.inv (.gen 0)) (.mul (.inv (.gen 1)) (.mul (.gen 0) (.inv (.gen 1))))) 4,
    .pow (.mul (.inv (.gen 0)) (.mul (.inv (.gen 1)) (.mul (.gen 0) (.gen 1)))) 4,
    .pow (.mul (.pow (.gen 0) 2) (.pow (.gen 1) 2)) 4 ]

/-- Unfolding identity for `FreeBurnsideGroup.b24NineTranscribed`. -/
theorem b24NineTranscribed_def :
    b24NineTranscribed =
      [ .pow (.inv (.gen 0)) 4,
        .pow (.inv (.gen 1)) 4,
        .pow (.mul (.inv (.gen 0)) (.inv (.gen 1))) 4,
        .pow (.mul (.inv (.gen 0)) (.gen 1)) 4,
        .pow (.mul (.pow (.inv (.gen 0)) 2) (.gen 1)) 4,
        .pow (.mul (.inv (.gen 0)) (.pow (.gen 1) 2)) 4,
        .pow (.mul (.inv (.gen 0)) (.mul (.inv (.gen 1)) (.mul (.gen 0) (.inv (.gen 1))))) 4,
        .pow (.mul (.inv (.gen 0)) (.mul (.inv (.gen 1)) (.mul (.gen 0) (.gen 1)))) 4,
        .pow (.mul (.pow (.gen 0) 2) (.pow (.gen 1) 2)) 4 ] := (rfl)

/-- Havas's nine-relator presentation for $B(2, 4)$ (`generatorCount := 2`,
`expectedRelatorCount := 9`, with `0 ↦ a` and `1 ↦ b`). -/
def b24NinePresentation : TauCeti.GroupPresentation where
  generatorCount := 2
  expectedRelatorCount := 9
  transcribed := b24NineTranscribed

/-- Unfolding identity for `FreeBurnsideGroup.b24NinePresentation`. -/
theorem b24NinePresentation_def :
    b24NinePresentation =
      { generatorCount := 2
        expectedRelatorCount := 9
        transcribed := b24NineTranscribed } := (rfl)

/-- Generator count of `b24NinePresentation` is `2`. -/
@[simp, grind =]
theorem b24NinePresentation_generatorCount : b24NinePresentation.generatorCount = 2 := (rfl)

/-- Every base word in `FreeBurnsideGroup.b24NineBases` is freely and cyclically reduced. -/
theorem isCyclicallyReduced_b24NineBases :
    ∀ b ∈ b24NineBases, FreeGroup.IsCyclicallyReduced b := by
  decide

private lemma b24NinePresentation_relators_body :
    (TauCeti.GroupPresentation.mk 2 9 b24NineTranscribed).relators =
      b24NineBases.map fun b ↦ (List.replicate 4 b).flatten := by
  simp only [TauCeti.GroupPresentation.relators_def, b24NineTranscribed_def, b24NineBases_def,
    List.map_cons, List.map_nil, TauCeti.Relator.toWord_pow, TauCeti.Relator.toWord_mul,
    TauCeti.Relator.toWord_inv, TauCeti.Relator.toWord_gen, FreeGroup.invRev]
  decide

/-- `b24NinePresentation` passes its metadata relator-count check (`9`). -/
theorem b24NinePresentation_matchesMetadata : b24NinePresentation.matchesMetadata := by
  rw [TauCeti.GroupPresentation.matchesMetadata_iff, b24NinePresentation_def,
    b24NineTranscribed_def]
  rfl

/-- Every compiled relator word of `b24NinePresentation` is cyclically reduced. -/
theorem b24NinePresentation_relatorsCyclicallyReduced :
    b24NinePresentation.relatorsCyclicallyReduced := by
  rw [b24NinePresentation_def, TauCeti.GroupPresentation.relatorsCyclicallyReduced_iff,
    b24NinePresentation_relators_body]
  intro w hw
  rw [List.mem_map] at hw
  obtain ⟨b, hb, rfl⟩ := hw
  exact (isCyclicallyReduced_b24NineBases b hb).flatten_replicate 4

/-- The relator set of `b24NinePresentation` coincides with `b24NineRelators`. -/
theorem b24NinePresentation_relatorSet : b24NinePresentation.relatorSet = b24NineRelators := by
  dsimp only [b24NinePresentation]
  change (TauCeti.GroupPresentation.mk 2 9 b24NineTranscribed).relatorSet = b24NineRelators
  ext r
  rw [TauCeti.GroupPresentation.mem_relatorSet_iff, mem_b24NineRelators_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hmem : t.toWord ∈ (TauCeti.GroupPresentation.mk 2 9 b24NineTranscribed).relators :=
      (TauCeti.GroupPresentation.mem_relators_iff _ _).mpr ⟨t, ht, rfl⟩
    rw [b24NinePresentation_relators_body, List.mem_map] at hmem
    obtain ⟨b, hb, hbw⟩ := hmem
    exact ⟨b, hb, by rw [← TauCeti.Relator.toWord_toFreeGroup t, ← hbw, FreeGroup.pow_mk]⟩
  · rintro ⟨b, hb, rfl⟩
    have hmem : (List.replicate 4 b).flatten ∈
        (TauCeti.GroupPresentation.mk 2 9 b24NineTranscribed).relators := by
      rw [b24NinePresentation_relators_body, List.mem_map]
      exact ⟨b, hb, rfl⟩
    obtain ⟨t, ht, htw⟩ := (TauCeti.GroupPresentation.mem_relators_iff _ _).mp hmem
    exact ⟨t, ht, by rw [← TauCeti.Relator.toWord_toFreeGroup t, htw, FreeGroup.pow_mk]⟩

/-! ### Coset Enumeration Upper Bound (`≤ 2 ^ 12`) -/

private def r9Rels : List (List ℕ) :=
  [ [1, 1, 1, 1],
    [3, 3, 3, 3],
    [1, 3, 1, 3, 1, 3, 1, 3],
    [1, 2, 1, 2, 1, 2, 1, 2],
    [1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2],
    [1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2],
    [1, 3, 0, 3, 1, 3, 0, 3, 1, 3, 0, 3, 1, 3, 0, 3],
    [1, 3, 0, 2, 1, 3, 0, 2, 1, 3, 0, 2, 1, 3, 0, 2],
    [0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2] ]

private lemma b24NinePresentation_relatorLetters_signed :
    b24NinePresentation.relatorLetters.map (List.map TauCeti.CosetEnumeration.signedLetter) =
      r9Rels := by
  rw [b24NinePresentation_def, TauCeti.GroupPresentation.relatorLetters_def,
    b24NinePresentation_relators_body]
  decide

private def b24ParentCodes : List ℕ := [
  2, 3, 4, 5, 6, 8, 9, 12, 14, 15, 18, 19, 20, 21, 24, 26, 27, 30, 31, 34, 35, 37, 38, 40, 41,
  44, 46, 48, 49, 52, 54, 55, 58, 59, 62, 63, 64, 65, 66, 69, 72, 73, 74, 76, 80, 81, 82, 84,
  85, 90, 91, 92, 93, 96, 98, 99, 102, 103, 106, 107, 108, 109, 112, 114, 115, 118, 119, 122,
  123, 125, 126, 128, 129, 132, 134, 136, 137, 140, 141, 142, 148, 151, 154, 155, 156, 157,
  162, 163, 164, 166, 167, 171, 172, 173, 178, 179, 182, 183, 186, 187, 188, 189, 192, 194,
  195, 198, 199, 200, 202, 204, 205, 208, 210, 211, 214, 215, 218, 219, 220, 221, 222, 225,
  228, 229, 230, 232, 237, 238, 240, 241, 244, 246, 247, 250, 251, 254, 255, 256, 257, 258,
  261, 264, 265, 266, 268, 272, 273, 274, 276, 277, 282, 283, 285, 288, 290, 294, 295, 298,
  299, 300, 304, 306, 307, 310, 312, 314, 315, 318, 319, 320, 321, 326, 327, 328, 329, 332,
  334, 336, 337, 340, 346, 347, 348, 349, 350, 352, 358, 359, 361, 362, 364, 365, 368, 369,
  372, 374, 375, 380, 381, 382, 385, 389, 390, 392, 396, 398, 401, 404, 406, 407, 410, 411,
  414, 415, 416, 417, 418, 421, 424, 425, 426, 428, 434, 435, 436, 437, 442, 443, 446, 447,
  450, 451, 453, 456, 457, 462, 464, 465, 468, 469, 470, 476, 479, 482, 483, 484, 485, 490,
  491, 494, 495, 499, 506, 507, 510, 511, 512, 513, 518, 519, 522, 523, 526, 527, 530, 532,
  533, 536, 544, 546, 566, 567, 568, 570, 571, 575, 576, 577, 582, 583, 586, 587, 590, 591,
  592, 596, 598, 599, 602, 603, 604, 606, 614, 615, 618, 619, 620, 621, 626, 628, 633, 634,
  642, 643, 646, 647, 650, 653, 656, 657, 663, 665, 666, 668, 672, 674, 676, 677, 680, 682,
  683, 686, 687, 690, 693, 696, 698, 699, 702, 703, 706, 707, 718, 722, 723, 724, 726, 739,
  740, 741, 746, 747, 750, 752, 758, 759, 772, 774, 775, 778, 779, 782, 783, 785, 786, 795,
  800, 801, 806, 807, 810, 811, 818, 819, 822, 823, 830, 831, 834, 835, 837, 838, 840, 844,
  846, 849, 852, 853, 854, 860, 863, 868, 869, 874, 875, 883, 884, 890, 891, 894, 896, 897,
  900, 902, 903, 906, 907, 908, 913, 917, 918, 920, 924, 925, 926, 928, 934, 938, 943, 944,
  948, 950, 951, 954, 962, 963, 964, 970, 971, 972, 976, 978, 981, 984, 990, 991, 993, 994,
  996, 1014, 1022, 1025, 1028, 1030, 1031, 1034, 1035, 1036, 1038, 1041, 1048, 1052, 1053,
  1054, 1057, 1061, 1064, 1066, 1070, 1071, 1074, 1078, 1079, 1081, 1086, 1094, 1095, 1097,
  1098, 1105, 1108, 1110, 1111, 1116, 1118, 1121, 1125, 1126, 1128, 1132, 1134, 1137, 1142,
  1143, 1146, 1148, 1150, 1153, 1157, 1158, 1160, 1166, 1167, 1168, 1169, 1172, 1174, 1176,
  1177, 1181, 1182, 1188, 1191, 1194, 1195, 1202, 1203, 1206, 1207, 1208, 1209, 1213, 1214,
  1216, 1217, 1220, 1222, 1234, 1235, 1236, 1238, 1239, 1243, 1244, 1245, 1250, 1251, 1253,
  1258, 1259, 1262, 1263, 1264, 1274, 1275, 1281, 1282, 1285, 1290, 1292, 1296, 1302, 1303,
  1306, 1307, 1308, 1309, 1310, 1313, 1317, 1320, 1325, 1326, 1336, 1338, 1340, 1341, 1346,
  1347, 1348, 1353, 1356, 1358, 1359, 1364, 1365, 1366, 1373, 1378, 1379, 1382, 1390, 1391,
  1397, 1400, 1401, 1402, 1404, 1409, 1410, 1412, 1413, 1418, 1421, 1424, 1428, 1434, 1435,
  1437, 1438, 1444, 1446, 1448, 1449, 1452, 1453, 1454, 1457, 1461, 1462, 1464, 1465, 1468,
  1469, 1470, 1472, 1476, 1480, 1481, 1486, 1487, 1489, 1494, 1498, 1499, 1500, 1506, 1508,
  1510, 1511, 1514, 1515, 1516, 1517, 1524, 1525, 1534, 1535, 1538, 1544, 1545, 1550, 1551,
  1554, 1560, 1566, 1567, 1574, 1575, 1578, 1580, 1584, 1588, 1589, 1595, 1598, 1599, 1603,
  1604, 1605, 1610, 1611, 1614, 1615, 1618, 1619, 1620, 1621, 1626, 1627, 1628, 1632, 1633,
  1636, 1642, 1643, 1646, 1647, 1650, 1656, 1657, 1662, 1670, 1671, 1674, 1676, 1677, 1682,
  1683, 1686, 1687, 1694, 1698, 1699, 1700, 1702, 1711, 1712, 1713, 1718, 1719, 1720, 1721,
  1725, 1730, 1731, 1734, 1735, 1737, 1746, 1749, 1755, 1756, 1757, 1762, 1763, 1766, 1767,
  1770, 1771, 1775, 1782, 1783, 1786, 1787, 1790, 1791, 1792, 1793, 1798, 1805, 1810, 1818,
  1819, 1820, 1821, 1826, 1828, 1834, 1835, 1842, 1843, 1846, 1847, 1849, 1850, 1859, 1860,
  1861, 1866, 1867, 1870, 1871, 1878, 1879, 1882, 1883, 1890, 1891, 1894, 1909, 1920, 1930,
  1932, 1936, 1939, 1948, 1952, 1955, 1958, 1962, 1963, 1964, 1976, 1981, 1986, 1994, 1997,
  2000, 2007, 2016, 2018, 2023, 2026, 2027, 2029, 2034, 2045, 2052, 2053, 2056, 2058, 2059,
  2062, 2063, 2066, 2075, 2076, 2077, 2078, 2086, 2095, 2096, 2097, 2098, 2109, 2115, 2116,
  2123, 2126, 2127, 2128, 2129, 2130, 2136, 2137, 2138, 2152, 2159, 2163, 2167, 2173, 2179,
  2180, 2181, 2191, 2202, 2203, 2207, 2223, 2228, 2234, 2235, 2238, 2244, 2248, 2250, 2259,
  2269, 2275, 2279, 2287, 2298, 2299, 2303, 2319, 2321, 2328, 2329, 2348, 2349, 2392, 2394,
  2395, 2398, 2399, 2402, 2410, 2411, 2413, 2418, 2426, 2427, 2428, 2435, 2438, 2446, 2454,
  2455, 2458, 2459, 2466, 2467, 2470, 2477, 2482, 2483, 2490, 2496, 2502, 2506, 2509, 2513,
  2517, 2521, 2526, 2530, 2535, 2538, 2546, 2556, 2558, 2564, 2566, 2569, 2573, 2576, 2582,
  2585, 2590, 2594, 2595, 2598, 2601, 2606, 2608, 2622, 2625, 2630, 2642, 2654, 2682, 2696,
  2697, 2702, 2709, 2712, 2714, 2722, 2728, 2734, 2738, 2742, 2744, 2748, 2758, 2760, 2766,
  2772, 2778, 2781, 2782, 2784, 2790, 2798, 2800, 2805, 2810, 2812, 2818, 2820, 2826, 2838,
  2846, 2854, 2860, 2862, 2878, 2902, 2908, 2912, 2918, 2922, 2932, 2933, 2937, 2941, 2952,
  2966, 2970, 2978, 2982, 2990, 2991, 2994, 3000, 3006, 3014, 3018, 3022, 3034, 3038, 3046,
  3049, 3058, 3066, 3074, 3090, 3098, 3118, 3119, 3134, 3135, 3210, 3222, 3223, 3230, 3262,
  3294, 3314, 3315, 3318, 3319, 3326, 3327, 3334, 3342, 3349, 3362, 3363, 3364, 3378, 3379,
  3394, 3402, 3409, 3416, 3433, 3441, 3450, 3451, 3454, 3455, 3458, 3459, 3463, 3465, 3469,
  3473, 3476, 3480, 3481, 3486, 3487, 3489, 3495, 3496, 3497, 3502, 3503, 3506, 3507, 3511,
  3518, 3519, 3521, 3524, 3526, 3538, 3539, 3555, 3568, 3579, 3587, 3591, 3596, 3608, 3618,
  3619, 3631, 3640, 3647, 3654, 3655, 3687, 3723, 3769, 3774, 3808, 3845, 3862, 3882, 3898,
  3921, 3947, 3958, 3962, 3978, 3984, 3990, 3994, 4006, 4016, 4022, 4034, 4038, 4060, 4110,
  4114, 4126, 4134, 4184, 4188, 4199, 4215, 4225, 4250, 4254]

private def b24StepCodes : List ℕ := [
  1, 2, 0, 0, 0, 0, 0, 486, 0, 0, 0, 770, 0, 0, 0, 0, 0, 0, 0, 1442, 0, 0, 1650, 0, 0, 874, 0,
  0, 0, 0, 2214, 0, 0, 0, 0, 2598, 0, 0, 0, 2882, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3750, 0, 2498, 0,
  0, 0, 4134, 0, 4226, 0, 0, 3482, 4322, 0, 4518, 0, 0, 0, 0, 0, 0, 0, 5186, 0, 0, 5394, 0, 0,
  0, 0, 0, 0, 0, 6050, 0, 0, 0, 0, 2986, 0, 0, 0, 0, 6822, 0, 6931, 0, 0, 0, 6854, 7206, 0, 0,
  3563, 0, 0, 0, 7686, 0, 7778, 0, 0, 0, 0, 0, 0, 0, 0, 8546, 0, 0, 0, 0, 0, 0, 0, 0, 9322, 0,
  8650, 0, 6258, 0, 9618, 0, 0, 0, 9890, 0, 0, 10098, 0, 0, 5674, 0, 0, 10470, 0, 0, 0, 10754,
  0, 0, 10984, 10854, 0, 0, 0, 0, 0, 0, 0, 11622, 0, 7106, 0, 0, 0, 12006, 0, 0, 0, 12294, 0,
  0, 0, 12578, 0, 0, 0, 8199, 0, 8166, 0, 0, 0, 0, 0, 13446, 0, 0, 0, 0, 13830, 0, 13922, 0, 0,
  0, 14214, 0, 0, 0, 0, 0, 0, 14786, 0, 14886, 0, 0, 0, 0, 15282, 0, 15362, 0, 15458, 0, 15562,
  0, 0, 15750, 0, 15842, 0, 15946, 0, 0, 9234, 0, 0, 0, 0, 10587, 16514, 0, 0, 0, 0, 0, 13478,
  16998, 0, 0, 0, 17282, 0, 0, 12682, 0, 0, 11354, 17570, 0, 17766, 0, 0, 12411, 17954, 0, 0,
  0, 18246, 18278, 0, 0, 0, 0, 0, 18722, 0, 0, 18930, 0, 0, 13178, 19010, 0, 19206, 0, 0,
  12098, 0, 19494, 0, 19586, 0, 19682, 0, 19782, 0, 16898, 0, 19970, 0, 0, 0, 0, 0, 0, 20570,
  14018, 0, 0, 0, 20838, 0, 10370, 0, 0, 0, 21222, 0, 21314, 0, 0, 0, 0, 0, 0, 0, 0, 10858, 0,
  0, 0, 19019, 0, 13315, 13266, 22474, 11810, 15003, 17498, 16994, 11042, 8762, 17090, 0,
  12962, 17203, 0, 22662, 0, 0, 11435, 0, 0, 0, 23142, 0, 23234, 0, 0, 0, 0, 0, 0, 19844, 0, 0,
  17127, 21860, 21803, 14658, 17574, 12002, 11270, 0, 17094, 24106, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  24978, 0, 24068, 19123, 10214, 0, 19110, 21898, 0, 0, 0, 25446, 0, 25555, 0, 0, 25747, 0,
  25826, 0, 25926, 0, 24356, 0, 0, 26210, 0, 0, 24258, 0, 0, 0, 0, 19506, 0, 26898, 0, 26986,
  0, 25930, 0, 15666, 0, 27282, 0, 14290, 0, 27458, 27484, 0, 0, 27666, 0, 0, 15178, 0, 0,
  28038, 0, 0, 0, 0, 19786, 0, 0, 0, 28710, 0, 0, 0, 28998, 0, 0, 0, 0, 29394, 0, 29478, 0, 0,
  0, 0, 0, 17858, 0, 30054, 16646, 30086, 0, 0, 30242, 0, 30342, 0, 0, 0, 30626, 0, 0, 0, 0, 0,
  31110, 27754, 0, 30146, 0, 31298, 0, 0, 31506, 0, 0, 21994, 0, 0, 31890, 0, 0, 0, 0, 0,
  32358, 0, 32466, 0, 0, 0, 0, 24530, 32850, 0, 30471, 30438, 32946, 28330, 32036, 0, 33026, 0,
  0, 24298, 33242, 0, 33314, 0, 33476, 0, 33522, 0, 0, 18826, 0, 0, 0, 0, 34086, 0, 26314, 0,
  0, 0, 0, 21418, 21460, 0, 30834, 0, 0, 0, 34962, 0, 35050, 0, 0, 0, 20074, 0, 30708, 0,
  30630, 0, 0, 35718, 35750, 25362, 0, 35827, 0, 0, 25478, 36006, 20362, 0, 20651, 0, 0, 0,
  36390, 0, 36482, 0, 0, 36683, 0, 0, 0, 0, 0, 0, 0, 0, 37446, 0, 0, 0, 37730, 0, 0, 0, 23655,
  0, 23622, 0, 38210, 0, 0, 0, 38502, 0, 38594, 0, 0, 0, 38886, 0, 38978, 0, 39078, 0, 39174,
  23558, 0, 31974, 0, 0, 39458, 0, 0, 0, 39750, 26534, 0, 24402, 24602, 0, 0, 0, 0, 0, 0, 0,
  29510, 40518, 0, 26402, 0, 40706, 0, 0, 29098, 0, 28418, 0, 23943, 0, 41186, 0, 41286, 0,
  41382, 0, 39842, 0, 41570, 0, 0, 41800, 41670, 0, 0, 0, 0, 42150, 0, 25730, 0, 42338, 0, 0,
  0, 42630, 0, 35810, 0, 0, 42914, 0, 43014, 0, 29540, 0, 0, 43302, 0, 37563, 43402, 26114, 0,
  40002, 0, 0, 43686, 0, 0, 0, 0, 26439, 28772, 28731, 0, 40322, 0, 44258, 0, 0, 44466, 0,
  44546, 0, 44646, 0, 37154, 0, 28802, 0, 27111, 0, 45026, 0, 45122, 0, 45222, 0, 40034, 0, 0,
  0, 45606, 0, 0, 45798, 0, 27938, 0, 0, 27879, 0, 46178, 0, 46324, 0, 0, 0, 33419, 33544, 0,
  0, 46758, 0, 0, 28523, 0, 0, 28455, 0, 47234, 0, 0, 34311, 0, 34278, 0, 0, 0, 47858, 0, 0,
  48019, 48067, 0, 0, 0, 48294, 0, 48403, 0, 0, 0, 48678, 0, 0, 0, 48962, 0, 0, 49192, 49062,
  0, 0, 0, 0, 49546, 0, 49658, 42434, 0, 48578, 0, 0, 49938, 30939, 0, 36978, 0, 50138, 38690,
  0, 50210, 0, 0, 30730, 0, 0, 50598, 50630, 33802, 0, 0, 34098, 50790, 0, 0, 50978, 0, 0,
  31786, 0, 0, 0, 0, 0, 51654, 0, 32258, 0, 33410, 0, 51938, 0, 0, 52134, 0, 52226, 0, 52326,
  0, 52443, 0, 37250, 0, 52660, 0, 0, 0, 40418, 0, 52994, 0, 53140, 0, 0, 0, 0, 53478, 0,
  45698, 0, 0, 53778, 53786, 53282, 28098, 0, 33255, 0, 0, 0, 42050, 0, 0, 0, 54438, 33638, 0,
  54530, 34012, 31844, 0, 50402, 0, 54726, 0, 54843, 0, 36866, 0, 55058, 0, 0, 55202, 0, 55298,
  0, 55442, 0, 0, 51170, 0, 34599, 55730, 0, 55778, 0, 55878, 0, 55995, 0, 40130, 0, 0, 54074,
  56162, 0, 56358, 0, 35906, 0, 50882, 0, 56646, 0, 56763, 0, 43778, 0, 0, 51386, 56930, 0,
  57126, 0, 57218, 0, 57339, 0, 0, 0, 0, 39562, 57722, 0, 39362, 0, 57894, 0, 0, 58098, 40514,
  0, 58178, 0, 58278, 0, 58370, 0, 58474, 0, 0, 37362, 0, 0, 45682, 0, 45602, 0, 0, 0, 0,
  37834, 59354, 28130, 0, 59430, 0, 0, 0, 0, 59826, 59834, 40898, 0, 59910, 0, 60019, 0, 0,
  60210, 0, 45780, 0, 45702, 60394, 0, 60486, 0, 60595, 0, 60691, 0, 60779, 60795, 0, 41762,
  38219, 0, 47530, 60978, 0, 47684, 0, 0, 0, 61363, 0, 56572, 0, 44946, 0, 61650, 0, 61738,
  56275, 0, 56262, 52138, 0, 39666, 0, 62034, 0, 42706, 62131, 0, 42626, 0, 0, 62418, 0, 62515,
  0, 56035, 62603, 0, 56843, 52435, 0, 62795, 62803, 0, 0, 0, 0, 63186, 0, 63270, 0, 63379, 0,
  0, 63558, 40018, 0, 0, 63762, 0, 63846, 0, 0, 0, 0, 64242, 0, 0, 64434, 0, 0, 45972, 0,
  45894, 0, 64828, 0, 64902, 0, 65010, 0, 54883, 0, 56755, 0, 0, 60050, 65394, 0, 52483, 65483,
  0, 0, 55787, 0, 64626, 0, 41674, 0, 46068, 0, 45990, 45522, 0, 44555, 0, 66246, 0, 42059, 0,
  0, 0, 52235, 0, 45284, 0, 45802, 0, 48795, 0, 0, 67114, 0, 48682, 66595, 0, 56934, 67314, 0,
  67402, 67475, 0, 43306, 0, 0, 0, 0, 45226, 0, 0, 56075, 0, 68166, 0, 56459, 0, 43527, 62372,
  63658, 0, 63570, 65348, 0, 66922, 68570, 0, 0, 54923, 55987, 0, 68838, 58790, 0, 0, 0, 47626,
  69146, 0, 0, 44362, 0, 46215, 60106, 0, 46182, 0, 0, 69702, 0, 49066, 0, 69899, 0, 52523, 0,
  62331, 70082, 69669, 0, 46282, 65716, 0, 49044, 0, 48966, 0, 53076, 70482, 23779, 0, 52998,
  45460, 0, 47316, 0, 47238, 0, 55335, 70916, 0, 55302, 45418, 0, 48326, 71046, 55506, 46834,
  47970, 28234, 0, 51755, 0, 71251, 0, 71334, 0, 71443, 61178, 67634, 0, 71522, 71539, 0,
  52614, 68210, 71634, 31474, 48930, 0, 48370, 0, 71810, 71827, 0, 53094, 71922, 0, 72006,
  61286, 47355, 0, 47730, 0, 0, 57091, 0, 55651, 0, 49154, 51851, 0, 72582, 0, 72594, 72678,
  62932, 63014, 0, 51947, 0, 50947, 72866, 0, 55014, 63274, 63316, 0, 73058, 73084, 0, 73158,
  0, 55398, 60490, 0, 73354, 0, 0, 56171, 0, 71346, 73638, 0, 53291, 0, 0, 33611, 66514, 0,
  74018, 0, 0, 58706, 74226, 0, 0, 50026, 58516, 0, 74502, 64372, 64347, 58834, 36586, 68930,
  0, 58036, 0, 0, 0, 74886, 74867, 74690, 0, 74982, 69074, 58642, 69107, 58562, 0, 57650, 0, 0,
  0, 75366, 75347, 75170, 0, 52802, 0, 59764, 0, 75650, 0, 59242, 59315, 68132, 0, 71451,
  75850, 0, 72258, 0, 33091, 0, 0, 51207, 51154, 0, 0, 0, 76518, 51302, 0, 56245, 76610, 0,
  66004, 0, 0, 59474, 76914, 0, 0, 0, 54802, 77195, 0, 54722, 0, 52618, 66388, 0, 77482, 0,
  73682, 77586, 0, 53098, 67156, 0, 70708, 0, 77858, 77867, 0, 67026, 72836, 0, 76234, 78114,
  0, 75954, 53844, 78154, 77090, 0, 0, 30595, 0, 75090, 78438, 0, 75370, 59956, 0, 66434,
  57043, 0, 60298, 0, 76276, 73442, 76578, 0, 60586, 78930, 0, 73170, 0, 62890, 72628, 0,
  61930, 79218, 0, 70282, 0, 72098, 57235, 0, 56722, 0, 56642, 59739, 69668, 0, 57202, 0,
  57122, 0, 79874, 79900, 74044, 0, 68850, 79978, 0, 78442, 80082, 0, 75762, 80170, 0, 57994,
  76564, 0, 57780, 0, 75687, 0, 75654, 0, 74978, 0, 58164, 0, 75540, 0, 75462, 0, 74578, 0,
  74022, 81130, 0, 58599, 81234, 0, 67803, 58836, 0, 69426, 0, 70324, 0, 81610, 0, 70666, 0,
  64580, 0, 65770, 81652, 0, 81990, 0, 74882, 0, 82244, 0, 81418, 60148, 0, 59847, 0, 75442, 0,
  82566, 0, 82662, 0, 60674, 0, 0, 66050, 0, 77061, 0, 61332, 0, 83238, 0, 64518, 0, 60999, 0,
  83526, 0, 83618, 0, 78900, 0, 83810, 0, 83910, 0, 71234, 0, 62786, 0, 84194, 0, 84294, 0,
  72290, 0, 77223, 0, 0, 0, 84774, 0, 62498, 0, 79476, 85012, 0, 85058, 0, 85158, 0, 0, 85350,
  0, 85446, 0, 63783, 85546, 67762, 0, 80946, 64455, 0, 85755, 0, 69506, 0, 79284, 0, 72386, 0,
  65266, 0, 84326, 78996, 0, 84690, 65460, 0, 86402, 65596, 0, 71972, 0, 66567, 0, 86694,
  86698, 0, 86786, 0, 0, 69831, 0, 87074, 87123, 0, 66471, 0, 87266, 0, 77127, 0, 67874, 0,
  66855, 0, 87650, 0, 87750, 0, 67239, 0, 87938, 0, 78242, 0, 67527, 88138, 0, 88226, 0, 67719,
  0, 85618, 88483, 0, 67911, 85412, 0, 69927, 84836, 0, 77895, 88754, 0, 69714, 68583, 85331,
  0, 88898, 0, 73275, 83123, 0, 69159, 89098, 0, 77703, 0, 89282, 0, 89378, 0, 77415, 87908, 0,
  70215, 84755, 0, 89691, 0, 70754, 0, 81314, 0, 70946, 0, 81298, 0, 88595, 90150, 0, 85382,
  90227, 90246, 0, 78567, 81011, 0, 80804, 75636, 0, 88338, 90538, 0, 0, 74631, 0, 78133,
  90835, 0, 72276, 0, 78708, 91018, 0, 82694, 91110, 0, 91206, 0, 80562, 76935, 0, 80370,
  75783, 0, 75111, 0, 75851, 75955, 0, 73479, 0, 83730, 76647, 0, 91122, 86756, 77844, 0,
  86907, 74292, 91978, 0, 78738, 74439, 82931, 0, 79314, 92170, 0, 92294, 0, 81714, 77828, 0,
  76866, 0, 90834, 77555, 0, 90930, 92650, 0, 0, 90642, 77607, 0, 79035, 91667, 0, 79143,
  90707, 0, 80466, 93130, 0, 89194, 85972, 0, 79719, 0, 79686, 0, 83154, 87236, 0, 80842,
  80500, 0, 80103, 0, 80295, 93802, 0, 82187, 82300, 0, 82503, 0, 82470, 0, 81973, 94195, 0,
  94002, 82119, 0, 82086, 0, 91506, 81588, 94474, 0, 82386, 81780, 94570, 0, 82178, 0, 84243,
  91570, 94763, 0, 90722, 88043, 86419, 0, 83819, 0, 84356, 0, 84778, 0, 83346, 90087, 91268,
  0, 90054, 91306, 95378, 0, 91698, 95434, 0, 83242, 95538, 0, 92550, 0, 87170, 89771, 0,
  86978, 89963, 0, 91202, 86891, 89875, 0, 89715, 83506, 96011, 0, 87826, 0, 87746, 85739,
  89683, 0, 88263, 96298, 0, 88230, 93322, 0, 86027, 0, 85450, 0, 87634, 96683, 0, 87554,
  85835, 0, 91076, 0, 84970, 94996, 0, 94098, 94436, 85140, 0, 85062, 93418, 93460, 0, 88902,
  84628, 92802, 0, 89415, 93860, 0, 89382, 84490, 0, 86123, 87955, 0, 86467, 88117, 97634, 0,
  85170, 84711, 97738, 0, 87303, 93380, 0, 87270, 94282, 96340, 0, 86502, 0, 89923, 90418,
  86965, 0, 85930, 89236, 0, 86218, 95092, 0, 87942, 93706, 97396, 0, 89650, 98507, 0, 87507,
  0, 87858, 0, 88180, 96578, 0, 92934, 0, 89331, 98978, 0, 88660, 95202, 0, 91794, 96548, 0,
  98602, 88756, 0, 88998, 0, 98698, 99474, 0, 94178, 92363, 92467, 0, 90663, 99689, 0, 92211,
  93970, 92341, 0, 92450, 0, 92850, 92775, 93107, 0, 99378, 93255, 98084, 0, 98898, 93639,
  95684, 0, 94370, 94667, 99859, 0, 99846, 100330, 0, 96615, 0, 95175, 0, 95559, 0, 98962,
  100715, 0, 96711, 0, 98535, 100906, 0, 98034, 99428, 0, 97906, 0, 98343, 101194, 0, 98247,
  100580, 0, 96999, 100676, 0, 97618, 0, 100979, 99156, 0, 101348, 98868, 0, 100818, 99495, 0,
  100626, 99303, 0, 101523, 101650, 0, 101139, 101746, 0, 100998, 102154, 0, 101770, 101236, 0,
  101858, 101491, 0, 102375, 102473, 0, 102279, 102569]

private theorem run_b24Nine :
    TauCeti.CosetEnumeration.run b24NinePresentation.generatorCount
      (b24NinePresentation.relatorLetters.map (List.map TauCeti.CosetEnumeration.signedLetter))
      [0] b24ParentCodes b24StepCodes = some (1024, 4) := by
  rw [b24NinePresentation_generatorCount, b24NinePresentation_relatorLetters_signed]
  decide +kernel

/-- The group presented by Havas's nine-relator presentation `b24NinePresentation` is finite. -/
theorem finite_b24NinePresentation : Finite b24NinePresentation.Group :=
  TauCeti.GroupPresentation.finite_of_run _ run_b24Nine (by decide)

/-- Coset-enumeration upper bound: `b24NinePresentation.Group` has order at most `2 ^ 12`. -/
theorem natCard_b24NinePresentation_le : Nat.card b24NinePresentation.Group ≤ 2 ^ 12 :=
  (TauCeti.GroupPresentation.natCard_le_of_run _ run_b24Nine (by decide)).trans_eq (by decide)

/-! ### Canonical Surjection and Order Squeeze -/

/-- Canonical homomorphism from Havas's nine-relator presentation `b24NinePresentation.Group`
onto `FreeBurnsideGroup 2 4`, sending generator `i` to `FreeBurnsideGroup.of i`. -/
def b24NineToFreeBurnside : b24NinePresentation.Group →* FreeBurnsideGroup 2 4 :=
  PresentedGroup.toGroup (f := FreeBurnsideGroup.of (m := 2) (n := 4)) fun r hr ↦ by
    rw [b24NinePresentation_relatorSet, mem_b24NineRelators_iff] at hr
    obtain ⟨b, _, rfl⟩ := hr
    rw [map_pow]
    exact FreeBurnsideGroup.pow_eq_one 2 4 _

/-- Unfolding identity for `FreeBurnsideGroup.b24NineToFreeBurnside`. -/
theorem b24NineToFreeBurnside_def :
    b24NineToFreeBurnside =
      PresentedGroup.toGroup (f := FreeBurnsideGroup.of (m := 2) (n := 4)) fun r hr ↦ by
        rw [b24NinePresentation_relatorSet, mem_b24NineRelators_iff] at hr
        obtain ⟨b, _, rfl⟩ := hr
        rw [map_pow]
        exact FreeBurnsideGroup.pow_eq_one 2 4 _ := (rfl)

/-- Evaluating `b24NineToFreeBurnside` on a presentation generator `PresentedGroup.of i` gives
`FreeBurnsideGroup.of i`. -/
@[simp, grind =]
theorem b24NineToFreeBurnside_of (i : Fin 2) :
    b24NineToFreeBurnside (PresentedGroup.of i) = FreeBurnsideGroup.of i :=
  PresentedGroup.toGroup.of _

/-- `FreeBurnsideGroup.b24NineToFreeBurnside` is surjective onto `FreeBurnsideGroup 2 4`. -/
theorem b24NineToFreeBurnside_surjective : Function.Surjective b24NineToFreeBurnside := by
  intro y
  obtain ⟨w, rfl⟩ := FreeBurnsideGroup.mk_surjective 2 4 y
  refine FreeGroup.induction_on w ⟨1, map_one _⟩
    (fun i ↦ ⟨PresentedGroup.of i, by rw [b24NineToFreeBurnside_of, FreeBurnsideGroup.of_def]⟩)
    (fun i _ ↦ ⟨(PresentedGroup.of i)⁻¹,
      by rw [map_inv, b24NineToFreeBurnside_of, FreeBurnsideGroup.of_def, map_inv]⟩)
    (fun _ _ hx hy ↦ by
      obtain ⟨x, hx⟩ := hx
      obtain ⟨y', hy'⟩ := hy
      exact ⟨x * y', by rw [map_mul, hx, hy', map_mul]⟩)

/-- The free Burnside group $B(2, 4)$ is finite. -/
theorem finite_freeBurnsideGroup_two_four : Finite (FreeBurnsideGroup 2 4) :=
  @Finite.of_surjective _ _ finite_b24NinePresentation b24NineToFreeBurnside
    b24NineToFreeBurnside_surjective

/-- Exact order of $B(2, 4)$: `Nat.card (FreeBurnsideGroup 2 4) = 2 ^ 12` (`4096`). -/
theorem natCard_freeBurnsideGroup_two_four : Nat.card (FreeBurnsideGroup 2 4) = 2 ^ 12 := by
  have hfin9 : Finite b24NinePresentation.Group := finite_b24NinePresentation
  have hfinB : Finite (FreeBurnsideGroup 2 4) := finite_freeBurnsideGroup_two_four
  have hlow : 2 ^ 12 ≤ Nat.card (FreeBurnsideGroup 2 4) := by
    rw [← natCard_b24PermModel]
    exact Nat.card_le_card_of_surjective _ b24PermHom_surjective
  have hup : Nat.card (FreeBurnsideGroup 2 4) ≤ 2 ^ 12 :=
    (Nat.card_le_card_of_surjective _ b24NineToFreeBurnside_surjective).trans
      natCard_b24NinePresentation_le
  exact le_antisymm hup hlow

/-- Exact order of Havas's nine-relator group:
`Nat.card b24NinePresentation.Group = 2 ^ 12` (`4096`). -/
theorem natCard_b24NinePresentation : Nat.card b24NinePresentation.Group = 2 ^ 12 := by
  have hfin9 : Finite b24NinePresentation.Group := finite_b24NinePresentation
  have hlow : 2 ^ 12 ≤ Nat.card b24NinePresentation.Group := by
    rw [← natCard_freeBurnsideGroup_two_four]
    exact Nat.card_le_card_of_surjective _ b24NineToFreeBurnside_surjective
  exact le_antisymm natCard_b24NinePresentation_le hlow

/-- `FreeBurnsideGroup.b24NineToFreeBurnside` is a multiplicative isomorphism between
`b24NinePresentation.Group` and `FreeBurnsideGroup 2 4`. -/
noncomputable def b24NinePresentationEquivFreeBurnsideGroup :
    b24NinePresentation.Group ≃* FreeBurnsideGroup 2 4 :=
  MulEquiv.ofBijective b24NineToFreeBurnside
    (@Function.Surjective.bijective_of_nat_card_le _ _ finite_b24NinePresentation
      b24NineToFreeBurnside b24NineToFreeBurnside_surjective
      (by rw [natCard_b24NinePresentation, natCard_freeBurnsideGroup_two_four]))

/-- Applying `b24NinePresentationEquivFreeBurnsideGroup` agrees with `b24NineToFreeBurnside`. -/
@[simp, grind =]
theorem b24NinePresentationEquivFreeBurnsideGroup_apply (x : b24NinePresentation.Group) :
    b24NinePresentationEquivFreeBurnsideGroup x = b24NineToFreeBurnside x := (rfl)

/-- `FreeBurnsideGroup.b24PermHom` is a multiplicative isomorphism between `FreeBurnsideGroup 2 4`
and the degree-56 permutation model `FreeBurnsideGroup.b24PermModel`. -/
noncomputable def freeBurnsideGroupTwoFourEquivB24PermModel :
    FreeBurnsideGroup 2 4 ≃* b24PermModel :=
  MulEquiv.ofBijective b24PermHom
    (@Function.Surjective.bijective_of_nat_card_le _ _ finite_freeBurnsideGroup_two_four
      b24PermHom b24PermHom_surjective
      (by rw [natCard_freeBurnsideGroup_two_four, natCard_b24PermModel]))

/-- Applying `freeBurnsideGroupTwoFourEquivB24PermModel` agrees with `b24PermHom`. -/
@[simp, grind =]
theorem freeBurnsideGroupTwoFourEquivB24PermModel_apply (x : FreeBurnsideGroup 2 4) :
    freeBurnsideGroupTwoFourEquivB24PermModel x = b24PermHom x := (rfl)

/-! ### Headline $B(2, 4)$ 5-Engel Summary and Sharpness -/

/-- The free Burnside group $B(2, 4)$ satisfies the $5$-Engel identity. -/
theorem isNEngel_freeBurnsideGroup_two_four_five : Group.IsNEngel (FreeBurnsideGroup 2 4) 5 :=
  FreeBurnsideGroup.isNEngel_five 2

/-- Combined characterization of $B(2, 4)$: `FreeBurnsideGroup 2 4` is finite of exact order
$2^{12} = 4096$, satisfies the $5$-Engel identity, and does not satisfy the $4$-Engel identity. -/
theorem freeBurnsideGroup_two_four_summary :
    Finite (FreeBurnsideGroup 2 4) ∧
    Nat.card (FreeBurnsideGroup 2 4) = 2 ^ 12 ∧
    Group.IsNEngel (FreeBurnsideGroup 2 4) 5 ∧
    ¬ Group.IsNEngel (FreeBurnsideGroup 2 4) 4 :=
  ⟨finite_freeBurnsideGroup_two_four, natCard_freeBurnsideGroup_two_four,
    isNEngel_freeBurnsideGroup_two_four_five, not_isNEngel_freeBurnsideGroup_two_four_four⟩

end FreeBurnsideGroup

end Papers.arxiv_2401_13859

end
