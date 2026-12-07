module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pang Ern, "Finding Squares in a
   Product of Squares", arXiv:2411.00012, https://arxiv.org/abs/2411.00012. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00012.PrimeWitnessSmall

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime

/-!
# Restricted Prime-Sum Lower Bound and Non-Squareness for $n \ge 28663$

Formalization in Lean 4 under standard Lean axioms of the explicit prime-sum lower bound for
$n \ge 28663$ and the resulting non-squareness of $P_n = \prod_{k=1}^n (k^2 + 1)$ for all
$n \ge 28663$, bridging the asymptotic bound of Thang Pang Ern,
*Finding Squares in a Product involving Squares*, `arXiv:2411.00012v2`
(`main.tex`), to finite interval elimination.

## Main declarations

- `Papers.«arxiv-2411.00012».fifty_five_div_ten_lt_sumLogDivPredNotModFourOne_of_ge_28663`:
  $\frac{55}{10} < \sum_{p \le n,\, p \not\equiv 1 \pmod 4} \frac{\log p}{p - 1}$ for
  $n \ge 28663$.
- `Papers.«arxiv-2411.00012».not_isSquare_sqPlusOneProd_of_ge_28663`:
  $P_n$ is not a square for any $n \ge 28663$.

## Source correspondence

Extends the computational bound of `main.tex` (`lines 452–457`)
to the explicit threshold $n = 28663$ where the explicit upper bound
`Papers.«arxiv-2411.00012».sumLogDivPredNotModFourOne_lt_of_isSquare_of_ge` applies.
-/

namespace Papers.arxiv_2411_00012

@[expose] public section

private def witnessChunk28663_0 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (2, 16))
  (BinTree.node (BinTree.leaf (3, 25)) (BinTree.leaf (7, 44)))) (BinTree.node (BinTree.node (
  BinTree.leaf (11, 55)) (BinTree.leaf (19, 67))) (BinTree.node (BinTree.leaf (23, 72)) (
  BinTree.leaf (31, 79))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (43, 86))
  (BinTree.leaf (47, 88))) (BinTree.node (BinTree.leaf (59, 94)) (BinTree.leaf (67, 97)))) (
  BinTree.node (BinTree.node (BinTree.leaf (71, 98)) (BinTree.leaf (79, 100))) (BinTree.node (
  BinTree.leaf (83, 102)) (BinTree.leaf (103, 106)))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (107, 107)) (BinTree.node (BinTree.leaf (127, 111)) (
  BinTree.leaf (131, 112)))) (BinTree.node (BinTree.node (BinTree.leaf (139, 113)) (
  BinTree.leaf (151, 115))) (BinTree.node (BinTree.leaf (163, 117)) (BinTree.leaf (167, 118))
  ))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (179, 119)) (BinTree.leaf (191,
  121))) (BinTree.node (BinTree.leaf (199, 122)) (BinTree.leaf (211, 123)))) (BinTree.node (
  BinTree.node (BinTree.leaf (223, 124)) (BinTree.leaf (227, 125))) (BinTree.node (
  BinTree.leaf (239, 126)) (BinTree.leaf (251, 127))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (263, 128)) (BinTree.node (BinTree.leaf (271, 129)
  ) (BinTree.leaf (283, 130)))) (BinTree.node (BinTree.node (BinTree.leaf (307, 132)) (
  BinTree.leaf (311, 132))) (BinTree.node (BinTree.leaf (331, 133)) (BinTree.leaf (347, 135))
  ))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (359, 135)) (BinTree.leaf (367,
  136))) (BinTree.node (BinTree.leaf (379, 137)) (BinTree.leaf (383, 137)))) (BinTree.node (
  BinTree.node (BinTree.leaf (419, 139)) (BinTree.leaf (431, 140))) (BinTree.node (
  BinTree.leaf (439, 140)) (BinTree.leaf (443, 140)))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (463, 141)) (BinTree.node (BinTree.leaf (467, 141)) (
  BinTree.leaf (479, 142)))) (BinTree.node (BinTree.node (BinTree.leaf (487, 142)) (
  BinTree.leaf (491, 143))) (BinTree.node (BinTree.leaf (499, 143)) (BinTree.leaf (503, 143))
  ))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (523, 144)) (BinTree.leaf (547,
  145))) (BinTree.node (BinTree.leaf (563, 146)) (BinTree.leaf (571, 146)))) (BinTree.node (
  BinTree.node (BinTree.leaf (587, 147)) (BinTree.leaf (599, 147))) (BinTree.node (
  BinTree.leaf (607, 147)) (BinTree.leaf (619, 148)))))))

private lemma witnessChunk28663_0_prime :
    witnessChunk28663_0.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_0]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_0_pow :
    witnessChunk28663_0.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_0]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_1 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (631, 148
  )) (BinTree.node (BinTree.leaf (643, 149)) (BinTree.leaf (647, 149)))) (BinTree.node (
  BinTree.node (BinTree.leaf (659, 149)) (BinTree.leaf (683, 150))) (BinTree.node (
  BinTree.leaf (691, 150)) (BinTree.leaf (719, 151))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (727, 152)) (BinTree.leaf (739, 152))) (BinTree.node (
  BinTree.leaf (743, 152)) (BinTree.leaf (751, 152)))) (BinTree.node (BinTree.node (
  BinTree.leaf (787, 153)) (BinTree.leaf (811, 154))) (BinTree.node (BinTree.leaf (823, 154))
  (BinTree.leaf (827, 155)))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (839,
  155)) (BinTree.node (BinTree.leaf (859, 155)) (BinTree.leaf (863, 156)))) (BinTree.node (
  BinTree.node (BinTree.leaf (883, 156)) (BinTree.leaf (887, 156))) (BinTree.node (
  BinTree.leaf (907, 157)) (BinTree.leaf (911, 157))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (919, 157)) (BinTree.leaf (947, 158))) (BinTree.node (
  BinTree.leaf (967, 158)) (BinTree.leaf (971, 158)))) (BinTree.node (BinTree.node (
  BinTree.leaf (983, 159)) (BinTree.leaf (991, 159))) (BinTree.node (BinTree.leaf (1019, 159)
  ) (BinTree.leaf (1031, 160))))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.node (
  BinTree.leaf (1039, 160)) (BinTree.node (BinTree.leaf (1051, 160)) (BinTree.leaf (1063, 160
  )))) (BinTree.node (BinTree.node (BinTree.leaf (1087, 161)) (BinTree.leaf (1091, 161))) (
  BinTree.node (BinTree.leaf (1103, 161)) (BinTree.leaf (1123, 162))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (1151, 162)) (BinTree.leaf (1163, 162))) (
  BinTree.node (BinTree.leaf (1171, 163)) (BinTree.leaf (1187, 163)))) (BinTree.node (
  BinTree.node (BinTree.leaf (1223, 164)) (BinTree.leaf (1231, 164))) (BinTree.node (
  BinTree.leaf (1259, 164)) (BinTree.leaf (1279, 165)))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (1283, 165)) (BinTree.node (BinTree.leaf (1291, 165)) (
  BinTree.leaf (1303, 165)))) (BinTree.node (BinTree.node (BinTree.leaf (1307, 165)) (
  BinTree.leaf (1319, 165))) (BinTree.node (BinTree.leaf (1327, 165)) (BinTree.leaf (1367, 166
  ))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (1399, 167)) (BinTree.leaf (
  1423, 167))) (BinTree.node (BinTree.leaf (1427, 167)) (BinTree.leaf (1439, 167)))) (
  BinTree.node (BinTree.node (BinTree.leaf (1447, 167)) (BinTree.leaf (1451, 168))) (
  BinTree.node (BinTree.leaf (1459, 168)) (BinTree.leaf (1471, 168)))))))

private lemma witnessChunk28663_1_prime :
    witnessChunk28663_1.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_1]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_1_pow :
    witnessChunk28663_1.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_1]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_2 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (1483,
  168)) (BinTree.node (BinTree.leaf (1487, 168)) (BinTree.leaf (1499, 168)))) (BinTree.node (
  BinTree.node (BinTree.leaf (1511, 168)) (BinTree.leaf (1523, 169))) (BinTree.node (
  BinTree.leaf (1531, 169)) (BinTree.leaf (1543, 169))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (1559, 169)) (BinTree.leaf (1567, 169))) (BinTree.node (
  BinTree.leaf (1571, 169)) (BinTree.leaf (1579, 169)))) (BinTree.node (BinTree.node (
  BinTree.leaf (1583, 170)) (BinTree.leaf (1607, 170))) (BinTree.node (BinTree.leaf (1619, 170
  )) (BinTree.leaf (1627, 170)))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (
  1663, 171)) (BinTree.node (BinTree.leaf (1667, 171)) (BinTree.leaf (1699, 171)))) (
  BinTree.node (BinTree.node (BinTree.leaf (1723, 172)) (BinTree.leaf (1747, 172))) (
  BinTree.node (BinTree.leaf (1759, 172)) (BinTree.leaf (1783, 172))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (1787, 172)) (BinTree.leaf (1811, 173))) (
  BinTree.node (BinTree.leaf (1823, 173)) (BinTree.leaf (1831, 173)))) (BinTree.node (
  BinTree.node (BinTree.leaf (1847, 173)) (BinTree.leaf (1867, 173))) (BinTree.node (
  BinTree.leaf (1871, 173)) (BinTree.leaf (1879, 174))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (1907, 174)) (BinTree.node (BinTree.leaf (1931, 174
  )) (BinTree.leaf (1951, 174)))) (BinTree.node (BinTree.node (BinTree.leaf (1979, 175)) (
  BinTree.leaf (1987, 175))) (BinTree.node (BinTree.leaf (1999, 175)) (BinTree.leaf (2003, 175
  ))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (2011, 175)) (BinTree.leaf (
  2027, 175))) (BinTree.node (BinTree.leaf (2039, 175)) (BinTree.leaf (2063, 176)))) (
  BinTree.node (BinTree.node (BinTree.leaf (2083, 176)) (BinTree.leaf (2087, 176))) (
  BinTree.node (BinTree.leaf (2099, 176)) (BinTree.leaf (2111, 176)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (2131, 176)) (BinTree.node (BinTree.leaf (2143, 177
  )) (BinTree.leaf (2179, 177)))) (BinTree.node (BinTree.node (BinTree.leaf (2203, 177)) (
  BinTree.leaf (2207, 177))) (BinTree.node (BinTree.leaf (2239, 178)) (BinTree.leaf (2243, 178
  ))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (2251, 178)) (BinTree.leaf (
  2267, 178))) (BinTree.node (BinTree.leaf (2287, 178)) (BinTree.leaf (2311, 178)))) (
  BinTree.node (BinTree.node (BinTree.leaf (2339, 179)) (BinTree.leaf (2347, 179))) (
  BinTree.node (BinTree.leaf (2351, 179)) (BinTree.leaf (2371, 179)))))))

private lemma witnessChunk28663_2_prime :
    witnessChunk28663_2.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_2]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_2_pow :
    witnessChunk28663_2.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_2]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_3 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (2383,
  179)) (BinTree.node (BinTree.leaf (2399, 179)) (BinTree.leaf (2411, 179)))) (BinTree.node (
  BinTree.node (BinTree.leaf (2423, 179)) (BinTree.leaf (2447, 180))) (BinTree.node (
  BinTree.leaf (2459, 180)) (BinTree.leaf (2467, 180))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (2503, 180)) (BinTree.leaf (2531, 180))) (BinTree.node (
  BinTree.leaf (2539, 180)) (BinTree.leaf (2543, 180)))) (BinTree.node (BinTree.node (
  BinTree.leaf (2551, 181)) (BinTree.leaf (2579, 181))) (BinTree.node (BinTree.leaf (2591, 181
  )) (BinTree.leaf (2647, 181)))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (
  2659, 182)) (BinTree.node (BinTree.leaf (2663, 182)) (BinTree.leaf (2671, 182)))) (
  BinTree.node (BinTree.node (BinTree.leaf (2683, 182)) (BinTree.leaf (2687, 182))) (
  BinTree.node (BinTree.leaf (2699, 182)) (BinTree.leaf (2707, 182))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (2711, 182)) (BinTree.leaf (2719, 182))) (
  BinTree.node (BinTree.leaf (2731, 182)) (BinTree.leaf (2767, 182)))) (BinTree.node (
  BinTree.node (BinTree.leaf (2791, 183)) (BinTree.leaf (2803, 183))) (BinTree.node (
  BinTree.leaf (2819, 183)) (BinTree.leaf (2843, 183))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (2851, 183)) (BinTree.node (BinTree.leaf (2879, 183
  )) (BinTree.leaf (2887, 183)))) (BinTree.node (BinTree.node (BinTree.leaf (2903, 184)) (
  BinTree.leaf (2927, 184))) (BinTree.node (BinTree.leaf (2939, 184)) (BinTree.leaf (2963, 184
  ))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (2971, 184)) (BinTree.leaf (
  2999, 184))) (BinTree.node (BinTree.leaf (3011, 184)) (BinTree.leaf (3019, 184)))) (
  BinTree.node (BinTree.node (BinTree.leaf (3023, 184)) (BinTree.leaf (3067, 185))) (
  BinTree.node (BinTree.leaf (3079, 185)) (BinTree.leaf (3083, 185)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (3119, 185)) (BinTree.node (BinTree.leaf (3163, 186
  )) (BinTree.leaf (3167, 186)))) (BinTree.node (BinTree.node (BinTree.leaf (3187, 186)) (
  BinTree.leaf (3191, 186))) (BinTree.node (BinTree.leaf (3203, 186)) (BinTree.leaf (3251, 186
  ))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (3259, 186)) (BinTree.leaf (
  3271, 186))) (BinTree.node (BinTree.leaf (3299, 187)) (BinTree.leaf (3307, 187)))) (
  BinTree.node (BinTree.node (BinTree.leaf (3319, 187)) (BinTree.leaf (3323, 187))) (
  BinTree.node (BinTree.leaf (3331, 187)) (BinTree.leaf (3343, 187)))))))

private lemma witnessChunk28663_3_prime :
    witnessChunk28663_3.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_3]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_3_pow :
    witnessChunk28663_3.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_3]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_4 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (3347,
  187)) (BinTree.node (BinTree.leaf (3359, 187)) (BinTree.leaf (3371, 187)))) (BinTree.node (
  BinTree.node (BinTree.leaf (3391, 187)) (BinTree.leaf (3407, 187))) (BinTree.node (
  BinTree.leaf (3463, 188)) (BinTree.leaf (3467, 188))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (3491, 188)) (BinTree.leaf (3499, 188))) (BinTree.node (
  BinTree.leaf (3511, 188)) (BinTree.leaf (3527, 188)))) (BinTree.node (BinTree.node (
  BinTree.leaf (3539, 188)) (BinTree.leaf (3547, 188))) (BinTree.node (BinTree.leaf (3559, 188
  )) (BinTree.leaf (3571, 188)))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (
  3583, 188)) (BinTree.node (BinTree.leaf (3607, 189)) (BinTree.leaf (3623, 189)))) (
  BinTree.node (BinTree.node (BinTree.leaf (3631, 189)) (BinTree.leaf (3643, 189))) (
  BinTree.node (BinTree.leaf (3659, 189)) (BinTree.leaf (3671, 189))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (3691, 189)) (BinTree.leaf (3719, 189))) (
  BinTree.node (BinTree.leaf (3727, 189)) (BinTree.leaf (3739, 189)))) (BinTree.node (
  BinTree.node (BinTree.leaf (3767, 190)) (BinTree.leaf (3779, 190))) (BinTree.node (
  BinTree.leaf (3803, 190)) (BinTree.leaf (3823, 190))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (3847, 190)) (BinTree.node (BinTree.leaf (3851, 190
  )) (BinTree.leaf (3863, 190)))) (BinTree.node (BinTree.node (BinTree.leaf (3907, 190)) (
  BinTree.leaf (3911, 190))) (BinTree.node (BinTree.leaf (3919, 190)) (BinTree.leaf (3923, 191
  ))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (3931, 191)) (BinTree.leaf (
  3943, 191))) (BinTree.node (BinTree.leaf (3947, 191)) (BinTree.leaf (3967, 191)))) (
  BinTree.node (BinTree.node (BinTree.leaf (4003, 191)) (BinTree.leaf (4007, 191))) (
  BinTree.node (BinTree.leaf (4019, 191)) (BinTree.leaf (4027, 191)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (4051, 191)) (BinTree.node (BinTree.leaf (4079, 191
  )) (BinTree.leaf (4091, 191)))) (BinTree.node (BinTree.node (BinTree.leaf (4099, 192)) (
  BinTree.leaf (4111, 192))) (BinTree.node (BinTree.leaf (4127, 192)) (BinTree.leaf (4139, 192
  ))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (4159, 192)) (BinTree.leaf (
  4211, 192))) (BinTree.node (BinTree.leaf (4219, 192)) (BinTree.leaf (4231, 192)))) (
  BinTree.node (BinTree.node (BinTree.leaf (4243, 192)) (BinTree.leaf (4259, 192))) (
  BinTree.node (BinTree.leaf (4271, 192)) (BinTree.leaf (4283, 193)))))))

private lemma witnessChunk28663_4_prime :
    witnessChunk28663_4.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_4]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_4_pow :
    witnessChunk28663_4.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_4]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_5 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (4327,
  193)) (BinTree.node (BinTree.leaf (4339, 193)) (BinTree.leaf (4363, 193)))) (BinTree.node (
  BinTree.node (BinTree.leaf (4391, 193)) (BinTree.leaf (4423, 193))) (BinTree.node (
  BinTree.leaf (4447, 193)) (BinTree.leaf (4451, 193))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (4463, 193)) (BinTree.leaf (4483, 194))) (BinTree.node (
  BinTree.leaf (4507, 194)) (BinTree.leaf (4519, 194)))) (BinTree.node (BinTree.node (
  BinTree.leaf (4523, 194)) (BinTree.leaf (4547, 194))) (BinTree.node (BinTree.leaf (4567, 194
  )) (BinTree.leaf (4583, 194)))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (
  4591, 194)) (BinTree.node (BinTree.leaf (4603, 194)) (BinTree.leaf (4639, 194)))) (
  BinTree.node (BinTree.node (BinTree.leaf (4643, 194)) (BinTree.leaf (4651, 194))) (
  BinTree.node (BinTree.leaf (4663, 194)) (BinTree.leaf (4679, 195))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (4691, 195)) (BinTree.leaf (4703, 195))) (
  BinTree.node (BinTree.leaf (4723, 195)) (BinTree.leaf (4751, 195)))) (BinTree.node (
  BinTree.node (BinTree.leaf (4759, 195)) (BinTree.leaf (4783, 195))) (BinTree.node (
  BinTree.leaf (4787, 195)) (BinTree.leaf (4799, 195))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (4831, 195)) (BinTree.node (BinTree.leaf (4871, 196
  )) (BinTree.leaf (4903, 196)))) (BinTree.node (BinTree.node (BinTree.leaf (4919, 196)) (
  BinTree.leaf (4931, 196))) (BinTree.node (BinTree.leaf (4943, 196)) (BinTree.leaf (4951, 196
  ))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (4967, 196)) (BinTree.leaf (
  4987, 196))) (BinTree.node (BinTree.leaf (4999, 196)) (BinTree.leaf (5003, 196)))) (
  BinTree.node (BinTree.node (BinTree.leaf (5011, 196)) (BinTree.leaf (5023, 196))) (
  BinTree.node (BinTree.leaf (5039, 196)) (BinTree.leaf (5051, 196)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (5059, 196)) (BinTree.node (BinTree.leaf (5087, 197
  )) (BinTree.leaf (5099, 197)))) (BinTree.node (BinTree.node (BinTree.leaf (5107, 197)) (
  BinTree.leaf (5119, 197))) (BinTree.node (BinTree.leaf (5147, 197)) (BinTree.leaf (5167, 197
  ))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (5171, 197)) (BinTree.leaf (
  5179, 197))) (BinTree.node (BinTree.leaf (5227, 197)) (BinTree.leaf (5231, 197)))) (
  BinTree.node (BinTree.node (BinTree.leaf (5279, 197)) (BinTree.leaf (5303, 197))) (
  BinTree.node (BinTree.leaf (5323, 198)) (BinTree.leaf (5347, 198)))))))

private lemma witnessChunk28663_5_prime :
    witnessChunk28663_5.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_5]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_5_pow :
    witnessChunk28663_5.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_5]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_6 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (5351,
  198)) (BinTree.node (BinTree.leaf (5387, 198)) (BinTree.leaf (5399, 198)))) (BinTree.node (
  BinTree.node (BinTree.leaf (5407, 198)) (BinTree.leaf (5419, 198))) (BinTree.node (
  BinTree.leaf (5431, 198)) (BinTree.leaf (5443, 198))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (5471, 198)) (BinTree.leaf (5479, 198))) (BinTree.node (
  BinTree.leaf (5483, 198)) (BinTree.leaf (5503, 198)))) (BinTree.node (BinTree.node (
  BinTree.leaf (5507, 198)) (BinTree.leaf (5519, 198))) (BinTree.node (BinTree.leaf (5527, 198
  )) (BinTree.leaf (5531, 198)))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (
  5563, 199)) (BinTree.node (BinTree.leaf (5591, 199)) (BinTree.leaf (5623, 199)))) (
  BinTree.node (BinTree.node (BinTree.leaf (5639, 199)) (BinTree.leaf (5647, 199))) (
  BinTree.node (BinTree.leaf (5651, 199)) (BinTree.leaf (5659, 199))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (5683, 199)) (BinTree.leaf (5711, 199))) (
  BinTree.node (BinTree.leaf (5743, 199)) (BinTree.leaf (5779, 199)))) (BinTree.node (
  BinTree.node (BinTree.leaf (5783, 199)) (BinTree.leaf (5791, 199))) (BinTree.node (
  BinTree.leaf (5807, 200)) (BinTree.leaf (5827, 200))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (5839, 200)) (BinTree.node (BinTree.leaf (5843, 200
  )) (BinTree.leaf (5851, 200)))) (BinTree.node (BinTree.node (BinTree.leaf (5867, 200)) (
  BinTree.leaf (5879, 200))) (BinTree.node (BinTree.leaf (5903, 200)) (BinTree.leaf (5923, 200
  ))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (5927, 200)) (BinTree.leaf (
  5939, 200))) (BinTree.node (BinTree.leaf (5987, 200)) (BinTree.leaf (6007, 200)))) (
  BinTree.node (BinTree.node (BinTree.leaf (6011, 200)) (BinTree.leaf (6043, 200))) (
  BinTree.node (BinTree.leaf (6047, 200)) (BinTree.leaf (6067, 201)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (6079, 201)) (BinTree.node (BinTree.leaf (6091, 201
  )) (BinTree.leaf (6131, 201)))) (BinTree.node (BinTree.node (BinTree.leaf (6143, 201)) (
  BinTree.leaf (6151, 201))) (BinTree.node (BinTree.leaf (6163, 201)) (BinTree.leaf (6199, 201
  ))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (6203, 201)) (BinTree.leaf (
  6211, 201))) (BinTree.node (BinTree.leaf (6247, 201)) (BinTree.leaf (6263, 201)))) (
  BinTree.node (BinTree.node (BinTree.leaf (6271, 201)) (BinTree.leaf (6287, 201))) (
  BinTree.node (BinTree.leaf (6299, 201)) (BinTree.leaf (6311, 201)))))))

private lemma witnessChunk28663_6_prime :
    witnessChunk28663_6.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_6]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_6_pow :
    witnessChunk28663_6.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_6]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_7 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (6323,
  202)) (BinTree.node (BinTree.leaf (6343, 202)) (BinTree.leaf (6359, 202)))) (BinTree.node (
  BinTree.node (BinTree.leaf (6367, 202)) (BinTree.leaf (6379, 202))) (BinTree.node (
  BinTree.leaf (6427, 202)) (BinTree.leaf (6451, 202))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (6491, 202)) (BinTree.leaf (6547, 202))) (BinTree.node (
  BinTree.leaf (6551, 202)) (BinTree.leaf (6563, 202)))) (BinTree.node (BinTree.node (
  BinTree.leaf (6571, 202)) (BinTree.leaf (6599, 203))) (BinTree.node (BinTree.leaf (6607, 203
  )) (BinTree.leaf (6619, 203)))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (
  6659, 203)) (BinTree.node (BinTree.leaf (6679, 203)) (BinTree.leaf (6691, 203)))) (
  BinTree.node (BinTree.node (BinTree.leaf (6703, 203)) (BinTree.leaf (6719, 203))) (
  BinTree.node (BinTree.leaf (6763, 203)) (BinTree.leaf (6779, 203))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (6791, 203)) (BinTree.leaf (6803, 203))) (
  BinTree.node (BinTree.leaf (6823, 203)) (BinTree.leaf (6827, 203)))) (BinTree.node (
  BinTree.node (BinTree.leaf (6863, 203)) (BinTree.leaf (6871, 203))) (BinTree.node (
  BinTree.leaf (6883, 203)) (BinTree.leaf (6899, 204))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (6907, 204)) (BinTree.node (BinTree.leaf (6911, 204
  )) (BinTree.leaf (6947, 204)))) (BinTree.node (BinTree.node (BinTree.leaf (6959, 204)) (
  BinTree.leaf (6967, 204))) (BinTree.node (BinTree.leaf (6971, 204)) (BinTree.leaf (6983, 204
  ))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (6991, 204)) (BinTree.leaf (
  7019, 204))) (BinTree.node (BinTree.leaf (7027, 204)) (BinTree.leaf (7039, 204)))) (
  BinTree.node (BinTree.node (BinTree.leaf (7043, 204)) (BinTree.leaf (7079, 204))) (
  BinTree.node (BinTree.leaf (7103, 204)) (BinTree.leaf (7127, 204)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (7151, 204)) (BinTree.node (BinTree.leaf (7159, 204
  )) (BinTree.leaf (7187, 204)))) (BinTree.node (BinTree.node (BinTree.leaf (7207, 205)) (
  BinTree.leaf (7211, 205))) (BinTree.node (BinTree.leaf (7219, 205)) (BinTree.leaf (7243, 205
  ))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (7247, 205)) (BinTree.leaf (
  7283, 205))) (BinTree.node (BinTree.leaf (7307, 205)) (BinTree.leaf (7331, 205)))) (
  BinTree.node (BinTree.node (BinTree.leaf (7351, 205)) (BinTree.leaf (7411, 205))) (
  BinTree.node (BinTree.leaf (7451, 205)) (BinTree.leaf (7459, 205)))))))

private lemma witnessChunk28663_7_prime :
    witnessChunk28663_7.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_7]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_7_pow :
    witnessChunk28663_7.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_7]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_8 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (7487,
  205)) (BinTree.node (BinTree.leaf (7499, 205)) (BinTree.leaf (7507, 205)))) (BinTree.node (
  BinTree.node (BinTree.leaf (7523, 206)) (BinTree.leaf (7547, 206))) (BinTree.node (
  BinTree.leaf (7559, 206)) (BinTree.leaf (7583, 206))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (7591, 206)) (BinTree.leaf (7603, 206))) (BinTree.node (
  BinTree.leaf (7607, 206)) (BinTree.leaf (7639, 206)))) (BinTree.node (BinTree.node (
  BinTree.leaf (7643, 206)) (BinTree.leaf (7687, 206))) (BinTree.node (BinTree.leaf (7691, 206
  )) (BinTree.leaf (7699, 206)))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (
  7703, 206)) (BinTree.node (BinTree.leaf (7723, 206)) (BinTree.leaf (7727, 206)))) (
  BinTree.node (BinTree.node (BinTree.leaf (7759, 206)) (BinTree.leaf (7823, 206))) (
  BinTree.node (BinTree.leaf (7867, 207)) (BinTree.leaf (7879, 207))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (7883, 207)) (BinTree.leaf (7907, 207))) (
  BinTree.node (BinTree.leaf (7919, 207)) (BinTree.leaf (7927, 207)))) (BinTree.node (
  BinTree.node (BinTree.leaf (7951, 207)) (BinTree.leaf (7963, 207))) (BinTree.node (
  BinTree.leaf (8011, 207)) (BinTree.leaf (8039, 207))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (8059, 207)) (BinTree.node (BinTree.leaf (8087, 207
  )) (BinTree.leaf (8111, 207)))) (BinTree.node (BinTree.node (BinTree.leaf (8123, 207)) (
  BinTree.leaf (8147, 207))) (BinTree.node (BinTree.leaf (8167, 207)) (BinTree.leaf (8171, 207
  ))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (8179, 207)) (BinTree.leaf (
  8191, 207))) (BinTree.node (BinTree.leaf (8219, 208)) (BinTree.leaf (8231, 208)))) (
  BinTree.node (BinTree.node (BinTree.leaf (8243, 208)) (BinTree.leaf (8263, 208))) (
  BinTree.node (BinTree.leaf (8287, 208)) (BinTree.leaf (8291, 208)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (8311, 208)) (BinTree.node (BinTree.leaf (8363, 208
  )) (BinTree.leaf (8387, 208)))) (BinTree.node (BinTree.node (BinTree.leaf (8419, 208)) (
  BinTree.leaf (8423, 208))) (BinTree.node (BinTree.leaf (8431, 208)) (BinTree.leaf (8443, 208
  ))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (8447, 208)) (BinTree.leaf (
  8467, 208))) (BinTree.node (BinTree.leaf (8527, 208)) (BinTree.leaf (8539, 208)))) (
  BinTree.node (BinTree.node (BinTree.leaf (8543, 208)) (BinTree.leaf (8563, 209))) (
  BinTree.node (BinTree.leaf (8599, 209)) (BinTree.leaf (8623, 209)))))))

private lemma witnessChunk28663_8_prime :
    witnessChunk28663_8.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_8]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_8_pow :
    witnessChunk28663_8.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_8]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_9 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (8627,
  209)) (BinTree.node (BinTree.leaf (8647, 209)) (BinTree.leaf (8663, 209)))) (BinTree.node (
  BinTree.node (BinTree.leaf (8699, 209)) (BinTree.leaf (8707, 209))) (BinTree.node (
  BinTree.leaf (8719, 209)) (BinTree.leaf (8731, 209))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (8747, 209)) (BinTree.leaf (8779, 209))) (BinTree.node (
  BinTree.leaf (8783, 209)) (BinTree.leaf (8803, 209)))) (BinTree.node (BinTree.node (
  BinTree.leaf (8807, 209)) (BinTree.leaf (8819, 209))) (BinTree.node (BinTree.leaf (8831, 209
  )) (BinTree.leaf (8839, 209)))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (
  8863, 209)) (BinTree.node (BinTree.leaf (8867, 209)) (BinTree.leaf (8887, 209)))) (
  BinTree.node (BinTree.node (BinTree.leaf (8923, 209)) (BinTree.leaf (8951, 210))) (
  BinTree.node (BinTree.leaf (8963, 210)) (BinTree.leaf (8971, 210))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (8999, 210)) (BinTree.leaf (9007, 210))) (
  BinTree.node (BinTree.leaf (9011, 210)) (BinTree.leaf (9043, 210)))) (BinTree.node (
  BinTree.node (BinTree.leaf (9059, 210)) (BinTree.leaf (9067, 210))) (BinTree.node (
  BinTree.leaf (9091, 210)) (BinTree.leaf (9103, 210))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (9127, 210)) (BinTree.node (BinTree.leaf (9151, 210
  )) (BinTree.leaf (9187, 210)))) (BinTree.node (BinTree.node (BinTree.leaf (9199, 210)) (
  BinTree.leaf (9203, 210))) (BinTree.node (BinTree.leaf (9227, 210)) (BinTree.leaf (9239, 210
  ))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (9283, 210)) (BinTree.leaf (
  9311, 210))) (BinTree.node (BinTree.leaf (9319, 210)) (BinTree.leaf (9323, 210)))) (
  BinTree.node (BinTree.node (BinTree.leaf (9343, 211)) (BinTree.leaf (9371, 211))) (
  BinTree.node (BinTree.leaf (9391, 211)) (BinTree.leaf (9403, 211)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (9419, 211)) (BinTree.node (BinTree.leaf (9431, 211
  )) (BinTree.leaf (9439, 211)))) (BinTree.node (BinTree.node (BinTree.leaf (9463, 211)) (
  BinTree.leaf (9467, 211))) (BinTree.node (BinTree.leaf (9479, 211)) (BinTree.leaf (9491, 211
  ))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (9511, 211)) (BinTree.leaf (
  9539, 211))) (BinTree.node (BinTree.leaf (9547, 211)) (BinTree.leaf (9551, 211)))) (
  BinTree.node (BinTree.node (BinTree.leaf (9587, 211)) (BinTree.leaf (9619, 211))) (
  BinTree.node (BinTree.leaf (9623, 211)) (BinTree.leaf (9631, 211)))))))

private lemma witnessChunk28663_9_prime :
    witnessChunk28663_9.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_9]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_9_pow :
    witnessChunk28663_9.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_9]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_10 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (9643,
  211)) (BinTree.node (BinTree.leaf (9679, 211)) (BinTree.leaf (9719, 211)))) (BinTree.node (
  BinTree.node (BinTree.leaf (9739, 211)) (BinTree.leaf (9743, 212))) (BinTree.node (
  BinTree.leaf (9767, 212)) (BinTree.leaf (9787, 212))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (9791, 212)) (BinTree.leaf (9803, 212))) (BinTree.node (
  BinTree.leaf (9811, 212)) (BinTree.leaf (9839, 212)))) (BinTree.node (BinTree.node (
  BinTree.leaf (9851, 212)) (BinTree.leaf (9859, 212))) (BinTree.node (BinTree.leaf (9871, 212
  )) (BinTree.leaf (9883, 212)))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (
  9887, 212)) (BinTree.node (BinTree.leaf (9907, 212)) (BinTree.leaf (9923, 212)))) (
  BinTree.node (BinTree.node (BinTree.leaf (9931, 212)) (BinTree.leaf (9967, 212))) (
  BinTree.node (BinTree.leaf (10007, 212)) (BinTree.leaf (10039, 212))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (10067, 212)) (BinTree.leaf (10079, 212))) (
  BinTree.node (BinTree.leaf (10091, 212)) (BinTree.leaf (10099, 212)))) (BinTree.node (
  BinTree.node (BinTree.leaf (10103, 212)) (BinTree.leaf (10111, 212))) (BinTree.node (
  BinTree.leaf (10139, 212)) (BinTree.leaf (10151, 212))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (10159, 212)) (BinTree.node (BinTree.leaf (10163,
  212)) (BinTree.leaf (10211, 213)))) (BinTree.node (BinTree.node (BinTree.leaf (10223, 213))
  (BinTree.leaf (10243, 213))) (BinTree.node (BinTree.leaf (10247, 213)) (BinTree.leaf (
  10259, 213))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (10267, 213)) (
  BinTree.leaf (10271, 213))) (BinTree.node (BinTree.leaf (10303, 213)) (BinTree.leaf (10331,
  213)))) (BinTree.node (BinTree.node (BinTree.leaf (10343, 213)) (BinTree.leaf (10391, 213))
  ) (BinTree.node (BinTree.leaf (10399, 213)) (BinTree.leaf (10427, 213)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (10459, 213)) (BinTree.node (BinTree.leaf (10463,
  213)) (BinTree.leaf (10487, 213)))) (BinTree.node (BinTree.node (BinTree.leaf (10499, 213))
  (BinTree.leaf (10531, 213))) (BinTree.node (BinTree.leaf (10559, 213)) (BinTree.leaf (
  10567, 213))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (10607, 213)) (
  BinTree.leaf (10627, 214))) (BinTree.node (BinTree.leaf (10631, 214)) (BinTree.leaf (10639,
  214)))) (BinTree.node (BinTree.node (BinTree.leaf (10651, 214)) (BinTree.leaf (10663, 214))
  ) (BinTree.node (BinTree.leaf (10667, 214)) (BinTree.leaf (10687, 214)))))))

private lemma witnessChunk28663_10_prime :
    witnessChunk28663_10.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_10]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_10_pow :
    witnessChunk28663_10.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_10]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_11 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (10691,
  214)) (BinTree.node (BinTree.leaf (10711, 214)) (BinTree.leaf (10723, 214)))) (BinTree.node
  (BinTree.node (BinTree.leaf (10739, 214)) (BinTree.leaf (10771, 214))) (BinTree.node (
  BinTree.leaf (10799, 214)) (BinTree.leaf (10831, 214))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (10847, 214)) (BinTree.leaf (10859, 214))) (BinTree.node (
  BinTree.leaf (10867, 214)) (BinTree.leaf (10883, 214)))) (BinTree.node (BinTree.node (
  BinTree.leaf (10891, 214)) (BinTree.leaf (10903, 214))) (BinTree.node (BinTree.leaf (10939,
  214)) (BinTree.leaf (10979, 214)))))) (BinTree.node (BinTree.node (BinTree.node (
  BinTree.leaf (10987, 214)) (BinTree.node (BinTree.leaf (11003, 214)) (BinTree.leaf (11027,
  214)))) (BinTree.node (BinTree.node (BinTree.leaf (11047, 214)) (BinTree.leaf (11059, 214))
  ) (BinTree.node (BinTree.leaf (11071, 214)) (BinTree.leaf (11083, 214))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (11087, 214)) (BinTree.leaf (11119, 215))) (
  BinTree.node (BinTree.leaf (11131, 215)) (BinTree.leaf (11159, 215)))) (BinTree.node (
  BinTree.node (BinTree.leaf (11171, 215)) (BinTree.leaf (11239, 215))) (BinTree.node (
  BinTree.leaf (11243, 215)) (BinTree.leaf (11251, 215))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (11279, 215)) (BinTree.node (BinTree.leaf (11287,
  215)) (BinTree.leaf (11299, 215)))) (BinTree.node (BinTree.node (BinTree.leaf (11311, 215))
  (BinTree.leaf (11351, 215))) (BinTree.node (BinTree.leaf (11383, 215)) (BinTree.leaf (
  11399, 215))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (11411, 215)) (
  BinTree.leaf (11423, 215))) (BinTree.node (BinTree.leaf (11443, 215)) (BinTree.leaf (11447,
  215)))) (BinTree.node (BinTree.node (BinTree.leaf (11467, 215)) (BinTree.leaf (11471, 215))
  ) (BinTree.node (BinTree.leaf (11483, 215)) (BinTree.leaf (11491, 215)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (11503, 215)) (BinTree.node (BinTree.leaf (11519,
  215)) (BinTree.leaf (11527, 215)))) (BinTree.node (BinTree.node (BinTree.leaf (11551, 215))
  (BinTree.leaf (11579, 215))) (BinTree.node (BinTree.leaf (11587, 216)) (BinTree.leaf (
  11699, 216))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (11719, 216)) (
  BinTree.leaf (11731, 216))) (BinTree.node (BinTree.leaf (11743, 216)) (BinTree.leaf (11779,
  216)))) (BinTree.node (BinTree.node (BinTree.leaf (11783, 216)) (BinTree.leaf (11807, 216))
  ) (BinTree.node (BinTree.leaf (11827, 216)) (BinTree.leaf (11831, 216)))))))

private lemma witnessChunk28663_11_prime :
    witnessChunk28663_11.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_11]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_11_pow :
    witnessChunk28663_11.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_11]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_12 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (11839,
  216)) (BinTree.node (BinTree.leaf (11863, 216)) (BinTree.leaf (11867, 216)))) (BinTree.node
  (BinTree.node (BinTree.leaf (11887, 216)) (BinTree.leaf (11903, 216))) (BinTree.node (
  BinTree.leaf (11923, 216)) (BinTree.leaf (11927, 216))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (11939, 216)) (BinTree.leaf (11959, 216))) (BinTree.node (
  BinTree.leaf (11971, 216)) (BinTree.leaf (11987, 216)))) (BinTree.node (BinTree.node (
  BinTree.leaf (12007, 216)) (BinTree.leaf (12011, 216))) (BinTree.node (BinTree.leaf (12043,
  216)) (BinTree.leaf (12071, 216)))))) (BinTree.node (BinTree.node (BinTree.node (
  BinTree.leaf (12107, 217)) (BinTree.node (BinTree.leaf (12119, 217)) (BinTree.leaf (12143,
  217)))) (BinTree.node (BinTree.node (BinTree.leaf (12163, 217)) (BinTree.leaf (12203, 217))
  ) (BinTree.node (BinTree.leaf (12211, 217)) (BinTree.leaf (12227, 217))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (12239, 217)) (BinTree.leaf (12251, 217))) (
  BinTree.node (BinTree.leaf (12263, 217)) (BinTree.leaf (12323, 217)))) (BinTree.node (
  BinTree.node (BinTree.leaf (12343, 217)) (BinTree.leaf (12347, 217))) (BinTree.node (
  BinTree.leaf (12379, 217)) (BinTree.leaf (12391, 217))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (12451, 217)) (BinTree.node (BinTree.leaf (12479,
  217)) (BinTree.leaf (12487, 217)))) (BinTree.node (BinTree.node (BinTree.leaf (12491, 217))
  (BinTree.leaf (12503, 217))) (BinTree.node (BinTree.leaf (12511, 217)) (BinTree.leaf (
  12527, 217))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (12539, 217)) (
  BinTree.leaf (12547, 217))) (BinTree.node (BinTree.leaf (12583, 217)) (BinTree.leaf (12611,
  217)))) (BinTree.node (BinTree.node (BinTree.leaf (12619, 217)) (BinTree.leaf (12647, 218))
  ) (BinTree.node (BinTree.leaf (12659, 218)) (BinTree.leaf (12671, 218)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (12703, 218)) (BinTree.node (BinTree.leaf (12739,
  218)) (BinTree.leaf (12743, 218)))) (BinTree.node (BinTree.node (BinTree.leaf (12763, 218))
  (BinTree.leaf (12791, 218))) (BinTree.node (BinTree.leaf (12799, 218)) (BinTree.leaf (
  12823, 218))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (12899, 218)) (
  BinTree.leaf (12907, 218))) (BinTree.node (BinTree.leaf (12911, 218)) (BinTree.leaf (12919,
  218)))) (BinTree.node (BinTree.node (BinTree.leaf (12923, 218)) (BinTree.leaf (12959, 218))
  ) (BinTree.node (BinTree.leaf (12967, 218)) (BinTree.leaf (12979, 218)))))))

private lemma witnessChunk28663_12_prime :
    witnessChunk28663_12.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_12]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_12_pow :
    witnessChunk28663_12.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_12]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_13 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (12983,
  218)) (BinTree.node (BinTree.leaf (13003, 218)) (BinTree.leaf (13007, 218)))) (BinTree.node
  (BinTree.node (BinTree.leaf (13043, 218)) (BinTree.leaf (13063, 218))) (BinTree.node (
  BinTree.leaf (13099, 218)) (BinTree.leaf (13103, 218))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (13127, 218)) (BinTree.leaf (13147, 218))) (BinTree.node (
  BinTree.leaf (13151, 218)) (BinTree.leaf (13159, 218)))) (BinTree.node (BinTree.node (
  BinTree.leaf (13163, 218)) (BinTree.leaf (13171, 218))) (BinTree.node (BinTree.leaf (13183,
  218)) (BinTree.leaf (13187, 218)))))) (BinTree.node (BinTree.node (BinTree.node (
  BinTree.leaf (13219, 219)) (BinTree.node (BinTree.leaf (13259, 219)) (BinTree.leaf (13267,
  219)))) (BinTree.node (BinTree.node (BinTree.leaf (13291, 219)) (BinTree.leaf (13327, 219))
  ) (BinTree.node (BinTree.leaf (13331, 219)) (BinTree.leaf (13339, 219))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (13367, 219)) (BinTree.leaf (13399, 219))) (
  BinTree.node (BinTree.leaf (13411, 219)) (BinTree.leaf (13451, 219)))) (BinTree.node (
  BinTree.node (BinTree.leaf (13463, 219)) (BinTree.leaf (13487, 219))) (BinTree.node (
  BinTree.leaf (13499, 219)) (BinTree.leaf (13523, 219))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (13567, 219)) (BinTree.node (BinTree.leaf (13591,
  219)) (BinTree.leaf (13619, 219)))) (BinTree.node (BinTree.node (BinTree.leaf (13627, 219))
  (BinTree.leaf (13679, 219))) (BinTree.node (BinTree.leaf (13687, 219)) (BinTree.leaf (
  13691, 219))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (13711, 219)) (
  BinTree.leaf (13723, 219))) (BinTree.node (BinTree.leaf (13751, 219)) (BinTree.leaf (13759,
  219)))) (BinTree.node (BinTree.node (BinTree.leaf (13763, 219)) (BinTree.leaf (13799, 220))
  ) (BinTree.node (BinTree.leaf (13807, 220)) (BinTree.leaf (13831, 220)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (13859, 220)) (BinTree.node (BinTree.leaf (13879,
  220)) (BinTree.leaf (13883, 220)))) (BinTree.node (BinTree.node (BinTree.leaf (13903, 220))
  (BinTree.leaf (13907, 220))) (BinTree.node (BinTree.leaf (13931, 220)) (BinTree.leaf (
  13963, 220))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (13967, 220)) (
  BinTree.leaf (13999, 220))) (BinTree.node (BinTree.leaf (14011, 220)) (BinTree.leaf (14051,
  220)))) (BinTree.node (BinTree.node (BinTree.leaf (14071, 220)) (BinTree.leaf (14083, 220))
  ) (BinTree.node (BinTree.leaf (14087, 220)) (BinTree.leaf (14107, 220)))))))

private lemma witnessChunk28663_13_prime :
    witnessChunk28663_13.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_13]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_13_pow :
    witnessChunk28663_13.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_13]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_14 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (14143,
  220)) (BinTree.node (BinTree.leaf (14159, 220)) (BinTree.leaf (14207, 220)))) (BinTree.node
  (BinTree.node (BinTree.leaf (14243, 220)) (BinTree.leaf (14251, 220))) (BinTree.node (
  BinTree.leaf (14303, 220)) (BinTree.leaf (14323, 220))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (14327, 220)) (BinTree.leaf (14347, 220))) (BinTree.node (
  BinTree.leaf (14387, 220)) (BinTree.leaf (14407, 221)))) (BinTree.node (BinTree.node (
  BinTree.leaf (14411, 221)) (BinTree.leaf (14419, 221))) (BinTree.node (BinTree.leaf (14423,
  221)) (BinTree.leaf (14431, 221)))))) (BinTree.node (BinTree.node (BinTree.node (
  BinTree.leaf (14447, 221)) (BinTree.node (BinTree.leaf (14479, 221)) (BinTree.leaf (14503,
  221)))) (BinTree.node (BinTree.node (BinTree.leaf (14519, 221)) (BinTree.leaf (14543, 221))
  ) (BinTree.node (BinTree.leaf (14551, 221)) (BinTree.leaf (14563, 221))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (14591, 221)) (BinTree.leaf (14627, 221))) (
  BinTree.node (BinTree.leaf (14639, 221)) (BinTree.leaf (14683, 221)))) (BinTree.node (
  BinTree.node (BinTree.leaf (14699, 221)) (BinTree.leaf (14723, 221))) (BinTree.node (
  BinTree.leaf (14731, 221)) (BinTree.leaf (14747, 221))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (14759, 221)) (BinTree.node (BinTree.leaf (14767,
  221)) (BinTree.leaf (14771, 221)))) (BinTree.node (BinTree.node (BinTree.leaf (14779, 221))
  (BinTree.leaf (14783, 221))) (BinTree.node (BinTree.leaf (14827, 221)) (BinTree.leaf (
  14831, 221))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (14843, 221)) (
  BinTree.leaf (14851, 221))) (BinTree.node (BinTree.leaf (14867, 221)) (BinTree.leaf (14879,
  221)))) (BinTree.node (BinTree.node (BinTree.leaf (14887, 221)) (BinTree.leaf (14891, 221))
  ) (BinTree.node (BinTree.leaf (14923, 221)) (BinTree.leaf (14939, 221)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (14947, 221)) (BinTree.node (BinTree.leaf (14951,
  221)) (BinTree.leaf (14983, 221)))) (BinTree.node (BinTree.node (BinTree.leaf (15031, 222))
  (BinTree.leaf (15083, 222))) (BinTree.node (BinTree.leaf (15091, 222)) (BinTree.leaf (
  15107, 222))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (15131, 222)) (
  BinTree.leaf (15139, 222))) (BinTree.node (BinTree.leaf (15187, 222)) (BinTree.leaf (15199,
  222)))) (BinTree.node (BinTree.node (BinTree.leaf (15227, 222)) (BinTree.leaf (15259, 222))
  ) (BinTree.node (BinTree.leaf (15263, 222)) (BinTree.leaf (15271, 222)))))))

private lemma witnessChunk28663_14_prime :
    witnessChunk28663_14.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_14]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_14_pow :
    witnessChunk28663_14.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_14]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_15 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (15287,
  222)) (BinTree.node (BinTree.leaf (15299, 222)) (BinTree.leaf (15307, 222)))) (BinTree.node
  (BinTree.node (BinTree.leaf (15319, 222)) (BinTree.leaf (15331, 222))) (BinTree.node (
  BinTree.leaf (15359, 222)) (BinTree.leaf (15383, 222))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (15391, 222)) (BinTree.leaf (15427, 222))) (BinTree.node (
  BinTree.leaf (15439, 222)) (BinTree.leaf (15443, 222)))) (BinTree.node (BinTree.node (
  BinTree.leaf (15451, 222)) (BinTree.leaf (15467, 222))) (BinTree.node (BinTree.leaf (15511,
  222)) (BinTree.leaf (15527, 222)))))) (BinTree.node (BinTree.node (BinTree.node (
  BinTree.leaf (15551, 222)) (BinTree.node (BinTree.leaf (15559, 222)) (BinTree.leaf (15583,
  222)))) (BinTree.node (BinTree.node (BinTree.leaf (15607, 222)) (BinTree.leaf (15619, 222))
  ) (BinTree.node (BinTree.leaf (15643, 222)) (BinTree.leaf (15647, 222))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (15667, 222)) (BinTree.leaf (15671, 222))) (
  BinTree.node (BinTree.leaf (15679, 222)) (BinTree.leaf (15683, 222)))) (BinTree.node (
  BinTree.node (BinTree.leaf (15727, 223)) (BinTree.leaf (15731, 223))) (BinTree.node (
  BinTree.leaf (15739, 223)) (BinTree.leaf (15767, 223))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (15787, 223)) (BinTree.node (BinTree.leaf (15791,
  223)) (BinTree.leaf (15803, 223)))) (BinTree.node (BinTree.node (BinTree.leaf (15823, 223))
  (BinTree.leaf (15859, 223))) (BinTree.node (BinTree.leaf (15887, 223)) (BinTree.leaf (
  15907, 223))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (15919, 223)) (
  BinTree.leaf (15923, 223))) (BinTree.node (BinTree.leaf (15959, 223)) (BinTree.leaf (15971,
  223)))) (BinTree.node (BinTree.node (BinTree.leaf (15991, 223)) (BinTree.leaf (16007, 223))
  ) (BinTree.node (BinTree.leaf (16063, 223)) (BinTree.leaf (16067, 223)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (16087, 223)) (BinTree.node (BinTree.leaf (16091,
  223)) (BinTree.leaf (16103, 223)))) (BinTree.node (BinTree.node (BinTree.leaf (16111, 223))
  (BinTree.leaf (16127, 223))) (BinTree.node (BinTree.leaf (16139, 223)) (BinTree.leaf (
  16183, 223))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (16187, 223)) (
  BinTree.leaf (16223, 223))) (BinTree.node (BinTree.leaf (16231, 223)) (BinTree.leaf (16267,
  223)))) (BinTree.node (BinTree.node (BinTree.leaf (16319, 223)) (BinTree.leaf (16339, 223))
  ) (BinTree.node (BinTree.leaf (16363, 223)) (BinTree.leaf (16411, 224)))))))

private lemma witnessChunk28663_15_prime :
    witnessChunk28663_15.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_15]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_15_pow :
    witnessChunk28663_15.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_15]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_16 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (16427,
  224)) (BinTree.node (BinTree.leaf (16447, 224)) (BinTree.leaf (16451, 224)))) (BinTree.node
  (BinTree.node (BinTree.leaf (16487, 224)) (BinTree.leaf (16519, 224))) (BinTree.node (
  BinTree.leaf (16547, 224)) (BinTree.leaf (16567, 224))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (16603, 224)) (BinTree.leaf (16607, 224))) (BinTree.node (
  BinTree.leaf (16619, 224)) (BinTree.leaf (16631, 224)))) (BinTree.node (BinTree.node (
  BinTree.leaf (16651, 224)) (BinTree.leaf (16691, 224))) (BinTree.node (BinTree.leaf (16699,
  224)) (BinTree.leaf (16703, 224)))))) (BinTree.node (BinTree.node (BinTree.node (
  BinTree.leaf (16747, 224)) (BinTree.node (BinTree.leaf (16759, 224)) (BinTree.leaf (16763,
  224)))) (BinTree.node (BinTree.node (BinTree.leaf (16787, 224)) (BinTree.leaf (16811, 224))
  ) (BinTree.node (BinTree.leaf (16823, 224)) (BinTree.leaf (16831, 224))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (16843, 224)) (BinTree.leaf (16871, 224))) (
  BinTree.node (BinTree.leaf (16879, 224)) (BinTree.leaf (16883, 224)))) (BinTree.node (
  BinTree.node (BinTree.leaf (16903, 224)) (BinTree.leaf (16927, 224))) (BinTree.node (
  BinTree.leaf (16931, 224)) (BinTree.leaf (16943, 224))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (16963, 224)) (BinTree.node (BinTree.leaf (16979,
  224)) (BinTree.leaf (16987, 224)))) (BinTree.node (BinTree.node (BinTree.leaf (17011, 224))
  (BinTree.leaf (17027, 224))) (BinTree.node (BinTree.leaf (17047, 224)) (BinTree.leaf (
  17099, 224))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (17107, 224)) (
  BinTree.leaf (17123, 225))) (BinTree.node (BinTree.leaf (17159, 225)) (BinTree.leaf (17167,
  225)))) (BinTree.node (BinTree.node (BinTree.leaf (17183, 225)) (BinTree.leaf (17191, 225))
  ) (BinTree.node (BinTree.leaf (17203, 225)) (BinTree.leaf (17207, 225)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (17231, 225)) (BinTree.node (BinTree.leaf (17239,
  225)) (BinTree.leaf (17291, 225)))) (BinTree.node (BinTree.node (BinTree.leaf (17299, 225))
  (BinTree.leaf (17327, 225))) (BinTree.node (BinTree.leaf (17351, 225)) (BinTree.leaf (
  17359, 225))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (17383, 225)) (
  BinTree.leaf (17387, 225))) (BinTree.node (BinTree.leaf (17419, 225)) (BinTree.leaf (17431,
  225)))) (BinTree.node (BinTree.node (BinTree.leaf (17443, 225)) (BinTree.leaf (17467, 225))
  ) (BinTree.node (BinTree.leaf (17471, 225)) (BinTree.leaf (17483, 225)))))))

private lemma witnessChunk28663_16_prime :
    witnessChunk28663_16.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_16]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_16_pow :
    witnessChunk28663_16.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_16]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_17 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (17491,
  225)) (BinTree.node (BinTree.leaf (17519, 225)) (BinTree.leaf (17539, 225)))) (BinTree.node
  (BinTree.node (BinTree.leaf (17551, 225)) (BinTree.leaf (17579, 225))) (BinTree.node (
  BinTree.leaf (17599, 225)) (BinTree.leaf (17623, 225))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (17627, 225)) (BinTree.leaf (17659, 225))) (BinTree.node (
  BinTree.leaf (17683, 225)) (BinTree.leaf (17707, 225)))) (BinTree.node (BinTree.node (
  BinTree.leaf (17747, 225)) (BinTree.leaf (17783, 225))) (BinTree.node (BinTree.leaf (17791,
  225)) (BinTree.leaf (17807, 225)))))) (BinTree.node (BinTree.node (BinTree.node (
  BinTree.leaf (17827, 225)) (BinTree.node (BinTree.leaf (17839, 225)) (BinTree.leaf (17851,
  225)))) (BinTree.node (BinTree.node (BinTree.leaf (17863, 225)) (BinTree.leaf (17891, 226))
  ) (BinTree.node (BinTree.leaf (17903, 226)) (BinTree.leaf (17911, 226))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (17923, 226)) (BinTree.leaf (17939, 226))) (
  BinTree.node (BinTree.leaf (17959, 226)) (BinTree.leaf (17971, 226)))) (BinTree.node (
  BinTree.node (BinTree.leaf (17987, 226)) (BinTree.leaf (18043, 226))) (BinTree.node (
  BinTree.leaf (18047, 226)) (BinTree.leaf (18059, 226))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (18119, 226)) (BinTree.node (BinTree.leaf (18127,
  226)) (BinTree.leaf (18131, 226)))) (BinTree.node (BinTree.node (BinTree.leaf (18143, 226))
  (BinTree.leaf (18191, 226))) (BinTree.node (BinTree.leaf (18199, 226)) (BinTree.leaf (
  18211, 226))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (18223, 226)) (
  BinTree.leaf (18251, 226))) (BinTree.node (BinTree.leaf (18287, 226)) (BinTree.leaf (18307,
  226)))) (BinTree.node (BinTree.node (BinTree.leaf (18311, 226)) (BinTree.leaf (18367, 226))
  ) (BinTree.node (BinTree.leaf (18371, 226)) (BinTree.leaf (18379, 226)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (18427, 226)) (BinTree.node (BinTree.leaf (18439,
  226)) (BinTree.leaf (18443, 226)))) (BinTree.node (BinTree.node (BinTree.leaf (18451, 226))
  (BinTree.leaf (18503, 226))) (BinTree.node (BinTree.leaf (18523, 226)) (BinTree.leaf (
  18539, 226))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (18583, 226)) (
  BinTree.leaf (18587, 226))) (BinTree.node (BinTree.leaf (18671, 227)) (BinTree.leaf (18679,
  227)))) (BinTree.node (BinTree.node (BinTree.leaf (18691, 227)) (BinTree.leaf (18719, 227))
  ) (BinTree.node (BinTree.leaf (18731, 227)) (BinTree.leaf (18743, 227)))))))

private lemma witnessChunk28663_17_prime :
    witnessChunk28663_17.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_17]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_17_pow :
    witnessChunk28663_17.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_17]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_18 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (18787,
  227)) (BinTree.node (BinTree.leaf (18803, 227)) (BinTree.leaf (18839, 227)))) (BinTree.node
  (BinTree.node (BinTree.leaf (18859, 227)) (BinTree.leaf (18899, 227))) (BinTree.node (
  BinTree.leaf (18911, 227)) (BinTree.leaf (18919, 227))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (18947, 227)) (BinTree.leaf (18959, 227))) (BinTree.node (
  BinTree.leaf (18979, 227)) (BinTree.leaf (19031, 227)))) (BinTree.node (BinTree.node (
  BinTree.leaf (19051, 227)) (BinTree.leaf (19079, 227))) (BinTree.node (BinTree.leaf (19087,
  227)) (BinTree.leaf (19139, 227)))))) (BinTree.node (BinTree.node (BinTree.node (
  BinTree.leaf (19163, 227)) (BinTree.node (BinTree.leaf (19183, 227)) (BinTree.leaf (19207,
  227)))) (BinTree.node (BinTree.node (BinTree.leaf (19211, 227)) (BinTree.leaf (19219, 227))
  ) (BinTree.node (BinTree.leaf (19231, 227)) (BinTree.leaf (19259, 227))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (19267, 227)) (BinTree.leaf (19319, 227))) (
  BinTree.node (BinTree.leaf (19379, 227)) (BinTree.leaf (19387, 227)))) (BinTree.node (
  BinTree.node (BinTree.leaf (19391, 227)) (BinTree.leaf (19403, 227))) (BinTree.node (
  BinTree.leaf (19423, 227)) (BinTree.leaf (19427, 227))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (19447, 227)) (BinTree.node (BinTree.leaf (19463,
  227)) (BinTree.leaf (19471, 227)))) (BinTree.node (BinTree.node (BinTree.leaf (19483, 227))
  (BinTree.leaf (19507, 228))) (BinTree.node (BinTree.leaf (19531, 228)) (BinTree.leaf (
  19543, 228))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (19559, 228)) (
  BinTree.leaf (19571, 228))) (BinTree.node (BinTree.leaf (19583, 228)) (BinTree.leaf (19603,
  228)))) (BinTree.node (BinTree.node (BinTree.leaf (19687, 228)) (BinTree.leaf (19699, 228))
  ) (BinTree.node (BinTree.leaf (19727, 228)) (BinTree.leaf (19739, 228)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (19751, 228)) (BinTree.node (BinTree.leaf (19759,
  228)) (BinTree.leaf (19763, 228)))) (BinTree.node (BinTree.node (BinTree.leaf (19819, 228))
  (BinTree.leaf (19843, 228))) (BinTree.node (BinTree.leaf (19867, 228)) (BinTree.leaf (
  19891, 228))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (19919, 228)) (
  BinTree.leaf (19927, 228))) (BinTree.node (BinTree.leaf (19963, 228)) (BinTree.leaf (19979,
  228)))) (BinTree.node (BinTree.node (BinTree.leaf (19991, 228)) (BinTree.leaf (20011, 228))
  ) (BinTree.node (BinTree.leaf (20023, 228)) (BinTree.leaf (20047, 228)))))))

private lemma witnessChunk28663_18_prime :
    witnessChunk28663_18.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_18]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_18_pow :
    witnessChunk28663_18.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_18]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_19 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (20051,
  228)) (BinTree.node (BinTree.leaf (20063, 228)) (BinTree.leaf (20071, 228)))) (BinTree.node
  (BinTree.node (BinTree.leaf (20107, 228)) (BinTree.leaf (20123, 228))) (BinTree.node (
  BinTree.leaf (20143, 228)) (BinTree.leaf (20147, 228))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (20183, 228)) (BinTree.leaf (20219, 228))) (BinTree.node (
  BinTree.leaf (20231, 228)) (BinTree.leaf (20287, 228)))) (BinTree.node (BinTree.node (
  BinTree.leaf (20323, 228)) (BinTree.leaf (20327, 228))) (BinTree.node (BinTree.leaf (20347,
  229)) (BinTree.leaf (20359, 229)))))) (BinTree.node (BinTree.node (BinTree.node (
  BinTree.leaf (20399, 229)) (BinTree.node (BinTree.leaf (20407, 229)) (BinTree.leaf (20411,
  229)))) (BinTree.node (BinTree.node (BinTree.leaf (20431, 229)) (BinTree.leaf (20443, 229))
  ) (BinTree.node (BinTree.leaf (20479, 229)) (BinTree.leaf (20483, 229))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (20507, 229)) (BinTree.leaf (20543, 229))) (
  BinTree.node (BinTree.leaf (20551, 229)) (BinTree.leaf (20563, 229)))) (BinTree.node (
  BinTree.node (BinTree.leaf (20599, 229)) (BinTree.leaf (20611, 229))) (BinTree.node (
  BinTree.leaf (20627, 229)) (BinTree.leaf (20639, 229))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (20663, 229)) (BinTree.node (BinTree.leaf (20707,
  229)) (BinTree.leaf (20719, 229)))) (BinTree.node (BinTree.node (BinTree.leaf (20731, 229))
  (BinTree.leaf (20743, 229))) (BinTree.node (BinTree.leaf (20747, 229)) (BinTree.leaf (
  20759, 229))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (20771, 229)) (
  BinTree.leaf (20807, 229))) (BinTree.node (BinTree.leaf (20879, 229)) (BinTree.leaf (20887,
  229)))) (BinTree.node (BinTree.node (BinTree.leaf (20899, 229)) (BinTree.leaf (20903, 229))
  ) (BinTree.node (BinTree.leaf (20939, 229)) (BinTree.leaf (20947, 229)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (20959, 229)) (BinTree.node (BinTree.leaf (20963,
  229)) (BinTree.leaf (20983, 229)))) (BinTree.node (BinTree.node (BinTree.leaf (21011, 229))
  (BinTree.leaf (21019, 229))) (BinTree.node (BinTree.leaf (21023, 229)) (BinTree.leaf (
  21031, 229))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (21059, 229)) (
  BinTree.leaf (21067, 229))) (BinTree.node (BinTree.leaf (21107, 229)) (BinTree.leaf (21139,
  229)))) (BinTree.node (BinTree.node (BinTree.leaf (21143, 229)) (BinTree.leaf (21163, 229))
  ) (BinTree.node (BinTree.leaf (21179, 229)) (BinTree.leaf (21187, 229)))))))

private lemma witnessChunk28663_19_prime :
    witnessChunk28663_19.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_19]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_19_pow :
    witnessChunk28663_19.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_19]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_20 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (21191,
  229)) (BinTree.node (BinTree.leaf (21211, 229)) (BinTree.leaf (21227, 229)))) (BinTree.node
  (BinTree.node (BinTree.leaf (21247, 229)) (BinTree.leaf (21283, 230))) (BinTree.node (
  BinTree.leaf (21319, 230)) (BinTree.leaf (21323, 230))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (21347, 230)) (BinTree.leaf (21379, 230))) (BinTree.node (
  BinTree.leaf (21383, 230)) (BinTree.leaf (21391, 230)))) (BinTree.node (BinTree.node (
  BinTree.leaf (21407, 230)) (BinTree.leaf (21419, 230))) (BinTree.node (BinTree.leaf (21467,
  230)) (BinTree.leaf (21487, 230)))))) (BinTree.node (BinTree.node (BinTree.node (
  BinTree.leaf (21491, 230)) (BinTree.node (BinTree.leaf (21499, 230)) (BinTree.leaf (21503,
  230)))) (BinTree.node (BinTree.node (BinTree.leaf (21523, 230)) (BinTree.leaf (21559, 230))
  ) (BinTree.node (BinTree.leaf (21563, 230)) (BinTree.leaf (21587, 230))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (21599, 230)) (BinTree.leaf (21611, 230))) (
  BinTree.node (BinTree.leaf (21647, 230)) (BinTree.leaf (21683, 230)))) (BinTree.node (
  BinTree.node (BinTree.leaf (21727, 230)) (BinTree.leaf (21739, 230))) (BinTree.node (
  BinTree.leaf (21751, 230)) (BinTree.leaf (21767, 230))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (21787, 230)) (BinTree.node (BinTree.leaf (21799,
  230)) (BinTree.leaf (21803, 230)))) (BinTree.node (BinTree.node (BinTree.leaf (21839, 230))
  (BinTree.leaf (21851, 230))) (BinTree.node (BinTree.leaf (21859, 230)) (BinTree.leaf (
  21863, 230))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (21871, 230)) (
  BinTree.leaf (21911, 230))) (BinTree.node (BinTree.leaf (21943, 230)) (BinTree.leaf (21991,
  230)))) (BinTree.node (BinTree.node (BinTree.leaf (22003, 230)) (BinTree.leaf (22027, 230))
  ) (BinTree.node (BinTree.leaf (22031, 230)) (BinTree.leaf (22039, 230)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (22051, 230)) (BinTree.node (BinTree.leaf (22063,
  230)) (BinTree.leaf (22067, 230)))) (BinTree.node (BinTree.node (BinTree.leaf (22079, 230))
  (BinTree.leaf (22091, 230))) (BinTree.node (BinTree.leaf (22111, 230)) (BinTree.leaf (
  22123, 230))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (22147, 230)) (
  BinTree.leaf (22159, 230))) (BinTree.node (BinTree.leaf (22171, 230)) (BinTree.leaf (22247,
  231)))) (BinTree.node (BinTree.node (BinTree.leaf (22259, 231)) (BinTree.leaf (22271, 231))
  ) (BinTree.node (BinTree.leaf (22279, 231)) (BinTree.leaf (22283, 231)))))))

private lemma witnessChunk28663_20_prime :
    witnessChunk28663_20.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_20]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_20_pow :
    witnessChunk28663_20.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_20]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_21 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (22291,
  231)) (BinTree.node (BinTree.leaf (22303, 231)) (BinTree.leaf (22307, 231)))) (BinTree.node
  (BinTree.node (BinTree.leaf (22343, 231)) (BinTree.leaf (22367, 231))) (BinTree.node (
  BinTree.leaf (22391, 231)) (BinTree.leaf (22447, 231))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (22483, 231)) (BinTree.leaf (22511, 231))) (BinTree.node (
  BinTree.leaf (22531, 231)) (BinTree.leaf (22543, 231)))) (BinTree.node (BinTree.node (
  BinTree.leaf (22567, 231)) (BinTree.leaf (22571, 231))) (BinTree.node (BinTree.leaf (22619,
  231)) (BinTree.leaf (22639, 231)))))) (BinTree.node (BinTree.node (BinTree.node (
  BinTree.leaf (22643, 231)) (BinTree.node (BinTree.leaf (22651, 231)) (BinTree.leaf (22679,
  231)))) (BinTree.node (BinTree.node (BinTree.leaf (22691, 231)) (BinTree.leaf (22699, 231))
  ) (BinTree.node (BinTree.leaf (22727, 231)) (BinTree.leaf (22739, 231))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (22751, 231)) (BinTree.leaf (22783, 231))) (
  BinTree.node (BinTree.leaf (22787, 231)) (BinTree.leaf (22807, 231)))) (BinTree.node (
  BinTree.node (BinTree.leaf (22811, 231)) (BinTree.leaf (22859, 231))) (BinTree.node (
  BinTree.leaf (22871, 231)) (BinTree.leaf (22907, 231))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (22943, 231)) (BinTree.node (BinTree.leaf (22963,
  231)) (BinTree.leaf (23003, 231)))) (BinTree.node (BinTree.node (BinTree.leaf (23011, 231))
  (BinTree.leaf (23027, 231))) (BinTree.node (BinTree.leaf (23039, 231)) (BinTree.leaf (
  23059, 231))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (23063, 231)) (
  BinTree.leaf (23071, 231))) (BinTree.node (BinTree.leaf (23087, 231)) (BinTree.leaf (23099,
  231)))) (BinTree.node (BinTree.node (BinTree.leaf (23131, 231)) (BinTree.leaf (23143, 231))
  ) (BinTree.node (BinTree.leaf (23159, 231)) (BinTree.leaf (23167, 231)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (23203, 232)) (BinTree.node (BinTree.leaf (23227,
  232)) (BinTree.leaf (23251, 232)))) (BinTree.node (BinTree.node (BinTree.leaf (23279, 232))
  (BinTree.leaf (23291, 232))) (BinTree.node (BinTree.leaf (23311, 232)) (BinTree.leaf (
  23327, 232))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (23339, 232)) (
  BinTree.leaf (23371, 232))) (BinTree.node (BinTree.leaf (23399, 232)) (BinTree.leaf (23431,
  232)))) (BinTree.node (BinTree.node (BinTree.leaf (23447, 232)) (BinTree.leaf (23459, 232))
  ) (BinTree.node (BinTree.leaf (23531, 232)) (BinTree.leaf (23539, 232)))))))

private lemma witnessChunk28663_21_prime :
    witnessChunk28663_21.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_21]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_21_pow :
    witnessChunk28663_21.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_21]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_22 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (23563,
  232)) (BinTree.node (BinTree.leaf (23567, 232)) (BinTree.leaf (23599, 232)))) (BinTree.node
  (BinTree.node (BinTree.leaf (23603, 232)) (BinTree.leaf (23623, 232))) (BinTree.node (
  BinTree.leaf (23627, 232)) (BinTree.leaf (23663, 232))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (23671, 232)) (BinTree.leaf (23687, 232))) (BinTree.node (
  BinTree.leaf (23719, 232)) (BinTree.leaf (23743, 232)))) (BinTree.node (BinTree.node (
  BinTree.leaf (23747, 232)) (BinTree.leaf (23767, 232))) (BinTree.node (BinTree.leaf (23819,
  232)) (BinTree.leaf (23827, 232)))))) (BinTree.node (BinTree.node (BinTree.node (
  BinTree.leaf (23831, 232)) (BinTree.node (BinTree.leaf (23879, 232)) (BinTree.leaf (23887,
  232)))) (BinTree.node (BinTree.node (BinTree.leaf (23899, 232)) (BinTree.leaf (23911, 232))
  ) (BinTree.node (BinTree.leaf (23971, 232)) (BinTree.leaf (24007, 232))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (24019, 232)) (BinTree.leaf (24023, 232))) (
  BinTree.node (BinTree.leaf (24043, 232)) (BinTree.leaf (24071, 232)))) (BinTree.node (
  BinTree.node (BinTree.leaf (24083, 232)) (BinTree.leaf (24091, 232))) (BinTree.node (
  BinTree.leaf (24103, 232)) (BinTree.leaf (24107, 232))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (24151, 232)) (BinTree.node (BinTree.leaf (24179,
  232)) (BinTree.leaf (24203, 233)))) (BinTree.node (BinTree.node (BinTree.leaf (24223, 233))
  (BinTree.leaf (24239, 233))) (BinTree.node (BinTree.leaf (24247, 233)) (BinTree.leaf (
  24251, 233))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (24359, 233)) (
  BinTree.leaf (24371, 233))) (BinTree.node (BinTree.leaf (24379, 233)) (BinTree.leaf (24391,
  233)))) (BinTree.node (BinTree.node (BinTree.leaf (24407, 233)) (BinTree.leaf (24419, 233))
  ) (BinTree.node (BinTree.leaf (24439, 233)) (BinTree.leaf (24443, 233)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (24499, 233)) (BinTree.node (BinTree.leaf (24527,
  233)) (BinTree.leaf (24547, 233)))) (BinTree.node (BinTree.node (BinTree.leaf (24551, 233))
  (BinTree.leaf (24571, 233))) (BinTree.node (BinTree.leaf (24611, 233)) (BinTree.leaf (
  24623, 233))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (24631, 233)) (
  BinTree.leaf (24659, 233))) (BinTree.node (BinTree.leaf (24671, 233)) (BinTree.leaf (24683,
  233)))) (BinTree.node (BinTree.node (BinTree.leaf (24691, 233)) (BinTree.leaf (24763, 233))
  ) (BinTree.node (BinTree.leaf (24767, 233)) (BinTree.leaf (24799, 233)))))))

private lemma witnessChunk28663_22_prime :
    witnessChunk28663_22.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_22]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_22_pow :
    witnessChunk28663_22.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_22]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_23 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (24847,
  233)) (BinTree.node (BinTree.leaf (24851, 233)) (BinTree.leaf (24859, 233)))) (BinTree.node
  (BinTree.node (BinTree.leaf (24907, 233)) (BinTree.leaf (24919, 233))) (BinTree.node (
  BinTree.leaf (24923, 233)) (BinTree.leaf (24943, 233))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (24967, 233)) (BinTree.leaf (24971, 233))) (BinTree.node (
  BinTree.leaf (24979, 233)) (BinTree.leaf (25031, 233)))) (BinTree.node (BinTree.node (
  BinTree.leaf (25087, 233)) (BinTree.leaf (25111, 233))) (BinTree.node (BinTree.leaf (25127,
  233)) (BinTree.leaf (25147, 233)))))) (BinTree.node (BinTree.node (BinTree.node (
  BinTree.leaf (25163, 233)) (BinTree.node (BinTree.leaf (25171, 233)) (BinTree.leaf (25183,
  233)))) (BinTree.node (BinTree.node (BinTree.leaf (25219, 233)) (BinTree.leaf (25243, 233))
  ) (BinTree.node (BinTree.leaf (25247, 233)) (BinTree.leaf (25303, 234))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (25307, 234)) (BinTree.leaf (25339, 234))) (
  BinTree.node (BinTree.leaf (25343, 234)) (BinTree.leaf (25367, 234)))) (BinTree.node (
  BinTree.node (BinTree.leaf (25391, 234)) (BinTree.leaf (25411, 234))) (BinTree.node (
  BinTree.leaf (25423, 234)) (BinTree.leaf (25439, 234))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (25447, 234)) (BinTree.node (BinTree.leaf (25463,
  234)) (BinTree.leaf (25471, 234)))) (BinTree.node (BinTree.node (BinTree.leaf (25523, 234))
  (BinTree.leaf (25579, 234))) (BinTree.node (BinTree.leaf (25583, 234)) (BinTree.leaf (
  25603, 234))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (25639, 234)) (
  BinTree.leaf (25643, 234))) (BinTree.node (BinTree.leaf (25667, 234)) (BinTree.leaf (25679,
  234)))) (BinTree.node (BinTree.node (BinTree.leaf (25703, 234)) (BinTree.leaf (25747, 234))
  ) (BinTree.node (BinTree.leaf (25759, 234)) (BinTree.leaf (25763, 234)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (25771, 234)) (BinTree.node (BinTree.leaf (25799,
  234)) (BinTree.leaf (25819, 234)))) (BinTree.node (BinTree.node (BinTree.leaf (25847, 234))
  (BinTree.leaf (25867, 234))) (BinTree.node (BinTree.leaf (25903, 234)) (BinTree.leaf (
  25919, 234))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (25931, 234)) (
  BinTree.leaf (25939, 234))) (BinTree.node (BinTree.leaf (25943, 234)) (BinTree.leaf (25951,
  234)))) (BinTree.node (BinTree.node (BinTree.leaf (25999, 234)) (BinTree.leaf (26003, 234))
  ) (BinTree.node (BinTree.leaf (26083, 234)) (BinTree.leaf (26099, 234)))))))

private lemma witnessChunk28663_23_prime :
    witnessChunk28663_23.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_23]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_23_pow :
    witnessChunk28663_23.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_23]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_24 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (26107,
  234)) (BinTree.node (BinTree.leaf (26111, 234)) (BinTree.leaf (26119, 234)))) (BinTree.node
  (BinTree.node (BinTree.leaf (26171, 234)) (BinTree.leaf (26183, 234))) (BinTree.node (
  BinTree.leaf (26203, 234)) (BinTree.leaf (26227, 234))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (26251, 234)) (BinTree.leaf (26263, 234))) (BinTree.node (
  BinTree.leaf (26267, 234)) (BinTree.leaf (26339, 234)))) (BinTree.node (BinTree.node (
  BinTree.leaf (26347, 234)) (BinTree.leaf (26371, 234))) (BinTree.node (BinTree.leaf (26387,
  235)) (BinTree.leaf (26399, 235)))))) (BinTree.node (BinTree.node (BinTree.node (
  BinTree.leaf (26407, 235)) (BinTree.node (BinTree.leaf (26423, 235)) (BinTree.leaf (26431,
  235)))) (BinTree.node (BinTree.node (BinTree.leaf (26459, 235)) (BinTree.leaf (26479, 235))
  ) (BinTree.node (BinTree.leaf (26539, 235)) (BinTree.leaf (26591, 235))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (26627, 235)) (BinTree.leaf (26647, 235))) (
  BinTree.node (BinTree.leaf (26683, 235)) (BinTree.leaf (26687, 235)))) (BinTree.node (
  BinTree.node (BinTree.leaf (26699, 235)) (BinTree.leaf (26711, 235))) (BinTree.node (
  BinTree.leaf (26723, 235)) (BinTree.leaf (26731, 235))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (26759, 235)) (BinTree.node (BinTree.leaf (26783,
  235)) (BinTree.leaf (26839, 235)))) (BinTree.node (BinTree.node (BinTree.leaf (26863, 235))
  (BinTree.leaf (26879, 235))) (BinTree.node (BinTree.leaf (26891, 235)) (BinTree.leaf (
  26903, 235))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (26927, 235)) (
  BinTree.leaf (26947, 235))) (BinTree.node (BinTree.leaf (26951, 235)) (BinTree.leaf (26959,
  235)))) (BinTree.node (BinTree.node (BinTree.leaf (26987, 235)) (BinTree.leaf (27011, 235))
  ) (BinTree.node (BinTree.leaf (27031, 235)) (BinTree.leaf (27043, 235)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (27059, 235)) (BinTree.node (BinTree.leaf (27067,
  235)) (BinTree.leaf (27091, 235)))) (BinTree.node (BinTree.node (BinTree.leaf (27103, 235))
  (BinTree.leaf (27107, 235))) (BinTree.node (BinTree.leaf (27127, 235)) (BinTree.leaf (
  27143, 235))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (27179, 235)) (
  BinTree.leaf (27191, 235))) (BinTree.node (BinTree.leaf (27211, 235)) (BinTree.leaf (27239,
  235)))) (BinTree.node (BinTree.node (BinTree.leaf (27259, 235)) (BinTree.leaf (27271, 235))
  ) (BinTree.node (BinTree.leaf (27283, 235)) (BinTree.leaf (27299, 235)))))))

private lemma witnessChunk28663_24_prime :
    witnessChunk28663_24.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_24]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_24_pow :
    witnessChunk28663_24.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_24]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_25 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (27367,
  235)) (BinTree.node (BinTree.leaf (27407, 235)) (BinTree.leaf (27427, 235)))) (BinTree.node
  (BinTree.node (BinTree.leaf (27431, 235)) (BinTree.leaf (27479, 235))) (BinTree.node (
  BinTree.leaf (27487, 235)) (BinTree.leaf (27527, 235))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (27539, 235)) (BinTree.leaf (27551, 235))) (BinTree.node (
  BinTree.leaf (27583, 236)) (BinTree.leaf (27611, 236)))) (BinTree.node (BinTree.node (
  BinTree.leaf (27631, 236)) (BinTree.leaf (27647, 236))) (BinTree.node (BinTree.leaf (27691,
  236)) (BinTree.leaf (27739, 236)))))) (BinTree.node (BinTree.node (BinTree.node (
  BinTree.leaf (27743, 236)) (BinTree.node (BinTree.leaf (27751, 236)) (BinTree.leaf (27763,
  236)))) (BinTree.node (BinTree.node (BinTree.leaf (27767, 236)) (BinTree.leaf (27779, 236))
  ) (BinTree.node (BinTree.leaf (27791, 236)) (BinTree.leaf (27799, 236))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (27803, 236)) (BinTree.leaf (27823, 236))) (
  BinTree.node (BinTree.leaf (27827, 236)) (BinTree.leaf (27847, 236)))) (BinTree.node (
  BinTree.node (BinTree.leaf (27851, 236)) (BinTree.leaf (27883, 236))) (BinTree.node (
  BinTree.leaf (27919, 236)) (BinTree.leaf (27943, 236))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (27947, 236)) (BinTree.node (BinTree.leaf (27967,
  236)) (BinTree.leaf (27983, 236)))) (BinTree.node (BinTree.node (BinTree.leaf (28019, 236))
  (BinTree.leaf (28027, 236))) (BinTree.node (BinTree.leaf (28031, 236)) (BinTree.leaf (
  28051, 236))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (28087, 236)) (
  BinTree.leaf (28099, 236))) (BinTree.node (BinTree.leaf (28111, 236)) (BinTree.leaf (28123,
  236)))) (BinTree.node (BinTree.node (BinTree.leaf (28151, 236)) (BinTree.leaf (28163, 236))
  ) (BinTree.node (BinTree.leaf (28183, 236)) (BinTree.leaf (28211, 236)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (28219, 236)) (BinTree.node (BinTree.leaf (28279,
  236)) (BinTree.leaf (28283, 236)))) (BinTree.node (BinTree.node (BinTree.leaf (28307, 236))
  (BinTree.leaf (28319, 236))) (BinTree.node (BinTree.leaf (28351, 236)) (BinTree.leaf (
  28387, 236))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (28403, 236)) (
  BinTree.leaf (28411, 236))) (BinTree.node (BinTree.leaf (28439, 236)) (BinTree.leaf (28447,
  236)))) (BinTree.node (BinTree.node (BinTree.leaf (28463, 236)) (BinTree.leaf (28499, 236))
  ) (BinTree.node (BinTree.leaf (28547, 236)) (BinTree.leaf (28559, 236)))))))

private lemma witnessChunk28663_25_prime :
    witnessChunk28663_25.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_25]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_25_pow :
    witnessChunk28663_25.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_25]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessChunk28663_26 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (28571, 236)) (BinTree.leaf (28579,
  236))) (BinTree.node (BinTree.leaf (28591, 236)) (BinTree.node (BinTree.leaf (28603, 236)) (
  BinTree.leaf (28607, 236))))) (BinTree.node (BinTree.node (BinTree.leaf (28619, 236)) (
  BinTree.leaf (28627, 236))) (BinTree.node (BinTree.leaf (28631, 236)) (BinTree.node (
  BinTree.leaf (28643, 236)) (BinTree.leaf (28663, 236)))))

private lemma witnessChunk28663_26_prime :
    witnessChunk28663_26.allProp (fun x ↦ x.1.Prime) := by
  dsimp only [witnessChunk28663_26]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private lemma witnessChunk28663_26_pow :
    witnessChunk28663_26.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
  dsimp only [witnessChunk28663_26]
  simp only [BinTree.allProp_leaf, BinTree.allProp_node]
  norm_num

private def witnessTree28663 : BinTree (ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node witnessChunk28663_0 (
  BinTree.node witnessChunk28663_1 witnessChunk28663_2)) (
  BinTree.node witnessChunk28663_3 (BinTree.node
  witnessChunk28663_4 witnessChunk28663_5))) (BinTree.node (BinTree.node
  witnessChunk28663_6 (BinTree.node witnessChunk28663_7
  witnessChunk28663_8)) (BinTree.node (BinTree.node
  witnessChunk28663_9 witnessChunk28663_10) (BinTree.node
  witnessChunk28663_11 witnessChunk28663_12)))) (BinTree.node (BinTree.node (
  BinTree.node witnessChunk28663_13 (BinTree.node
  witnessChunk28663_14 witnessChunk28663_15)) (BinTree.node (BinTree.node
  witnessChunk28663_16 witnessChunk28663_17) (BinTree.node
  witnessChunk28663_18 witnessChunk28663_19))) (BinTree.node (
  BinTree.node witnessChunk28663_20 (BinTree.node
  witnessChunk28663_21 witnessChunk28663_22)) (BinTree.node (BinTree.node
  witnessChunk28663_23 witnessChunk28663_24) (BinTree.node
  witnessChunk28663_25 witnessChunk28663_26))))

private lemma witnessTree28663_all_prime :
    witnessTree28663.allProp (fun x ↦ x.1.Prime) :=
  ⟨⟨⟨⟨witnessChunk28663_0_prime, ⟨witnessChunk28663_1_prime, witnessChunk28663_2_prime⟩⟩,
  ⟨witnessChunk28663_3_prime, ⟨witnessChunk28663_4_prime, witnessChunk28663_5_prime⟩⟩⟩,
  ⟨⟨witnessChunk28663_6_prime, ⟨witnessChunk28663_7_prime, witnessChunk28663_8_prime⟩⟩,
  ⟨⟨witnessChunk28663_9_prime, witnessChunk28663_10_prime⟩, ⟨witnessChunk28663_11_prime,
  witnessChunk28663_12_prime⟩⟩⟩⟩, ⟨⟨⟨witnessChunk28663_13_prime, ⟨witnessChunk28663_14_prime,
  witnessChunk28663_15_prime⟩⟩, ⟨⟨witnessChunk28663_16_prime, witnessChunk28663_17_prime⟩,
  ⟨witnessChunk28663_18_prime, witnessChunk28663_19_prime⟩⟩⟩, ⟨⟨witnessChunk28663_20_prime,
  ⟨witnessChunk28663_21_prime, witnessChunk28663_22_prime⟩⟩, ⟨⟨witnessChunk28663_23_prime,
  witnessChunk28663_24_prime⟩, ⟨witnessChunk28663_25_prime, witnessChunk28663_26_prime⟩⟩⟩⟩⟩

private lemma witnessTree28663_all_pow :
    witnessTree28663.allProp (fun x ↦ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) :=
  ⟨⟨⟨⟨witnessChunk28663_0_pow, ⟨witnessChunk28663_1_pow, witnessChunk28663_2_pow⟩⟩,
  ⟨witnessChunk28663_3_pow, ⟨witnessChunk28663_4_pow, witnessChunk28663_5_pow⟩⟩⟩,
  ⟨⟨witnessChunk28663_6_pow, ⟨witnessChunk28663_7_pow, witnessChunk28663_8_pow⟩⟩,
  ⟨⟨witnessChunk28663_9_pow, witnessChunk28663_10_pow⟩, ⟨witnessChunk28663_11_pow,
  witnessChunk28663_12_pow⟩⟩⟩⟩, ⟨⟨⟨witnessChunk28663_13_pow, ⟨witnessChunk28663_14_pow,
  witnessChunk28663_15_pow⟩⟩, ⟨⟨witnessChunk28663_16_pow, witnessChunk28663_17_pow⟩,
  ⟨witnessChunk28663_18_pow, witnessChunk28663_19_pow⟩⟩⟩, ⟨⟨witnessChunk28663_20_pow,
  ⟨witnessChunk28663_21_pow, witnessChunk28663_22_pow⟩⟩, ⟨⟨witnessChunk28663_23_pow,
  witnessChunk28663_24_pow⟩, ⟨witnessChunk28663_25_pow, witnessChunk28663_26_pow⟩⟩⟩⟩⟩

/-- Explicit lower bound for every $n \ge 28663$:
$\frac{55}{10} < \sum_{p \le n,\, p \not\equiv 1 \pmod 4} \frac{\log p}{p - 1}$. -/
theorem fifty_five_div_ten_lt_sumLogDivPredNotModFourOne_of_ge_28663 {n : ℕ} (hn : 28663 ≤ n) :
    55 / 10 < sumLogDivPredNotModFourOne n := by
  have h28663 : 55 / 10 < sumLogDivPredNotModFourOne 28663 := by
    have hsort : witnessTree28663.sortedBy (fun x ↦ x.1) :=
      witnessTree28663.sortedBy_of_isSortedBy _ (by decide)
    have hcond1 : witnessTree28663.allProp (fun x ↦ x.1 ≤ 28663 ∧ x.1 % 4 ≠ 1) := by
      have h := witnessTree28663.allProp_of_allBool
        (fun x ↦ decide (x.1 ≤ 28663) && decide (x.1 % 4 ≠ 1)) (by decide)
      have hconv :
          ∀ t : BinTree (ℕ × ℕ),
            t.allProp (fun x ↦ (decide (x.1 ≤ 28663) && decide (x.1 % 4 ≠ 1)) = true) →
              t.allProp (fun x ↦ x.1 ≤ 28663 ∧ x.1 % 4 ≠ 1) := by
        intro t
        induction t with
        | leaf x =>
          intro hx
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
          exact hx
        | node l r ihl ihr =>
          rintro ⟨hl, hr⟩
          exact ⟨ihl hl, ihr hr⟩
      exact hconv witnessTree28663 h
    have hprop :
        witnessTree28663.allProp (fun x ↦
          x.1 ≤ 28663 ∧ x.1.Prime ∧ x.1 % 4 ≠ 1 ∧ (2 : ℕ) ^ x.2 ≤ x.1 ^ 16) := by
      rw [BinTree.allProp_iff_and]
      refine ⟨?_, ?_⟩
      · have h := hcond1
        rw [BinTree.allProp_iff_and] at h
        exact h.1
      · rw [BinTree.allProp_iff_and]
        refine ⟨witnessTree28663_all_prime, ?_⟩
        rw [BinTree.allProp_iff_and]
        refine ⟨?_, witnessTree28663_all_pow⟩
        have h := hcond1
        rw [BinTree.allProp_iff_and] at h
        exact h.2
    have hnum :
        witnessTree28663.fold
          (fun x ↦ (1000000000000 * x.2) / (16 * (x.1 - 1))) (· + ·) =
          7949457005971 := by
      decide
    have hge := witnessTree28663.bound_sumLogDivPredNotModFourOne
      (fun x ↦ x.1) (fun x ↦ x.2)
      (by decide : 1 ≤ 16) (by decide : 1 ≤ 1000000000000) hsort hprop
    rw [hnum] at hge
    push_cast at hge
    have hlog_lo := Real.log_two_gt_d9
    linarith
  exact h28663.trans_le (sumLogDivPredNotModFourOne_mono hn)

/-- For every $n \ge 28663$, $P_n$ is not a square. -/
theorem not_isSquare_sqPlusOneProd_of_ge_28663 {n : ℕ} (hn : 28663 ≤ n) :
    ¬ IsSquare (sqPlusOneProd n) := by
  intro hsq
  have hup := sumLogDivPredNotModFourOne_lt_of_isSquare_of_ge (by omega : 100 ≤ n) hsq
  have hlo := fifty_five_div_ten_lt_sumLogDivPredNotModFourOne_of_ge_28663 hn
  linarith

end

end Papers.arxiv_2411_00012
