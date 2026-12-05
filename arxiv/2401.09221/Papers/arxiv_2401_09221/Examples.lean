module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Zadok, Nadav Voloch, Noa Voloch-Bloch,
   Maor Meir Hajaj, "Multiple Subset Problem as an encryption scheme for communication",
   arXiv:2401.09221, https://arxiv.org/abs/2401.09221. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09221.Defs
public import Papers.arxiv_2401_09221.Encryption

/-!
# Verification of All Worked Examples (Table 1, Figures 1–2, Tables 2–3)

This module formally verifies every concrete MISSP and encryption/decryption example presented in
Zadok, Voloch, Voloch-Bloch, and Hajaj (*"Multiple Subset Problem as an encryption scheme for
communication"*, `arXiv:2401.09221`):

- **Table 1 (§2–§3)**: Set `A` has unique common nonempty subset sum `49` (suitable for
  encryption); Set `B` has `0` common nonempty subset sums (unsuitable); Set `C` has exactly `2`
  common nonempty subset sums `{10, 21}` (unsuitable).
- **Figures 1–2 (§3)**: The 32-digit ciphertext `55495458205016966826278532461565` under private
  key `(K_n = 4, K_d = 2)` (hence `m = 4`) decomposes into four 8-digit blocks, then into four
  4-element sets of 2-digit integers, and uniquely decrypts to `112`; re-serializing the grid
  recovers the exact ciphertext (Fig. 2).
- **Table 2 (§4)**: The 176-digit ciphertext under `(n = 4, m = 11, d = 4)` decomposes into the
  four 11-element sets `A₁..A₄` and uniquely decrypts to `26931` (additionally proving that
  deduplicating the repeated entry `3931` in `A₃` eliminates `26931` as a subset sum).
- **Table 3 (§4)**: The 108-digit ciphertext under `(n = 4, m = 9, d = 3)` decomposes into the
  four 9-element sets `A₁..A₄` (including `A₄ = [711, 109, 183, 474, 250, 893, 534, 771, 926]`
  decoded directly from the ciphertext string) and uniquely decrypts to `2942`.

## Main results

- `Papers.arxiv_2401_09221.table1A_isSingular`, `Papers.arxiv_2401_09221.table1B_not_mem_MISSP`,
  `Papers.arxiv_2401_09221.table1C_commonSubsetSums`
- `Papers.arxiv_2401_09221.fig1_decompose`, `Papers.arxiv_2401_09221.fig1_decrypt`,
  `Papers.arxiv_2401_09221.fig2_serialize`
- `Papers.arxiv_2401_09221.table2_decompose`, `Papers.arxiv_2401_09221.table2_isSingular`,
  `Papers.arxiv_2401_09221.table2_decrypt`, `Papers.arxiv_2401_09221.table2_dedup_no_26931`
- `Papers.arxiv_2401_09221.table3_decompose`, `Papers.arxiv_2401_09221.table3_isSingular`,
  `Papers.arxiv_2401_09221.table3_decrypt`
-/

public section

namespace Papers.arxiv_2401_09221

/-! ### Table 1: Small-Scale MISSP Examples (§2–§3) -/

/-- Table 1, Set `A` (`arXiv:2401.09221`, §3 Table 1). -/
@[expose] def table1A : List (List ℕ) :=
  [[22, 4, 23, 16], [8, 3, 17, 21], [8, 13, 9, 19]]

/-- Table 1, Set `B` (`arXiv:2401.09221`, §3 Table 1). -/
@[expose] def table1B : List (List ℕ) :=
  [[22, 3, 20, 15], [5, 1, 17, 21], [8, 10, 7, 19], [23, 5, 26, 19, 4]]

/-- Table 1, Set `C` (`arXiv:2401.09221`, §3 Table 1). -/
@[expose] def table1C : List (List ℕ) :=
  [[8, 15, 11, 9, 1], [13, 2, 7, 1], [18, 11, 10, 19]]

/-- Table 1, Set `A` has unique common nonempty subset sum `49`, so it is suitable for MISSP
encryption (`22 + 23 + 4 = 49`, `17 + 21 + 8 + 3 = 49`, `13 + 9 + 8 + 19 = 49`). -/
theorem table1A_isSingular : IsSingular ⟨table1A⟩ 49 :=
  isSingular_iff_solveMISSP_eq_singleton.mpr rfl

/-- Table 1, Set `A` has `commonSubsetSums ⟨table1A⟩ = {49}`. -/
theorem table1A_commonSubsetSums : commonSubsetSums ⟨table1A⟩ = {49} :=
  isSingular_iff_commonSubsetSums_eq_singleton.mp table1A_isSingular

/-- Table 1, Set `B` has no common nonempty subset sum (`None`), so it is unsuitable for MISSP
encryption. -/
theorem table1B_commonSubsetSums : commonSubsetSums ⟨table1B⟩ = ∅ :=
  commonSubsetSums_eq_empty_iff.mpr rfl

/-- Table 1, Set `B` does not belong to `MISSP`. -/
theorem table1B_not_mem_MISSP : (⟨table1B⟩ : MISSPInstance) ∉ MISSP := by
  rw [mem_MISSP_iff_commonSubsetSums_nonempty, table1B_commonSubsetSums]
  simp

/-- Table 1, Set `C` has exactly two common nonempty subset sums: `10` and `21`. -/
theorem table1C_commonSubsetSums : commonSubsetSums ⟨table1C⟩ = {10, 21} := by
  have h : solveMISSP table1C = [10, 21] := rfl
  ext s
  simp [mem_commonSubsetSums_iff, ← mem_solveMISSP_iff, h]

/-- Table 1, Set `C` violates the singularity constraint (it has two distinct solutions). -/
theorem table1C_not_isSingular (s : ℕ) : ¬ IsSingular ⟨table1C⟩ s := by
  intro h
  have hu := (isSingular_iff.mp h).2
  have h10 : 10 = s :=
    hu 10 ((mem_commonSubsetSums_iff).mp (by rw [table1C_commonSubsetSums]; simp))
  have h21 : 21 = s :=
    hu 21 ((mem_commonSubsetSums_iff).mp (by rw [table1C_commonSubsetSums]; simp))
  omega

/-! ### Figures 1 and 2: Decryption and Encryption Walkthrough (§3) -/

/-- The 32-digit ciphertext `55495458205016966826278532461565` from §3, Fig. 1–2. -/
@[expose] def fig1Ciphertext : List ℕ :=
  [5, 5, 4, 9, 5, 4, 5, 8,
   2, 0, 5, 0, 1, 6, 9, 6,
   6, 8, 2, 6, 2, 7, 8, 5,
   3, 2, 4, 6, 1, 5, 6, 5]

/-- The 2D integer grid from §3, Fig. 1–2. -/
@[expose] def fig1Grid : List (List ℕ) :=
  [[55, 49, 54, 58], [20, 50, 16, 96], [68, 26, 27, 85], [32, 46, 15, 65]]

/-- Stage 1 of Fig. 1: decomposing `fig1Ciphertext` into `K_n = 4` 8-digit integers produces
`[55495458, 20501696, 68262785, 32461565]`. -/
theorem fig1_stage1 :
    (chunks 8 fig1Ciphertext).map (fromDigits 10) =
      [55495458, 20501696, 68262785, 32461565] := rfl

/-- Stage 2 of Fig. 1: sets-first and items-first decomposition both yield `fig1Grid`. -/
theorem fig1_decompose :
    decomposeSetsFirst 10 4 2 fig1Ciphertext = fig1Grid ∧
    decomposeItemsFirst 10 4 2 fig1Ciphertext = fig1Grid :=
  ⟨rfl, rfl⟩

/-- Stage 3 of Fig. 1: `fig1Grid` has unique common nonempty subset sum `112`
(`54 + 58`, `96 + 16`, `85 + 27`, `65 + 15 + 32`). -/
theorem fig1_isSingular : IsSingular ⟨fig1Grid⟩ 112 :=
  isSingular_iff_solveMISSP_eq_singleton.mpr rfl

/-- Full decryption of Fig. 1 agrees across all three key pairs `(m, d) = (4, 2)`,
`(n, d) = (4, 2)`, and `(n, m) = (4, 4)` and yields `some 112`. -/
theorem fig1_decrypt :
    decryptCiphertext 10 4 2 fig1Ciphertext = some 112 ∧
    decryptWithND 10 4 2 fig1Ciphertext = some 112 ∧
    decryptWithNM 10 4 4 fig1Ciphertext = some 112 :=
  ⟨rfl, rfl, rfl⟩

/-- Fig. 2 reverse process: serializing `fig1Grid` with `d = 2` digits recovers
`fig1Ciphertext`. -/
theorem fig2_serialize : serializeGrid 10 2 fig1Grid = fig1Ciphertext := rfl

/-! ### Table 2: Four 11-Element Sets of 4-Digit Integers (§4) -/

/-- The 176-digit ciphertext from §4, Table 2 (`n = 4`, `m = 11`, `d = 4`), grouped by its four
44-digit row blocks. -/
@[expose] def table2Ciphertext : List ℕ :=
  [3, 5, 4, 9, 3, 1, 3, 1, 7, 4, 8, 8, 1, 3, 1, 5, 4, 4, 5, 8, 7, 3, 6, 5,
   2, 8, 5, 5, 2, 7, 4, 0, 7, 0, 4, 8, 6, 2, 2, 9, 8, 2, 2, 8] ++
  [2, 9, 2, 9, 5, 4, 5, 5, 4, 9, 5, 8, 9, 8, 5, 4, 5, 1, 4, 0, 6, 6, 8, 4,
   4, 2, 2, 1, 9, 6, 4, 4, 3, 3, 1, 1, 5, 1, 3, 8, 4, 9, 2, 9] ++
  [2, 2, 1, 8, 2, 8, 5, 6, 7, 9, 3, 4, 5, 1, 4, 8, 1, 6, 8, 5, 3, 1, 6, 1,
   2, 5, 8, 3, 6, 9, 2, 9, 5, 6, 5, 4, 3, 9, 3, 1, 3, 9, 3, 1] ++
  [6, 5, 9, 7, 1, 9, 2, 5, 9, 0, 1, 2, 6, 0, 7, 9, 9, 4, 6, 6, 5, 1, 5, 3,
   1, 8, 9, 7, 3, 1, 3, 6, 9, 9, 8, 9, 7, 5, 3, 0, 1, 8, 9, 5]

/-- The 4 × 11 grid of 4-digit integers from §4, Table 2. -/
@[expose] def table2Grid : List (List ℕ) :=
  [[3549, 3131, 7488, 1315, 4458, 7365, 2855, 2740, 7048, 6229, 8228],
   [2929, 5455, 4958, 9854, 5140, 6684, 4221, 9644, 3311, 5138, 4929],
   [2218, 2856, 7934, 5148, 1685, 3161, 2583, 6929, 5654, 3931, 3931],
   [6597, 1925, 9012, 6079, 9466, 5153, 1897, 3136, 9989, 7530, 1895]]

/-- Table 2 ciphertext decomposes into `table2Grid` and re-serializes identically. -/
theorem table2_decompose :
    decomposeSetsFirst 10 11 4 table2Ciphertext = table2Grid ∧
    serializeGrid 10 4 table2Grid = table2Ciphertext := by
  have h1 : [3549, 3131, 7488, 1315, 4458, 7365, 2855, 2740, 7048, 6229, 8228].flatMap
      (toFixedDigits 10 4) =
      [3, 5, 4, 9, 3, 1, 3, 1, 7, 4, 8, 8, 1, 3, 1, 5, 4, 4, 5, 8, 7, 3, 6, 5,
       2, 8, 5, 5, 2, 7, 4, 0, 7, 0, 4, 8, 6, 2, 2, 9, 8, 2, 2, 8] := rfl
  have h2 : [2929, 5455, 4958, 9854, 5140, 6684, 4221, 9644, 3311, 5138, 4929].flatMap
      (toFixedDigits 10 4) =
      [2, 9, 2, 9, 5, 4, 5, 5, 4, 9, 5, 8, 9, 8, 5, 4, 5, 1, 4, 0, 6, 6, 8, 4,
       4, 2, 2, 1, 9, 6, 4, 4, 3, 3, 1, 1, 5, 1, 3, 8, 4, 9, 2, 9] := rfl
  have h3 : [2218, 2856, 7934, 5148, 1685, 3161, 2583, 6929, 5654, 3931, 3931].flatMap
      (toFixedDigits 10 4) =
      [2, 2, 1, 8, 2, 8, 5, 6, 7, 9, 3, 4, 5, 1, 4, 8, 1, 6, 8, 5, 3, 1, 6, 1,
       2, 5, 8, 3, 6, 9, 2, 9, 5, 6, 5, 4, 3, 9, 3, 1, 3, 9, 3, 1] := rfl
  have h4 : [6597, 1925, 9012, 6079, 9466, 5153, 1897, 3136, 9989, 7530, 1895].flatMap
      (toFixedDigits 10 4) =
      [6, 5, 9, 7, 1, 9, 2, 5, 9, 0, 1, 2, 6, 0, 7, 9, 9, 4, 6, 6, 5, 1, 5, 3,
       1, 8, 9, 7, 3, 1, 3, 6, 9, 9, 8, 9, 7, 5, 3, 0, 1, 8, 9, 5] := rfl
  have hser : serializeGrid 10 4 table2Grid = table2Ciphertext := by
    simp only [table2Grid, table2Ciphertext, serializeGrid_cons, serializeGrid_nil,
      List.append_nil, h1, h2, h3, h4, List.append_assoc]
  refine ⟨?_, hser⟩
  rw [← hser]
  exact decomposeSetsFirst_serializeGrid (by omega) (by omega) (by decide) (by decide)

/-- Explicit verification of the four summations to `26931` reported in Table 2. -/
theorem table2_witness_26931 : IsCommonSubsetSum ⟨table2Grid⟩ 26931 := by
  rw [isCommonSubsetSum_iff]
  refine ⟨by simp [table2Grid], fun A hA ↦ ?_⟩
  simp only [table2Grid, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact isNonemptySubsetSum_of_sublist (B := [3549, 7365, 2740, 7048, 6229])
      (by decide) (by simp) rfl
  · exact isNonemptySubsetSum_of_sublist (B := [2929, 5455, 4958, 5140, 3311, 5138])
      (by decide) (by simp) rfl
  · exact isNonemptySubsetSum_of_sublist (B := [2218, 1685, 2583, 6929, 5654, 3931, 3931])
      (by decide) (by simp) rfl
  · exact isNonemptySubsetSum_of_sublist (B := [6597, 9012, 1897, 7530, 1895])
      (by decide) (by simp) rfl

/-- Table 2 has unique common nonempty subset sum `26931`, verified via radix-2 trie
subset-sum intersection (`isSingular_of_natTrie`). -/
theorem table2_isSingular : IsSingular ⟨table2Grid⟩ 26931 :=
  isSingular_of_natTrie 7 (by decide) table2_witness_26931 rfl

/-- Full decryption of Table 2 yields `some 26931`. -/
theorem table2_decrypt : decryptCiphertext 10 11 4 table2Ciphertext = some 26931 := by
  rw [← table2_decompose.2]
  exact decryptCiphertext_serializeGrid (b := 10) (by omega)
    ⟨4, 11, 4, by omega, by omega, by omega⟩
    (by decide) (by decide) (by decide) table2_isSingular

/-- Multiplicity necessity in Table 2: deduplicating the repeated entry `3931` in `A₃` eliminates
`26931` as a nonempty subset sum of `A₃`, confirming that MISSP rows must be modeled as multisets
(lists) rather than deduplicated sets. -/
theorem table2_dedup_no_26931 :
    ¬ IsNonemptySubsetSum [2218, 2856, 7934, 5148, 1685, 3161, 2583, 6929, 5654, 3931] 26931 := by
  intro hsum
  have hsub : IsSubsetSum
      ([2218, 2856, 7934, 5148, 1685] ++ [3161, 2583, 6929, 5654, 3931]) 26931 :=
    isSubsetSum_of_isNonemptySubsetSum hsum
  have htrue := (twoPointerSum_sortedSums_iff
    [2218, 2856, 7934, 5148, 1685] [3161, 2583, 6929, 5654, 3931] 26931).mpr hsub
  have hfalse : twoPointerSum 26931
      (sortedSums [2218, 2856, 7934, 5148, 1685])
      (sortedSums [3161, 2583, 6929, 5654, 3931]).reverse = false := rfl
  rw [hfalse] at htrue
  cases htrue

/-! ### Table 3: Four 9-Element Sets of 3-Digit Integers (§4) -/

/-- The 108-digit ciphertext from §4, Table 3 (`n = 4`, `m = 9`, `d = 3`), grouped by its four
27-digit row blocks. -/
@[expose] def table3Ciphertext : List ℕ :=
  [7, 9, 9, 9, 8, 3, 3, 4, 2, 7, 6, 7, 1, 5, 2, 5, 7, 7, 2, 4, 2, 6, 6, 3, 4, 4, 1] ++
  [7, 4, 0, 9, 8, 5, 6, 7, 1, 6, 7, 8, 7, 2, 0, 8, 4, 5, 4, 7, 2, 5, 5, 9, 6, 4, 6] ++
  [2, 0, 8, 9, 7, 8, 6, 7, 8, 2, 4, 9, 2, 9, 5, 8, 7, 5, 5, 0, 6, 1, 6, 2, 2, 0, 4] ++
  [7, 1, 1, 1, 0, 9, 1, 8, 3, 4, 7, 4, 2, 5, 0, 8, 9, 3, 5, 3, 4, 7, 7, 1, 9, 2, 6]

/-- The 4 × 9 grid of 3-digit integers decoded from §4, Table 3 (including `A₄` decoded directly
from the last 27 digits of `table3Ciphertext`). -/
@[expose] def table3Grid : List (List ℕ) :=
  [[799, 983, 342, 767, 152, 577, 242, 663, 441],
   [740, 985, 671, 678, 720, 845, 472, 559, 646],
   [208, 978, 678, 249, 295, 875, 506, 162, 204],
   [711, 109, 183, 474, 250, 893, 534, 771, 926]]

/-- Table 3 ciphertext decomposes into `table3Grid` and re-serializes identically. -/
theorem table3_decompose :
    decomposeSetsFirst 10 9 3 table3Ciphertext = table3Grid ∧
    serializeGrid 10 3 table3Grid = table3Ciphertext := by
  have h1 : [799, 983, 342, 767, 152, 577, 242, 663, 441].flatMap (toFixedDigits 10 3) =
      [7, 9, 9, 9, 8, 3, 3, 4, 2, 7, 6, 7, 1, 5, 2, 5, 7, 7, 2, 4, 2, 6, 6, 3, 4, 4, 1] := rfl
  have h2 : [740, 985, 671, 678, 720, 845, 472, 559, 646].flatMap (toFixedDigits 10 3) =
      [7, 4, 0, 9, 8, 5, 6, 7, 1, 6, 7, 8, 7, 2, 0, 8, 4, 5, 4, 7, 2, 5, 5, 9, 6, 4, 6] := rfl
  have h3 : [208, 978, 678, 249, 295, 875, 506, 162, 204].flatMap (toFixedDigits 10 3) =
      [2, 0, 8, 9, 7, 8, 6, 7, 8, 2, 4, 9, 2, 9, 5, 8, 7, 5, 5, 0, 6, 1, 6, 2, 2, 0, 4] := rfl
  have h4 : [711, 109, 183, 474, 250, 893, 534, 771, 926].flatMap (toFixedDigits 10 3) =
      [7, 1, 1, 1, 0, 9, 1, 8, 3, 4, 7, 4, 2, 5, 0, 8, 9, 3, 5, 3, 4, 7, 7, 1, 9, 2, 6] := rfl
  have hser : serializeGrid 10 3 table3Grid = table3Ciphertext := by
    simp only [table3Grid, table3Ciphertext, serializeGrid_cons, serializeGrid_nil,
      List.append_nil, h1, h2, h3, h4, List.append_assoc]
  refine ⟨?_, hser⟩
  rw [← hser]
  exact decomposeSetsFirst_serializeGrid (by omega) (by omega) (by decide) (by decide)

/-- Explicit verification of the four summations to `2942` for Table 3 (`A₁..A₃` as printed,
plus `711 + 534 + 771 + 926 = 2942` for `A₄`). -/
theorem table3_witness_2942 : IsCommonSubsetSum ⟨table3Grid⟩ 2942 := by
  rw [isCommonSubsetSum_iff]
  refine ⟨by simp [table3Grid], fun A hA ↦ ?_⟩
  simp only [table3Grid, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact isNonemptySubsetSum_of_sublist (B := [342, 767, 152, 577, 663, 441])
      (by decide) (by simp) rfl
  · exact isNonemptySubsetSum_of_sublist (B := [985, 678, 720, 559])
      (by decide) (by simp) rfl
  · exact isNonemptySubsetSum_of_sublist (B := [978, 678, 249, 875, 162])
      (by decide) (by simp) rfl
  · exact isNonemptySubsetSum_of_sublist (B := [711, 534, 771, 926])
      (by decide) (by simp) rfl

/-- Table 3 has unique common nonempty subset sum `2942`, verified via radix-2 trie
subset-sum intersection (`isSingular_of_natTrie`). -/
theorem table3_isSingular : IsSingular ⟨table3Grid⟩ 2942 :=
  isSingular_of_natTrie 4 (by decide) table3_witness_2942 rfl

/-- Full decryption of Table 3 yields `some 2942`. -/
theorem table3_decrypt : decryptCiphertext 10 9 3 table3Ciphertext = some 2942 := by
  rw [← table3_decompose.2]
  exact decryptCiphertext_serializeGrid (b := 10) (by omega)
    ⟨4, 9, 3, by omega, by omega, by omega⟩
    (by decide) (by decide) (by decide) table3_isSingular

end Papers.arxiv_2401_09221
