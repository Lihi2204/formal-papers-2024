module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Hetman, "Steiner systems
   S(2,6,121/126), S(2,7,169) based on difference families", arXiv:2401.08274,
   https://arxiv.org/abs/2401.08274. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.ProjectiveSteiner
public import PaperLib.Combinatorics.DifferenceFamily.Defs
public import PaperLib.Combinatorics.DifferenceFamily.Development
public import PaperLib.Combinatorics.DifferenceFamily.Mirroring
public import Papers.arxiv_2401_08274.Defs
import Papers.arxiv_2401_08274.Section2
public import Papers.arxiv_2401_08274.SkewCentroidInvariant

/-!
# Example 2: The `8` Base `(126, 6, 6, 1)` Relative Difference Families and `64` Designs

Formalization of Example 2 (`main.tex` lines 49–60,
`arXiv:2401.08274`, source dated 2025-04-09):

1. **Relative difference-family verification (`ex2Base_isRelativeDifferenceFamily`,
   `ex2Mirroring_isRelativeDifferenceFamily`)**: all `8` base families `ex2Base idx` (`idx : Fin 8`)
   and all `8 × 8 = 64` reduced mirrorings `ex2Mirroring idx mask` (`mask : Fin 8`) are
   `(126, 6, 6, 1)` relative difference families in `ZMod 126` relative to the order-`6`
   subgroup `ZMod.zmodOrderSubgroup 126 6` whose coset block is the omitted short block
   `ex2ShortBlock = {0, 21, 42, 63, 84, 105}`.
2. **Short-block cosets and mirroring reduction (`ex2ShortBlock_cosets`,
   `ex2Mirroring_reduction`)**: `ex2ShortBlock` generates `126 / 6 = 21` cosets in
   `Finset.subgroupBlockCosets (ZMod.zmodOrderSubgroup 126 6)`, and selective mirroring via
   `Finset.mirrorFamily` preserves `(126, 6, 6, 1)` relative difference families while reducing
   modulo multiplier equivalence to `2 ^ (126 / (6 * 5) - 1) = 8` reduced masks with `s 0 = false`.
3. **Steiner system development (`ex2Mirroring_develops_steiner`)**: adjoining the `21` cosets of
   `ex2ShortBlock` to the `4 * 126 = 504` full-orbit translates via
   `Finset.subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup 126 6)` produces a
   `(126, 6, 1)`-BIBD and `Configuration.IsSteinerTwoDesign` (Steiner system `S(2, 6, 126)`) with
   `525` blocks containing `ex2ShortBlock`.
4. **Pairwise multiplier non-equivalence (`ex2Mirroring_pairwise_not_multiplierEquiv`)**: all `64`
   mirrored `(126, 6, 6, 1)` relative difference families are pairwise non-equivalent under
   `Finset.AreMultiplierEquiv`, certified via distinct `listFamilySkewCentroidSig 126 [2]`
   signatures (`ex2Mirroring_sig_eq`).

## Main declarations

- `ex2Base_isRelativeDifferenceFamily`, `ex2Mirroring_isRelativeDifferenceFamily`,
  `ex2ShortBlock_cosets`, `ex2Mirroring_reduction`, `ex2Mirroring_develops_steiner`,
  `ex2ExpectedSigs`, `ex2Mirroring_sig_eq`, `ex2Mirroring_pairwise_not_multiplierEquiv`.

## Source correspondence

Anchored to Section 3, Example 2 (`main.tex` lines 49–60,
`arXiv:2401.08274`, source dated 2025-04-09). Note that the exhaustive claim that `ex2BaseLists`
lists *all* base `(126, 6, 6, 1)` relative difference families up to mirroring and multiplier
equivalence reflects the author's external computer search (`main.tex` lines 21, 30, 49).

## Formalization Notes

None (the short-orbit subgroup formula discrepancy on `main.tex` line 28 is formalized in
`Section2.lean` via `ex2WrongShortBlock_card_ne` and `zmodOrderSubgroup_shortOrbit_repair`).
-/

public section

namespace Papers.arxiv_2401_08274

open ZMod
open scoped Finset

section Example2Verification

private lemma ex2BaseLists_getD_wf (idx : Fin 8) :
    (ex2BaseLists.getD idx.1 []).length = 4 ∧
      ∀ B ∈ ex2BaseLists.getD idx.1 [],
        (B.head? = some 0 ∧ 2 ≤ B.length) ∧
          B.length = 6 ∧ B.Nodup ∧ ∀ x ∈ B, x < 126 := by
  have hwf := ex2BaseLists_wf
  have hi : idx.1 < ex2BaseLists.length := by rw [hwf.1]; exact idx.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hwf.2 ex2BaseLists[idx.1] (List.getElem_mem hi)

private lemma ex2Base_diffs_sorted :
    ∀ idx : Fin 8,
      listInsSort (fun a b : ℕ ↦ decide (a ≤ b))
        (listFamilyDiffs 126 (ex2BaseLists.getD idx.1 []) ++
          (List.range' 1 5).map (· * (126 / 6))) = List.range' 1 125 := by
  decide

/-- Each of the `8` base families `ex2Base idx` (`idx : Fin 8`) from Example 2 (`main.tex`
lines 51–58) is a `(126, 6, 6, 1)` relative difference family in `ZMod 126` relative to
`ZMod.zmodOrderSubgroup 126 6`. -/
theorem ex2Base_isRelativeDifferenceFamily (idx : Fin 8) :
    Finset.IsRelativeDifferenceFamily 126 6 6 1 (zmodOrderSubgroup 126 6) (ex2Base idx) := by
  have hwf := ex2BaseLists_getD_wf idx
  refine isRelativeDifferenceFamily_listFamilyToZMod_of_mergeSort_eq (by decide) (by decide) hwf.1
    (fun B hB ↦ (hwf.2 B hB).2) ?_
  rw [mergeSort_nat_eq_listInsSort]
  exact ex2Base_diffs_sorted idx

/-- Every one of the `8 × 8 = 64` mirrored families `ex2Mirroring idx mask`
(`idx : Fin 8`, `mask : Fin 8`) is a `(126, 6, 6, 1)` relative difference family in `ZMod 126`
relative to `ZMod.zmodOrderSubgroup 126 6` (`main.tex` line 49). -/
theorem ex2Mirroring_isRelativeDifferenceFamily (idx : Fin 8) (mask : Fin 8) :
    Finset.IsRelativeDifferenceFamily 126 6 6 1 (zmodOrderSubgroup 126 6)
      (ex2Mirroring idx mask) := by
  have hwf := ex2BaseLists_getD_wf idx
  rw [ex2Mirroring_def, ex2MirrorLists_def,
    isRelativeDifferenceFamily_mirrorNatFamily_iff hwf.1
      (fun B hB ↦ (hwf.2 B hB).1) (fun B hB ↦ (hwf.2 B hB).2.2.2)]
  exact ex2Base_isRelativeDifferenceFamily idx

/-- The omitted short block `ex2ShortBlock = {0, 21, 42, 63, 84, 105}` lies in
`Finset.subgroupBlockCosets (ZMod.zmodOrderSubgroup 126 6)`, and the coset family has
cardinality `126 / 6 = 21` (`main.tex` line 49). -/
theorem ex2ShortBlock_cosets :
    ex2ShortBlock = {0, 21, 42, 63, 84, 105} ∧
      ex2ShortBlock ∈ Finset.subgroupBlockCosets (zmodOrderSubgroup 126 6) ∧
      #(Finset.subgroupBlockCosets (zmodOrderSubgroup 126 6)) = 21 := by
  refine ⟨ex2ShortBlock_eq, ?_, ?_⟩
  · refine Finset.mem_subgroupBlockCosets_iff.mpr ⟨0, ?_⟩
    rw [subgroupCosetFinset_zmodOrderSubgroup (by decide) (by decide), ex2ShortBlock_def]
    ext x; simp
  · have hmul := Finset.card_subgroupBlockCosets (zmodOrderSubgroup 126 6)
    rw [card_zmodOrderSubgroup (by decide) (by decide) (by decide), ZMod.card] at hmul
    omega

/-- Mirroring symmetry and reduced-mask count for each `(126, 6, 6, 1)` base family `ex2Base idx`:
for any Boolean mirror mask `s : Fin 4 → Bool` and centers `c : Fin 4 → ZMod 126`,
`Finset.mirrorFamily c s (ex2Base idx)` is a `(126, 6, 6, 1)` relative difference family, is
multiplier equivalent to its complement `fun i ↦ !s i` and to a reduced mask `s'` with
`s' 0 = false`, and there are `2 ^ (126 / (6 * (6 - 1)) - 1) = 8` reduced masks (`main.tex`
lines 32, 49). -/
theorem ex2Mirroring_reduction (idx : Fin 8) (c : Fin 4 → ZMod 126) (s : Fin 4 → Bool) :
    Finset.IsRelativeDifferenceFamily 126 6 6 1 (zmodOrderSubgroup 126 6)
        (Finset.mirrorFamily c s (ex2Base idx)) ∧
      Finset.AreMultiplierEquiv (Finset.mirrorFamily c s (ex2Base idx))
        (Finset.mirrorFamily c (fun i ↦ !s i) (ex2Base idx)) ∧
      (∃ s' : Fin 4 → Bool, s' 0 = false ∧
        Finset.AreMultiplierEquiv (Finset.mirrorFamily c s (ex2Base idx))
          (Finset.mirrorFamily c s' (ex2Base idx))) ∧
      Fintype.card {m : Fin 4 → Bool // m 0 = false} = 2 ^ (126 / (6 * (6 - 1)) - 1) := by
  have hm := mirroring_preserves_and_reduces (v := 126) (k := 6) (by decide) (by decide) c s
    (ex2Base idx)
  refine ⟨hm.2.1.mpr (ex2Base_isRelativeDifferenceFamily idx), hm.2.2.1, hm.2.2.2.2.1,
    hm.2.2.2.2.2 (Or.inr ⟨zmodOrderSubgroup 126 6, ex2Base_isRelativeDifferenceFamily idx⟩)⟩

/-- Each of the `64` mirrored `(126, 6, 6, 1)` relative difference families `ex2Mirroring idx mask`
develops via `Finset.subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup 126 6)` into a
`(126, 6, 1)`-BIBD and `Configuration.IsSteinerTwoDesign` (Steiner system `S(2, 6, 126)`) on
`ZMod 126` with `4 * 126 + 21 = 525` blocks containing `ex2ShortBlock` (`main.tex` lines 21, 26,
49). -/
theorem ex2Mirroring_develops_steiner (idx : Fin 8) (mask : Fin 8) :
    (Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 126 6)
        (ex2Mirroring idx mask)).IsBIBD 126 6 1 ∧
      Configuration.IsSteinerTwoDesign (ZMod 126)
        (Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 126 6)
          (ex2Mirroring idx mask)) 6 ∧
      #(Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 126 6)
        (ex2Mirroring idx mask)) = 525 ∧
      ex2ShortBlock ∈
        Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 126 6)
          (ex2Mirroring idx mask) := by
  have h := shortOrbit_diffFamily_produces_bibd (ex2Mirroring_isRelativeDifferenceFamily idx mask)
    (by decide)
  exact ⟨h.1, h.2.1, h.2.2.1,
    Finset.mem_subgroupDiffFamilyDevelopment_iff.mpr (Or.inr ex2ShortBlock_cosets.2.1)⟩

/-- Precomputed `listFamilySkewCentroidSig 126 [2]` row for base family `0` across all `8` masks. -/
@[expose]
def ex2Row0 : List (List (List ℕ)) :=
  [ [[4], [4], [4], [5], [5], [5], [6], [7], [7], [9], [9], [10]],
    [[3], [3], [4], [5], [5], [5], [5], [6], [7], [9], [9], [10]],
    [[3], [4], [4], [4], [4], [5], [5], [5], [6], [7], [7], [9]],
    [[3], [4], [4], [5], [5], [5], [5], [5], [5], [6], [7], [9]],
    [[3], [3], [4], [4], [5], [5], [5], [6], [7], [7], [9], [10]],
    [[3], [3], [5], [5], [5], [5], [6], [7], [7], [7], [9], [10]],
    [[3], [3], [3], [4], [4], [4], [4], [4], [5], [6], [10], [10]],
    [[3], [4], [4], [4], [5], [5], [5], [5], [6], [7], [10], [10]] ]

/-- Precomputed `listFamilySkewCentroidSig 126 [2]` row for base family `1` across all `8` masks. -/
@[expose]
def ex2Row1 : List (List (List ℕ)) :=
  [ [[2], [3], [4], [6], [6], [6], [6], [6], [7], [7], [8], [16]],
    [[3], [5], [6], [6], [6], [6], [7], [8], [11], [13], [14], [16]],
    [[2], [4], [4], [6], [6], [6], [6], [7], [7], [8], [8], [13]],
    [[4], [4], [4], [5], [6], [7], [7], [7], [8], [8], [11], [14]],
    [[3], [3], [4], [4], [5], [6], [6], [7], [7], [7], [7], [10]],
    [[2], [3], [3], [4], [6], [6], [6], [7], [10], [11], [13], [14]],
    [[3], [4], [5], [6], [6], [6], [7], [7], [8], [10], [13], [16]],
    [[2], [3], [4], [4], [6], [6], [7], [8], [10], [11], [14], [16]] ]

/-- Precomputed `listFamilySkewCentroidSig 126 [2]` row for base family `2` across all `8` masks. -/
@[expose]
def ex2Row2 : List (List (List ℕ)) :=
  [ [[4], [4], [4], [5], [5], [5], [7], [8], [8], [10], [11], [14]],
    [[3], [5], [5], [5], [5], [6], [6], [8], [8], [8], [10], [11]],
    [[4], [4], [4], [5], [5], [6], [6], [6], [7], [7], [8], [13]],
    [[3], [5], [5], [5], [6], [7], [7], [7], [8], [8], [13], [14]],
    [[3], [3], [4], [4], [7], [7], [7], [8], [10], [11], [12], [14]],
    [[3], [4], [5], [5], [5], [6], [6], [7], [7], [10], [11], [12]],
    [[3], [3], [4], [4], [5], [6], [6], [6], [8], [8], [12], [13]],
    [[3], [4], [5], [5], [5], [5], [6], [7], [8], [12], [13], [14]] ]

/-- Precomputed `listFamilySkewCentroidSig 126 [2]` row for base family `3` across all `8` masks. -/
@[expose]
def ex2Row3 : List (List (List ℕ)) :=
  [ [[2], [6], [6], [6], [7], [7], [7], [8], [9], [10], [10], [11]],
    [[3], [5], [5], [5], [6], [6], [7], [7], [9], [10], [10], [15]],
    [[2], [5], [5], [6], [6], [7], [7], [8], [9], [10], [10], [11]],
    [[3], [5], [6], [6], [6], [7], [9], [10], [10], [11], [11], [15]],
    [[5], [6], [6], [6], [7], [7], [8], [9], [10], [10], [10], [11]],
    [[2], [3], [5], [5], [6], [6], [7], [9], [10], [10], [10], [15]],
    [[5], [5], [5], [6], [6], [7], [8], [9], [9], [9], [10], [11]],
    [[2], [3], [6], [6], [6], [9], [9], [9], [10], [11], [11], [15]] ]

/-- Precomputed `listFamilySkewCentroidSig 126 [2]` row for base family `4` across all `8` masks. -/
@[expose]
def ex2Row4 : List (List (List ℕ)) :=
  [ [[2], [4], [5], [6], [6], [7], [8], [8], [9], [9], [10], [11]],
    [[2], [3], [4], [6], [6], [6], [7], [8], [8], [8], [10], [11]],
    [[3], [5], [6], [6], [6], [7], [8], [8], [9], [9], [9], [11]],
    [[3], [3], [4], [4], [6], [6], [7], [8], [8], [8], [9], [11]],
    [[2], [3], [4], [4], [5], [5], [6], [6], [8], [8], [9], [10]],
    [[2], [3], [3], [5], [6], [6], [6], [8], [9], [9], [9], [10]],
    [[4], [5], [5], [6], [6], [6], [7], [7], [8], [8], [8], [8]],
    [[3], [4], [5], [6], [6], [7], [7], [8], [8], [8], [9], [9]] ]

/-- Precomputed `listFamilySkewCentroidSig 126 [2]` row for base family `5` across all `8` masks. -/
@[expose]
def ex2Row5 : List (List (List ℕ)) :=
  [ [[1], [4], [4], [7], [7], [8], [8], [9], [10], [10], [10], [10]],
    [[3], [4], [4], [5], [6], [6], [7], [7], [10], [10], [10], [13]],
    [[3], [4], [6], [6], [6], [7], [8], [9], [10], [10], [10], [13]],
    [[1], [3], [3], [4], [5], [6], [6], [6], [7], [8], [13], [13]],
    [[1], [5], [6], [6], [6], [7], [8], [8], [8], [9], [10], [10]],
    [[3], [6], [6], [6], [7], [8], [9], [9], [10], [10], [10], [13]],
    [[3], [4], [5], [6], [6], [8], [8], [9], [10], [10], [10], [13]],
    [[1], [3], [3], [4], [8], [8], [9], [9], [10], [10], [13], [13]] ]

/-- Precomputed `listFamilySkewCentroidSig 126 [2]` row for base family `6` across all `8` masks. -/
@[expose]
def ex2Row6 : List (List (List ℕ)) :=
  [ [[2], [4], [6], [6], [6], [7], [8], [8], [8], [9], [9], [12]],
    [[2], [3], [5], [6], [6], [6], [7], [8], [8], [8], [9], [12]],
    [[2], [6], [6], [6], [6], [7], [8], [8], [8], [8], [9], [12]],
    [[2], [3], [4], [5], [6], [6], [6], [6], [7], [8], [8], [12]],
    [[2], [4], [5], [6], [6], [6], [7], [7], [8], [8], [8], [8]],
    [[2], [3], [5], [5], [6], [6], [6], [8], [8], [8], [8], [9]],
    [[2], [5], [6], [6], [6], [6], [7], [7], [8], [8], [8], [9]],
    [[2], [3], [4], [5], [5], [6], [6], [6], [6], [8], [9], [9]] ]

/-- Precomputed `listFamilySkewCentroidSig 126 [2]` row for base family `7` across all `8` masks. -/
@[expose]
def ex2Row7 : List (List (List ℕ)) :=
  [ [[4], [4], [5], [5], [7], [7], [8], [9], [10], [11], [12], [15]],
    [[4], [4], [5], [5], [5], [6], [7], [8], [8], [9], [11], [15]],
    [[2], [4], [4], [4], [5], [5], [7], [7], [7], [8], [8], [9]],
    [[2], [4], [4], [4], [5], [6], [7], [7], [8], [9], [10], [12]],
    [[2], [4], [4], [5], [5], [5], [7], [7], [8], [10], [11], [12]],
    [[2], [4], [4], [4], [4], [5], [5], [6], [7], [8], [8], [11]],
    [[4], [5], [5], [5], [5], [5], [7], [7], [7], [8], [8], [15]],
    [[4], [4], [4], [5], [5], [6], [7], [7], [8], [10], [12], [15]] ]

/-- Precomputed `listFamilySkewCentroidSig 126 [2]` signatures for the `8 × 8 = 64` mirrored
`(126, 6, 6, 1)` relative difference families (`ex2ExpectedSigs[idx][mask]`). -/
@[expose]
def ex2ExpectedSigs : List (List (List (List ℕ))) :=
  [ex2Row0, ex2Row1, ex2Row2, ex2Row3, ex2Row4, ex2Row5, ex2Row6, ex2Row7]

private lemma ex2ExpectedSigs_nodup : ex2ExpectedSigs.flatten.Nodup := by
  decide

private lemma ex2ExpectedSigs_shape :
    ex2ExpectedSigs.length = 8 ∧ ∀ row ∈ ex2ExpectedSigs, row.length = 8 := by
  decide

private def ex2CheckMask (idx m : ℕ) : Bool :=
  fastListFamilySkewCentroidSig 126 [2]
    (mirrorNatFamily 126 (2 * m) (ex2BaseLists.getD idx [])) ==
    (ex2ExpectedSigs.getD idx []).getD m []

private lemma ex2_c0a : [0, 1, 2, 3].all (ex2CheckMask 0) = true := by decide
private lemma ex2_c0b : [4, 5, 6, 7].all (ex2CheckMask 0) = true := by decide
private lemma ex2_c1a : [0, 1, 2, 3].all (ex2CheckMask 1) = true := by decide
private lemma ex2_c1b : [4, 5, 6, 7].all (ex2CheckMask 1) = true := by decide
private lemma ex2_c2a : [0, 1, 2, 3].all (ex2CheckMask 2) = true := by decide
private lemma ex2_c2b : [4, 5, 6, 7].all (ex2CheckMask 2) = true := by decide
private lemma ex2_c3a : [0, 1, 2, 3].all (ex2CheckMask 3) = true := by decide
private lemma ex2_c3b : [4, 5, 6, 7].all (ex2CheckMask 3) = true := by decide
private lemma ex2_c4a : [0, 1, 2, 3].all (ex2CheckMask 4) = true := by decide
private lemma ex2_c4b : [4, 5, 6, 7].all (ex2CheckMask 4) = true := by decide
private lemma ex2_c5a : [0, 1, 2, 3].all (ex2CheckMask 5) = true := by decide
private lemma ex2_c5b : [4, 5, 6, 7].all (ex2CheckMask 5) = true := by decide
private lemma ex2_c6a : [0, 1, 2, 3].all (ex2CheckMask 6) = true := by decide
private lemma ex2_c6b : [4, 5, 6, 7].all (ex2CheckMask 6) = true := by decide
private lemma ex2_c7a : [0, 1, 2, 3].all (ex2CheckMask 7) = true := by decide
private lemma ex2_c7b : [4, 5, 6, 7].all (ex2CheckMask 7) = true := by decide

private lemma all_eight_of_halves' {p : ℕ → Bool}
    (ha : [0, 1, 2, 3].all p = true) (hb : [4, 5, 6, 7].all p = true)
    {m : ℕ} (hm : m < 8) : p m = true := by
  interval_cases m
  all_goals first
    | exact List.all_eq_true.mp ha _ (by decide)
    | exact List.all_eq_true.mp hb _ (by decide)

private lemma ex2_all_true {idx m : ℕ} (hidx : idx < 8) (hm : m < 8) :
    ex2CheckMask idx m = true := by
  interval_cases idx
  · exact all_eight_of_halves' ex2_c0a ex2_c0b hm
  · exact all_eight_of_halves' ex2_c1a ex2_c1b hm
  · exact all_eight_of_halves' ex2_c2a ex2_c2b hm
  · exact all_eight_of_halves' ex2_c3a ex2_c3b hm
  · exact all_eight_of_halves' ex2_c4a ex2_c4b hm
  · exact all_eight_of_halves' ex2_c5a ex2_c5b hm
  · exact all_eight_of_halves' ex2_c6a ex2_c6b hm
  · exact all_eight_of_halves' ex2_c7a ex2_c7b hm

/-- For every `idx : Fin 8` and `mask : Fin 8`, the computable skew-centroid signature of
`ex2MirrorLists idx mask` equals `(ex2ExpectedSigs.getD idx.1 []).getD mask.1 []`. -/
theorem ex2Mirroring_sig_eq (idx : Fin 8) (mask : Fin 8) :
    listFamilySkewCentroidSig 126 [2] (ex2MirrorLists idx mask) =
      (ex2ExpectedSigs.getD idx.1 []).getD mask.1 [] := by
  rw [← fastListFamilySkewCentroidSig_eq, ex2MirrorLists_def]
  exact beq_iff_eq.mp (ex2_all_true idx.2 mask.2)

/-- All `8 × 8 = 64` mirrored `(126, 6, 6, 1)` relative difference families
`ex2Mirroring idx mask` are pairwise non-equivalent under `Finset.AreMultiplierEquiv` (`main.tex`
line 49). -/
theorem ex2Mirroring_pairwise_not_multiplierEquiv {idx₁ idx₂ : Fin 8} {mask₁ mask₂ : Fin 8}
    (hne : (idx₁, mask₁) ≠ (idx₂, mask₂)) :
    ¬ Finset.AreMultiplierEquiv (ex2Mirroring idx₁ mask₁) (ex2Mirroring idx₂ mask₂) := by
  have hwf₁ := ex2MirrorLists_wf idx₁ mask₁
  have hwf₂ := ex2MirrorLists_wf idx₂ mask₂
  refine not_areMultiplierEquiv_of_listFamilySkewCentroidSig_ne (v := 126) (t := 4) (by decide) [2]
    hwf₁.1 hwf₂.1 (fun B hB ↦ (hwf₁.2 B hB).2) (fun B hB ↦ (hwf₂.2 B hB).2) ?_
  rw [ex2Mirroring_sig_eq idx₁ mask₁, ex2Mirroring_sig_eq idx₂ mask₂]
  intro hsig_eq
  have hsh := ex2ExpectedSigs_shape
  have hi₁ : idx₁.1 < ex2ExpectedSigs.length := by rw [hsh.1]; exact idx₁.2
  have hi₂ : idx₂.1 < ex2ExpectedSigs.length := by rw [hsh.1]; exact idx₂.2
  have hm₁ : mask₁.1 < (ex2ExpectedSigs[idx₁.1]).length := by
    rw [hsh.2 ex2ExpectedSigs[idx₁.1] (List.getElem_mem hi₁)]; exact mask₁.2
  have hm₂ : mask₂.1 < (ex2ExpectedSigs[idx₂.1]).length := by
    rw [hsh.2 ex2ExpectedSigs[idx₂.1] (List.getElem_mem hi₂)]; exact mask₂.2
  have hget₁ : (ex2ExpectedSigs.getD idx₁.1 []).getD mask₁.1 [] =
      ex2ExpectedSigs[idx₁.1][mask₁.1] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
      List.getElem?_eq_getElem hm₁, Option.getD_some]
  have hget₂ : (ex2ExpectedSigs.getD idx₂.1 []).getD mask₂.1 [] =
      ex2ExpectedSigs[idx₂.1][mask₂.1] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂,
      List.getElem?_eq_getElem hm₂, Option.getD_some]
  rw [hget₁, hget₂] at hsig_eq
  have hflen : ex2ExpectedSigs.flatten.length = 64 := by decide
  have hlt₁ : idx₁.1 * 8 + mask₁.1 < ex2ExpectedSigs.flatten.length := by omega
  have hlt₂ : idx₂.1 * 8 + mask₂.1 < ex2ExpectedSigs.flatten.length := by omega
  have hgd₁ : ex2ExpectedSigs.flatten.getD (idx₁.1 * 8 + mask₁.1) [] =
      (ex2ExpectedSigs.getD idx₁.1 []).getD mask₁.1 [] := by
    fin_cases idx₁ <;> fin_cases mask₁ <;> decide
  have hgd₂ : ex2ExpectedSigs.flatten.getD (idx₂.1 * 8 + mask₂.1) [] =
      (ex2ExpectedSigs.getD idx₂.1 []).getD mask₂.1 [] := by
    fin_cases idx₂ <;> fin_cases mask₂ <;> decide
  have hfeq₁ : ex2ExpectedSigs.flatten[idx₁.1 * 8 + mask₁.1] =
      ex2ExpectedSigs[idx₁.1][mask₁.1] := by
    rw [← hget₁, ← hgd₁, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt₁,
      Option.getD_some]
  have hfeq₂ : ex2ExpectedSigs.flatten[idx₂.1 * 8 + mask₂.1] =
      ex2ExpectedSigs[idx₂.1][mask₂.1] := by
    rw [← hget₂, ← hgd₂, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt₂,
      Option.getD_some]
  have hidx_eq : idx₁.1 * 8 + mask₁.1 = idx₂.1 * 8 + mask₂.1 :=
    ex2ExpectedSigs_nodup.getElem_inj_iff.mp (hfeq₁.trans (hsig_eq.trans hfeq₂.symm))
  have hpair : idx₁ = idx₂ ∧ mask₁ = mask₂ := ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  exact hne (Prod.ext hpair.1 hpair.2)

end Example2Verification

end Papers.arxiv_2401_08274
