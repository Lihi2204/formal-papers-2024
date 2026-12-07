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
# Example 1: The `6` Base `(121, 6, 1)` Difference Families and `48` Steiner Systems `S(2, 6, 121)`

Formalization of Example 1 (`main.tex` lines 39–48,
`arXiv:2401.08274`, source dated 2025-04-09):

1. **Difference-family verification (`ex1Base_isDifferenceFamily`,
   `ex1Mirroring_isDifferenceFamily`)**: all `6` base families `ex1Base idx` (`idx : Fin 6`) and
   all `6 × 8 = 48` reduced mirrorings `ex1Mirroring idx mask` (`mask : Fin 8`) are `(121, 6, 1)`
   cyclic difference families in `ZMod 121`.
2. **Mirroring reduction (`ex1Mirroring_reduction`)**: for every base family `ex1Base idx` and
   arbitrary Boolean mirror mask `s : Fin 4 → Bool`, selective mirroring via `Finset.mirrorFamily`
   preserves `(121, 6, 1)` difference families and reduces modulo multiplier equivalence (and
   induced `Configuration.Iso`) to one of the `2 ^ (121 / (6 * 5) - 1) = 8` reduced masks with
   `s 0 = false`.
3. **Steiner system development (`ex1Mirroring_develops_steiner`)**: each of the `48` mirrored
   families develops via `Finset.differenceFamilyDevelopment` into a `(121, 6, 1)`-BIBD and
   `Configuration.IsSteinerTwoDesign` (Steiner system `S(2, 6, 121)`) with `4 * 121 = 484`
   blocks.
4. **Pairwise multiplier non-equivalence (`ex1Mirroring_pairwise_not_multiplierEquiv`)**: all `48`
   mirrored `(121, 6, 1)` difference families are pairwise non-equivalent under
   `Finset.AreMultiplierEquiv`, certified via distinct `listFamilySkewCentroidSig 121 [2]`
   signatures (`ex1Mirroring_sig_eq`).

## Main declarations

- `ex1Base_isDifferenceFamily`, `ex1Mirroring_isDifferenceFamily`, `ex1Mirroring_reduction`,
  `ex1Mirroring_develops_steiner`, `ex1ExpectedSigs`, `ex1Mirroring_sig_eq`,
  `ex1Mirroring_pairwise_not_multiplierEquiv`.

## Source correspondence

Anchored to Section 3, Example 1 (`main.tex` lines 39–48,
`arXiv:2401.08274`, source dated 2025-04-09). Note that the exhaustive claim that `ex1BaseLists`
lists *all* base `(121, 6, 1)` difference families up to mirroring and multiplier equivalence
reflects the author's external computer search (`main.tex` lines 21, 30, 39).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_08274

open ZMod
open scoped Finset

section Example1Verification

private lemma ex1BaseLists_getD_wf (idx : Fin 6) :
    (ex1BaseLists.getD idx.1 []).length = 4 ∧
      ∀ B ∈ ex1BaseLists.getD idx.1 [],
        (B.head? = some 0 ∧ 2 ≤ B.length) ∧
          B.length = 6 ∧ B.Nodup ∧ ∀ x ∈ B, x < 121 := by
  have hwf := ex1BaseLists_wf
  have hi : idx.1 < ex1BaseLists.length := by rw [hwf.1]; exact idx.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hwf.2 ex1BaseLists[idx.1] (List.getElem_mem hi)

private lemma ex1Base_diffs_sorted :
    ∀ idx : Fin 6,
      listInsSort (fun a b : ℕ ↦ decide (a ≤ b))
        (listFamilyDiffs 121 (ex1BaseLists.getD idx.1 [])) = List.range' 1 120 := by
  decide

/-- Each of the `6` base families `ex1Base idx` (`idx : Fin 6`) from Example 1 (`main.tex`
lines 41–46) is a `(121, 6, 1)` cyclic difference family in `ZMod 121`. -/
theorem ex1Base_isDifferenceFamily (idx : Fin 6) :
    Finset.IsDifferenceFamily 121 6 1 (ex1Base idx) := by
  have hwf := ex1BaseLists_getD_wf idx
  refine isDifferenceFamily_listFamilyToZMod_of_mergeSort_eq hwf.1
    (fun B hB ↦ (hwf.2 B hB).2) ?_
  rw [mergeSort_nat_eq_listInsSort]
  exact ex1Base_diffs_sorted idx

/-- Every one of the `6 × 8 = 48` mirrored families `ex1Mirroring idx mask`
(`idx : Fin 6`, `mask : Fin 8`) is a `(121, 6, 1)` cyclic difference family in `ZMod 121`
(`main.tex` line 39). -/
theorem ex1Mirroring_isDifferenceFamily (idx : Fin 6) (mask : Fin 8) :
    Finset.IsDifferenceFamily 121 6 1 (ex1Mirroring idx mask) := by
  have hwf := ex1BaseLists_getD_wf idx
  rw [ex1Mirroring_def, ex1MirrorLists_def,
    isDifferenceFamily_mirrorNatFamily_iff hwf.1
      (fun B hB ↦ (hwf.2 B hB).1) (fun B hB ↦ (hwf.2 B hB).2.2.2)]
  exact ex1Base_isDifferenceFamily idx

/-- Mirroring symmetry and reduced-mask count for each `(121, 6, 1)` base family `ex1Base idx`:
for any Boolean mirror mask `s : Fin 4 → Bool` and centers `c : Fin 4 → ZMod 121`,
`Finset.mirrorFamily c s (ex1Base idx)` is a `(121, 6, 1)` difference family, is multiplier
equivalent (with isomorphic `484`-block design) to its complement `fun i ↦ !s i` and to a reduced
mask `s'` with `s' 0 = false`, and there are `2 ^ (121 / (6 * (6 - 1)) - 1) = 8` reduced masks
(`main.tex` lines 32, 39). -/
theorem ex1Mirroring_reduction (idx : Fin 6) (c : Fin 4 → ZMod 121) (s : Fin 4 → Bool) :
    Finset.IsDifferenceFamily 121 6 1 (Finset.mirrorFamily c s (ex1Base idx)) ∧
      Finset.AreMultiplierEquiv (Finset.mirrorFamily c s (ex1Base idx))
        (Finset.mirrorFamily c (fun i ↦ !s i) (ex1Base idx)) ∧
      Nonempty (Configuration.Iso (ZMod 121)
        (Finset.differenceFamilyDevelopment (Finset.mirrorFamily c s (ex1Base idx)))
        (ZMod 121)
        (Finset.differenceFamilyDevelopment
          (Finset.mirrorFamily c (fun i ↦ !s i) (ex1Base idx)))) ∧
      (∃ s' : Fin 4 → Bool, s' 0 = false ∧
        Finset.AreMultiplierEquiv (Finset.mirrorFamily c s (ex1Base idx))
          (Finset.mirrorFamily c s' (ex1Base idx))) ∧
      Fintype.card {m : Fin 4 → Bool // m 0 = false} = 2 ^ (121 / (6 * (6 - 1)) - 1) := by
  have hm := mirroring_preserves_and_reduces (v := 121) (k := 6) (by decide) (by decide) c s
    (ex1Base idx)
  refine ⟨hm.1.mpr (ex1Base_isDifferenceFamily idx), hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1,
    hm.2.2.2.2.2 (Or.inl (ex1Base_isDifferenceFamily idx))⟩

/-- Each of the `48` mirrored `(121, 6, 1)` difference families `ex1Mirroring idx mask` develops
into a `(121, 6, 1)`-BIBD and `Configuration.IsSteinerTwoDesign` (Steiner system `S(2, 6, 121)`)
on `ZMod 121` with `484` blocks (`main.tex` lines 21, 26, 39). -/
theorem ex1Mirroring_develops_steiner (idx : Fin 6) (mask : Fin 8) :
    (Finset.differenceFamilyDevelopment (ex1Mirroring idx mask)).IsBIBD 121 6 1 ∧
      Configuration.IsSteinerTwoDesign (ZMod 121)
        (Finset.differenceFamilyDevelopment (ex1Mirroring idx mask)) 6 ∧
      #(Finset.differenceFamilyDevelopment (ex1Mirroring idx mask)) = 484 := by
  have h := (diffFamily_produces_bibd (ex1Mirroring_isDifferenceFamily idx mask)).2.2 rfl
    (by decide)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Precomputed `listFamilySkewCentroidSig 121 [2]` row for base family `0` across all `8` masks. -/
@[expose]
def ex1Row0 : List (List (List ℕ)) :=
  [ [[4], [4], [5], [8], [8], [8], [8], [9], [9], [10], [11], [12]],
    [[4], [5], [6], [6], [6], [8], [8], [9], [9], [10], [11], [12]],
    [[2], [4], [4], [6], [6], [8], [8], [8], [8], [9], [11], [12]],
    [[2], [4], [6], [8], [8], [8], [8], [9], [10], [10], [11], [12]],
    [[2], [4], [7], [8], [8], [8], [8], [8], [9], [9], [10], [10]],
    [[2], [4], [4], [6], [6], [6], [7], [8], [8], [8], [9], [9]],
    [[4], [5], [6], [6], [7], [8], [8], [8], [8], [8], [9], [10]],
    [[4], [4], [5], [6], [7], [8], [8], [8], [8], [8], [9], [10]] ]

/-- Precomputed `listFamilySkewCentroidSig 121 [2]` row for base family `1` across all `8` masks. -/
@[expose]
def ex1Row1 : List (List (List ℕ)) :=
  [ [[2], [5], [6], [6], [7], [7], [8], [8], [9], [11], [12], [14]],
    [[3], [3], [4], [5], [6], [7], [7], [8], [8], [8], [11], [12]],
    [[2], [3], [3], [5], [5], [6], [6], [6], [8], [8], [9], [12]],
    [[3], [3], [4], [5], [5], [6], [6], [8], [11], [11], [12], [14]],
    [[2], [3], [5], [5], [5], [6], [7], [8], [8], [11], [11], [14]],
    [[3], [4], [5], [5], [5], [6], [6], [7], [8], [8], [8], [9]],
    [[2], [3], [3], [3], [5], [5], [7], [8], [8], [8], [8], [11]],
    [[3], [4], [5], [5], [6], [7], [8], [8], [8], [9], [11], [14]] ]

/-- Precomputed `listFamilySkewCentroidSig 121 [2]` row for base family `2` across all `8` masks. -/
@[expose]
def ex1Row2 : List (List (List ℕ)) :=
  [ [[5], [5], [6], [6], [7], [8], [8], [8], [9], [9], [10], [10]],
    [[2], [4], [5], [6], [6], [6], [8], [8], [9], [9], [9], [10]],
    [[4], [5], [6], [7], [7], [8], [8], [8], [9], [10], [10], [11]],
    [[2], [5], [5], [6], [6], [7], [8], [8], [9], [9], [10], [11]],
    [[4], [5], [5], [6], [6], [7], [8], [8], [8], [9], [10], [11]],
    [[2], [4], [4], [5], [6], [8], [8], [9], [9], [10], [10], [11]],
    [[4], [4], [5], [6], [6], [6], [7], [7], [8], [8], [8], [10]],
    [[2], [4], [5], [5], [6], [6], [7], [8], [8], [9], [10], [10]] ]

/-- Precomputed `listFamilySkewCentroidSig 121 [2]` row for base family `3` across all `8` masks. -/
@[expose]
def ex1Row3 : List (List (List ℕ)) :=
  [ [[3], [4], [4], [4], [6], [6], [7], [8], [8], [9], [9], [10]],
    [[3], [3], [4], [6], [6], [7], [7], [8], [8], [8], [9], [10]],
    [[3], [4], [4], [6], [7], [8], [8], [9], [9], [9], [9], [10]],
    [[3], [3], [4], [4], [6], [7], [7], [8], [8], [8], [9], [10]],
    [[3], [3], [4], [4], [6], [6], [7], [8], [8], [9], [9], [11]],
    [[3], [4], [4], [6], [6], [7], [7], [8], [9], [9], [9], [11]],
    [[3], [3], [4], [6], [7], [8], [8], [8], [8], [9], [9], [11]],
    [[3], [4], [4], [4], [6], [7], [7], [8], [8], [8], [9], [11]] ]

/-- Precomputed `listFamilySkewCentroidSig 121 [2]` row for base family `4` across all `8` masks. -/
@[expose]
def ex1Row4 : List (List (List ℕ)) :=
  [ [[4], [5], [6], [7], [7], [8], [8], [9], [9], [10], [10], [14]],
    [[4], [4], [5], [5], [6], [6], [7], [7], [8], [10], [10], [14]],
    [[3], [5], [6], [6], [7], [7], [8], [8], [8], [9], [10], [13]],
    [[3], [4], [6], [6], [6], [7], [7], [9], [9], [9], [10], [13]],
    [[6], [6], [6], [7], [8], [9], [9], [10], [10], [13], [13], [14]],
    [[4], [5], [6], [6], [7], [8], [8], [10], [10], [13], [13], [14]],
    [[3], [4], [5], [5], [6], [6], [7], [8], [8], [9], [10], [13]],
    [[3], [4], [4], [5], [6], [7], [8], [9], [9], [9], [10], [13]] ]

/-- Precomputed `listFamilySkewCentroidSig 121 [2]` row for base family `5` across all `8` masks. -/
@[expose]
def ex1Row5 : List (List (List ℕ)) :=
  [ [[4], [5], [5], [5], [6], [7], [8], [8], [8], [9], [12], [12]],
    [[3], [4], [5], [5], [6], [8], [8], [9], [9], [9], [10], [12]],
    [[4], [5], [5], [5], [6], [8], [8], [9], [9], [12], [12], [12]],
    [[3], [4], [5], [5], [6], [7], [8], [9], [9], [10], [12], [12]],
    [[3], [5], [5], [6], [7], [8], [8], [9], [12], [12], [12], [12]],
    [[5], [5], [5], [6], [8], [9], [9], [9], [10], [12], [12], [12]],
    [[3], [5], [5], [6], [8], [8], [8], [9], [9], [12], [12], [12]],
    [[5], [5], [5], [6], [7], [8], [8], [9], [9], [10], [12], [12]] ]

/-- Precomputed `listFamilySkewCentroidSig 121 [2]` signatures for the `6 × 8 = 48` mirrored
`(121, 6, 1)` difference families (`ex1ExpectedSigs[idx][mask]`). -/
@[expose]
def ex1ExpectedSigs : List (List (List (List ℕ))) :=
  [ex1Row0, ex1Row1, ex1Row2, ex1Row3, ex1Row4, ex1Row5]

private lemma ex1ExpectedSigs_nodup : ex1ExpectedSigs.flatten.Nodup := by
  decide

private lemma ex1ExpectedSigs_shape :
    ex1ExpectedSigs.length = 6 ∧ ∀ row ∈ ex1ExpectedSigs, row.length = 8 := by
  decide

private def ex1CheckMask (idx m : ℕ) : Bool :=
  fastListFamilySkewCentroidSig 121 [2]
    (mirrorNatFamily 121 (2 * m) (ex1BaseLists.getD idx [])) ==
    (ex1ExpectedSigs.getD idx []).getD m []

private lemma ex1_c0a : [0, 1, 2, 3].all (ex1CheckMask 0) = true := by decide
private lemma ex1_c0b : [4, 5, 6, 7].all (ex1CheckMask 0) = true := by decide
private lemma ex1_c1a : [0, 1, 2, 3].all (ex1CheckMask 1) = true := by decide
private lemma ex1_c1b : [4, 5, 6, 7].all (ex1CheckMask 1) = true := by decide
private lemma ex1_c2a : [0, 1, 2, 3].all (ex1CheckMask 2) = true := by decide
private lemma ex1_c2b : [4, 5, 6, 7].all (ex1CheckMask 2) = true := by decide
private lemma ex1_c3a : [0, 1, 2, 3].all (ex1CheckMask 3) = true := by decide
private lemma ex1_c3b : [4, 5, 6, 7].all (ex1CheckMask 3) = true := by decide
private lemma ex1_c4a : [0, 1, 2, 3].all (ex1CheckMask 4) = true := by decide
private lemma ex1_c4b : [4, 5, 6, 7].all (ex1CheckMask 4) = true := by decide
private lemma ex1_c5a : [0, 1, 2, 3].all (ex1CheckMask 5) = true := by decide
private lemma ex1_c5b : [4, 5, 6, 7].all (ex1CheckMask 5) = true := by decide

private lemma all_eight_of_halves {p : ℕ → Bool}
    (ha : [0, 1, 2, 3].all p = true) (hb : [4, 5, 6, 7].all p = true)
    {m : ℕ} (hm : m < 8) : p m = true := by
  interval_cases m
  all_goals first
    | exact List.all_eq_true.mp ha _ (by decide)
    | exact List.all_eq_true.mp hb _ (by decide)

private lemma ex1_all_true {idx m : ℕ} (hidx : idx < 6) (hm : m < 8) :
    ex1CheckMask idx m = true := by
  interval_cases idx
  · exact all_eight_of_halves ex1_c0a ex1_c0b hm
  · exact all_eight_of_halves ex1_c1a ex1_c1b hm
  · exact all_eight_of_halves ex1_c2a ex1_c2b hm
  · exact all_eight_of_halves ex1_c3a ex1_c3b hm
  · exact all_eight_of_halves ex1_c4a ex1_c4b hm
  · exact all_eight_of_halves ex1_c5a ex1_c5b hm

/-- For every `idx : Fin 6` and `mask : Fin 8`, the computable skew-centroid signature of
`ex1MirrorLists idx mask` equals `(ex1ExpectedSigs.getD idx.1 []).getD mask.1 []`. -/
theorem ex1Mirroring_sig_eq (idx : Fin 6) (mask : Fin 8) :
    listFamilySkewCentroidSig 121 [2] (ex1MirrorLists idx mask) =
      (ex1ExpectedSigs.getD idx.1 []).getD mask.1 [] := by
  rw [← fastListFamilySkewCentroidSig_eq, ex1MirrorLists_def]
  exact beq_iff_eq.mp (ex1_all_true idx.2 mask.2)

/-- All `6 × 8 = 48` mirrored `(121, 6, 1)` difference families `ex1Mirroring idx mask` are
pairwise non-equivalent under `Finset.AreMultiplierEquiv` (`main.tex` line 39). -/
theorem ex1Mirroring_pairwise_not_multiplierEquiv {idx₁ idx₂ : Fin 6} {mask₁ mask₂ : Fin 8}
    (hne : (idx₁, mask₁) ≠ (idx₂, mask₂)) :
    ¬ Finset.AreMultiplierEquiv (ex1Mirroring idx₁ mask₁) (ex1Mirroring idx₂ mask₂) := by
  have hwf₁ := ex1MirrorLists_wf idx₁ mask₁
  have hwf₂ := ex1MirrorLists_wf idx₂ mask₂
  refine not_areMultiplierEquiv_of_listFamilySkewCentroidSig_ne (v := 121) (t := 4) (by decide) [2]
    hwf₁.1 hwf₂.1 (fun B hB ↦ (hwf₁.2 B hB).2) (fun B hB ↦ (hwf₂.2 B hB).2) ?_
  rw [ex1Mirroring_sig_eq idx₁ mask₁, ex1Mirroring_sig_eq idx₂ mask₂]
  intro hsig_eq
  have hsh := ex1ExpectedSigs_shape
  have hi₁ : idx₁.1 < ex1ExpectedSigs.length := by rw [hsh.1]; exact idx₁.2
  have hi₂ : idx₂.1 < ex1ExpectedSigs.length := by rw [hsh.1]; exact idx₂.2
  have hm₁ : mask₁.1 < (ex1ExpectedSigs[idx₁.1]).length := by
    rw [hsh.2 ex1ExpectedSigs[idx₁.1] (List.getElem_mem hi₁)]; exact mask₁.2
  have hm₂ : mask₂.1 < (ex1ExpectedSigs[idx₂.1]).length := by
    rw [hsh.2 ex1ExpectedSigs[idx₂.1] (List.getElem_mem hi₂)]; exact mask₂.2
  have hget₁ : (ex1ExpectedSigs.getD idx₁.1 []).getD mask₁.1 [] =
      ex1ExpectedSigs[idx₁.1][mask₁.1] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
      List.getElem?_eq_getElem hm₁, Option.getD_some]
  have hget₂ : (ex1ExpectedSigs.getD idx₂.1 []).getD mask₂.1 [] =
      ex1ExpectedSigs[idx₂.1][mask₂.1] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂,
      List.getElem?_eq_getElem hm₂, Option.getD_some]
  rw [hget₁, hget₂] at hsig_eq
  have hflen : ex1ExpectedSigs.flatten.length = 48 := by decide
  have hlt₁ : idx₁.1 * 8 + mask₁.1 < ex1ExpectedSigs.flatten.length := by omega
  have hlt₂ : idx₂.1 * 8 + mask₂.1 < ex1ExpectedSigs.flatten.length := by omega
  have hgd₁ : ex1ExpectedSigs.flatten.getD (idx₁.1 * 8 + mask₁.1) [] =
      (ex1ExpectedSigs.getD idx₁.1 []).getD mask₁.1 [] := by
    fin_cases idx₁ <;> fin_cases mask₁ <;> decide
  have hgd₂ : ex1ExpectedSigs.flatten.getD (idx₂.1 * 8 + mask₂.1) [] =
      (ex1ExpectedSigs.getD idx₂.1 []).getD mask₂.1 [] := by
    fin_cases idx₂ <;> fin_cases mask₂ <;> decide
  have hfeq₁ : ex1ExpectedSigs.flatten[idx₁.1 * 8 + mask₁.1] =
      ex1ExpectedSigs[idx₁.1][mask₁.1] := by
    rw [← hget₁, ← hgd₁, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt₁,
      Option.getD_some]
  have hfeq₂ : ex1ExpectedSigs.flatten[idx₂.1 * 8 + mask₂.1] =
      ex1ExpectedSigs[idx₂.1][mask₂.1] := by
    rw [← hget₂, ← hgd₂, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt₂,
      Option.getD_some]
  have hidx_eq : idx₁.1 * 8 + mask₁.1 = idx₂.1 * 8 + mask₂.1 :=
    ex1ExpectedSigs_nodup.getElem_inj_iff.mp (hfeq₁.trans (hsig_eq.trans hfeq₂.symm))
  have hpair : idx₁ = idx₂ ∧ mask₁ = mask₂ := ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  exact hne (Prod.ext hpair.1 hpair.2)

end Example1Verification

end Papers.arxiv_2401_08274
