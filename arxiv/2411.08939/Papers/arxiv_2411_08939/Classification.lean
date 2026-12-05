module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliette Favereau, Mathieu Hoyrup, "Local
   generation of tilings: the even bicolor Wang tilesets", arXiv:2411.08939,
   https://arxiv.org/abs/2411.08939. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08939.WiresMixing
public import Papers.arxiv_2411_08939.Section4Zigzag
public import Papers.arxiv_2411_08939.PositiveL0
public import Papers.arxiv_2411_08939.PositiveSmallOrbits

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

/-!
# Complete Classification of the Even Bicolor Wang Tilesets

This module formalizes Section 6 of Juliette Favereau and Mathieu Hoyrup, *Local generation of
tilings: the even bicolor Wang tilesets* (`arXiv:2411.08939`, `content2.tex`, Section 6,
Tables 1–2 and Sections 6.1–6.8) under standard Lean axioms.

It partitions the `36` symmetry equivalence classes (`evenOrbitReps36`) of the `255` nonempty
even bicolor Wang tilesets under `SymGroup = K_4 ⋊_φ D_4` into:
* `13` minimal equivalence classes in `L^0_2`,
* `8` minimal equivalence classes that are ramified and mixing and hence lie outside `L^0_2`,
* `7` minimal equivalence classes that lie outside `L^1` (and hence outside `L^0_2`),
* `8` non-minimal equivalence classes (`2` empty subshifts and `6` tilesets with unused corner
  tiles inducing the same subshift as a smaller `L^0_2` tileset),

and establishes the complete classification theorem and exact `L^0_2` membership criterion for
every nonempty even bicolor Wang tileset.

## Main declarations

* `Papers.arxiv_2411_08939.inL0MinimalOrbits13`, `notInL0Orbits8`, `notInL1Orbits7`,
  `emptyOrbits2`, `unusedTileInL0Orbits6`, `inL0AllOrbits19`: canonical orbit-bitmask lists.
* `Papers.arxiv_2411_08939.evenOrbitReps36_partition`: exact partition of all `36` symmetry
  orbits (`13 + 8 + 7 + 2 + 6 = 36`).
* `Papers.arxiv_2411_08939.wangSubshift_weaklyConjugate_minOrbitMask8`: weak conjugacy between
  any even bicolor tileset `T` and its canonical orbit representative `maskToTileset`.
* `Papers.arxiv_2411_08939.evenBicolorTileset_classification`,
  `Papers.arxiv_2411_08939.inL0_evenBicolorTileset_iff`: master classification of all `255`
  nonempty even bicolor Wang tilesets and exact `L^0_2` membership equivalence.

## Source correspondence

* `arXiv:2411.08939` (`content2.tex`, Section 6, lines 607–1673, Tables 1–2, Sections 6.1–6.8):
  complete classification of the `36` symmetry orbits and `255` nonempty even bicolor tilesets.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_08939

open Set

/-! ### Orbit lists of the 36 equivalence classes -/

/-- The `13` minimal `SymGroup`-orbit bitmasks of even bicolor Wang tilesets belonging to `L^0_2`
(Table 1, first column). -/
def inL0MinimalOrbits13 : List Nat :=
  [1, 96, 33, 10, 97, 98, 11, 225, 106, 30, 63, 127, 255]

/-- The `8` minimal `SymGroup`-orbit bitmasks of even bicolor Wang tilesets that are ramified and
mixing and therefore lie outside `L^0_2` (Table 1, second column; Theorem 3.2). -/
def notInL0Orbits8 : List Nat :=
  [43, 107, 47, 31, 235, 111, 126, 239]

/-- The `7` minimal `SymGroup`-orbit bitmasks of even bicolor Wang tilesets lying outside `L^1`
(Table 1, third column; Theorem 4.2). -/
def notInL1Orbits7 : List Nat :=
  [99, 45, 227, 103, 110, 231, 102]

/-- The `2` non-minimal `SymGroup`-orbit bitmasks of even bicolor Wang tilesets inducing the
empty subshift (Table 2, first column). -/
def emptyOrbits2 : List Nat :=
  [2, 6]

/-- The `6` non-minimal `SymGroup`-orbit bitmasks of even bicolor Wang tilesets containing an
unused corner tile and reducing to a smaller `L^0_2` orbit (Table 2, second column). -/
def unusedTileInL0Orbits6 : List Nat :=
  [3, 35, 7, 14, 39, 15]

/-- All `19 = 13 + 6` `SymGroup`-orbit bitmasks of nonempty even bicolor Wang tilesets whose
induced subshift belongs to `L^0_2`. -/
def inL0AllOrbits19 : List Nat :=
  inL0MinimalOrbits13 ++ unusedTileInL0Orbits6

/-- Cardinalities of the five orbit classes (`13`, `8`, `7`, `2`, `6`) and total `L^0_2` orbits
(`19`). -/
theorem orbitClass_lengths :
    inL0MinimalOrbits13.length = 13 ∧
      notInL0Orbits8.length = 8 ∧
      notInL1Orbits7.length = 7 ∧
      emptyOrbits2.length = 2 ∧
      unusedTileInL0Orbits6.length = 6 ∧
      inL0AllOrbits19.length = 19 := by
  decide

/-- Every canonical orbit bitmask in `evenOrbitReps36` belongs to a unique class among
`inL0MinimalOrbits13`, `notInL0Orbits8`, `notInL1Orbits7`, `emptyOrbits2`, and
`unusedTileInL0Orbits6`. -/
theorem evenOrbitReps36_partition :
    (∀ r ∈ evenOrbitReps36,
      (r ∈ inL0MinimalOrbits13 ∨ r ∈ unusedTileInL0Orbits6 ∨ r ∈ emptyOrbits2 ∨
        r ∈ notInL0Orbits8 ∨ r ∈ notInL1Orbits7)) ∧
    (inL0AllOrbits19.Disjoint emptyOrbits2) ∧
    (inL0AllOrbits19.Disjoint notInL0Orbits8) ∧
    (inL0AllOrbits19.Disjoint notInL1Orbits7) ∧
    (emptyOrbits2.Disjoint notInL0Orbits8) ∧
    (emptyOrbits2.Disjoint notInL1Orbits7) ∧
    (notInL0Orbits8.Disjoint notInL1Orbits7) := by
  simp only [List.disjoint_iff_ne]
  decide

/-! ### Symmetry-orbit bridge between `T` and `maskToTileset (minOrbitMask8 (tilesetToMask T))` -/

private def hasSymGroupWitness (m : Nat) : Bool :=
  symGroupList.any fun g ↦
    decide (symFinsetAct g (maskToTileset m) = maskToTileset (minOrbitMask8 m))

private theorem hasSymGroupWitness_chunk0 :
    (List.range 64).all (fun i ↦ hasSymGroupWitness i) = true := by decide

private theorem hasSymGroupWitness_chunk1 :
    (List.range 64).all (fun i ↦ hasSymGroupWitness (i + 64)) = true := by decide

private theorem hasSymGroupWitness_chunk2 :
    (List.range 64).all (fun i ↦ hasSymGroupWitness (i + 128)) = true := by decide

private theorem hasSymGroupWitness_chunk3 :
    (List.range 64).all (fun i ↦ hasSymGroupWitness (i + 192)) = true := by decide

private theorem exists_symFinsetAct_eq_minOrbitMask8 {m : Nat} (hm : m ≤ 255) :
    ∃ g : SymGroup, symFinsetAct g (maskToTileset m) = maskToTileset (minOrbitMask8 m) := by
  have hw : hasSymGroupWitness m = true := by
    by_cases h1 : m < 64
    · exact List.all_eq_true.mp hasSymGroupWitness_chunk0 m (List.mem_range.mpr h1)
    · by_cases h2 : m < 128
      · have h := List.all_eq_true.mp hasSymGroupWitness_chunk1 (m - 64)
          (List.mem_range.mpr (by omega))
        rwa [show m - 64 + 64 = m by omega] at h
      · by_cases h3 : m < 192
        · have h := List.all_eq_true.mp hasSymGroupWitness_chunk2 (m - 128)
            (List.mem_range.mpr (by omega))
          rwa [show m - 128 + 128 = m by omega] at h
        · have h := List.all_eq_true.mp hasSymGroupWitness_chunk3 (m - 192)
            (List.mem_range.mpr (by omega))
          rwa [show m - 192 + 192 = m by omega] at h
  obtain ⟨g, _, hg⟩ := List.any_eq_true.mp hw
  exact ⟨g, of_decide_eq_true hg⟩

private def finsetOfBool8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Finset BicolorTile :=
  let s0 : Finset BicolorTile := if b0 then {evenTileAt 0} else ∅
  let s1 : Finset BicolorTile := if b1 then insert (evenTileAt 1) s0 else s0
  let s2 : Finset BicolorTile := if b2 then insert (evenTileAt 2) s1 else s1
  let s3 : Finset BicolorTile := if b3 then insert (evenTileAt 3) s2 else s2
  let s4 : Finset BicolorTile := if b4 then insert (evenTileAt 4) s3 else s3
  let s5 : Finset BicolorTile := if b5 then insert (evenTileAt 5) s4 else s4
  let s6 : Finset BicolorTile := if b6 then insert (evenTileAt 6) s5 else s5
  if b7 then insert (evenTileAt 7) s6 else s6

private theorem mem_finsetOfBool8_evenTileAt (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    (evenTileAt 0 ∈ finsetOfBool8 b0 b1 b2 b3 b4 b5 b6 b7 ↔ b0 = true) ∧
    (evenTileAt 1 ∈ finsetOfBool8 b0 b1 b2 b3 b4 b5 b6 b7 ↔ b1 = true) ∧
    (evenTileAt 2 ∈ finsetOfBool8 b0 b1 b2 b3 b4 b5 b6 b7 ↔ b2 = true) ∧
    (evenTileAt 3 ∈ finsetOfBool8 b0 b1 b2 b3 b4 b5 b6 b7 ↔ b3 = true) ∧
    (evenTileAt 4 ∈ finsetOfBool8 b0 b1 b2 b3 b4 b5 b6 b7 ↔ b4 = true) ∧
    (evenTileAt 5 ∈ finsetOfBool8 b0 b1 b2 b3 b4 b5 b6 b7 ↔ b5 = true) ∧
    (evenTileAt 6 ∈ finsetOfBool8 b0 b1 b2 b3 b4 b5 b6 b7 ↔ b6 = true) ∧
    (evenTileAt 7 ∈ finsetOfBool8 b0 b1 b2 b3 b4 b5 b6 b7 ↔ b7 = true) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide

private theorem finsetOfBool8_subset_evenTilesFinset (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    finsetOfBool8 b0 b1 b2 b3 b4 b5 b6 b7 ⊆ evenTilesFinset := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide

private theorem maskToTileset_tilesetToMask_finsetOfBool8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    maskToTileset (tilesetToMask (finsetOfBool8 b0 b1 b2 b3 b4 b5 b6 b7)) =
      finsetOfBool8 b0 b1 b2 b3 b4 b5 b6 b7 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide

private theorem tilesetToMask_finsetOfBool8_le_255 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    tilesetToMask (finsetOfBool8 b0 b1 b2 b3 b4 b5 b6 b7) ≤ 255 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide

private theorem tilesetToMask_finsetOfBool8_pos (b0 b1 b2 b3 b4 b5 b6 b7 : Bool)
    (hne : (finsetOfBool8 b0 b1 b2 b3 b4 b5 b6 b7).Nonempty) :
    1 ≤ tilesetToMask (finsetOfBool8 b0 b1 b2 b3 b4 b5 b6 b7) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> revert hne <;> decide

private theorem eq_finsetOfBool8_of_subset {T : Finset BicolorTile}
    (hsub : T ⊆ evenTilesFinset) :
    T = finsetOfBool8 (decide (evenTileAt 0 ∈ T)) (decide (evenTileAt 1 ∈ T))
      (decide (evenTileAt 2 ∈ T)) (decide (evenTileAt 3 ∈ T))
      (decide (evenTileAt 4 ∈ T)) (decide (evenTileAt 5 ∈ T))
      (decide (evenTileAt 6 ∈ T)) (decide (evenTileAt 7 ∈ T)) := by
  have hmem := mem_finsetOfBool8_evenTileAt (decide (evenTileAt 0 ∈ T)) (decide (evenTileAt 1 ∈ T))
    (decide (evenTileAt 2 ∈ T)) (decide (evenTileAt 3 ∈ T)) (decide (evenTileAt 4 ∈ T))
    (decide (evenTileAt 5 ∈ T)) (decide (evenTileAt 6 ∈ T)) (decide (evenTileAt 7 ∈ T))
  have hsub2 := finsetOfBool8_subset_evenTilesFinset (decide (evenTileAt 0 ∈ T))
    (decide (evenTileAt 1 ∈ T)) (decide (evenTileAt 2 ∈ T)) (decide (evenTileAt 3 ∈ T))
    (decide (evenTileAt 4 ∈ T)) (decide (evenTileAt 5 ∈ T)) (decide (evenTileAt 6 ∈ T))
    (decide (evenTileAt 7 ∈ T))
  ext t
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · have ht8 : t ∈ [evenTileAt 0, evenTileAt 1, evenTileAt 2, evenTileAt 3,
        evenTileAt 4, evenTileAt 5, evenTileAt 6, evenTileAt 7] := by
      have hte := hsub ht; clear hsub hsub2 hmem ht T; revert t hte; decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht8
    rcases ht8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmem.1.mpr (decide_eq_true ht)
    · exact hmem.2.1.mpr (decide_eq_true ht)
    · exact hmem.2.2.1.mpr (decide_eq_true ht)
    · exact hmem.2.2.2.1.mpr (decide_eq_true ht)
    · exact hmem.2.2.2.2.1.mpr (decide_eq_true ht)
    · exact hmem.2.2.2.2.2.1.mpr (decide_eq_true ht)
    · exact hmem.2.2.2.2.2.2.1.mpr (decide_eq_true ht)
    · exact hmem.2.2.2.2.2.2.2.mpr (decide_eq_true ht)
  · have ht8 : t ∈ [evenTileAt 0, evenTileAt 1, evenTileAt 2, evenTileAt 3,
        evenTileAt 4, evenTileAt 5, evenTileAt 6, evenTileAt 7] := by
      have hte := hsub2 ht; clear hsub hsub2 hmem ht T; revert t hte; decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht8
    rcases ht8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact of_decide_eq_true (hmem.1.mp ht)
    · exact of_decide_eq_true (hmem.2.1.mp ht)
    · exact of_decide_eq_true (hmem.2.2.1.mp ht)
    · exact of_decide_eq_true (hmem.2.2.2.1.mp ht)
    · exact of_decide_eq_true (hmem.2.2.2.2.1.mp ht)
    · exact of_decide_eq_true (hmem.2.2.2.2.2.1.mp ht)
    · exact of_decide_eq_true (hmem.2.2.2.2.2.2.1.mp ht)
    · exact of_decide_eq_true (hmem.2.2.2.2.2.2.2.mp ht)

private theorem maskToTileset_tilesetToMask {T : Finset BicolorTile}
    (hsub : T ⊆ evenTilesFinset) :
    maskToTileset (tilesetToMask T) = T := by
  have heq := eq_finsetOfBool8_of_subset hsub
  conv_lhs => rw [heq]
  conv_rhs => rw [heq]
  exact maskToTileset_tilesetToMask_finsetOfBool8 _ _ _ _ _ _ _ _

private theorem tilesetToMask_bounds {T : Finset BicolorTile}
    (hsub : T ⊆ evenTilesFinset) (hne : T.Nonempty) :
    1 ≤ tilesetToMask T ∧ tilesetToMask T ≤ 255 := by
  have heq := eq_finsetOfBool8_of_subset hsub
  have hne' : (finsetOfBool8 (decide (evenTileAt 0 ∈ T)) (decide (evenTileAt 1 ∈ T))
      (decide (evenTileAt 2 ∈ T)) (decide (evenTileAt 3 ∈ T))
      (decide (evenTileAt 4 ∈ T)) (decide (evenTileAt 5 ∈ T))
      (decide (evenTileAt 6 ∈ T)) (decide (evenTileAt 7 ∈ T))).Nonempty := heq ▸ hne
  rw [heq]
  exact ⟨tilesetToMask_finsetOfBool8_pos _ _ _ _ _ _ _ _ hne',
    tilesetToMask_finsetOfBool8_le_255 _ _ _ _ _ _ _ _⟩

/-- Every even bicolor Wang tileset `T ⊆ evenTilesFinset` induces a subshift weakly conjugate to
the canonical orbit representative `wangSubshift (maskToTileset (minOrbitMask8 (tilesetToMask T)))`.
-/
theorem wangSubshift_weaklyConjugate_minOrbitMask8 {T : Finset BicolorTile}
    (hsub : T ⊆ evenTilesFinset) :
    IsSubshiftWeaklyConjugate (wangSubshift (T : Set BicolorTile))
      (wangSubshift (maskToTileset (minOrbitMask8 (tilesetToMask T)) : Set BicolorTile)) := by
  have hm_le : tilesetToMask T ≤ 255 := by
    have heq := eq_finsetOfBool8_of_subset hsub
    rw [heq]
    exact tilesetToMask_finsetOfBool8_le_255 _ _ _ _ _ _ _ _
  obtain ⟨g, hg⟩ := exists_symFinsetAct_eq_minOrbitMask8 hm_le
  rw [maskToTileset_tilesetToMask hsub] at hg
  have hset : symSetAct g (T : Set BicolorTile) =
      (maskToTileset (minOrbitMask8 (tilesetToMask T)) : Set BicolorTile) := by
    rw [← coe_symFinsetAct, hg]
  exact hset ▸ wangSubshift_weaklyConjugate_symAction g (T : Set BicolorTile)

/-! ### Orbit-level classification across all 36 symmetry classes -/

/-- Every tileset in the `13` minimal `L^0_2` orbits induces a subshift in `L^0_2`. -/
theorem inL0_of_mem_inL0MinimalOrbits13 {r : Nat} (hr : r ∈ inL0MinimalOrbits13) :
    InL0 2 (wangSubshift (maskToTileset r : Set BicolorTile)) := by
  simp only [inL0MinimalOrbits13, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact inL0_maskToTileset_1
  · exact inL0_maskToTileset_96
  · exact inL0_maskToTileset_33
  · exact inL0_maskToTileset_10
  · exact inL0_maskToTileset_97
  · exact inL0_maskToTileset_98
  · exact inL0_maskToTileset_11
  · exact inL0_maskToTileset_225
  · exact inL0_maskToTileset_106
  · exact inL0_maskToTileset_30
  · exact inL0_maskToTileset_63
  · exact inL0_maskToTileset_127
  · exact inL0_maskToTileset_255

/-- Every tileset in the `6` non-minimal unused-corner orbits induces a subshift in `L^0_2`. -/
theorem inL0_of_mem_unusedTileInL0Orbits6 {r : Nat} (hr : r ∈ unusedTileInL0Orbits6) :
    InL0 2 (wangSubshift (maskToTileset r : Set BicolorTile)) := by
  simp only [unusedTileInL0Orbits6, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact inL0_maskToTileset_3
  · exact inL0_maskToTileset_35
  · exact inL0_maskToTileset_7
  · exact inL0_maskToTileset_14
  · exact inL0_maskToTileset_39
  · exact inL0_maskToTileset_15

/-- Every tileset in the `19 = 13 + 6` `L^0_2` orbits induces a subshift in `L^0_2`. -/
theorem inL0_of_mem_inL0AllOrbits19 {r : Nat} (hr : r ∈ inL0AllOrbits19) :
    InL0 2 (wangSubshift (maskToTileset r : Set BicolorTile)) := by
  rcases List.mem_append.mp hr with h13 | h6
  · exact inL0_of_mem_inL0MinimalOrbits13 h13
  · exact inL0_of_mem_unusedTileInL0Orbits6 h6

/-- Every tileset in the `2` empty orbits induces the empty subshift (and lies outside `L^1` and
`L^0_2`). -/
theorem eq_empty_of_mem_emptyOrbits2 {r : Nat} (hr : r ∈ emptyOrbits2) :
    (wangSubshift (maskToTileset r : Set BicolorTile) : Set (Zd 2 → BicolorTile)) = ∅ ∧
      ¬ InL1 (wangSubshift (maskToTileset r : Set BicolorTile) : Set (Zd 2 → BicolorTile)) ∧
      ¬ InL0 2 (wangSubshift (maskToTileset r : Set BicolorTile)) := by
  simp only [emptyOrbits2, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨wangSubshift_maskToTileset_2_eq_empty, not_inL1_maskToTileset_2,
      not_inL0_maskToTileset_2⟩
  · exact ⟨wangSubshift_maskToTileset_6_eq_empty, not_inL1_maskToTileset_6,
      not_inL0_maskToTileset_6⟩

private theorem isRamified_mixing_not_inL0_of_sec3 {T : Finset BicolorTile}
    (hsub : T ⊆ evenTilesFinset) (hram : IsRamified (wangSubshift (T : Set BicolorTile)))
    (hmix : IsMixing (wangSubshift (T : Set BicolorTile)))
    (hnot : ¬ InL0 2 (wangSubshift (T : Set BicolorTile))) :
    IsRamified (wangSubshift (maskToTileset (minOrbitMask8 (tilesetToMask T)) : Set BicolorTile)) ∧
      IsMixing (wangSubshift (maskToTileset (minOrbitMask8 (tilesetToMask T)) : Set BicolorTile)) ∧
      ¬ InL0 2 (wangSubshift (maskToTileset (minOrbitMask8 (tilesetToMask T)) :
        Set BicolorTile)) := by
  have hwc := wangSubshift_weaklyConjugate_minOrbitMask8 hsub
  refine ⟨hram.of_isSubshiftWeaklyConjugate hwc, hmix.of_isSubshiftWeaklyConjugate hwc, fun h0 ↦ ?_⟩
  exact hnot (h0.of_isSubshiftWeaklyConjugate hwc.symm)

/-- Every tileset in the `8` non-`L^0_2` orbits (Theorem 3.2) induces a ramified and mixing
subshift that does not belong to `L^0_2`. -/
theorem isRamified_and_not_inL0_of_mem_notInL0Orbits8 {r : Nat} (hr : r ∈ notInL0Orbits8) :
    IsRamified (wangSubshift (maskToTileset r : Set BicolorTile)) ∧
      IsMixing (wangSubshift (maskToTileset r : Set BicolorTile)) ∧
      ¬ InL0 2 (wangSubshift (maskToTileset r : Set BicolorTile)) := by
  simp only [notInL0Orbits8, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact minOrbitMask8_sec3T1 ▸ isRamified_mixing_not_inL0_of_sec3 (by decide)
      isRamified_sec3T1 isMixing_sec3T1 not_inL0_sec3T1
  · exact minOrbitMask8_sec3T2 ▸ isRamified_mixing_not_inL0_of_sec3 (by decide)
      isRamified_sec3T2 isMixing_sec3T2 not_inL0_sec3T2
  · exact minOrbitMask8_sec3T3 ▸ isRamified_mixing_not_inL0_of_sec3 (by decide)
      isRamified_sec3T3 isMixing_sec3T3 not_inL0_sec3T3
  · exact minOrbitMask8_sec3T4 ▸ isRamified_mixing_not_inL0_of_sec3 (by decide)
      isRamified_sec3T4 isMixing_sec3T4 not_inL0_sec3T4
  · exact minOrbitMask8_sec3T5 ▸ isRamified_mixing_not_inL0_of_sec3 (by decide)
      isRamified_sec3T5 isMixing_sec3T5 not_inL0_sec3T5
  · exact minOrbitMask8_sec3T6 ▸ isRamified_mixing_not_inL0_of_sec3 (by decide)
      isRamified_sec3T6 isMixing_sec3T6 not_inL0_sec3T6
  · exact minOrbitMask8_sec3T7.2 ▸ isRamified_mixing_not_inL0_of_sec3 (by decide)
      isRamified_sec3T7 isMixing_sec3T7 not_inL0_sec3T7
  · exact minOrbitMask8_sec3T8 ▸ isRamified_mixing_not_inL0_of_sec3 (by decide)
      isRamified_sec3T8 isMixing_sec3T8 not_inL0_sec3T8

private theorem not_inL1_of_sec4 {T : Finset BicolorTile}
    (hsub : T ⊆ evenTilesFinset)
    (hnot : ¬ InL1 (wangSubshift (T : Set BicolorTile) : Set (Zd 2 → BicolorTile))) :
    ¬ InL1 (wangSubshift (maskToTileset (minOrbitMask8 (tilesetToMask T)) : Set BicolorTile) :
      Set (Zd 2 → BicolorTile)) ∧
      ¬ InL0 2 (wangSubshift (maskToTileset (minOrbitMask8 (tilesetToMask T)) :
        Set BicolorTile)) := by
  have hwc := wangSubshift_weaklyConjugate_minOrbitMask8 hsub
  have hnot1 : ¬ InL1 (wangSubshift (maskToTileset (minOrbitMask8 (tilesetToMask T)) :
      Set BicolorTile) : Set (Zd 2 → BicolorTile)) := fun h1 ↦
    hnot (h1.of_isSubshiftWeakFactor hwc.symm.isSubshiftWeakFactor)
  exact ⟨hnot1, fun h0 ↦ hnot1 h0.inL1⟩

/-- Every tileset in the `7` non-`L^1` orbits (Theorem 4.2) induces a subshift outside `L^1` and
hence outside `L^0_2`. -/
theorem not_inL1_of_mem_notInL1Orbits7 {r : Nat} (hr : r ∈ notInL1Orbits7) :
    ¬ InL1 (wangSubshift (maskToTileset r : Set BicolorTile) : Set (Zd 2 → BicolorTile)) ∧
      ¬ InL0 2 (wangSubshift (maskToTileset r : Set BicolorTile)) := by
  simp only [notInL1Orbits7, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact minOrbitMask8_sec4T1 ▸ not_inL1_of_sec4 (by decide) not_inL1_sec4T1
  · exact minOrbitMask8_sec4T2 ▸ not_inL1_of_sec4 (by decide) not_inL1_sec4T2
  · exact minOrbitMask8_sec4T3 ▸ not_inL1_of_sec4 (by decide) not_inL1_sec4T3
  · exact minOrbitMask8_sec4T4 ▸ not_inL1_of_sec4 (by decide) not_inL1_sec4T4
  · exact minOrbitMask8_sec4T5 ▸ not_inL1_of_sec4 (by decide) not_inL1_sec4T5
  · exact minOrbitMask8_sec4T6 ▸ not_inL1_of_sec4 (by decide) not_inL1_sec4T6
  · exact minOrbitMask8_sec4T7 ▸ not_inL1_of_sec4 (by decide) not_inL1_sec4T7

/-! ### Complete classification of all 255 nonempty even bicolor Wang tilesets -/

/-- **Complete Classification of Even Bicolor Wang Tilesets (Section 6)**: for every nonempty
even bicolor Wang tileset `T ⊆ evenTilesFinset` (`255` tilesets across `36` symmetry orbits),
its canonical orbit representative `r = minOrbitMask8 (tilesetToMask T)` falls into one of four
mutually exclusive cases:
1. `r ∈ inL0AllOrbits19` (`13` minimal + `6` unused-corner orbits) and
   `InL0 2 (wangSubshift (T : Set BicolorTile))`,
2. `r ∈ emptyOrbits2` (`2` orbits) and `(wangSubshift (T : Set BicolorTile) : Set _) = ∅`,
3. `r ∈ notInL0Orbits8` (`8` orbits) and `wangSubshift (T : Set BicolorTile)` is ramified and
   mixing, hence outside `L^0_2`,
4. `r ∈ notInL1Orbits7` (`7` orbits) and `wangSubshift (T : Set BicolorTile)` lies outside
   `L^1` (and outside `L^0_2`). -/
theorem evenBicolorTileset_classification {T : Finset BicolorTile}
    (hsub : T ⊆ evenTilesFinset) (hne : T.Nonempty) :
    let r := minOrbitMask8 (tilesetToMask T)
    (r ∈ inL0AllOrbits19 ∧ InL0 2 (wangSubshift (T : Set BicolorTile))) ∨
    (r ∈ emptyOrbits2 ∧
      (wangSubshift (T : Set BicolorTile) : Set (Zd 2 → BicolorTile)) = ∅ ∧
      ¬ InL1 (wangSubshift (T : Set BicolorTile) : Set (Zd 2 → BicolorTile)) ∧
      ¬ InL0 2 (wangSubshift (T : Set BicolorTile))) ∨
    (r ∈ notInL0Orbits8 ∧
      IsRamified (wangSubshift (T : Set BicolorTile)) ∧
      IsMixing (wangSubshift (T : Set BicolorTile)) ∧
      ¬ InL0 2 (wangSubshift (T : Set BicolorTile))) ∨
    (r ∈ notInL1Orbits7 ∧
      ¬ InL1 (wangSubshift (T : Set BicolorTile) : Set (Zd 2 → BicolorTile)) ∧
      ¬ InL0 2 (wangSubshift (T : Set BicolorTile))) := by
  intro r
  obtain ⟨hm1, hm2⟩ := tilesetToMask_bounds hsub hne
  have hcov : r ∈ evenOrbitReps36 :=
    List.contains_iff_mem.mp (evenOrbitReps36_all_covered (tilesetToMask T) hm1 hm2)
  have hwc := wangSubshift_weaklyConjugate_minOrbitMask8 hsub
  obtain ⟨hpart, _⟩ := evenOrbitReps36_partition
  rcases hpart r hcov with h13 | h6 | h2 | h8 | h7
  · have hr19 : r ∈ inL0AllOrbits19 := List.mem_append.mpr (Or.inl h13)
    exact Or.inl ⟨hr19, (inL0_of_mem_inL0MinimalOrbits13 h13).of_isSubshiftWeaklyConjugate hwc.symm⟩
  · have hr19 : r ∈ inL0AllOrbits19 := List.mem_append.mpr (Or.inr h6)
    exact Or.inl ⟨hr19,
      (inL0_of_mem_unusedTileInL0Orbits6 h6).of_isSubshiftWeaklyConjugate hwc.symm⟩
  · obtain ⟨hempty, hnot1, hnot0⟩ := eq_empty_of_mem_emptyOrbits2 h2
    refine Or.inr (Or.inl ⟨h2, ?_, fun h1 ↦ hnot1 (h1.of_isSubshiftWeakFactor
      hwc.isSubshiftWeakFactor), fun h0 ↦ hnot0 (h0.of_isSubshiftWeaklyConjugate hwc)⟩)
    ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
    rcases hwc with ⟨f, _, _⟩
    have hy : (f ⟨x, hx⟩).1 ∈
        (wangSubshift (maskToTileset r : Set BicolorTile) : Set (Zd 2 → BicolorTile)) :=
      (f ⟨x, hx⟩).2
    rw [hempty] at hy; exact hy
  · obtain ⟨hram, hmix, hnot0⟩ := isRamified_and_not_inL0_of_mem_notInL0Orbits8 h8
    exact Or.inr (Or.inr (Or.inl ⟨h8, hram.of_isSubshiftWeaklyConjugate hwc.symm,
      hmix.of_isSubshiftWeaklyConjugate hwc.symm,
      fun h0 ↦ hnot0 (h0.of_isSubshiftWeaklyConjugate hwc)⟩))
  · obtain ⟨hnot1, hnot0⟩ := not_inL1_of_mem_notInL1Orbits7 h7
    exact Or.inr (Or.inr (Or.inr ⟨h7,
      fun h1 ↦ hnot1 (h1.of_isSubshiftWeakFactor hwc.isSubshiftWeakFactor),
      fun h0 ↦ hnot0 (h0.of_isSubshiftWeaklyConjugate hwc)⟩))

/-- Exact `L^0_2` membership characterization for nonempty even bicolor Wang tilesets:
`wangSubshift (T : Set BicolorTile)` belongs to `L^0_2` if and only if its canonical orbit
representative `minOrbitMask8 (tilesetToMask T)` lies in `inL0AllOrbits19` (`13` minimal orbits
plus `6` unused-corner orbits). -/
theorem inL0_evenBicolorTileset_iff {T : Finset BicolorTile}
    (hsub : T ⊆ evenTilesFinset) (hne : T.Nonempty) :
    InL0 2 (wangSubshift (T : Set BicolorTile)) ↔
      minOrbitMask8 (tilesetToMask T) ∈ inL0AllOrbits19 := by
  rcases evenBicolorTileset_classification hsub hne with
    ⟨hr19, h0⟩ | ⟨_, _, _, hnot0⟩ | ⟨_, _, _, hnot0⟩ | ⟨_, _, hnot0⟩
  · exact ⟨fun _ ↦ hr19, fun _ ↦ h0⟩
  · exact ⟨fun h0 ↦ absurd h0 hnot0, fun hr ↦ by
      exfalso; exact (evenOrbitReps36_partition.2.1 hr ‹_›)⟩
  · exact ⟨fun h0 ↦ absurd h0 hnot0, fun hr ↦ by
      exfalso; exact (evenOrbitReps36_partition.2.2.1 hr ‹_›)⟩
  · exact ⟨fun h0 ↦ absurd h0 hnot0, fun hr ↦ by
      exfalso; exact (evenOrbitReps36_partition.2.2.2.1 hr ‹_›)⟩

end Papers.arxiv_2411_08939
