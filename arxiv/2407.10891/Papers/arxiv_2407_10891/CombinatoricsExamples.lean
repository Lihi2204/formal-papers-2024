module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Astra Kolomatskaia, "You Wouldn't
   Permutahedron", arXiv:2407.10891, https://arxiv.org/abs/2407.10891. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10891.Combinatorics

/-!
# Part I and Interlude: Worked Examples, Diagrams, and Tatami Obstruction

Formalizes every worked example and geometric diagram from Part I and the Interlude of
Kolomatskaia, *You Wouldn't Permutahedron* (`arXiv:2407.10891`):

1. The 5-permutation encoding example `[E][B][D][A][C] ↦ (0, 1, 2, 1, 3)` (`main.tex`, L362–369).
2. The two 5-permutahedron facet regions `[BD][C][AE]` and `[BC][ADE]` (`main.tex`, L372–386).
3. The 3-permutahedron hexagon layout of all 13 facets in `MooreCube 2` (`main.tex`, L388–406).
4. The worked *Idea* example `(1, 1.7, 2, 0.5) ∈ [AE][BCD]` and its four intermediate restrictions
   (`main.tex`, L415–452).
5. The 4-permutahedron net (Figure 1, `main.tex`, L465–560): all 14 2-cells, 36 1-cells, and 24
   0-cells as elements of `PermFacet 3`, their pairwise distinctness, dimensions, exhaustive count
   `14 + 36 + 24 + 1 = 75`, and the `2 × 3` face decomposition on the `i = 0` cube face.
6. The Interlude rectangle vs. tatami mat comparison (`main.tex`, L570–588): covering with
   pairwise disjoint open interiors, existence of a vertical guillotine cut on the `2 × 3`
   diagram, and non-existence of any vertical or horizontal guillotine cut on the `3 × 3` tatami
   tiling.

All theorems are proved under standard Lean axioms.

## Main declarations

* `examplePerm5`, `permEncode_examplePerm5`: worked 5-permutation encoding.
* `facet5_BD_C_AE`, `facet5_BC_ADE`, `coordSet_facet5_BD_C_AE`, `coordSet_facet5_BC_ADE`:
  the two 5-permutahedron facet region examples.
* `facets3`, `facets3_nodup`, `facets3_dims`, `regions3_vertices`, `regions3_edges_and_face`:
  exact 3-permutahedron hexagon layout in `MooreCube 2`.
* `ideaPoint4`, `facet5_AE_BCD`, `enclosingFacet_ideaPoint4`,
  `ideaPoint4_intermediate_restrictions`: worked *Idea* example and intermediate restrictions.
* `figNetTwoCells`, `figNetOneCells`, `figNetZeroCells`, `figNet_counts_and_dims`,
  `figNet_exhaustive`, `figNet_face0_cover`: Figure 1 net verification.
* `tatamiBounds`, `tatamiClosedTile`, `tatamiOpenTile`, `rectFaceBounds`, `rectFaceClosedTile`,
  `rectFaceOpenTile`, `tatamiTiles_cover`, `tatamiTiles_interior_pairwiseDisjoint`,
  `tatamiTiles_no_vertical_cut`, `tatamiTiles_no_horizontal_cut`,
  `rectFaceTiles_has_vertical_cut`: Interlude rectangle vs. tatami mat theorems.

## Source correspondence

* Part I (`main.tex`, lines 362–369): `examplePerm5`, `permEncode_examplePerm5`.
* Part I (`main.tex`, lines 372–386): `facet5_BD_C_AE`, `facet5_BC_ADE`.
* Part I (`main.tex`, lines 388–406): `facets3`, `regions3_vertices`, `regions3_edges_and_face`.
* Part I (`main.tex`, lines 415–452): `ideaPoint4`, `enclosingFacet_ideaPoint4`.
* Figure 1 (`main.tex`, lines 465–560): `figNetTwoCells`, `figNetOneCells`, `figNetZeroCells`,
  `figNet_exhaustive`, `figNet_face0_cover`.
* Interlude (`main.tex`, lines 570–588): `tatamiClosedTile`, `tatamiOpenTile`,
  `tatamiTiles_no_vertical_cut`, `tatamiTiles_no_horizontal_cut`, `rectFaceTiles_has_vertical_cut`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2407_10891

public section

open PermFacet

/-! ### Computational bridge lemmas for concrete `PermFacet n` verification -/

/-- Builds a `PermFacet n` from a concrete list of blocks verified decidably. -/
def mkPermFacet {n : ℕ} (L : List (Finset (Fin (n + 1))))
    (h : BooleanChain.IsOrderedPartition Finset.univ L := by decide) : PermFacet n :=
  ⟨L, h⟩

@[simp] theorem mkPermFacet_val {n : ℕ} (L : List (Finset (Fin (n + 1))))
    (h : BooleanChain.IsOrderedPartition Finset.univ L) :
    (mkPermFacet L h).1 = L := by rfl

private theorem leftCount_eq_compute {n : ℕ} (F : PermFacet n) (j : Fin n) :
    F.leftCount j =
      let a : Fin (n + 1) := ⟨n - 1 - j.val, by omega⟩
      ((F.1.take (F.1.findIdx fun B ↦ decide (a ∈ B))).map fun B ↦
        (B.filter (a ≤ ·)).card).sum := by
  rw [leftCount_def, blockIdx_val, letterOfCoord_def]

private theorem activeWidth_eq_compute {n : ℕ} (F : PermFacet n) (j : Fin n) :
    F.activeWidth j =
      let a : Fin (n + 1) := ⟨n - 1 - j.val, by omega⟩
      ((F.1.getD (F.1.findIdx fun B ↦ decide (a ∈ B)) ∅).filter (a ≤ ·)).card - 1 := by
  rw [activeWidth_def]
  have hget : F.1[F.blockIdx (letterOfCoord n j)] =
      F.1.getD (F.blockIdx (letterOfCoord n j)).val ∅ := by
    simp [List.getD]
  rw [hget, blockIdx_val, letterOfCoord_def]

private theorem coordSet_eq_singleton_of {n : ℕ} {F : PermFacet n} {j : Fin n} {a : ℕ}
    (hL : F.leftCount j = a) (hW : F.activeWidth j = 0) :
    F.coordSet j = {(a : ℝ)} := by
  rw [coordSet_of_activeWidth_eq_zero _ _ hW, hL]

private theorem coordSet_eq_Ioo_of {n : ℕ} {F : PermFacet n} {j : Fin n} {a w : ℕ}
    (hL : F.leftCount j = a) (hW : F.activeWidth j = w) (hw : w ≠ 0) :
    F.coordSet j = Set.Ioo (a : ℝ) ((a + w : ℕ) : ℝ) := by
  rw [coordSet_of_activeWidth_ne_zero _ _ (hW ▸ hw), hL, hW]

private theorem leftCount_of_compute {n : ℕ} {F : PermFacet n} {L : List (Finset (Fin (n + 1)))}
    (hF : F.1 = L) (j : Fin n) (a : ℕ)
    (h : ((L.take (L.findIdx fun B ↦ decide ((⟨n - 1 - j.val, by omega⟩ : Fin (n + 1)) ∈ B))).map
      fun B ↦ (B.filter ((⟨n - 1 - j.val, by omega⟩ : Fin (n + 1)) ≤ ·)).card).sum = a) :
    F.leftCount j = a := by
  rw [leftCount_eq_compute, hF]; exact h

private theorem activeWidth_of_compute {n : ℕ} {F : PermFacet n} {L : List (Finset (Fin (n + 1)))}
    (hF : F.1 = L) (j : Fin n) (w : ℕ)
    (h : ((L.getD (L.findIdx fun B ↦ decide ((⟨n - 1 - j.val, by omega⟩ : Fin (n + 1)) ∈ B))
      ∅).filter ((⟨n - 1 - j.val, by omega⟩ : Fin (n + 1)) ≤ ·)).card - 1 = w) :
    F.activeWidth j = w := by
  rw [activeWidth_eq_compute, hF]; exact h

/-! ### Section 1: 5-Permutation Encoding Example (`main.tex`, L362–369) -/

/-- The 5-permutation `[E][B][D][A][C]` on `Fin 5` (`A = 0, B = 1, C = 2, D = 3, E = 4`),
sending positions `0 ↦ 4, 1 ↦ 1, 2 ↦ 3, 3 ↦ 0, 4 ↦ 2`. -/
def examplePerm5 : Equiv.Perm (Fin 5) where
  toFun := ![4, 1, 3, 0, 2]
  invFun := ![3, 1, 4, 2, 0]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- `[E][B][D][A][C]` encodes under `permEncode 5` to `(0, 1, 2, 1, 3)` (`main.tex`, L369). -/
theorem permEncode_examplePerm5 :
    (permEncode 5 examplePerm5 0).val = 0 ∧
    (permEncode 5 examplePerm5 1).val = 1 ∧
    (permEncode 5 examplePerm5 2).val = 2 ∧
    (permEncode 5 examplePerm5 3).val = 1 ∧
    (permEncode 5 examplePerm5 4).val = 3 := by
  simp only [permEncode_val, permLetter_def]
  decide

/-! ### Section 2: Two 5-Permutahedron Facet Region Examples (`main.tex`, L372–386) -/

/-- The 5-permutahedron facet `[BD][C][AE]` (`A = 0, B = 1, C = 2, D = 3, E = 4`). -/
def facet5_BD_C_AE : PermFacet 4 :=
  mkPermFacet [{1, 3}, {2}, {0, 4}]

/-- The 5-permutahedron facet `[BC][ADE]` (`A = 0, B = 1, C = 2, D = 3, E = 4`). -/
def facet5_BC_ADE : PermFacet 4 :=
  mkPermFacet [{1, 2}, {0, 3, 4}]

/-- Coordinate intervals of `[BD][C][AE]` in `MooreCube 4`:
`{0} × {1} × (0, 1) × (3, 4)` (`main.tex`, L373–386). -/
theorem coordSet_facet5_BD_C_AE :
    facet5_BD_C_AE.coordSet 0 = {(0 : ℝ)} ∧
    facet5_BD_C_AE.coordSet 1 = {(1 : ℝ)} ∧
    facet5_BD_C_AE.coordSet 2 = Set.Ioo (0 : ℝ) 1 ∧
    facet5_BD_C_AE.coordSet 3 = Set.Ioo (3 : ℝ) 4 := by
  have hval : facet5_BD_C_AE.1 = [{1, 3}, {2}, {0, 4}] := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using coordSet_eq_singleton_of (leftCount_of_compute hval 0 0 (by decide))
      (activeWidth_of_compute hval 0 0 (by decide))
  · simpa using coordSet_eq_singleton_of (leftCount_of_compute hval 1 1 (by decide))
      (activeWidth_of_compute hval 1 0 (by decide))
  · simpa using coordSet_eq_Ioo_of (leftCount_of_compute hval 2 0 (by decide))
      (activeWidth_of_compute hval 2 1 (by decide)) (by omega)
  · simpa using coordSet_eq_Ioo_of (leftCount_of_compute hval 3 3 (by decide))
      (activeWidth_of_compute hval 3 1 (by decide)) (by omega)

/-- Coordinate intervals of `[BC][ADE]` in `MooreCube 4`:
`(0, 1) × {0} × (0, 1) × (2, 4)` (`main.tex`, L373–386). -/
theorem coordSet_facet5_BC_ADE :
    facet5_BC_ADE.coordSet 0 = Set.Ioo (0 : ℝ) 1 ∧
    facet5_BC_ADE.coordSet 1 = {(0 : ℝ)} ∧
    facet5_BC_ADE.coordSet 2 = Set.Ioo (0 : ℝ) 1 ∧
    facet5_BC_ADE.coordSet 3 = Set.Ioo (2 : ℝ) 4 := by
  have hval : facet5_BC_ADE.1 = [{1, 2}, {0, 3, 4}] := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using coordSet_eq_Ioo_of (leftCount_of_compute hval 0 0 (by decide))
      (activeWidth_of_compute hval 0 1 (by decide)) (by omega)
  · simpa using coordSet_eq_singleton_of (leftCount_of_compute hval 1 0 (by decide))
      (activeWidth_of_compute hval 1 0 (by decide))
  · simpa using coordSet_eq_Ioo_of (leftCount_of_compute hval 2 0 (by decide))
      (activeWidth_of_compute hval 2 1 (by decide)) (by omega)
  · simpa using coordSet_eq_Ioo_of (leftCount_of_compute hval 3 2 (by decide))
      (activeWidth_of_compute hval 3 2 (by decide)) (by omega)

/-! ### Section 3: 3-Permutahedron Hexagon Layout (`main.tex`, L388–406) -/

/-- Vertex `[A][B][C]` of the 3-permutahedron (`A = 0, B = 1, C = 2`). -/
def v3_A_B_C : PermFacet 2 := mkPermFacet [{0}, {1}, {2}]

/-- Vertex `[B][A][C]` of the 3-permutahedron. -/
def v3_B_A_C : PermFacet 2 := mkPermFacet [{1}, {0}, {2}]

/-- Vertex `[B][C][A]` of the 3-permutahedron. -/
def v3_B_C_A : PermFacet 2 := mkPermFacet [{1}, {2}, {0}]

/-- Vertex `[A][C][B]` of the 3-permutahedron. -/
def v3_A_C_B : PermFacet 2 := mkPermFacet [{0}, {2}, {1}]

/-- Vertex `[C][A][B]` of the 3-permutahedron. -/
def v3_C_A_B : PermFacet 2 := mkPermFacet [{2}, {0}, {1}]

/-- Vertex `[C][B][A]` of the 3-permutahedron. -/
def v3_C_B_A : PermFacet 2 := mkPermFacet [{2}, {1}, {0}]

/-- Edge `[A][BC]` of the 3-permutahedron (`A = 0, B = 1, C = 2`). -/
def e3_A_BC : PermFacet 2 := mkPermFacet [{0}, {1, 2}]

/-- Edge `[AB][C]` of the 3-permutahedron. -/
def e3_AB_C : PermFacet 2 := mkPermFacet [{0, 1}, {2}]

/-- Edge `[B][AC]` of the 3-permutahedron. -/
def e3_B_AC : PermFacet 2 := mkPermFacet [{1}, {0, 2}]

/-- Edge `[AC][B]` of the 3-permutahedron. -/
def e3_AC_B : PermFacet 2 := mkPermFacet [{0, 2}, {1}]

/-- Edge `[C][AB]` of the 3-permutahedron. -/
def e3_C_AB : PermFacet 2 := mkPermFacet [{2}, {0, 1}]

/-- Edge `[BC][A]` of the 3-permutahedron. -/
def e3_BC_A : PermFacet 2 := mkPermFacet [{1, 2}, {0}]

/-- The unique 2-cell `[ABC]` of the 3-permutahedron. -/
def f3_ABC : PermFacet 2 := mkPermFacet [{0, 1, 2}]

/-- List of all 13 facets of the 3-permutahedron. -/
def facets3 : List (PermFacet 2) :=
  [v3_A_B_C, v3_B_A_C, v3_B_C_A, v3_A_C_B, v3_C_A_B, v3_C_B_A,
   e3_A_BC, e3_AB_C, e3_B_AC, e3_AC_B, e3_C_AB, e3_BC_A, f3_ABC]

/-- All 13 facets of the 3-permutahedron are pairwise distinct. -/
theorem facets3_nodup : facets3.Nodup := by
  refine List.Nodup.of_map Subtype.val ?_
  decide

/-- Dimensions of the 6 vertices, 6 edges, and 1 face of the 3-permutahedron. -/
theorem facets3_dims :
    (∀ F ∈ [v3_A_B_C, v3_B_A_C, v3_B_C_A, v3_A_C_B, v3_C_A_B, v3_C_B_A], F.dim = 0) ∧
    (∀ F ∈ [e3_A_BC, e3_AB_C, e3_B_AC, e3_AC_B, e3_C_AB, e3_BC_A], F.dim = 1) ∧
    f3_ABC.dim = 2 := by
  simp only [dim_def]
  decide

private theorem region2_eq {F : PermFacet 2} {S₀ S₁ : Set ℝ}
    (h0 : F.coordSet 0 = S₀) (h1 : F.coordSet 1 = S₁) :
    F.region = {p : MooreCube 2 | (p 0 : ℝ) ∈ S₀ ∧ (p 1 : ℝ) ∈ S₁} := by
  ext p
  simp only [mem_region_iff, Set.mem_ofPred_eq, Fin.forall_fin_two, h0, h1]

/-- Exact `MooreCube 2 = [0, 1] × [0, 2]` regions of all 6 vertices of the 3-permutahedron
(`main.tex`, L389–405; coordinate 0 places `B` relative to `C`, coordinate 1 places `A` relative
to `B, C`). -/
theorem regions3_vertices :
    v3_A_B_C.region = {p : MooreCube 2 | (p 0 : ℝ) = 0 ∧ (p 1 : ℝ) = 0} ∧
    v3_B_A_C.region = {p : MooreCube 2 | (p 0 : ℝ) = 0 ∧ (p 1 : ℝ) = 1} ∧
    v3_B_C_A.region = {p : MooreCube 2 | (p 0 : ℝ) = 0 ∧ (p 1 : ℝ) = 2} ∧
    v3_A_C_B.region = {p : MooreCube 2 | (p 0 : ℝ) = 1 ∧ (p 1 : ℝ) = 0} ∧
    v3_C_A_B.region = {p : MooreCube 2 | (p 0 : ℝ) = 1 ∧ (p 1 : ℝ) = 1} ∧
    v3_C_B_A.region = {p : MooreCube 2 | (p 0 : ℝ) = 1 ∧ (p 1 : ℝ) = 2} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using region2_eq
      (coordSet_eq_singleton_of (leftCount_of_compute (F := v3_A_B_C) rfl 0 0 (by decide))
        (activeWidth_of_compute (F := v3_A_B_C) rfl 0 0 (by decide)))
      (coordSet_eq_singleton_of (leftCount_of_compute (F := v3_A_B_C) rfl 1 0 (by decide))
        (activeWidth_of_compute (F := v3_A_B_C) rfl 1 0 (by decide)))
  · simpa using region2_eq
      (coordSet_eq_singleton_of (leftCount_of_compute (F := v3_B_A_C) rfl 0 0 (by decide))
        (activeWidth_of_compute (F := v3_B_A_C) rfl 0 0 (by decide)))
      (coordSet_eq_singleton_of (leftCount_of_compute (F := v3_B_A_C) rfl 1 1 (by decide))
        (activeWidth_of_compute (F := v3_B_A_C) rfl 1 0 (by decide)))
  · simpa using region2_eq
      (coordSet_eq_singleton_of (leftCount_of_compute (F := v3_B_C_A) rfl 0 0 (by decide))
        (activeWidth_of_compute (F := v3_B_C_A) rfl 0 0 (by decide)))
      (coordSet_eq_singleton_of (leftCount_of_compute (F := v3_B_C_A) rfl 1 2 (by decide))
        (activeWidth_of_compute (F := v3_B_C_A) rfl 1 0 (by decide)))
  · simpa using region2_eq
      (coordSet_eq_singleton_of (leftCount_of_compute (F := v3_A_C_B) rfl 0 1 (by decide))
        (activeWidth_of_compute (F := v3_A_C_B) rfl 0 0 (by decide)))
      (coordSet_eq_singleton_of (leftCount_of_compute (F := v3_A_C_B) rfl 1 0 (by decide))
        (activeWidth_of_compute (F := v3_A_C_B) rfl 1 0 (by decide)))
  · simpa using region2_eq
      (coordSet_eq_singleton_of (leftCount_of_compute (F := v3_C_A_B) rfl 0 1 (by decide))
        (activeWidth_of_compute (F := v3_C_A_B) rfl 0 0 (by decide)))
      (coordSet_eq_singleton_of (leftCount_of_compute (F := v3_C_A_B) rfl 1 1 (by decide))
        (activeWidth_of_compute (F := v3_C_A_B) rfl 1 0 (by decide)))
  · simpa using region2_eq
      (coordSet_eq_singleton_of (leftCount_of_compute (F := v3_C_B_A) rfl 0 1 (by decide))
        (activeWidth_of_compute (F := v3_C_B_A) rfl 0 0 (by decide)))
      (coordSet_eq_singleton_of (leftCount_of_compute (F := v3_C_B_A) rfl 1 2 (by decide))
        (activeWidth_of_compute (F := v3_C_B_A) rfl 1 0 (by decide)))

/-- Exact `MooreCube 2 = [0, 1] × [0, 2]` regions of all 6 edges and the 2-cell of the
3-permutahedron (`main.tex`, L389–405). -/
theorem regions3_edges_and_face :
    e3_A_BC.region = {p : MooreCube 2 | (p 0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (p 1 : ℝ) = 0} ∧
    e3_AB_C.region = {p : MooreCube 2 | (p 0 : ℝ) = 0 ∧ (p 1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1} ∧
    e3_B_AC.region = {p : MooreCube 2 | (p 0 : ℝ) = 0 ∧ (p 1 : ℝ) ∈ Set.Ioo (1 : ℝ) 2} ∧
    e3_AC_B.region = {p : MooreCube 2 | (p 0 : ℝ) = 1 ∧ (p 1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1} ∧
    e3_C_AB.region = {p : MooreCube 2 | (p 0 : ℝ) = 1 ∧ (p 1 : ℝ) ∈ Set.Ioo (1 : ℝ) 2} ∧
    e3_BC_A.region = {p : MooreCube 2 | (p 0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (p 1 : ℝ) = 2} ∧
    f3_ABC.region = {p : MooreCube 2 |
      (p 0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (p 1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using region2_eq
      (coordSet_eq_Ioo_of (leftCount_of_compute (F := e3_A_BC) rfl 0 0 (by decide))
        (activeWidth_of_compute (F := e3_A_BC) rfl 0 1 (by decide)) (by omega))
      (coordSet_eq_singleton_of (leftCount_of_compute (F := e3_A_BC) rfl 1 0 (by decide))
        (activeWidth_of_compute (F := e3_A_BC) rfl 1 0 (by decide)))
  · simpa using region2_eq
      (coordSet_eq_singleton_of (leftCount_of_compute (F := e3_AB_C) rfl 0 0 (by decide))
        (activeWidth_of_compute (F := e3_AB_C) rfl 0 0 (by decide)))
      (coordSet_eq_Ioo_of (leftCount_of_compute (F := e3_AB_C) rfl 1 0 (by decide))
        (activeWidth_of_compute (F := e3_AB_C) rfl 1 1 (by decide)) (by omega))
  · simpa using region2_eq
      (coordSet_eq_singleton_of (leftCount_of_compute (F := e3_B_AC) rfl 0 0 (by decide))
        (activeWidth_of_compute (F := e3_B_AC) rfl 0 0 (by decide)))
      (coordSet_eq_Ioo_of (leftCount_of_compute (F := e3_B_AC) rfl 1 1 (by decide))
        (activeWidth_of_compute (F := e3_B_AC) rfl 1 1 (by decide)) (by omega))
  · simpa using region2_eq
      (coordSet_eq_singleton_of (leftCount_of_compute (F := e3_AC_B) rfl 0 1 (by decide))
        (activeWidth_of_compute (F := e3_AC_B) rfl 0 0 (by decide)))
      (coordSet_eq_Ioo_of (leftCount_of_compute (F := e3_AC_B) rfl 1 0 (by decide))
        (activeWidth_of_compute (F := e3_AC_B) rfl 1 1 (by decide)) (by omega))
  · simpa using region2_eq
      (coordSet_eq_singleton_of (leftCount_of_compute (F := e3_C_AB) rfl 0 1 (by decide))
        (activeWidth_of_compute (F := e3_C_AB) rfl 0 0 (by decide)))
      (coordSet_eq_Ioo_of (leftCount_of_compute (F := e3_C_AB) rfl 1 1 (by decide))
        (activeWidth_of_compute (F := e3_C_AB) rfl 1 1 (by decide)) (by omega))
  · simpa using region2_eq
      (coordSet_eq_Ioo_of (leftCount_of_compute (F := e3_BC_A) rfl 0 0 (by decide))
        (activeWidth_of_compute (F := e3_BC_A) rfl 0 1 (by decide)) (by omega))
      (coordSet_eq_singleton_of (leftCount_of_compute (F := e3_BC_A) rfl 1 2 (by decide))
        (activeWidth_of_compute (F := e3_BC_A) rfl 1 0 (by decide)))
  · simpa using region2_eq
      (coordSet_eq_Ioo_of (leftCount_of_compute (F := f3_ABC) rfl 0 0 (by decide))
        (activeWidth_of_compute (F := f3_ABC) rfl 0 1 (by decide)) (by omega))
      (coordSet_eq_Ioo_of (leftCount_of_compute (F := f3_ABC) rfl 1 0 (by decide))
        (activeWidth_of_compute (F := f3_ABC) rfl 1 2 (by decide)) (by omega))

/-! ### Section 4: Worked *Idea* Example (`main.tex`, L415–452) -/

/-- The point `p = (1, 1.7, 2, 0.5) ∈ MooreCube 4` from the *Idea* diagram (`main.tex`, L415). -/
noncomputable def ideaPoint4 : MooreCube 4 :=
  fun j ↦ match j with
    | ⟨0, _⟩ => MooreInterval.mkReal 1 (by norm_num) (by norm_num)
    | ⟨1, _⟩ => MooreInterval.mkReal (17 / 10 : ℝ) (by norm_num) (by norm_num)
    | ⟨2, _⟩ => MooreInterval.mkReal 2 (by norm_num) (by norm_num)
    | ⟨3, _⟩ => MooreInterval.mkReal (1 / 2 : ℝ) (by norm_num) (by norm_num)

/-- The enclosing 5-permutahedron facet `[AE][BCD]` for `ideaPoint4`. -/
def facet5_AE_BCD : PermFacet 4 :=
  mkPermFacet [{0, 4}, {1, 2, 3}]

/-- Stage 0 facet `[E]` in the *Idea* diagram (`main.tex`, L418). -/
def ideaStage0 : PermFacet 0 := mkPermFacet [{0}]

/-- Stage 1 facet `[E][D]` in the *Idea* diagram (`main.tex`, L423). -/
def ideaStage1 : PermFacet 1 := mkPermFacet [{1}, {0}]

/-- Stage 2 facet `[E][CD]` in the *Idea* diagram (`main.tex`, L432). -/
def ideaStage2 : PermFacet 2 := mkPermFacet [{2}, {0, 1}]

/-- Stage 3 facet `[E][BCD]` in the *Idea* diagram (`main.tex`, L441). -/
def ideaStage3 : PermFacet 3 := mkPermFacet [{3}, {0, 1, 2}]

/-- `enclosingFacet ideaPoint4 = [AE][BCD]` (`main.tex`, L415–452). -/
theorem enclosingFacet_ideaPoint4 : enclosingFacet ideaPoint4 = facet5_AE_BCD := by
  refine enclosingFacet_eq_of_mem (mem_region_iff.2 fun j ↦ ?_)
  fin_cases j
  · dsimp only
    change (ideaPoint4 0 : ℝ) ∈ facet5_AE_BCD.coordSet 0
    rw [coordSet_eq_singleton_of (leftCount_of_compute (F := facet5_AE_BCD) rfl 0 1 (by decide))
      (activeWidth_of_compute (F := facet5_AE_BCD) rfl 0 0 (by decide))]
    simp [ideaPoint4]
  · dsimp only
    change (ideaPoint4 1 : ℝ) ∈ facet5_AE_BCD.coordSet 1
    rw [coordSet_eq_Ioo_of (leftCount_of_compute (F := facet5_AE_BCD) rfl 1 1 (by decide))
      (activeWidth_of_compute (F := facet5_AE_BCD) rfl 1 1 (by decide)) (by omega)]
    simp only [ideaPoint4, MooreInterval.coe_mkReal, Set.mem_Ioo]
    norm_num
  · dsimp only
    change (ideaPoint4 2 : ℝ) ∈ facet5_AE_BCD.coordSet 2
    rw [coordSet_eq_Ioo_of (leftCount_of_compute (F := facet5_AE_BCD) rfl 2 1 (by decide))
      (activeWidth_of_compute (F := facet5_AE_BCD) rfl 2 2 (by decide)) (by omega)]
    simp only [ideaPoint4, MooreInterval.coe_mkReal, Set.mem_Ioo]
    norm_num
  · dsimp only
    change (ideaPoint4 3 : ℝ) ∈ facet5_AE_BCD.coordSet 3
    rw [coordSet_eq_Ioo_of (leftCount_of_compute (F := facet5_AE_BCD) rfl 3 0 (by decide))
      (activeWidth_of_compute (F := facet5_AE_BCD) rfl 3 1 (by decide)) (by omega)]
    simp only [ideaPoint4, MooreInterval.coe_mkReal, Set.mem_Ioo]
    norm_num

/-- The four intermediate suffix restrictions of `[AE][BCD]` match `[E]`, `[E][D]`, `[E][CD]`,
and `[E][BCD]` (`main.tex`, L418–450). -/
theorem ideaPoint4_intermediate_restrictions :
    facet5_AE_BCD.restrictLast 0 (by omega) = ideaStage0 ∧
    facet5_AE_BCD.restrictLast 1 (by omega) = ideaStage1 ∧
    facet5_AE_BCD.restrictLast 2 (by omega) = ideaStage2 ∧
    facet5_AE_BCD.restrictLast 3 (by omega) = ideaStage3 := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
  · rw [restrictLast_val]
    simp only [facet5_AE_BCD, mkPermFacet_val, List.map_cons, List.map_nil, pullBlock_def,
      embedLast_def]
    decide

/-! ### Section 5: Figure 1 — The Net of the 4-Permutahedron (`main.tex`, L465–560) -/

/-- All 14 2-cells of the 4-permutahedron listed in Figure 1 (`main.tex`, L472–485). -/
def figNetTwoCells : List (PermFacet 3) :=
  [ mkPermFacet [{0, 1}, {2, 3}],
    mkPermFacet [{1}, {0, 2, 3}],
    mkPermFacet [{0, 1, 2}, {3}],
    mkPermFacet [{1, 2}, {0, 3}],
    mkPermFacet [{0}, {1, 2, 3}],
    mkPermFacet [{1, 2, 3}, {0}],
    mkPermFacet [{0, 2}, {1, 3}],
    mkPermFacet [{2}, {0, 1, 3}],
    mkPermFacet [{0, 2, 3}, {1}],
    mkPermFacet [{2, 3}, {0, 1}],
    mkPermFacet [{3}, {0, 1, 2}],
    mkPermFacet [{0, 3}, {1, 2}],
    mkPermFacet [{0, 1, 3}, {2}],
    mkPermFacet [{1, 3}, {0, 2}] ]

/-- All 36 1-cells of the 4-permutahedron listed in Figure 1 (`main.tex`, L488–523). -/
def figNetOneCells : List (PermFacet 3) :=
  [ mkPermFacet [{1}, {0, 3}, {2}],
    mkPermFacet [{1}, {3}, {0, 2}],
    mkPermFacet [{1}, {0}, {2, 3}],
    mkPermFacet [{1}, {2, 3}, {0}],
    mkPermFacet [{0}, {1}, {2, 3}],
    mkPermFacet [{0, 1}, {2}, {3}],
    mkPermFacet [{1}, {0, 2}, {3}],
    mkPermFacet [{1}, {2}, {0, 3}],
    mkPermFacet [{0}, {1, 3}, {2}],
    mkPermFacet [{0}, {1, 2}, {3}],
    mkPermFacet [{1, 2}, {0}, {3}],
    mkPermFacet [{1, 2}, {3}, {0}],
    mkPermFacet [{1, 3}, {2}, {0}],
    mkPermFacet [{0, 2}, {1}, {3}],
    mkPermFacet [{2}, {0, 1}, {3}],
    mkPermFacet [{2}, {1}, {0, 3}],
    mkPermFacet [{0}, {3}, {1, 2}],
    mkPermFacet [{0}, {2}, {1, 3}],
    mkPermFacet [{2}, {0}, {1, 3}],
    mkPermFacet [{2}, {1, 3}, {0}],
    mkPermFacet [{0}, {2, 3}, {1}],
    mkPermFacet [{0, 2}, {3}, {1}],
    mkPermFacet [{2}, {0, 3}, {1}],
    mkPermFacet [{2}, {3}, {0, 1}],
    mkPermFacet [{2, 3}, {1}, {0}],
    mkPermFacet [{2, 3}, {0}, {1}],
    mkPermFacet [{0, 3}, {2}, {1}],
    mkPermFacet [{3}, {0, 2}, {1}],
    mkPermFacet [{3}, {2}, {0, 1}],
    mkPermFacet [{3}, {0}, {1, 2}],
    mkPermFacet [{3}, {1, 2}, {0}],
    mkPermFacet [{0, 3}, {1}, {2}],
    mkPermFacet [{3}, {0, 1}, {2}],
    mkPermFacet [{3}, {1}, {0, 2}],
    mkPermFacet [{1, 3}, {0}, {2}],
    mkPermFacet [{0, 1}, {3}, {2}] ]

/-- All 24 0-cells (vertices) of the 4-permutahedron listed in Figure 1 (`main.tex`, L533–556). -/
def figNetZeroCells : List (PermFacet 3) :=
  [ mkPermFacet [{0}, {1}, {3}, {2}],
    mkPermFacet [{1}, {0}, {3}, {2}],
    mkPermFacet [{0}, {1}, {2}, {3}],
    mkPermFacet [{1}, {0}, {2}, {3}],
    mkPermFacet [{1}, {2}, {0}, {3}],
    mkPermFacet [{1}, {2}, {3}, {0}],
    mkPermFacet [{0}, {2}, {1}, {3}],
    mkPermFacet [{2}, {0}, {1}, {3}],
    mkPermFacet [{2}, {1}, {0}, {3}],
    mkPermFacet [{2}, {1}, {3}, {0}],
    mkPermFacet [{0}, {2}, {3}, {1}],
    mkPermFacet [{2}, {0}, {3}, {1}],
    mkPermFacet [{2}, {3}, {0}, {1}],
    mkPermFacet [{2}, {3}, {1}, {0}],
    mkPermFacet [{0}, {3}, {2}, {1}],
    mkPermFacet [{3}, {0}, {2}, {1}],
    mkPermFacet [{3}, {2}, {0}, {1}],
    mkPermFacet [{3}, {2}, {1}, {0}],
    mkPermFacet [{0}, {3}, {1}, {2}],
    mkPermFacet [{3}, {0}, {1}, {2}],
    mkPermFacet [{3}, {1}, {0}, {2}],
    mkPermFacet [{3}, {1}, {2}, {0}],
    mkPermFacet [{1}, {3}, {0}, {2}],
    mkPermFacet [{1}, {3}, {2}, {0}] ]

/-- The top 3-cell `[ABCD]` of the 4-permutahedron. -/
def figNetTopCell : PermFacet 3 := mkPermFacet [{0, 1, 2, 3}]

/-- All 75 facets of the 4-permutahedron: 14 2-cells, 36 1-cells, 24 0-cells, and 1 3-cell. -/
def figNetAllCells : List (PermFacet 3) :=
  figNetTwoCells ++ figNetOneCells ++ figNetZeroCells ++ [figNetTopCell]

/-- Exact counts, pairwise distinctness, and dimensions of all Figure 1 cells. -/
theorem figNet_counts_and_dims :
    figNetTwoCells.length = 14 ∧
    figNetOneCells.length = 36 ∧
    figNetZeroCells.length = 24 ∧
    figNetAllCells.length = 75 ∧
    figNetTwoCells.Nodup ∧
    figNetOneCells.Nodup ∧
    figNetZeroCells.Nodup ∧
    figNetAllCells.Nodup ∧
    (∀ F ∈ figNetTwoCells, F.dim = 2) ∧
    (∀ F ∈ figNetOneCells, F.dim = 1) ∧
    (∀ F ∈ figNetZeroCells, F.dim = 0) := by
  refine ⟨by decide, by decide, by decide, by decide,
    List.Nodup.of_map Subtype.val (by decide),
    List.Nodup.of_map Subtype.val (by decide),
    List.Nodup.of_map Subtype.val (by decide),
    List.Nodup.of_map Subtype.val (by decide),
    ?_, ?_, ?_⟩ <;>
  · simp only [dim_def]
    decide

/-- Pure list-level enumeration of all ordered partitions of `Fin (n + 1)`. -/
def allPermFacetLists : (n : ℕ) → List (List (Finset (Fin (n + 1))))
  | 0 => [[{0}]]
  | n + 1 =>
    let shift (B : Finset (Fin (n + 1))) : Finset (Fin (n + 2)) :=
      B.map ⟨Fin.succ, Fin.succ_injective _⟩
    (allPermFacetLists n).flatMap fun L ↦
      ((List.finRange (L.length + 1)).map fun l ↦
        (L.take l.val).map shift ++ ({(0 : Fin (n + 2))} : Finset (Fin (n + 2))) ::
          (L.drop l.val).map shift) ++
      ((List.finRange L.length).map fun l ↦
        (L.take l.val).map shift ++
          insert (0 : Fin (n + 2)) (shift L[l]) :: (L.drop (l.val + 1)).map shift)

/-- Every `F : PermFacet n` has its underlying block list in `allPermFacetLists n`. -/
theorem val_mem_allPermFacetLists : ∀ {n : ℕ} (F : PermFacet n), F.1 ∈ allPermFacetLists n
  | 0, F => by rw [F.eq_uniqueZero, uniqueZero_val]; simp [allPermFacetLists]
  | n + 1, G => by
    simp only [allPermFacetLists, List.mem_flatMap, List.mem_append, List.mem_map,
      List.mem_finRange, true_and]
    set F := G.restrictPred
    refine ⟨F.1, val_mem_allPermFacetLists F, ?_⟩
    have hshift : (succBlock (n := n)) = fun B ↦ B.map ⟨Fin.succ, Fin.succ_injective _⟩ :=
      funext succBlock_def
    rcases eq_insertDiscrete_or_insertIntoGroup (F := F) (rfl : G.restrictPred = F) with
      ⟨l, h⟩ | ⟨l, h⟩
    · left; refine ⟨l, ?_⟩
      rw [h, insertDiscrete_val, hshift]
    · right; refine ⟨l, ?_⟩
      rw [h, insertIntoGroup_val, hshift]

/-- `allPermFacetLists 3` has exactly 75 elements and every `PermFacet 3` lies in `figNetAllCells`,
confirming Figure 1 plus `[ABCD]` exhausts all 75 facets of the 4-permutahedron. -/
theorem figNet_exhaustive :
    (allPermFacetLists 3).length = 75 ∧
    ∀ F : PermFacet 3, F ∈ figNetAllCells := by
  refine ⟨by decide, fun F ↦ ?_⟩
  have hsub : ∀ L ∈ allPermFacetLists 3, L ∈ figNetAllCells.map Subtype.val := by decide
  rcases List.mem_map.1 (hsub F.1 (val_mem_allPermFacetLists F)) with ⟨G, hG, hGF⟩
  exact Subtype.ext hGF ▸ hG

/-- 2-cell `[ABC][D]` on the `p 0 = 0` face of `MooreCube 3` (`main.tex`, L474). -/
def face0_ABC_D : PermFacet 3 := mkPermFacet [{0, 1, 2}, {3}]

/-- 2-cell `[BC][AD]` on the `p 0 = 0` face of `MooreCube 3` (`main.tex`, L475). -/
def face0_BC_AD : PermFacet 3 := mkPermFacet [{1, 2}, {0, 3}]

/-- 2-cell `[AC][BD]` on the `p 0 = 0` face of `MooreCube 3` (`main.tex`, L478). -/
def face0_AC_BD : PermFacet 3 := mkPermFacet [{0, 2}, {1, 3}]

/-- 2-cell `[C][ABD]` on the `p 0 = 0` face of `MooreCube 3` (`main.tex`, L479). -/
def face0_C_ABD : PermFacet 3 := mkPermFacet [{2}, {0, 1, 3}]

/-- The closed regions of the four 2-cells `[ABC][D]`, `[BC][AD]`, `[AC][BD]`, `[C][ABD]` form a
`2 × 3` tiling covering the entire `p 0 = 0` face of `MooreCube 3` (`main.tex`, L474–479, L570). -/
theorem figNet_face0_cover (p : MooreCube 3) (hp0 : (p 0 : ℝ) = 0) :
    p ∈ face0_ABC_D.closedRegion ∨
    p ∈ face0_BC_AD.closedRegion ∨
    p ∈ face0_AC_BD.closedRegion ∨
    p ∈ face0_C_ABD.closedRegion := by
  have hmem : ∀ (F : PermFacet 3) (a0 w0 a1 w1 a2 w2 : ℕ),
      F.leftCount 0 = a0 → F.activeWidth 0 = w0 →
      F.leftCount 1 = a1 → F.activeWidth 1 = w1 →
      F.leftCount 2 = a2 → F.activeWidth 2 = w2 →
      (((a0 : ℝ) ≤ (p 0 : ℝ) ∧ (p 0 : ℝ) ≤ ((a0 + w0 : ℕ) : ℝ)) ∧
       ((a1 : ℝ) ≤ (p 1 : ℝ) ∧ (p 1 : ℝ) ≤ ((a1 + w1 : ℕ) : ℝ)) ∧
       ((a2 : ℝ) ≤ (p 2 : ℝ) ∧ (p 2 : ℝ) ≤ ((a2 + w2 : ℕ) : ℝ))) →
      p ∈ F.closedRegion := by
    intro F a0 w0 a1 w1 a2 w2 hL0 hW0 hL1 hW1 hL2 hW2 h
    refine mem_closedRegion_iff.2 fun j ↦ ?_
    fin_cases j
    · simpa [hL0, hW0] using h.1
    · simpa [hL1, hW1] using h.2.1
    · simpa [hL2, hW2] using h.2.2
  have hp1_lo : (0 : ℝ) ≤ (p 1 : ℝ) := (p 1).nonneg
  have hp1_hi : (p 1 : ℝ) ≤ 2 := by simpa using (p 1).le_natCast
  have hp2_lo : (0 : ℝ) ≤ (p 2 : ℝ) := (p 2).nonneg
  have hp2_hi : (p 2 : ℝ) ≤ 3 := by simpa using (p 2).le_natCast
  by_cases h1 : (p 1 : ℝ) ≤ 1
  · by_cases h2 : (p 2 : ℝ) ≤ 2
    · left
      exact hmem face0_ABC_D 0 0 0 1 0 2
        (leftCount_of_compute rfl 0 0 (by decide)) (activeWidth_of_compute rfl 0 0 (by decide))
        (leftCount_of_compute rfl 1 0 (by decide)) (activeWidth_of_compute rfl 1 1 (by decide))
        (leftCount_of_compute rfl 2 0 (by decide)) (activeWidth_of_compute rfl 2 2 (by decide))
        ⟨by simp [hp0], ⟨by norm_num; linarith, by norm_num; linarith⟩,
          ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
    · right; left
      exact hmem face0_BC_AD 0 0 0 1 2 1
        (leftCount_of_compute rfl 0 0 (by decide)) (activeWidth_of_compute rfl 0 0 (by decide))
        (leftCount_of_compute rfl 1 0 (by decide)) (activeWidth_of_compute rfl 1 1 (by decide))
        (leftCount_of_compute rfl 2 2 (by decide)) (activeWidth_of_compute rfl 2 1 (by decide))
        ⟨by simp [hp0], ⟨by norm_num; linarith, by norm_num; linarith⟩,
          ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
  · by_cases h2 : (p 2 : ℝ) ≤ 1
    · right; right; left
      exact hmem face0_AC_BD 0 0 1 1 0 1
        (leftCount_of_compute rfl 0 0 (by decide)) (activeWidth_of_compute rfl 0 0 (by decide))
        (leftCount_of_compute rfl 1 1 (by decide)) (activeWidth_of_compute rfl 1 1 (by decide))
        (leftCount_of_compute rfl 2 0 (by decide)) (activeWidth_of_compute rfl 2 1 (by decide))
        ⟨by simp [hp0], ⟨by norm_num; linarith, by norm_num; linarith⟩,
          ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
    · right; right; right
      exact hmem face0_C_ABD 0 0 1 1 1 2
        (leftCount_of_compute rfl 0 0 (by decide)) (activeWidth_of_compute rfl 0 0 (by decide))
        (leftCount_of_compute rfl 1 1 (by decide)) (activeWidth_of_compute rfl 1 1 (by decide))
        (leftCount_of_compute rfl 2 1 (by decide)) (activeWidth_of_compute rfl 2 2 (by decide))
        ⟨by simp [hp0], ⟨by norm_num; linarith, by norm_num; linarith⟩,
          ⟨by norm_num; linarith, by norm_num; linarith⟩⟩

/-! ### Section 6: Interlude — `2 × 3` Face Rectangle vs. Tatami Mat (`main.tex`, L570–588) -/

/-- Endpoint bounds `(x₀, x₁, y₀, y₁)` of the 5 tiles of the `3 × 3` tatami mat diagram
(`main.tex`, L580–587, scaled by `4 / 3` from `[0, 2.25]²` to `[0, 3]²`):
`[0, 1]×[0, 2]`, `[0, 2]×[2, 3]`, `[2, 3]×[1, 3]`, `[1, 3]×[0, 1]`, `[1, 2]×[1, 2]`. -/
def tatamiBounds : Fin 5 → ℝ × ℝ × ℝ × ℝ
  | 0 => (0, 1, 0, 2)
  | 1 => (0, 2, 2, 3)
  | 2 => (2, 3, 1, 3)
  | 3 => (1, 3, 0, 1)
  | 4 => (1, 2, 1, 2)

/-- Closed rectangle `Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁` of the `i`-th tatami tile. -/
def tatamiClosedTile (i : Fin 5) : Set (ℝ × ℝ) :=
  let (x₀, x₁, y₀, y₁) := tatamiBounds i
  Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁

/-- Open interior `Set.Ioo x₀ x₁ ×ˢ Set.Ioo y₀ y₁` of the `i`-th tatami tile. -/
def tatamiOpenTile (i : Fin 5) : Set (ℝ × ℝ) :=
  let (x₀, x₁, y₀, y₁) := tatamiBounds i
  Set.Ioo x₀ x₁ ×ˢ Set.Ioo y₀ y₁

/-- Endpoint bounds `(x₀, x₁, y₀, y₁)` of the 4 tiles of the `2 × 3` face rectangle diagram
(`main.tex`, L572–578, scaled to `[0, 2] × [0, 3]`):
`[0, 1]×[0, 1]`, `[0, 1]×[1, 3]`, `[1, 2]×[0, 2]`, `[1, 2]×[2, 3]`. -/
def rectFaceBounds : Fin 4 → ℝ × ℝ × ℝ × ℝ
  | 0 => (0, 1, 0, 1)
  | 1 => (0, 1, 1, 3)
  | 2 => (1, 2, 0, 2)
  | 3 => (1, 2, 2, 3)

/-- Closed rectangle `Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁` of the `i`-th `2 × 3` face tile. -/
def rectFaceClosedTile (i : Fin 4) : Set (ℝ × ℝ) :=
  let (x₀, x₁, y₀, y₁) := rectFaceBounds i
  Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁

/-- Open interior `Set.Ioo x₀ x₁ ×ˢ Set.Ioo y₀ y₁` of the `i`-th `2 × 3` face tile. -/
def rectFaceOpenTile (i : Fin 4) : Set (ℝ × ℝ) :=
  let (x₀, x₁, y₀, y₁) := rectFaceBounds i
  Set.Ioo x₀ x₁ ×ˢ Set.Ioo y₀ y₁

/-- The 5 closed tatami tiles cover `Set.Icc 0 3 ×ˢ Set.Icc 0 3` (`main.tex`, L580–587). -/
theorem tatamiTiles_cover :
    (⋃ i : Fin 5, tatamiClosedTile i) = Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 3 := by
  ext ⟨x, y⟩
  simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Icc, tatamiClosedTile]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp only [tatamiBounds] at hi <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hx0, hx3⟩, ⟨hy0, hy3⟩⟩
    by_cases hx1 : x ≤ 1
    · by_cases hy2 : y ≤ 2
      · refine ⟨0, ?_⟩
        simp only [tatamiBounds]; exact ⟨⟨hx0, hx1⟩, ⟨hy0, hy2⟩⟩
      · refine ⟨1, ?_⟩
        simp only [tatamiBounds]
        exact ⟨⟨hx0, by linarith⟩, ⟨by linarith, hy3⟩⟩
    · by_cases hx2 : x ≤ 2
      · by_cases hy1 : y ≤ 1
        · refine ⟨3, ?_⟩
          simp only [tatamiBounds]
          exact ⟨⟨by linarith, by linarith⟩, ⟨hy0, hy1⟩⟩
        · by_cases hy2 : y ≤ 2
          · refine ⟨4, ?_⟩
            simp only [tatamiBounds]
            exact ⟨⟨by linarith, hx2⟩, ⟨by linarith, hy2⟩⟩
          · refine ⟨1, ?_⟩
            simp only [tatamiBounds]
            exact ⟨⟨hx0, hx2⟩, ⟨by linarith, hy3⟩⟩
      · by_cases hy1 : y ≤ 1
        · refine ⟨3, ?_⟩
          simp only [tatamiBounds]
          exact ⟨⟨by linarith, hx3⟩, ⟨hy0, hy1⟩⟩
        · refine ⟨2, ?_⟩
          simp only [tatamiBounds]
          exact ⟨⟨by linarith, hx3⟩, ⟨by linarith, hy3⟩⟩

/-- The open interiors of the 5 tatami tiles are pairwise disjoint. -/
theorem tatamiTiles_interior_pairwiseDisjoint :
    Pairwise fun i j : Fin 5 ↦ Disjoint (tatamiOpenTile i) (tatamiOpenTile j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro ⟨x, y⟩ hi hj
  simp only [tatamiOpenTile] at hi hj
  fin_cases i <;> fin_cases j
  all_goals first | exact hij rfl |
    (simp only [tatamiBounds, Set.mem_prod, Set.mem_Ioo] at hi hj; linarith)

/-- No vertical guillotine cut exists for the tatami mat: every vertical line `x ∈ (0, 3)` passes
through the open interior of at least one tile (`main.tex`, L570–587). -/
theorem tatamiTiles_no_vertical_cut (x : ℝ) (hx0 : 0 < x) (hx3 : x < 3) :
    ∃ i : Fin 5, ∃ y ∈ Set.Icc (0 : ℝ) 3, (x, y) ∈ tatamiOpenTile i := by
  by_cases hx1 : x < 1
  · refine ⟨0, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [tatamiOpenTile, tatamiBounds, Set.mem_prod, Set.mem_Ioo]
    exact ⟨⟨hx0, hx1⟩, ⟨by norm_num, by norm_num⟩⟩
  · by_cases hx2 : x < 2
    · refine ⟨1, 5 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      simp only [tatamiOpenTile, tatamiBounds, Set.mem_prod, Set.mem_Ioo]
      exact ⟨⟨hx0, hx2⟩, ⟨by norm_num, by norm_num⟩⟩
    · refine ⟨3, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      simp only [tatamiOpenTile, tatamiBounds, Set.mem_prod, Set.mem_Ioo]
      exact ⟨⟨by linarith, hx3⟩, ⟨by norm_num, by norm_num⟩⟩

/-- No horizontal guillotine cut exists for the tatami mat: every horizontal line `y ∈ (0, 3)`
passes through the open interior of at least one tile (`main.tex`, L570–587). -/
theorem tatamiTiles_no_horizontal_cut (y : ℝ) (hy0 : 0 < y) (hy3 : y < 3) :
    ∃ i : Fin 5, ∃ x ∈ Set.Icc (0 : ℝ) 3, (x, y) ∈ tatamiOpenTile i := by
  by_cases hy2 : y < 2
  · refine ⟨0, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [tatamiOpenTile, tatamiBounds, Set.mem_prod, Set.mem_Ioo]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨hy0, hy2⟩⟩
  · refine ⟨2, 5 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [tatamiOpenTile, tatamiBounds, Set.mem_prod, Set.mem_Ioo]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, hy3⟩⟩

/-- Contrast with the `2 × 3` face rectangle diagram (`main.tex`, L572–578): the 4 tiles cover
`[0, 2] × [0, 3]` with pairwise disjoint open interiors and admit the vertical guillotine cut
`x = 1` separating `[0, 1] × [0, 3]` and `[1, 2] × [0, 3]`. -/
theorem rectFaceTiles_has_vertical_cut :
    ((⋃ i : Fin 4, rectFaceClosedTile i) = Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 3) ∧
    Pairwise (fun i j : Fin 4 ↦ Disjoint (rectFaceOpenTile i) (rectFaceOpenTile j)) ∧
    (∀ i : Fin 4, ∀ y : ℝ, ((1 : ℝ), y) ∉ rectFaceOpenTile i) := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Icc, rectFaceClosedTile]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp only [rectFaceBounds] at hi <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨hx0, hx2⟩, ⟨hy0, hy3⟩⟩
      by_cases hx1 : x ≤ 1
      · by_cases hy1 : y ≤ 1
        · refine ⟨0, ?_⟩
          simp only [rectFaceBounds]; exact ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
        · refine ⟨1, ?_⟩
          simp only [rectFaceBounds]
          exact ⟨⟨hx0, hx1⟩, ⟨by linarith, hy3⟩⟩
      · by_cases hy2 : y ≤ 2
        · refine ⟨2, ?_⟩
          simp only [rectFaceBounds]
          exact ⟨⟨by linarith, hx2⟩, ⟨hy0, hy2⟩⟩
        · refine ⟨3, ?_⟩
          simp only [rectFaceBounds]
          exact ⟨⟨by linarith, hx2⟩, ⟨by linarith, hy3⟩⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro ⟨x, y⟩ hi hj
    simp only [rectFaceOpenTile] at hi hj
    fin_cases i <;> fin_cases j
    all_goals first | exact hij rfl |
      (simp only [rectFaceBounds, Set.mem_prod, Set.mem_Ioo] at hi hj; linarith)
  · intro i y hi
    simp only [rectFaceOpenTile] at hi
    fin_cases i <;> simp only [rectFaceBounds, Set.mem_prod, Set.mem_Ioo] at hi <;> linarith

end

end Papers.arxiv_2407_10891
