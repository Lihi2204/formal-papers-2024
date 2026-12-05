module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Chhabra, R. Inkulu, "Constant
   Workspace Algorithms for Computing Relative Hulls in the Plane", arXiv:2411.10043,
   https://arxiv.org/abs/2411.10043. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10043.PolygonRegions

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Counterexamples 4A and 4B (`arXiv:2411.10043`)

This module formalizes unconditional, general-position counterexamples refuting the Section 4
maximum-`y` vertex and slit-segment claims of Chhabra and Inkulu (`arXiv:2411.10043`,
`main.tex`, lines 549–559), directly affecting Theorem 3
(`main.tex:562-564`). See `Section4CDTRefutation` for the companion CDT-uniqueness refutation
(`main.tex:457, 472-475`).

1. **Refutation 4A (`main.tex:549-550`, Theorem 3)**: on a 10-vertex two-V-slit simple polygon
   `sec4P` and a 4-point set `sec4S ⊂ rint(sec4P)` whose combined 14 points satisfy **both**
   `GeneralPosition` (`main.tex:457`) and `NoFourCocircular`, the unique maximum-`y` point
   `s_max = (499, 621) ∈ sec4S` lies strictly in the interior of a valid simple competitor
   `sec4R0` (`polygonPerimeter sec4R0.toPolygon ≤ 4631`), while **every** weakly simple polygon
   `R` with `sec4S ⊆ weakRegion R ⊆ polygonRegion sec4P` and `s_max ∈ R.boundary ℝ` satisfies
   `polygonPerimeter sec4R0.toPolygon < polygonPerimeter R` (hence `¬ IsRelativeHullPoints
   sec4S sec4P R`). This directly refutes `main.tex:550` (*"It is immediate `s` is a vertex of
   both `P'` and `RH(S | P)`"*).
2. **Refutation 4B (`main.tex:551-553`)**: because `s_max ∈ weakRelInterior sec4R0.toPolygon`,
   for **every** vertex `p` of `sec4P` with `s_max.im < p.im`, the open segment `s_max p` enters
   `weakRelInterior sec4R0.toPolygon` (so it does not lie in `sec4P \ weakRegion sec4R0.toPolygon`),
   and for both upper outer vertices of `sec4P` it intersects `sec4R0.toPolygon.boundary ℝ`.

## Main definitions

- `sec4P`, `sec4S`, `sec4R0`: 10-vertex two-V-slit fork, 4-point set, and 7-vertex valid simple
  competitor (`D = 1`).

## Main results

- `sec4_standing_hypotheses_nonvacuous`: unconditional joint inhabitation of Section 4's standing
  hypotheses (`GeneralPosition`, `NoFourCocircular`, `S ⊆ rint(P)`).
- `refute_sec4_maxY_on_relativeHull`: disproof of `main.tex:549-550` and Theorem 3 for all weakly
  simple polygons `R : Polygon ℂ m`.
- `refute_sec4_slit_segment_in_complement`: disproof of the slit-segment claim (`main.tex:551-553`).
-/

public section

namespace Papers.arxiv_2411_10043

open Set

/-! ### Part 1: Two-V-slit fork `sec4P`, point set `sec4S`, and competitor `sec4R0` (`D = 1`) -/

/-- `ℕ`-indexed vertices of the strictly convex outer 8-gon `sec4B` (`D = 1`). -/
@[expose]
def sec4BCoords : ℕ → ℤ × ℤ
  | 0 => (80, 150) | 1 => (290, 21) | 2 => (310, 11) | 3 => (690, 1)
  | 4 => (710, 12) | 5 => (920, 161) | 6 => (911, 821) | _ => (71, 831)

/-- `ℕ`-indexed vertices of the left V-slit triangle `sec4D1`. -/
@[expose]
def sec4D1Coords : ℕ → ℤ × ℤ
  | 0 => (310, 11) | 1 => (300, 800) | _ => (290, 21)

/-- `ℕ`-indexed vertices of the right V-slit triangle `sec4D2`. -/
@[expose]
def sec4D2Coords : ℕ → ℤ × ℤ
  | 0 => (710, 12) | 1 => (700, 801) | _ => (690, 1)

/-- `ℕ`-indexed vertices of the 10-vertex two-V-slit simple polygon `sec4P`. -/
@[expose]
def sec4PCoords : ℕ → ℤ × ℤ
  | 0 => (80, 150) | 1 => (290, 21) | 2 => (300, 800) | 3 => (310, 11)
  | 4 => (690, 1) | 5 => (700, 801) | 6 => (710, 12) | 7 => (920, 161)
  | 8 => (911, 821) | _ => (71, 831)

/-- `ℕ`-indexed coordinates of the 4 points in `sec4S`. -/
@[expose]
def sec4SCoords : ℕ → ℤ × ℤ
  | 0 => (101, 171) | 1 => (899, 181) | 2 => (501, 31) | _ => (499, 621)

/-- Combined 14-point array `V(sec4P) ∪ sec4S` for `GeneralPosition` and `NoFourCocircular`. -/
@[expose]
def sec4AllVerts (i : Fin 14) : ℤ × ℤ :=
  if i.val < 10 then sec4PCoords i.val else sec4SCoords (i.val - 10)

/-- `ℕ`-indexed vertices of the 7-vertex valid simple competitor `sec4R0`. -/
@[expose]
def sec4R0Coords : ℕ → ℤ × ℤ
  | 0 => (101, 171) | 1 => (300, 801) | 2 => (501, 31) | 3 => (700, 802)
  | 4 => (899, 181) | 5 => (701, 806) | _ => (299, 805)

/-- Left whisker triangle `T₁` of `sec4R0`. -/
@[expose]
def sec4T1Coords : ℕ → ℤ × ℤ
  | 0 => (101, 171) | 1 => (300, 801) | _ => (299, 805)

/-- Middle convex pentagon `T₂` of `sec4R0` enclosing `s_max = (499, 621)`. -/
@[expose]
def sec4T2Coords : ℕ → ℤ × ℤ
  | 0 => (300, 801) | 1 => (501, 31) | 2 => (700, 802) | 3 => (701, 806) | _ => (299, 805)

/-- Right whisker triangle `T₃` of `sec4R0`. -/
@[expose]
def sec4T3Coords : ℕ → ℤ × ℤ
  | 0 => (700, 802) | 1 => (899, 181) | _ => (701, 806)

/-- Strictly convex outer 8-gon `sec4B`. -/
noncomputable def sec4B : PlanarSimplePolygon :=
  ⟨8, intPolygon 1 (fun i : Fin 8 ↦ sec4BCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Left V-slit triangle `sec4D1`. -/
noncomputable def sec4D1 : PlanarSimplePolygon :=
  ⟨3, intPolygon 1 (fun i : Fin 3 ↦ sec4D1Coords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Right V-slit triangle `sec4D2`. -/
noncomputable def sec4D2 : PlanarSimplePolygon :=
  ⟨3, intPolygon 1 (fun i : Fin 3 ↦ sec4D2Coords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- 10-vertex two-V-slit simple polygon `P` for Refutations 4A and 4B. -/
noncomputable def sec4P : PlanarSimplePolygon :=
  ⟨10, intPolygon 1 (fun i : Fin 10 ↦ sec4PCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- 4-point input set `S ⊂ rint(sec4P)` whose unique maximum-`y` point is `s_max = (499, 621)`. -/
noncomputable def sec4S : Set ℂ :=
  {intPt 1 (101, 171), intPt 1 (899, 181), intPt 1 (501, 31), intPt 1 (499, 621)}

/-- 7-vertex valid simple competitor `R₀` containing `sec4S` inside `sec4P` with `s_max` strictly
in its interior (`polygonPerimeter sec4R0.toPolygon ≤ 4631`). -/
noncomputable def sec4R0 : PlanarSimplePolygon :=
  ⟨7, intPolygon 1 (fun i : Fin 7 ↦ sec4R0Coords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

private noncomputable def sec4T1 : PlanarSimplePolygon :=
  ⟨3, intPolygon 1 (fun i : Fin 3 ↦ sec4T1Coords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

private noncomputable def sec4T2 : PlanarSimplePolygon :=
  ⟨5, intPolygon 1 (fun i : Fin 5 ↦ sec4T2Coords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

private noncomputable def sec4T3 : PlanarSimplePolygon :=
  ⟨3, intPolygon 1 (fun i : Fin 3 ↦ sec4T3Coords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

private theorem sec4B_v (i : Fin sec4B.numVertices) :
    sec4B.toPolygon i = intPt 1 (sec4BCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 8 ↦ sec4BCoords k.val) i

private theorem sec4B_rot (i : Fin sec4B.numVertices) :
    sec4B.toPolygon (finRotate sec4B.numVertices i) =
      intPt 1 (sec4BCoords ((i.val + 1) % 8)) := by
  rw [sec4B_v, finRotate_val_of_eq (n := sec4B.numVertices) (m := 8) rfl]

private theorem sec4D1_v (i : Fin sec4D1.numVertices) :
    sec4D1.toPolygon i = intPt 1 (sec4D1Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 3 ↦ sec4D1Coords k.val) i

private theorem sec4D1_rot (i : Fin sec4D1.numVertices) :
    sec4D1.toPolygon (finRotate sec4D1.numVertices i) =
      intPt 1 (sec4D1Coords ((i.val + 1) % 3)) := by
  rw [sec4D1_v, finRotate_val_of_eq (n := sec4D1.numVertices) (m := 3) rfl]

private theorem sec4D2_v (i : Fin sec4D2.numVertices) :
    sec4D2.toPolygon i = intPt 1 (sec4D2Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 3 ↦ sec4D2Coords k.val) i

private theorem sec4D2_rot (i : Fin sec4D2.numVertices) :
    sec4D2.toPolygon (finRotate sec4D2.numVertices i) =
      intPt 1 (sec4D2Coords ((i.val + 1) % 3)) := by
  rw [sec4D2_v, finRotate_val_of_eq (n := sec4D2.numVertices) (m := 3) rfl]

private theorem sec4P_v (i : Fin sec4P.numVertices) :
    sec4P.toPolygon i = intPt 1 (sec4PCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 10 ↦ sec4PCoords k.val) i

private theorem sec4P_rot (i : Fin sec4P.numVertices) :
    sec4P.toPolygon (finRotate sec4P.numVertices i) =
      intPt 1 (sec4PCoords ((i.val + 1) % 10)) := by
  rw [sec4P_v, finRotate_val_of_eq (n := sec4P.numVertices) (m := 10) rfl]

private theorem sec4R0_v (i : Fin sec4R0.numVertices) :
    sec4R0.toPolygon i = intPt 1 (sec4R0Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 7 ↦ sec4R0Coords k.val) i

private theorem sec4R0_rot (i : Fin sec4R0.numVertices) :
    sec4R0.toPolygon (finRotate sec4R0.numVertices i) =
      intPt 1 (sec4R0Coords ((i.val + 1) % 7)) := by
  rw [sec4R0_v, finRotate_val_of_eq (n := sec4R0.numVertices) (m := 7) rfl]

private theorem sec4T1_v (i : Fin sec4T1.numVertices) :
    sec4T1.toPolygon i = intPt 1 (sec4T1Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 3 ↦ sec4T1Coords k.val) i

private theorem sec4T1_rot (i : Fin sec4T1.numVertices) :
    sec4T1.toPolygon (finRotate sec4T1.numVertices i) =
      intPt 1 (sec4T1Coords ((i.val + 1) % 3)) := by
  rw [sec4T1_v, finRotate_val_of_eq (n := sec4T1.numVertices) (m := 3) rfl]

private theorem sec4T2_v (i : Fin sec4T2.numVertices) :
    sec4T2.toPolygon i = intPt 1 (sec4T2Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 5 ↦ sec4T2Coords k.val) i

private theorem sec4T2_rot (i : Fin sec4T2.numVertices) :
    sec4T2.toPolygon (finRotate sec4T2.numVertices i) =
      intPt 1 (sec4T2Coords ((i.val + 1) % 5)) := by
  rw [sec4T2_v, finRotate_val_of_eq (n := sec4T2.numVertices) (m := 5) rfl]

private theorem sec4T3_v (i : Fin sec4T3.numVertices) :
    sec4T3.toPolygon i = intPt 1 (sec4T3Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 3 ↦ sec4T3Coords k.val) i

private theorem sec4T3_rot (i : Fin sec4T3.numVertices) :
    sec4T3.toPolygon (finRotate sec4T3.numVertices i) =
      intPt 1 (sec4T3Coords ((i.val + 1) % 3)) := by
  rw [sec4T3_v, finRotate_val_of_eq (n := sec4T3.numVertices) (m := 3) rfl]

private theorem sec4B_chars :
    polygonRelInterior sec4B = {z : ℂ | ∀ i : Fin sec4B.numVertices,
      0 < cross2D (sec4B.toPolygon i) (sec4B.toPolygon (finRotate sec4B.numVertices i)) z} ∧
    polygonRegion sec4B = {z : ℂ | ∀ i : Fin sec4B.numVertices,
      0 ≤ cross2D (sec4B.toPolygon i) (sec4B.toPolygon (finRotate sec4B.numVertices i)) z} ∧
    polygonRegion sec4B = convexHull ℝ (polygonVertices sec4B.toPolygon) :=
  convexPolygon_relInterior_and_region sec4B (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 8 ↦ sec4BCoords k.val)
      (by norm_num) (by decide))

private theorem sec4D1_chars :
    polygonRelInterior sec4D1 = {z : ℂ | ∀ i : Fin sec4D1.numVertices,
      0 < cross2D (sec4D1.toPolygon i) (sec4D1.toPolygon (finRotate sec4D1.numVertices i)) z} ∧
    polygonRegion sec4D1 = {z : ℂ | ∀ i : Fin sec4D1.numVertices,
      0 ≤ cross2D (sec4D1.toPolygon i) (sec4D1.toPolygon (finRotate sec4D1.numVertices i)) z} ∧
    polygonRegion sec4D1 = convexHull ℝ (polygonVertices sec4D1.toPolygon) :=
  convexPolygon_relInterior_and_region sec4D1 (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 3 ↦ sec4D1Coords k.val)
      (by norm_num) (by decide))

private theorem sec4D2_chars :
    polygonRelInterior sec4D2 = {z : ℂ | ∀ i : Fin sec4D2.numVertices,
      0 < cross2D (sec4D2.toPolygon i) (sec4D2.toPolygon (finRotate sec4D2.numVertices i)) z} ∧
    polygonRegion sec4D2 = {z : ℂ | ∀ i : Fin sec4D2.numVertices,
      0 ≤ cross2D (sec4D2.toPolygon i) (sec4D2.toPolygon (finRotate sec4D2.numVertices i)) z} ∧
    polygonRegion sec4D2 = convexHull ℝ (polygonVertices sec4D2.toPolygon) :=
  convexPolygon_relInterior_and_region sec4D2 (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 3 ↦ sec4D2Coords k.val)
      (by norm_num) (by decide))

private theorem sec4T1_chars :
    polygonRelInterior sec4T1 = {z : ℂ | ∀ i : Fin sec4T1.numVertices,
      0 < cross2D (sec4T1.toPolygon i) (sec4T1.toPolygon (finRotate sec4T1.numVertices i)) z} ∧
    polygonRegion sec4T1 = {z : ℂ | ∀ i : Fin sec4T1.numVertices,
      0 ≤ cross2D (sec4T1.toPolygon i) (sec4T1.toPolygon (finRotate sec4T1.numVertices i)) z} ∧
    polygonRegion sec4T1 = convexHull ℝ (polygonVertices sec4T1.toPolygon) :=
  convexPolygon_relInterior_and_region sec4T1 (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 3 ↦ sec4T1Coords k.val)
      (by norm_num) (by decide))

private theorem sec4T2_chars :
    polygonRelInterior sec4T2 = {z : ℂ | ∀ i : Fin sec4T2.numVertices,
      0 < cross2D (sec4T2.toPolygon i) (sec4T2.toPolygon (finRotate sec4T2.numVertices i)) z} ∧
    polygonRegion sec4T2 = {z : ℂ | ∀ i : Fin sec4T2.numVertices,
      0 ≤ cross2D (sec4T2.toPolygon i) (sec4T2.toPolygon (finRotate sec4T2.numVertices i)) z} ∧
    polygonRegion sec4T2 = convexHull ℝ (polygonVertices sec4T2.toPolygon) :=
  convexPolygon_relInterior_and_region sec4T2 (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 5 ↦ sec4T2Coords k.val)
      (by norm_num) (by decide))

private theorem sec4T3_chars :
    polygonRelInterior sec4T3 = {z : ℂ | ∀ i : Fin sec4T3.numVertices,
      0 < cross2D (sec4T3.toPolygon i) (sec4T3.toPolygon (finRotate sec4T3.numVertices i)) z} ∧
    polygonRegion sec4T3 = {z : ℂ | ∀ i : Fin sec4T3.numVertices,
      0 ≤ cross2D (sec4T3.toPolygon i) (sec4T3.toPolygon (finRotate sec4T3.numVertices i)) z} ∧
    polygonRegion sec4T3 = convexHull ℝ (polygonVertices sec4T3.toPolygon) :=
  convexPolygon_relInterior_and_region sec4T3 (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 3 ↦ sec4T3Coords k.val)
      (by norm_num) (by decide))

/-! ### Exact Jordan-interior characterizations of `sec4P` and `sec4R0` -/

private theorem sec4P_relInterior_eq :
    polygonRelInterior sec4P =
      polygonRelInterior sec4B \ (polygonRegion sec4D1 ∪ polygonRegion sec4D2) ∧
    polygonRegion sec4P =
      closure (polygonRelInterior sec4B \ (polygonRegion sec4D1 ∪ polygonRegion sec4D2)) := by
  have hB := sec4B_chars; have h1 := sec4D1_chars; have h2 := sec4D2_chars
  have hB_int := convex_interior_frontier_closure hB.1 hB.2.1
  have h1_int := convex_interior_frontier_closure h1.1 h1.2.1
  have h2_int := convex_interior_frontier_closure h2.1 h2.2.1
  set D_all := polygonRegion sec4D1 ∪ polygonRegion sec4D2
  have hD_closed : IsClosed D_all := (isClosed_region sec4D1).union (isClosed_region sec4D2)
  apply excisedPolygon_relInterior_and_region hD_closed
  · refine ⟨⟨500, 500⟩, ?_, ?_⟩
    · rw [hB.1]; rintro ⟨iv, hiv⟩; have hiv' : iv < 8 := hiv
      rw [sec4B_v, sec4B_rot, cross2D_eq]
      interval_cases iv <;> (simp [sec4BCoords]; norm_num)
    · rintro (h | h)
      · rw [h1.2.1] at h; have he := h ⟨0, by decide⟩
        rw [sec4D1_v, sec4D1_rot, cross2D_eq] at he; simp [sec4D1Coords] at he; linarith
      · rw [h2.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec4D2_v, sec4D2_rot, cross2D_eq] at he; simp [sec4D2Coords] at he; linarith
  · rw [Set.disjoint_left]
    intro z ⟨hzB, hzNot⟩ hzP
    rw [Polygon.mem_boundary_iff] at hzP
    obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hzP; have hiv' : iv < 10 := hiv
    interval_cases iv
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨0, by decide⟩) (k := ⟨0, hiv⟩)
        (by rw [sec4P_v, sec4B_v]; simp [sec4PCoords, sec4BCoords])
        (by rw [sec4P_rot, sec4B_rot]; simp [sec4PCoords, sec4BCoords]) ht hzB
    · exact hzNot (Or.inl (boundary_subset_region sec4D1
        (by rw [Polygon.edgePath, sec4P_v, sec4P_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
              (by rw [sec4D1_rot]; simp [sec4PCoords, sec4D1Coords])
              (by rw [sec4D1_v]; simp [sec4PCoords, sec4D1Coords]) ht)))
    · exact hzNot (Or.inl (boundary_subset_region sec4D1
        (by rw [Polygon.edgePath, sec4P_v, sec4P_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨0, by decide⟩)
              (by rw [sec4D1_rot]; simp [sec4PCoords, sec4D1Coords])
              (by rw [sec4D1_v]; simp [sec4PCoords, sec4D1Coords]) ht)))
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨2, by decide⟩) (k := ⟨3, hiv⟩)
        (by rw [sec4P_v, sec4B_v]; simp [sec4PCoords, sec4BCoords])
        (by rw [sec4P_rot, sec4B_rot]; simp [sec4PCoords, sec4BCoords]) ht hzB
    · exact hzNot (Or.inr (boundary_subset_region sec4D2
        (by rw [Polygon.edgePath, sec4P_v, sec4P_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
              (by rw [sec4D2_rot]; simp [sec4PCoords, sec4D2Coords])
              (by rw [sec4D2_v]; simp [sec4PCoords, sec4D2Coords]) ht)))
    · exact hzNot (Or.inr (boundary_subset_region sec4D2
        (by rw [Polygon.edgePath, sec4P_v, sec4P_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨0, by decide⟩)
              (by rw [sec4D2_rot]; simp [sec4PCoords, sec4D2Coords])
              (by rw [sec4D2_v]; simp [sec4PCoords, sec4D2Coords]) ht)))
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨4, by decide⟩) (k := ⟨6, hiv⟩)
        (by rw [sec4P_v, sec4B_v]; simp [sec4PCoords, sec4BCoords])
        (by rw [sec4P_rot, sec4B_rot]; simp [sec4PCoords, sec4BCoords]) ht hzB
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨5, by decide⟩) (k := ⟨7, hiv⟩)
        (by rw [sec4P_v, sec4B_v]; simp [sec4PCoords, sec4BCoords])
        (by rw [sec4P_rot, sec4B_rot]; simp [sec4PCoords, sec4BCoords]) ht hzB
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨6, by decide⟩) (k := ⟨8, hiv⟩)
        (by rw [sec4P_v, sec4B_v]; simp [sec4PCoords, sec4BCoords])
        (by rw [sec4P_rot, sec4B_rot]; simp [sec4PCoords, sec4BCoords]) ht hzB
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨7, by decide⟩) (k := ⟨9, hiv⟩)
        (by rw [sec4P_v, sec4B_v]; simp [sec4PCoords, sec4BCoords])
        (by rw [sec4P_rot, sec4B_rot]; simp [sec4PCoords, sec4BCoords]) ht hzB
  · intro x hx
    have hsub := frontier_sdiff_subset_of_closed (isOpen_relInterior sec4B) hD_closed hx
    have hD_fr : frontier D_all ⊆
        sec4D1.toPolygon.boundary ℝ ∪ sec4D2.toPolygon.boundary ℝ := by
      have h := (frontier_union_subset (polygonRegion sec4D1) (polygonRegion sec4D2)).trans
        (union_subset_union inter_subset_left inter_subset_right)
      rwa [h1_int.2.1, h2_int.2.1] at h
    have hpos1 : 0 < cross2D (intPt 1 (310, 11)) (intPt 1 (300, 800)) (intPt 1 (290, 21)) := by
      rw [cross2D_eq]; simp; norm_num
    have hpos2 : 0 < cross2D (intPt 1 (710, 12)) (intPt 1 (700, 801)) (intPt 1 (690, 1)) := by
      rw [cross2D_eq]; simp; norm_num
    have hU1 : ∀ y ∈ polygonRelInterior sec4B,
        0 < cross2D (intPt 1 (290, 21)) (intPt 1 (310, 11)) y := by
      intro y hy; rw [hB.1] at hy; have h := hy ⟨1, by decide⟩
      rw [sec4B_v, sec4B_rot] at h; simpa [sec4BCoords] using h
    have hU2 : ∀ y ∈ polygonRelInterior sec4B,
        0 < cross2D (intPt 1 (690, 1)) (intPt 1 (710, 12)) y := by
      intro y hy; rw [hB.1] at hy; have h := hy ⟨3, by decide⟩
      rw [sec4B_v, sec4B_rot] at h; simpa [sec4BCoords] using h
    have hb1 : intPt 1 (290, 21) ∈ sec4P.toPolygon.boundary ℝ := by
      have h := sec4P.toPolygon.apply_mem_boundary ℝ ⟨1, by decide⟩
      rw [sec4P_v] at h; simpa [sec4PCoords] using h
    have hb3 : intPt 1 (310, 11) ∈ sec4P.toPolygon.boundary ℝ := by
      have h := sec4P.toPolygon.apply_mem_boundary ℝ ⟨3, by decide⟩
      rw [sec4P_v] at h; simpa [sec4PCoords] using h
    have hb4 : intPt 1 (690, 1) ∈ sec4P.toPolygon.boundary ℝ := by
      have h := sec4P.toPolygon.apply_mem_boundary ℝ ⟨4, by decide⟩
      rw [sec4P_v] at h; simpa [sec4PCoords] using h
    have hb6 : intPt 1 (710, 12) ∈ sec4P.toPolygon.boundary ℝ := by
      have h := sec4P.toPolygon.apply_mem_boundary ℝ ⟨6, by decide⟩
      rw [sec4P_v] at h; simpa [sec4PCoords] using h
    rcases hsub with ⟨hxBfr, _⟩ | ⟨_, hxDfr⟩
    · have hxB := hB_int.2.2.2 hxBfr
      rw [Polygon.mem_boundary_iff] at hxB
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxB; have hiv' : iv < 8 := hiv
      have hcl' := hx.1; rw [Polygon.edgePath, sec4B_v, sec4B_rot] at hcl' ⊢
      interval_cases iv
      · exact edge_eq_boundary_mem (i := ⟨0, by decide⟩)
          (by rw [sec4P_v]; simp [sec4PCoords, sec4BCoords])
          (by rw [sec4P_rot]; simp [sec4PCoords, sec4BCoords]) ht
      · simp only [sec4BCoords] at hcl' ⊢
        exact mem_boundary_of_open_base_edge (D := sec4D1)
          (p₀ := intPt 1 (310, 11)) (p₁ := intPt 1 (300, 800)) (p₂ := intPt 1 (290, 21))
          rfl subset_union_left h1.2.1 (by rw [sec4D1_v]; simp [sec4D1Coords])
          (by rw [sec4D1_v]; simp [sec4D1Coords]) (by rw [sec4D1_v]; simp [sec4D1Coords])
          hb3 hb1 hU1 hpos1 ht hcl'
      · exact edge_eq_boundary_mem (i := ⟨3, by decide⟩)
          (by rw [sec4P_v]; simp [sec4PCoords, sec4BCoords])
          (by rw [sec4P_rot]; simp [sec4PCoords, sec4BCoords]) ht
      · simp only [sec4BCoords] at hcl' ⊢
        exact mem_boundary_of_open_base_edge (D := sec4D2)
          (p₀ := intPt 1 (710, 12)) (p₁ := intPt 1 (700, 801)) (p₂ := intPt 1 (690, 1))
          rfl subset_union_right h2.2.1 (by rw [sec4D2_v]; simp [sec4D2Coords])
          (by rw [sec4D2_v]; simp [sec4D2Coords]) (by rw [sec4D2_v]; simp [sec4D2Coords])
          hb6 hb4 hU2 hpos2 ht hcl'
      · exact edge_eq_boundary_mem (i := ⟨6, by decide⟩)
          (by rw [sec4P_v]; simp [sec4PCoords, sec4BCoords])
          (by rw [sec4P_rot]; simp [sec4PCoords, sec4BCoords]) ht
      · exact edge_eq_boundary_mem (i := ⟨7, by decide⟩)
          (by rw [sec4P_v]; simp [sec4PCoords, sec4BCoords])
          (by rw [sec4P_rot]; simp [sec4PCoords, sec4BCoords]) ht
      · exact edge_eq_boundary_mem (i := ⟨8, by decide⟩)
          (by rw [sec4P_v]; simp [sec4PCoords, sec4BCoords])
          (by rw [sec4P_rot]; simp [sec4PCoords, sec4BCoords]) ht
      · exact edge_eq_boundary_mem (i := ⟨9, by decide⟩)
          (by rw [sec4P_v]; simp [sec4PCoords, sec4BCoords])
          (by rw [sec4P_rot]; simp [sec4PCoords, sec4BCoords]) ht
    · rcases hD_fr hxDfr with hx1 | hx2
      · rw [Polygon.mem_boundary_iff] at hx1
        obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx1; have hiv' : iv < 3 := hiv
        have hcl' := hx.1; rw [Polygon.edgePath, sec4D1_v, sec4D1_rot] at hcl' ⊢
        interval_cases iv
        · exact edge_eq_boundary_mem_rev (i := ⟨2, by decide⟩)
            (by rw [sec4P_rot]; simp [sec4PCoords, sec4D1Coords])
            (by rw [sec4P_v]; simp [sec4PCoords, sec4D1Coords]) ht
        · exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
            (by rw [sec4P_rot]; simp [sec4PCoords, sec4D1Coords])
            (by rw [sec4P_v]; simp [sec4PCoords, sec4D1Coords]) ht
        · simp only [sec4D1Coords] at hcl' ⊢
          exact mem_boundary_of_open_base_edge (D := sec4D1)
            (p₀ := intPt 1 (310, 11)) (p₁ := intPt 1 (300, 800)) (p₂ := intPt 1 (290, 21))
            rfl subset_union_left h1.2.1 (by rw [sec4D1_v]; simp [sec4D1Coords])
            (by rw [sec4D1_v]; simp [sec4D1Coords]) (by rw [sec4D1_v]; simp [sec4D1Coords])
            hb3 hb1 hU1 hpos1 ht hcl'
      · rw [Polygon.mem_boundary_iff] at hx2
        obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx2; have hiv' : iv < 3 := hiv
        have hcl' := hx.1; rw [Polygon.edgePath, sec4D2_v, sec4D2_rot] at hcl' ⊢
        interval_cases iv
        · exact edge_eq_boundary_mem_rev (i := ⟨5, by decide⟩)
            (by rw [sec4P_rot]; simp [sec4PCoords, sec4D2Coords])
            (by rw [sec4P_v]; simp [sec4PCoords, sec4D2Coords]) ht
        · exact edge_eq_boundary_mem_rev (i := ⟨4, by decide⟩)
            (by rw [sec4P_rot]; simp [sec4PCoords, sec4D2Coords])
            (by rw [sec4P_v]; simp [sec4PCoords, sec4D2Coords]) ht
        · simp only [sec4D2Coords] at hcl' ⊢
          exact mem_boundary_of_open_base_edge (D := sec4D2)
            (p₀ := intPt 1 (710, 12)) (p₁ := intPt 1 (700, 801)) (p₂ := intPt 1 (690, 1))
            rfl subset_union_right h2.2.1 (by rw [sec4D2_v]; simp [sec4D2Coords])
            (by rw [sec4D2_v]; simp [sec4D2Coords]) (by rw [sec4D2_v]; simp [sec4D2Coords])
            hb6 hb4 hU2 hpos2 ht hcl'

private theorem sec4R0_relInterior_eq :
    polygonRelInterior sec4R0 =
      interior (polygonRegion sec4T1 ∪ polygonRegion sec4T2 ∪ polygonRegion sec4T3) ∧
    polygonRegion sec4R0 =
      polygonRegion sec4T1 ∪ polygonRegion sec4T2 ∪ polygonRegion sec4T3 := by
  have h1 := sec4T1_chars; have h2 := sec4T2_chars; have h3 := sec4T3_chars
  have hi1 := convex_interior_frontier_closure h1.1 h1.2.1
  have hi2 := convex_interior_frontier_closure h2.1 h2.2.1
  have hi3 := convex_interior_frontier_closure h3.1 h3.2.1
  set K := polygonRegion sec4T1 ∪ polygonRegion sec4T2 ∪ polygonRegion sec4T3
  have hw_up : (⟨0, 1⟩ : ℂ) ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
  have hw_dn : (⟨0, -1⟩ : ℂ) ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
  apply union3_relInterior_and_region hi1.2.2.1 hi2.2.2.1 hi3.2.2.1
  · rw [Set.disjoint_right]
    intro z hzR
    rw [Polygon.mem_boundary_iff] at hzR
    obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hzR; have hiv' : iv < 7 := hiv
    rw [Polygon.edgePath, sec4R0_v, sec4R0_rot, AffineMap.lineMap_apply_module]
    interval_cases iv
    · refine notMem_interior_of_escape_dir hw_dn fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨0, by decide⟩
        rw [sec4T1_v, sec4T1_rot, cross2D_eq] at he
        simp [sec4R0Coords, sec4T1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he0 := h ⟨0, by decide⟩; have he4 := h ⟨4, by decide⟩
        rw [sec4T2_v, sec4T2_rot, cross2D_eq] at he0 he4
        simp [sec4R0Coords, sec4T2Coords] at he0 he4; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec4T3_v, sec4T3_rot, cross2D_eq] at he
        simp [sec4R0Coords, sec4T3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_dn fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he0 := h ⟨0, by decide⟩; have he1 := h ⟨1, by decide⟩
        rw [sec4T1_v, sec4T1_rot, cross2D_eq] at he0 he1
        simp [sec4R0Coords, sec4T1Coords] at he0 he1; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨0, by decide⟩
        rw [sec4T2_v, sec4T2_rot, cross2D_eq] at he
        simp [sec4R0Coords, sec4T2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec4T3_v, sec4T3_rot, cross2D_eq] at he
        simp [sec4R0Coords, sec4T3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_dn fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec4T1_v, sec4T1_rot, cross2D_eq] at he
        simp [sec4R0Coords, sec4T1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec4T2_v, sec4T2_rot, cross2D_eq] at he
        simp [sec4R0Coords, sec4T2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he0 := h ⟨0, by decide⟩; have he2 := h ⟨2, by decide⟩
        rw [sec4T3_v, sec4T3_rot, cross2D_eq] at he0 he2
        simp [sec4R0Coords, sec4T3Coords] at he0 he2; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_dn fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec4T1_v, sec4T1_rot, cross2D_eq] at he
        simp [sec4R0Coords, sec4T1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he1 := h ⟨1, by decide⟩; have he2 := h ⟨2, by decide⟩
        rw [sec4T2_v, sec4T2_rot, cross2D_eq] at he1 he2
        simp [sec4R0Coords, sec4T2Coords] at he1 he2; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨0, by decide⟩
        rw [sec4T3_v, sec4T3_rot, cross2D_eq] at he
        simp [sec4R0Coords, sec4T3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_up fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec4T1_v, sec4T1_rot, cross2D_eq] at he
        simp [sec4R0Coords, sec4T1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he2 := h ⟨2, by decide⟩; have he3 := h ⟨3, by decide⟩
        rw [sec4T2_v, sec4T2_rot, cross2D_eq] at he2 he3
        simp [sec4R0Coords, sec4T2Coords] at he2 he3; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec4T3_v, sec4T3_rot, cross2D_eq] at he
        simp [sec4R0Coords, sec4T3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_up fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he1 := h ⟨1, by decide⟩; have he2 := h ⟨2, by decide⟩
        rw [sec4T1_v, sec4T1_rot, cross2D_eq] at he1 he2
        simp [sec4R0Coords, sec4T1Coords] at he1 he2; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨3, by decide⟩
        rw [sec4T2_v, sec4T2_rot, cross2D_eq] at he
        simp [sec4R0Coords, sec4T2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he1 := h ⟨1, by decide⟩; have he2 := h ⟨2, by decide⟩
        rw [sec4T3_v, sec4T3_rot, cross2D_eq] at he1 he2
        simp [sec4R0Coords, sec4T3Coords] at he1 he2; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_up fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec4T1_v, sec4T1_rot, cross2D_eq] at he
        simp [sec4R0Coords, sec4T1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he3 := h ⟨3, by decide⟩; have he4 := h ⟨4, by decide⟩
        rw [sec4T2_v, sec4T2_rot, cross2D_eq] at he3 he4
        simp [sec4R0Coords, sec4T2Coords] at he3 he4; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec4T3_v, sec4T3_rot, cross2D_eq] at he
        simp [sec4R0Coords, sec4T3Coords] at he; linarith [ht.1, ht.2]
  · intro x hx
    have hfr := frontier_interior_union3_subset
      (polygonRegion sec4T1) (polygonRegion sec4T2) (polygonRegion sec4T3) hx
    rw [hi1.2.1, hi2.2.1, hi3.2.1] at hfr
    have hxNotInt : x ∉ interior K := by
      have hx2 := hx.2; rwa [interior_interior] at hx2
    have hdiag1 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap (intPt 1 (300, 801)) (intPt 1 (299, 805)) t ∉ interior K →
        AffineMap.lineMap (intPt 1 (300, 801)) (intPt 1 (299, 805)) t ∈
          sec4R0.toPolygon.boundary ℝ := by
      intro t ht hnot
      by_cases ht0 : t = 0
      · subst ht0; simp only [AffineMap.lineMap_apply_zero]
        have h := sec4R0.toPolygon.apply_mem_boundary ℝ ⟨1, by decide⟩
        rw [sec4R0_v] at h; simpa [sec4R0Coords] using h
      · by_cases ht1 : t = 1
        · subst ht1; simp only [AffineMap.lineMap_apply_one]
          have h := sec4R0.toPolygon.apply_mem_boundary ℝ ⟨6, by decide⟩
          rw [sec4R0_v] at h; simpa [sec4R0Coords] using h
        · exfalso; apply hnot
          have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have htlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
          refine interior_mono subset_union_left (mem_interior_union_of_shared_edge h1.2.1 h2.2.1
            (iA := ⟨1, by decide⟩) (iB := ⟨4, by decide⟩)
            (by rw [sec4T1_v, sec4T2_rot]; simp [sec4T1Coords, sec4T2Coords])
            (by rw [sec4T1_rot, sec4T2_v]; simp [sec4T1Coords, sec4T2Coords]) ?_ ?_)
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 3 := hiv
            rw [sec4T1_v, sec4T1_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv
            · simp [sec4T1Coords]; linarith
            · exact absurd (Fin.ext rfl) hne
            · simp [sec4T1Coords]; linarith
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 5 := hiv
            rw [sec4T2_v, sec4T2_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv
            · simp [sec4T2Coords]; linarith
            · simp [sec4T2Coords]; linarith
            · simp [sec4T2Coords]; linarith
            · simp [sec4T2Coords]; linarith
            · exact absurd (Fin.ext rfl) hne
    have hdiag2 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap (intPt 1 (700, 802)) (intPt 1 (701, 806)) t ∉ interior K →
        AffineMap.lineMap (intPt 1 (700, 802)) (intPt 1 (701, 806)) t ∈
          sec4R0.toPolygon.boundary ℝ := by
      intro t ht hnot
      by_cases ht0 : t = 0
      · subst ht0; simp only [AffineMap.lineMap_apply_zero]
        have h := sec4R0.toPolygon.apply_mem_boundary ℝ ⟨3, by decide⟩
        rw [sec4R0_v] at h; simpa [sec4R0Coords] using h
      · by_cases ht1 : t = 1
        · subst ht1; simp only [AffineMap.lineMap_apply_one]
          have h := sec4R0.toPolygon.apply_mem_boundary ℝ ⟨5, by decide⟩
          rw [sec4R0_v] at h; simpa [sec4R0Coords] using h
        · exfalso; apply hnot
          have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have htlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
          have hsub : polygonRegion sec4T2 ∪ polygonRegion sec4T3 ⊆ K :=
            union_subset (subset_union_right.trans subset_union_left) subset_union_right
          refine interior_mono hsub (mem_interior_union_of_shared_edge h2.2.1 h3.2.1
            (iA := ⟨2, by decide⟩) (iB := ⟨2, by decide⟩)
            (by rw [sec4T2_v, sec4T3_rot]; simp [sec4T2Coords, sec4T3Coords])
            (by rw [sec4T2_rot, sec4T3_v]; simp [sec4T2Coords, sec4T3Coords]) ?_ ?_)
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 5 := hiv
            rw [sec4T2_v, sec4T2_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv
            · simp [sec4T2Coords]; linarith
            · simp [sec4T2Coords]; linarith
            · exact absurd (Fin.ext rfl) hne
            · simp [sec4T2Coords]; linarith
            · simp [sec4T2Coords]; linarith
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 3 := hiv
            rw [sec4T3_v, sec4T3_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv
            · simp [sec4T3Coords]; linarith
            · simp [sec4T3Coords]; linarith
            · exact absurd (Fin.ext rfl) hne
    rcases hfr with (hx1 | hx2) | hx3
    · rw [Polygon.mem_boundary_iff] at hx1
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx1; have hiv' : iv < 3 := hiv
      rw [Polygon.edgePath, sec4T1_v, sec4T1_rot] at hxNotInt ⊢
      interval_cases iv
      · exact edge_eq_boundary_mem (i := ⟨0, by decide⟩)
          (by rw [sec4R0_v]; simp [sec4R0Coords, sec4T1Coords])
          (by rw [sec4R0_rot]; simp [sec4R0Coords, sec4T1Coords]) ht
      · simp only [sec4T1Coords] at hxNotInt ⊢; exact hdiag1 ht hxNotInt
      · exact edge_eq_boundary_mem (i := ⟨6, by decide⟩)
          (by rw [sec4R0_v]; simp [sec4R0Coords, sec4T1Coords])
          (by rw [sec4R0_rot]; simp [sec4R0Coords, sec4T1Coords]) ht
    · rw [Polygon.mem_boundary_iff] at hx2
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx2; have hiv' : iv < 5 := hiv
      rw [Polygon.edgePath, sec4T2_v, sec4T2_rot] at hxNotInt ⊢
      interval_cases iv
      · exact edge_eq_boundary_mem (i := ⟨1, by decide⟩)
          (by rw [sec4R0_v]; simp [sec4R0Coords, sec4T2Coords])
          (by rw [sec4R0_rot]; simp [sec4R0Coords, sec4T2Coords]) ht
      · exact edge_eq_boundary_mem (i := ⟨2, by decide⟩)
          (by rw [sec4R0_v]; simp [sec4R0Coords, sec4T2Coords])
          (by rw [sec4R0_rot]; simp [sec4R0Coords, sec4T2Coords]) ht
      · simp only [sec4T2Coords] at hxNotInt ⊢; exact hdiag2 ht hxNotInt
      · exact edge_eq_boundary_mem (i := ⟨5, by decide⟩)
          (by rw [sec4R0_v]; simp [sec4R0Coords, sec4T2Coords])
          (by rw [sec4R0_rot]; simp [sec4R0Coords, sec4T2Coords]) ht
      · simp only [sec4T2Coords] at hxNotInt ⊢
        rw [← AffineMap.lineMap_apply_one_sub] at hxNotInt ⊢
        exact hdiag1 ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩ hxNotInt
    · rw [Polygon.mem_boundary_iff] at hx3
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx3; have hiv' : iv < 3 := hiv
      rw [Polygon.edgePath, sec4T3_v, sec4T3_rot] at hxNotInt ⊢
      interval_cases iv
      · exact edge_eq_boundary_mem (i := ⟨3, by decide⟩)
          (by rw [sec4R0_v]; simp [sec4R0Coords, sec4T3Coords])
          (by rw [sec4R0_rot]; simp [sec4R0Coords, sec4T3Coords]) ht
      · exact edge_eq_boundary_mem (i := ⟨4, by decide⟩)
          (by rw [sec4R0_v]; simp [sec4R0Coords, sec4T3Coords])
          (by rw [sec4R0_rot]; simp [sec4R0Coords, sec4T3Coords]) ht
      · simp only [sec4T3Coords] at hxNotInt ⊢
        rw [← AffineMap.lineMap_apply_one_sub] at hxNotInt ⊢
        exact hdiag2 ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩ hxNotInt

/-! ### Standing hypotheses, competitor feasibility, and 6-case perimeter lower bound -/

private theorem sec4_gp_and_nocirc :
    GeneralPosition (polygonVertices sec4P.toPolygon ∪ sec4S) ∧
    NoFourCocircular (polygonVertices sec4P.toPolygon ∪ sec4S) := by
  have hsub : polygonVertices sec4P.toPolygon ∪ sec4S ⊆
      Set.range (fun i : Fin 14 ↦ intPt 1 (sec4AllVerts i)) := by
    rintro x (hx | hx)
    · obtain ⟨⟨iv, hiv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx; have hiv' : iv < 10 := hiv
      rw [sec4P_v]; refine ⟨⟨iv, by omega⟩, ?_⟩; simp [sec4AllVerts, hiv']
    · simp only [sec4S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨⟨10, by decide⟩, by simp [sec4AllVerts, sec4SCoords]⟩
      · exact ⟨⟨11, by decide⟩, by simp [sec4AllVerts, sec4SCoords]⟩
      · exact ⟨⟨12, by decide⟩, by simp [sec4AllVerts, sec4SCoords]⟩
      · exact ⟨⟨13, by decide⟩, by simp [sec4AllVerts, sec4SCoords]⟩
  refine ⟨(generalPosition_of_intGeneralPositionB (D := 1) (v := sec4AllVerts)
      (by norm_num) (by decide)).mono hsub, ?_⟩
  have hnc := noFourCocircular_iff.mp (noFourCocircular_of_intNoFourCocircularB (D := 1)
    (v := sec4AllVerts) (by norm_num) (by decide))
  rw [noFourCocircular_iff]
  intro a ha b hb c hc d hd hab hac had hbc hbd hcd
  exact hnc a (hsub ha) b (hsub hb) c (hsub hc) d (hsub hd) hab hac had hbc hbd hcd

private theorem sec4R0_subset_relInterior_P :
    polygonRegion sec4R0 ⊆ polygonRelInterior sec4P := by
  rw [sec4R0_relInterior_eq.2, sec4P_relInterior_eq.1]
  have hT_in_B : ∀ {T : PlanarSimplePolygon},
      polygonRegion T = convexHull ℝ (polygonVertices T.toPolygon) →
      (∀ j : Fin T.numVertices, T.toPolygon j ∈ polygonRelInterior sec4B) →
      polygonRegion T ⊆ polygonRelInterior sec4B :=
    fun hH hv ↦ region_subset_relInterior_of_vertices hH sec4B_chars.1 hv
  have hT1_B : polygonRegion sec4T1 ⊆ polygonRelInterior sec4B :=
    hT_in_B sec4T1_chars.2.2 fun ⟨jv, hjv⟩ ↦ by
      rw [sec4B_chars.1]; rintro ⟨iv, hiv⟩; have hjv' : jv < 3 := hjv; have hiv' : iv < 8 := hiv
      rw [sec4T1_v, sec4B_v, sec4B_rot, cross2D_eq]
      interval_cases jv <;> interval_cases iv <;>
        (simp only [sec4T1Coords, sec4BCoords, intPt_re, intPt_im]; norm_num)
  have hT2_B : polygonRegion sec4T2 ⊆ polygonRelInterior sec4B :=
    hT_in_B sec4T2_chars.2.2 fun ⟨jv, hjv⟩ ↦ by
      rw [sec4B_chars.1]; rintro ⟨iv, hiv⟩; have hjv' : jv < 5 := hjv; have hiv' : iv < 8 := hiv
      rw [sec4T2_v, sec4B_v, sec4B_rot, cross2D_eq]
      interval_cases jv <;> interval_cases iv <;>
        (simp only [sec4T2Coords, sec4BCoords, intPt_re, intPt_im]; norm_num)
  have hT3_B : polygonRegion sec4T3 ⊆ polygonRelInterior sec4B :=
    hT_in_B sec4T3_chars.2.2 fun ⟨jv, hjv⟩ ↦ by
      rw [sec4B_chars.1]; rintro ⟨iv, hiv⟩; have hjv' : jv < 3 := hjv; have hiv' : iv < 8 := hiv
      rw [sec4T3_v, sec4B_v, sec4B_rot, cross2D_eq]
      interval_cases jv <;> interval_cases iv <;>
        (simp only [sec4T3Coords, sec4BCoords, intPt_re, intPt_im]; norm_num)
  have hdisj_half : ∀ {T D : PlanarSimplePolygon} (a b : ℂ),
      (∀ z ∈ polygonRegion T, 0 ≤ cross2D a b z) →
      (∀ z ∈ polygonRegion D, cross2D a b z < 0) →
      ∀ z ∈ polygonRegion T, z ∉ polygonRegion D := fun _ _ hT hD z hzT hzD ↦
    not_lt_of_ge (hT z hzT) (hD z hzD)
  have hneg_hull : ∀ {D : PlanarSimplePolygon} (a b : ℂ),
      polygonRegion D = convexHull ℝ (polygonVertices D.toPolygon) →
      (∀ j : Fin D.numVertices, cross2D a b (D.toPolygon j) < 0) →
      ∀ z ∈ polygonRegion D, cross2D a b z < 0 := by
    intro D a b hH hverts z hz
    rw [hH] at hz
    have hconv : Convex ℝ {y : ℂ | cross2D a b y < 0} := by
      intro x hx y hy s t hs ht hst
      have hs' : s = 1 - t := by linarith
      have hc := cross2D_lineMap a b x y t
      rw [AffineMap.lineMap_apply_module, ← hs'] at hc
      change cross2D a b x < 0 at hx
      change cross2D a b y < 0 at hy
      change cross2D a b (s • x + t • y) < 0
      rw [hc]
      rcases eq_or_lt_of_le hs with rfl | hs0
      · have ht1 : t = 1 := by linarith
        rw [ht1]; linarith
      · nlinarith
    refine convexHull_min (fun y hy ↦ ?_) hconv hz
    obtain ⟨j, rfl⟩ := mem_polygonVertices_iff.mp hy
    exact hverts j
  rintro z ((hz1 | hz2) | hz3)
  · refine ⟨hT1_B hz1, ?_⟩
    rintro (hD1 | hD2)
    · exact hdisj_half (intPt 1 (101, 171)) (intPt 1 (300, 801))
        (fun y hy ↦ by rw [sec4T1_chars.2.1] at hy; have h := hy ⟨0, by decide⟩
                       rw [sec4T1_v, sec4T1_rot] at h; simpa [sec4T1Coords] using h)
        (hneg_hull _ _ sec4D1_chars.2.2 fun ⟨jv, hjv⟩ ↦ by
          have hjv' : jv < 3 := hjv; rw [sec4D1_v, cross2D_eq]
          interval_cases jv <;> (simp only [sec4D1Coords, intPt_re, intPt_im]; norm_num)) z hz1 hD1
    · exact hdisj_half (intPt 1 (101, 171)) (intPt 1 (300, 801))
        (fun y hy ↦ by rw [sec4T1_chars.2.1] at hy; have h := hy ⟨0, by decide⟩
                       rw [sec4T1_v, sec4T1_rot] at h; simpa [sec4T1Coords] using h)
        (hneg_hull _ _ sec4D2_chars.2.2 fun ⟨jv, hjv⟩ ↦ by
          have hjv' : jv < 3 := hjv; rw [sec4D2_v, cross2D_eq]
          interval_cases jv <;> (simp only [sec4D2Coords, intPt_re, intPt_im]; norm_num)) z hz1 hD2
  · refine ⟨hT2_B hz2, ?_⟩
    rintro (hD1 | hD2)
    · exact hdisj_half (intPt 1 (300, 801)) (intPt 1 (501, 31))
        (fun y hy ↦ by rw [sec4T2_chars.2.1] at hy; have h := hy ⟨0, by decide⟩
                       rw [sec4T2_v, sec4T2_rot] at h; simpa [sec4T2Coords] using h)
        (hneg_hull _ _ sec4D1_chars.2.2 fun ⟨jv, hjv⟩ ↦ by
          have hjv' : jv < 3 := hjv; rw [sec4D1_v, cross2D_eq]
          interval_cases jv <;> (simp only [sec4D1Coords, intPt_re, intPt_im]; norm_num)) z hz2 hD1
    · exact hdisj_half (intPt 1 (501, 31)) (intPt 1 (700, 802))
        (fun y hy ↦ by rw [sec4T2_chars.2.1] at hy; have h := hy ⟨1, by decide⟩
                       rw [sec4T2_v, sec4T2_rot] at h; simpa [sec4T2Coords] using h)
        (hneg_hull _ _ sec4D2_chars.2.2 fun ⟨jv, hjv⟩ ↦ by
          have hjv' : jv < 3 := hjv; rw [sec4D2_v, cross2D_eq]
          interval_cases jv <;> (simp only [sec4D2Coords, intPt_re, intPt_im]; norm_num)) z hz2 hD2
  · refine ⟨hT3_B hz3, ?_⟩
    rintro (hD1 | hD2)
    · exact hdisj_half (intPt 1 (700, 802)) (intPt 1 (899, 181))
        (fun y hy ↦ by rw [sec4T3_chars.2.1] at hy; have h := hy ⟨0, by decide⟩
                       rw [sec4T3_v, sec4T3_rot] at h; simpa [sec4T3Coords] using h)
        (hneg_hull _ _ sec4D1_chars.2.2 fun ⟨jv, hjv⟩ ↦ by
          have hjv' : jv < 3 := hjv; rw [sec4D1_v, cross2D_eq]
          interval_cases jv <;> (simp only [sec4D1Coords, intPt_re, intPt_im]; norm_num)) z hz3 hD1
    · exact hdisj_half (intPt 1 (700, 802)) (intPt 1 (899, 181))
        (fun y hy ↦ by rw [sec4T3_chars.2.1] at hy; have h := hy ⟨0, by decide⟩
                       rw [sec4T3_v, sec4T3_rot] at h; simpa [sec4T3Coords] using h)
        (hneg_hull _ _ sec4D2_chars.2.2 fun ⟨jv, hjv⟩ ↦ by
          have hjv' : jv < 3 := hjv; rw [sec4D2_v, cross2D_eq]
          interval_cases jv <;> (simp only [sec4D2Coords, intPt_re, intPt_im]; norm_num)) z hz3 hD2

private theorem smax_mem_sec4R0_relInterior :
    intPt 1 (499, 621) ∈ polygonRelInterior sec4R0 := by
  rw [sec4R0_relInterior_eq.1]
  refine interior_maximal ((relInterior_subset_region sec4T2).trans
    (subset_union_right.trans subset_union_left)) (isOpen_relInterior sec4T2) ?_
  rw [sec4T2_chars.1]; rintro ⟨iv, hiv⟩; have hiv' : iv < 5 := hiv
  rw [sec4T2_v, sec4T2_rot, cross2D_eq]
  interval_cases iv <;> (simp only [sec4T2Coords, intPt_re, intPt_im]; norm_num)

private theorem sec4S_subset_sec4R0 : sec4S ⊆ polygonRegion sec4R0 := by
  intro x hx
  simp only [sec4S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h := vertex_mem_region sec4R0 ⟨0, by decide⟩
    rw [sec4R0_v] at h; simpa [sec4R0Coords] using h
  · have h := vertex_mem_region sec4R0 ⟨4, by decide⟩
    rw [sec4R0_v] at h; simpa [sec4R0Coords] using h
  · have h := vertex_mem_region sec4R0 ⟨2, by decide⟩
    rw [sec4R0_v] at h; simpa [sec4R0Coords] using h
  · exact relInterior_subset_region sec4R0 smax_mem_sec4R0_relInterior

/-- **Unconditional non-vacuity of Section 4's standing hypotheses (`main.tex:455-457`):**
there exist a simple polygon `P` and a nonempty point set `S ⊆ polygonRelInterior P` whose combined
points satisfy both `GeneralPosition` and `NoFourCocircular`. -/
theorem sec4_standing_hypotheses_nonvacuous :
    ∃ (P : PlanarSimplePolygon) (S : Set ℂ),
      S.Nonempty ∧
      S ⊆ polygonRelInterior P ∧
      GeneralPosition (polygonVertices P.toPolygon ∪ S) ∧
      NoFourCocircular (polygonVertices P.toPolygon ∪ S) :=
  ⟨sec4P, sec4S, ⟨intPt 1 (499, 621), by simp [sec4S]⟩,
    sec4S_subset_sec4R0.trans sec4R0_subset_relInterior_P,
    sec4_gp_and_nocirc.1, sec4_gp_and_nocirc.2⟩

private theorem sec4R0_perimeter_le : polygonPerimeter sec4R0.toPolygon ≤ 4631 := by
  rw [polygonPerimeter_eq]
  have hsum : ∑ i : Fin sec4R0.numVertices,
      dist (sec4R0.toPolygon i) (sec4R0.toPolygon (finRotate sec4R0.numVertices i)) =
      ∑ k ∈ Finset.range 7,
        dist (intPt 1 (sec4R0Coords k)) (intPt 1 (sec4R0Coords ((k + 1) % 7))) := by
    rw [← Fin.sum_univ_eq_sum_range (n := 7) (fun k ↦
      dist (intPt 1 (sec4R0Coords k)) (intPt 1 (sec4R0Coords ((k + 1) % 7))))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sec4R0_v, sec4R0_rot]
  rw [hsum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hle : ∀ (a b : ℤ × ℤ) (c : ℝ), 0 ≤ c →
      ((a.1 : ℝ) - (b.1 : ℝ)) ^ 2 + ((a.2 : ℝ) - (b.2 : ℝ)) ^ 2 ≤ c ^ 2 →
      dist (intPt 1 a) (intPt 1 b) ≤ c := by
    intro a b c hc hsq
    rw [dist_complex_eq_sqrt, Real.sqrt_le_left hc]
    simpa [intPt_re, intPt_im] using hsq
  have e0 : dist (intPt 1 (sec4R0Coords 0)) (intPt 1 (sec4R0Coords 1)) ≤ 661 :=
    hle _ _ _ (by norm_num) (by simp [sec4R0Coords]; norm_num)
  have e1 : dist (intPt 1 (sec4R0Coords 1)) (intPt 1 (sec4R0Coords 2)) ≤ 796 :=
    hle _ _ _ (by norm_num) (by simp [sec4R0Coords]; norm_num)
  have e2 : dist (intPt 1 (sec4R0Coords 2)) (intPt 1 (sec4R0Coords 3)) ≤ 797 :=
    hle _ _ _ (by norm_num) (by simp [sec4R0Coords]; norm_num)
  have e3 : dist (intPt 1 (sec4R0Coords 3)) (intPt 1 (sec4R0Coords 4)) ≤ 653 :=
    hle _ _ _ (by norm_num) (by simp [sec4R0Coords]; norm_num)
  have e4 : dist (intPt 1 (sec4R0Coords 4)) (intPt 1 (sec4R0Coords 5)) ≤ 656 :=
    hle _ _ _ (by norm_num) (by simp [sec4R0Coords]; norm_num)
  have e5 : dist (intPt 1 (sec4R0Coords 5)) (intPt 1 (sec4R0Coords 6)) ≤ 403 :=
    hle _ _ _ (by norm_num) (by simp [sec4R0Coords]; norm_num)
  have e6 : dist (intPt 1 (sec4R0Coords 6)) (intPt 1 (sec4R0Coords 0)) ≤ 665 :=
    hle _ _ _ (by norm_num) (by simp [sec4R0Coords]; norm_num)
  norm_num at *
  linarith

private theorem sec4_gateL_im {z p₀ : ℂ} (hx : z.re = 300)
    (hp₀ : p₀ ∈ polygonRegion sec4P) (hd : dist z p₀ ≤ 1 / 100) : 799 ≤ z.im := by
  by_contra hlt; push Not at hlt
  have hre : |z.re - p₀.re| ≤ 1 / 100 := by
    have : |z.re - p₀.re| ≤ dist z p₀ := by
      rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm (z - p₀)
    exact this.trans hd
  have him : |z.im - p₀.im| ≤ 1 / 100 := by
    have : |z.im - p₀.im| ≤ dist z p₀ := by
      rw [dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm (z - p₀)
    exact this.trans hd
  rw [abs_le] at hre him
  have hU1 : ∀ y ∈ polygonRelInterior sec4B,
      0 < cross2D (intPt 1 (290, 21)) (intPt 1 (310, 11)) y := by
    intro y hy; rw [sec4B_chars.1] at hy; have h := hy ⟨1, by decide⟩
    rw [sec4B_v, sec4B_rot] at h; simpa [sec4BCoords] using h
  rw [sec4P_relInterior_eq.2] at hp₀
  exact notMem_closure_sdiff_of_open_wedge (D := sec4D1)
    (p₀ := intPt 1 (310, 11)) (p₁ := intPt 1 (300, 800)) (p₂ := intPt 1 (290, 21))
    rfl subset_union_left sec4D1_chars.2.1
    (by rw [sec4D1_v]; simp [sec4D1Coords]) (by rw [sec4D1_v]; simp [sec4D1Coords])
    (by rw [sec4D1_v]; simp [sec4D1Coords]) hU1
    (by rw [cross2D_eq]; simp; linarith) (by rw [cross2D_eq]; simp; linarith) hp₀

private theorem sec4_gateR_im {z p₀ : ℂ} (hx : z.re = 700)
    (hp₀ : p₀ ∈ polygonRegion sec4P) (hd : dist z p₀ ≤ 1 / 100) : 800 ≤ z.im := by
  by_contra hlt; push Not at hlt
  have hre : |z.re - p₀.re| ≤ 1 / 100 := by
    have : |z.re - p₀.re| ≤ dist z p₀ := by
      rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm (z - p₀)
    exact this.trans hd
  have him : |z.im - p₀.im| ≤ 1 / 100 := by
    have : |z.im - p₀.im| ≤ dist z p₀ := by
      rw [dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm (z - p₀)
    exact this.trans hd
  rw [abs_le] at hre him
  have hU2 : ∀ y ∈ polygonRelInterior sec4B,
      0 < cross2D (intPt 1 (690, 1)) (intPt 1 (710, 12)) y := by
    intro y hy; rw [sec4B_chars.1] at hy; have h := hy ⟨3, by decide⟩
    rw [sec4B_v, sec4B_rot] at h; simpa [sec4BCoords] using h
  rw [sec4P_relInterior_eq.2] at hp₀
  exact notMem_closure_sdiff_of_open_wedge (D := sec4D2)
    (p₀ := intPt 1 (710, 12)) (p₁ := intPt 1 (700, 801)) (p₂ := intPt 1 (690, 1))
    rfl subset_union_right sec4D2_chars.2.1
    (by rw [sec4D2_v]; simp [sec4D2Coords]) (by rw [sec4D2_v]; simp [sec4D2Coords])
    (by rw [sec4D2_v]; simp [sec4D2Coords]) hU2
    (by rw [cross2D_eq]; simp; linarith) (by rw [cross2D_eq]; simp; linarith) hp₀

private theorem dist_ge_of_deltas {p q : ℂ} {dx dy c : ℝ}
    (hc : 0 ≤ c) (hdx : 0 ≤ dx) (hdy : 0 ≤ dy)
    (hx : dx ≤ |p.re - q.re|) (hy : dy ≤ |p.im - q.im|) (hsq : c ^ 2 ≤ dx ^ 2 + dy ^ 2) :
    c ≤ dist p q := by
  rw [dist_complex_eq_sqrt, Real.le_sqrt hc (by positivity)]
  have h1 : dx ^ 2 ≤ (p.re - q.re) ^ 2 := by
    have := mul_self_le_mul_self hdx hx; simpa [sq, sq_abs] using this
  have h2 : dy ^ 2 ≤ (p.im - q.im) ^ 2 := by
    have := mul_self_le_mul_self hdy hy; simpa [sq, sq_abs] using this
  linarith

/-- **Refutation 4A (`main.tex:549-550`, Theorem 3):** on the 10-vertex two-V-slit simple polygon
`sec4P` and 4-point set `sec4S ⊂ rint(sec4P)` (satisfying both `GeneralPosition` and
`NoFourCocircular`), the point `s_max = (499, 621) ∈ sec4S` uniquely maximizes `im` over `sec4S`,
yet **every** weakly simple polygon `R` containing `sec4S` inside `sec4P` with
`s_max ∈ R.boundary ℝ` satisfies `polygonPerimeter sec4R0.toPolygon < polygonPerimeter R` and hence
`¬ IsRelativeHullPoints sec4S sec4P R`. -/
theorem refute_sec4_maxY_on_relativeHull :
    GeneralPosition (polygonVertices sec4P.toPolygon ∪ sec4S) ∧
    NoFourCocircular (polygonVertices sec4P.toPolygon ∪ sec4S) ∧
    sec4S ⊆ polygonRelInterior sec4P ∧
    intPt 1 (499, 621) ∈ sec4S ∧
    (∀ s ∈ sec4S, s ≠ intPt 1 (499, 621) → s.im < (intPt 1 (499, 621)).im) ∧
    ∀ (m : ℕ) (R : Polygon ℂ m),
      IsWeaklySimple R →
      sec4S ⊆ weakRegion R →
      weakRegion R ⊆ polygonRegion sec4P →
      intPt 1 (499, 621) ∈ R.boundary ℝ →
      polygonPerimeter sec4R0.toPolygon < polygonPerimeter R ∧
      ¬ IsRelativeHullPoints sec4S sec4P R := by
  have hR0_ws : IsWeaklySimple sec4R0.toPolygon := isWeaklySimple_of_isSimple sec4R0.isSimple
  have hR0_reg : weakRegion sec4R0.toPolygon = polygonRegion sec4R0 := by
    have : NeZero sec4R0.numVertices := sec4R0.neZero
    rw [polygonRegion_eq]; exact weakRegion_eq_filledHull_of_isSimple sec4R0.isSimple
  refine ⟨sec4_gp_and_nocirc.1, sec4_gp_and_nocirc.2,
    sec4S_subset_sec4R0.trans sec4R0_subset_relInterior_P, by simp [sec4S], ?_, ?_⟩
  · intro s hs hne
    simp only [sec4S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · simp; norm_num
    · simp; norm_num
    · simp; norm_num
    · exact absurd rfl hne
  · intro m R hws hS_sub hR_sub hsmax_bd
    have hstrict : polygonPerimeter sec4R0.toPolygon < polygonPerimeter R := by
      classical
      have : NeZero m := ⟨by have := (isWeaklySimple_iff.mp hws).1; omega⟩
      set s1 : ℂ := intPt 1 (101, 171)
      set s2 : ℂ := intPt 1 (899, 181)
      set s4 : ℂ := intPt 1 (501, 31)
      set smax : ℂ := intPt 1 (499, 621)
      set v1 : ℂ := intPt 1 (0, 171)
      set v2 : ℂ := intPt 1 (1000, 181)
      set v4 : ℂ := intPt 1 (501, -10)
      have hP_sub_B : polygonRegion sec4P ⊆ polygonRegion sec4B := by
        rw [sec4P_relInterior_eq.2]
        exact closure_minimal (sdiff_subset.trans (relInterior_subset_region _))
          (isClosed_region sec4B)
      have hv_out : ∀ v : ℂ, v ∉ polygonRegion sec4B → v ∉ weakRegion R := fun v hv hmem ↦
        hv (hP_sub_B (hR_sub hmem))
      have hv1 : v1 ∉ weakRegion R := hv_out v1 fun h ↦ by
        rw [sec4B_chars.2.1] at h; have he := h ⟨7, by decide⟩
        rw [sec4B_v, sec4B_rot, cross2D_eq] at he; simp [v1, sec4BCoords] at he; linarith
      have hv2 : v2 ∉ weakRegion R := hv_out v2 fun h ↦ by
        rw [sec4B_chars.2.1] at h; have he := h ⟨5, by decide⟩
        rw [sec4B_v, sec4B_rot, cross2D_eq] at he; simp [v2, sec4BCoords] at he; linarith
      have hv4 : v4 ∉ weakRegion R := hv_out v4 fun h ↦ by
        rw [sec4B_chars.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec4B_v, sec4B_rot, cross2D_eq] at he; simp [v4, sec4BCoords] at he; linarith
      let inPts : List ℂ := [s1, s2, s4].filter (fun x ↦ decide (x ∈ weakRelInterior R))
      set ε : ℝ := min (1 / 100) (1 / (2 * ((m : ℝ) + 1)))
      have hεpos : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε100 : ε ≤ 1 / 100 := min_le_left _ _
      have h2mε : 2 * (m : ℝ) * ε ≤ 1 := by
        have hle : ε ≤ 1 / (2 * ((m : ℝ) + 1)) := min_le_right _ _
        have hpos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
        calc
          2 * (m : ℝ) * ε ≤ 2 * (m : ℝ) * (1 / (2 * ((m : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (2 * (m : ℝ)) / (2 * ((m : ℝ) + 1)) := by ring
          _ ≤ 1 := by rw [div_le_one hpos]; linarith
      obtain ⟨q, hq, _, hperim_diff, hq_near_R, hR_near_q, hqIn, hqOut⟩ :=
        exists_perturbation_for_weaklySimple hws inPts [v1, v2, v4]
          (fun u hu ↦ by simp only [inPts, List.mem_filter, decide_eq_true_eq] at hu; exact hu.2)
          (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl <;> assumption)
          hεpos
      have hJC := isJordanCurve_boundary ⟨m, q, hq⟩
      have hnearP : ∀ t : ℝ, ∃ p₀ ∈ polygonRegion sec4P,
          dist (q.boundaryParam t) p₀ ≤ 1 / 100 := by
        intro t
        obtain ⟨p₀, hp₀_R, hd⟩ := hq_near_R _ (q.boundaryParam_mem_boundary t)
        exact ⟨p₀, hR_sub (mem_weakRegion_iff.mpr (Or.inl hp₀_R)), hd.trans hε100⟩
      -- Obtain `w1, w2, w4, wmax ∈ q.boundary ℝ` with exact zone coordinate bounds!
      have hget_w : ∀ (s v : ℂ), s ∈ sec4S → v ∈ [v1, v2, v4] →
          ∃ w ∈ q.boundary ℝ, dist w s ≤ 1 / 100 ∨ w ∈ affineSegment ℝ s v := by
        intro s v hs hv
        rcases mem_weakRegion_iff.mp (hS_sub hs) with hbd | hint
        · obtain ⟨w, hw, hd⟩ := hR_near_q s hbd
          exact ⟨w, hw, Or.inl (hd.trans hε100)⟩
        · have hs_in : s ∈ inPts := by
            simp only [inPts, List.mem_filter, decide_eq_true_eq]
            refine ⟨?_, hint⟩
            simp only [sec4S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
            rcases hs with rfl | rfl | rfl | rfl
            · simp [s1]
            · simp [s2]
            · simp [s4]
            · exact absurd hsmax_bd (mem_weakRelInterior_iff.mp hint).1
          obtain ⟨w, hw_seg, hw_bd⟩ :=
            segment_inter_nonempty_of_mem_jordanInside_of_mem_jordanOutside
              hJC (hqIn s hs_in) (hqOut v hv)
          exact ⟨w, hw_bd, Or.inr hw_seg⟩
      obtain ⟨w1, hw1_bd, hw1_case⟩ := hget_w s1 v1 (by simp [sec4S, s1]) (by simp)
      obtain ⟨w2, hw2_bd, hw2_case⟩ := hget_w s2 v2 (by simp [sec4S, s2]) (by simp)
      obtain ⟨w4, hw4_bd, hw4_case⟩ := hget_w s4 v4 (by simp [sec4S, s4]) (by simp)
      obtain ⟨wmax, hwmax_bd, hwmax_d⟩ := hR_near_q smax hsmax_bd
      have hw1_box : w1.re ≤ 101 + 1 / 100 ∧ |w1.im - 171| ≤ 1 / 100 := by
        rcases hw1_case with hd | ⟨t, ht, rfl⟩
        · have hnorm : ‖w1 - s1‖ ≤ 1 / 100 := by rwa [← dist_eq_norm]
          have hre : |w1.re - 101| ≤ 1 / 100 := by
            simpa [s1] using (Complex.abs_re_le_norm (w1 - s1)).trans hnorm
          have him : |w1.im - 171| ≤ 1 / 100 := by
            simpa [s1] using (Complex.abs_im_le_norm (w1 - s1)).trans hnorm
          rw [abs_le] at hre; exact ⟨by linarith, him⟩
        · rw [AffineMap.lineMap_apply_module]
          simp only [s1, v1, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, intPt_re, intPt_im,
            Int.cast_ofNat, Nat.cast_one, div_one]
          refine ⟨by linarith [ht.1, ht.2], by rw [abs_le]; constructor <;> linarith⟩
      have hw2_box : 899 - 1 / 100 ≤ w2.re ∧ |w2.im - 181| ≤ 1 / 100 := by
        rcases hw2_case with hd | ⟨t, ht, rfl⟩
        · have hnorm : ‖w2 - s2‖ ≤ 1 / 100 := by rwa [← dist_eq_norm]
          have hre : |w2.re - 899| ≤ 1 / 100 := by
            simpa [s2] using (Complex.abs_re_le_norm (w2 - s2)).trans hnorm
          have him : |w2.im - 181| ≤ 1 / 100 := by
            simpa [s2] using (Complex.abs_im_le_norm (w2 - s2)).trans hnorm
          rw [abs_le] at hre; exact ⟨by linarith, him⟩
        · rw [AffineMap.lineMap_apply_module]
          simp only [s2, v2, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, intPt_re, intPt_im,
            Int.cast_ofNat, Nat.cast_one, div_one]
          refine ⟨by linarith [ht.1, ht.2], by rw [abs_le]; constructor <;> linarith⟩
      have hw4_box : |w4.re - 501| ≤ 1 / 100 ∧ w4.im ≤ 31 + 1 / 100 := by
        rcases hw4_case with hd | ⟨t, ht, rfl⟩
        · have hnorm : ‖w4 - s4‖ ≤ 1 / 100 := by rwa [← dist_eq_norm]
          have hre : |w4.re - 501| ≤ 1 / 100 := by
            simpa [s4] using (Complex.abs_re_le_norm (w4 - s4)).trans hnorm
          have him : |w4.im - 31| ≤ 1 / 100 := by
            simpa [s4] using (Complex.abs_im_le_norm (w4 - s4)).trans hnorm
          rw [abs_le] at him; exact ⟨hre, by linarith⟩
        · rw [AffineMap.lineMap_apply_module]
          simp only [s4, v4, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, intPt_re, intPt_im,
            Int.cast_ofNat, Nat.cast_one, div_one]
          refine ⟨by rw [abs_le]; constructor <;> linarith, by linarith [ht.1, ht.2]⟩
      have hwmax_box : |wmax.re - 499| ≤ 1 / 100 ∧ |wmax.im - 621| ≤ 1 / 100 := by
        have hnorm : ‖wmax - smax‖ ≤ 1 / 100 := by
          rw [← dist_eq_norm]; exact hwmax_d.trans hε100
        have hre : |wmax.re - 499| ≤ 1 / 100 := by
          simpa [smax] using (Complex.abs_re_le_norm (wmax - smax)).trans hnorm
        have him : |wmax.im - 621| ≤ 1 / 100 := by
          simpa [smax] using (Complex.abs_im_le_norm (wmax - smax)).trans hnorm
        exact ⟨hre, him⟩
      -- Gate distance lower bounds for `gL` (`re = 300, im ≥ 799`) and `gR` (`re = 700, im ≥ 800`).
      have hd_w1_gL : ∀ g : ℂ, g.re = 300 → 799 ≤ g.im → (658 : ℝ) ≤ dist w1 g := by
        intro g hgx hgy
        have him := abs_le.mp hw1_box.2
        refine dist_ge_of_deltas (dx := 19899 / 100) (dy := 62799 / 100) (by norm_num)
          (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
        · rw [abs_of_nonpos (by linarith [hw1_box.1])]; linarith [hw1_box.1]
        · rw [abs_of_nonpos (by linarith)]; linarith
      have hd_w2_gR : ∀ g : ℂ, g.re = 700 → 800 ≤ g.im → (650 : ℝ) ≤ dist w2 g := by
        intro g hgx hgy
        have him := abs_le.mp hw2_box.2
        refine dist_ge_of_deltas (dx := 19899 / 100) (dy := 61899 / 100) (by norm_num)
          (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
        · rw [abs_of_nonneg (by linarith [hw2_box.1])]; linarith [hw2_box.1]
        · rw [abs_of_nonpos (by linarith)]; linarith
      have hd_w4_gL : ∀ g : ℂ, g.re = 300 → 799 ≤ g.im → (793 : ℝ) ≤ dist w4 g := by
        intro g hgx hgy
        have hre := abs_le.mp hw4_box.1
        refine dist_ge_of_deltas (dx := 20099 / 100) (dy := 76799 / 100) (by norm_num)
          (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith [hw4_box.2])]; linarith [hw4_box.2]
      have hd_w4_gR : ∀ g : ℂ, g.re = 700 → 800 ≤ g.im → (794 : ℝ) ≤ dist w4 g := by
        intro g hgx hgy
        have hre := abs_le.mp hw4_box.1
        refine dist_ge_of_deltas (dx := 19899 / 100) (dy := 76899 / 100) (by norm_num)
          (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith [hw4_box.2])]; linarith [hw4_box.2]
      have hd_wm_gL : ∀ g : ℂ, g.re = 300 → 799 ≤ g.im → (266 : ℝ) ≤ dist wmax g := by
        intro g hgx hgy
        have hre := abs_le.mp hwmax_box.1; have him := abs_le.mp hwmax_box.2
        refine dist_ge_of_deltas (dx := 19899 / 100) (dy := 17799 / 100) (by norm_num)
          (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
      have hd_wm_gR : ∀ g : ℂ, g.re = 700 → 800 ≤ g.im → (269 : ℝ) ≤ dist wmax g := by
        intro g hgx hgy
        have hre := abs_le.mp hwmax_box.1; have him := abs_le.mp hwmax_box.2
        refine dist_ge_of_deltas (dx := 20099 / 100) (dy := 17899 / 100) (by norm_num)
          (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
      have hd_w4_wm : (589 : ℝ) ≤ dist w4 wmax := by
        have him := abs_le.mp hwmax_box.2
        refine dist_ge_of_deltas (dx := 0) (dy := 58998 / 100) (by norm_num)
          (by norm_num) (by norm_num) (abs_nonneg _) ?_ (by norm_num)
        rw [abs_of_nonpos (by linarith [hw4_box.2])]; linarith [hw4_box.2]
      have hd_gL_gR : ∀ g1 g2 : ℂ, g1.re = 300 → g2.re = 700 → (400 : ℝ) ≤ dist g1 g2 := by
        intro g1 g2 h1 h2
        refine dist_ge_of_deltas (dx := 400) (dy := 0) (by norm_num) (by norm_num) (by norm_num)
          ?_ (abs_nonneg _) (by norm_num)
        rw [abs_of_nonpos (by linarith)]; linarith
      -- Arc-length lower bounds across the 6 unordered pairs of `{w1, w2, w4, wmax}`!
      have hcont_re : Continuous (fun t : ℝ ↦ (q.boundaryParam t).re) :=
        Complex.continuous_re.comp q.continuous_boundaryParam
      have harc_L : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
          ((q.boundaryParam a).re ≤ 300 ∧ 300 ≤ (q.boundaryParam b).re ∨
           (q.boundaryParam b).re ≤ 300 ∧ 300 ≤ (q.boundaryParam a).re) →
          ∃ tL ∈ Icc a b, (q.boundaryParam tL).re = 300 ∧ 799 ≤ (q.boundaryParam tL).im := by
        intro a b _ hab hcr
        obtain ⟨tL, htL, hreL⟩ := exists_crossing_between hab hcont_re.continuousOn hcr
        obtain ⟨p₀, hp₀, hd⟩ := hnearP tL
        exact ⟨tL, htL, hreL, sec4_gateL_im hreL hp₀ hd⟩
      have harc_R : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
          ((q.boundaryParam a).re ≤ 700 ∧ 700 ≤ (q.boundaryParam b).re ∨
           (q.boundaryParam b).re ≤ 700 ∧ 700 ≤ (q.boundaryParam a).re) →
          ∃ tR ∈ Icc a b, (q.boundaryParam tR).re = 700 ∧ 800 ≤ (q.boundaryParam tR).im := by
        intro a b _ hab hcr
        obtain ⟨tR, htR, hreR⟩ := exists_crossing_between hab hcont_re.continuousOn hcr
        obtain ⟨p₀, hp₀, hd⟩ := hnearP tR
        exact ⟨tR, htR, hreR, sec4_gateR_im hreR hp₀ hd⟩
      -- Shift parameters to start at `w1 = q.boundaryParam t0`.
      obtain ⟨t0, ht0_mem, ht0_eq⟩ := exists_param_in_zero_n q hw1_bd
      obtain ⟨t2, ht2_mem, ht2_eq⟩ := exists_param_in_shift q ht0_mem hw2_bd
      obtain ⟨t4, ht4_mem, ht4_eq⟩ := exists_param_in_shift q ht0_mem hw4_bd
      obtain ⟨tm, htm_mem, htm_eq⟩ := exists_param_in_shift q ht0_mem hwmax_bd
      -- Pairwise arc-length helper for any ordered pair `(a, b)` of these 4 points!
      have hb_12 : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
          q.boundaryParam a = w1 → q.boundaryParam b = w2 → (1708 : ℝ) ≤ polyArcLen q a b := by
        intro a b ha0 hab ha hb
        obtain ⟨tL, htL, hxL, hyL⟩ := harc_L ha0 hab
          (Or.inl ⟨by rw [ha]; linarith [hw1_box.1], by rw [hb]; linarith [hw2_box.1]⟩)
        obtain ⟨tR, htR, hxR, hyR⟩ := harc_R (le_trans ha0 htL.1) htL.2
          (Or.inl ⟨by linarith, by rw [hb]; linarith [hw2_box.1]⟩)
        have h1 := dist_boundaryParam_le_polyArcLen q ha0 htL.1
        have h2 := dist_boundaryParam_le_polyArcLen q (le_trans ha0 htL.1) htR.1
        have h3 := dist_boundaryParam_le_polyArcLen q (le_trans (le_trans ha0 htL.1) htR.1) htR.2
        rw [ha] at h1; rw [hb] at h3
        have hadd : polyArcLen q a b =
            polyArcLen q a tL + polyArcLen q tL tR + polyArcLen q tR b := by
          rw [polyArcLen_add q a tL tR, polyArcLen_add q a tR b]
        have hd1 := hd_w1_gL _ hxL hyL
        have hd2 := hd_gL_gR _ _ hxL hxR
        have hd3 := dist_comm w2 (q.boundaryParam tR) ▸ hd_w2_gR _ hxR hyR
        linarith
      have hb_21 : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
          q.boundaryParam a = w2 → q.boundaryParam b = w1 → (1708 : ℝ) ≤ polyArcLen q a b := by
        intro a b ha0 hab ha hb
        obtain ⟨tR, htR, hxR, hyR⟩ := harc_R ha0 hab
          (Or.inr ⟨by rw [hb]; linarith [hw1_box.1], by rw [ha]; linarith [hw2_box.1]⟩)
        obtain ⟨tL, htL, hxL, hyL⟩ := harc_L (le_trans ha0 htR.1) htR.2
          (Or.inr ⟨by rw [hb]; linarith [hw1_box.1], by linarith⟩)
        have h1 := dist_boundaryParam_le_polyArcLen q ha0 htR.1
        have h2 := dist_boundaryParam_le_polyArcLen q (le_trans ha0 htR.1) htL.1
        have h3 := dist_boundaryParam_le_polyArcLen q (le_trans (le_trans ha0 htR.1) htL.1) htL.2
        rw [ha] at h1; rw [hb] at h3
        have hadd : polyArcLen q a b =
            polyArcLen q a tR + polyArcLen q tR tL + polyArcLen q tL b := by
          rw [polyArcLen_add q a tR tL, polyArcLen_add q a tL b]
        have hd1 := hd_w2_gR _ hxR hyR
        have hd2 := dist_comm (q.boundaryParam tL) (q.boundaryParam tR) ▸ hd_gL_gR _ _ hxL hxR
        have hd3 := dist_comm w1 (q.boundaryParam tL) ▸ hd_w1_gL _ hxL hyL
        linarith
      have hb_14 : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
          (q.boundaryParam a = w1 ∧ q.boundaryParam b = w4 ∨
           q.boundaryParam a = w4 ∧ q.boundaryParam b = w1) → (1451 : ℝ) ≤ polyArcLen q a b := by
        intro a b ha0 hab hcase
        have hw4re := abs_le.mp hw4_box.1
        rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · obtain ⟨tL, htL, hxL, hyL⟩ := harc_L ha0 hab
            (Or.inl ⟨by rw [ha]; linarith [hw1_box.1], by rw [hb]; linarith⟩)
          have h1 := dist_boundaryParam_le_polyArcLen q ha0 htL.1
          have h2 := dist_boundaryParam_le_polyArcLen q (le_trans ha0 htL.1) htL.2
          rw [ha] at h1; rw [hb] at h2
          have hadd := polyArcLen_add q a tL b
          have hd1 := hd_w1_gL _ hxL hyL
          have hd2 := dist_comm w4 (q.boundaryParam tL) ▸ hd_w4_gL _ hxL hyL
          linarith
        · obtain ⟨tL, htL, hxL, hyL⟩ := harc_L ha0 hab
            (Or.inr ⟨by rw [hb]; linarith [hw1_box.1], by rw [ha]; linarith⟩)
          have h1 := dist_boundaryParam_le_polyArcLen q ha0 htL.1
          have h2 := dist_boundaryParam_le_polyArcLen q (le_trans ha0 htL.1) htL.2
          rw [ha] at h1; rw [hb] at h2
          have hadd := polyArcLen_add q a tL b
          have hd1 := hd_w4_gL _ hxL hyL
          have hd2 := dist_comm w1 (q.boundaryParam tL) ▸ hd_w1_gL _ hxL hyL
          linarith
      have hb_1m : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
          (q.boundaryParam a = w1 ∧ q.boundaryParam b = wmax ∨
           q.boundaryParam a = wmax ∧ q.boundaryParam b = w1) → (924 : ℝ) ≤ polyArcLen q a b := by
        intro a b ha0 hab hcase
        have hwmre := abs_le.mp hwmax_box.1
        rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · obtain ⟨tL, htL, hxL, hyL⟩ := harc_L ha0 hab
            (Or.inl ⟨by rw [ha]; linarith [hw1_box.1], by rw [hb]; linarith⟩)
          have h1 := dist_boundaryParam_le_polyArcLen q ha0 htL.1
          have h2 := dist_boundaryParam_le_polyArcLen q (le_trans ha0 htL.1) htL.2
          rw [ha] at h1; rw [hb] at h2
          have hadd := polyArcLen_add q a tL b
          have hd1 := hd_w1_gL _ hxL hyL
          have hd2 := dist_comm wmax (q.boundaryParam tL) ▸ hd_wm_gL _ hxL hyL
          linarith
        · obtain ⟨tL, htL, hxL, hyL⟩ := harc_L ha0 hab
            (Or.inr ⟨by rw [hb]; linarith [hw1_box.1], by rw [ha]; linarith⟩)
          have h1 := dist_boundaryParam_le_polyArcLen q ha0 htL.1
          have h2 := dist_boundaryParam_le_polyArcLen q (le_trans ha0 htL.1) htL.2
          rw [ha] at h1; rw [hb] at h2
          have hadd := polyArcLen_add q a tL b
          have hd1 := hd_wm_gL _ hxL hyL
          have hd2 := dist_comm w1 (q.boundaryParam tL) ▸ hd_w1_gL _ hxL hyL
          linarith
      have hb_24 : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
          (q.boundaryParam a = w2 ∧ q.boundaryParam b = w4 ∨
           q.boundaryParam a = w4 ∧ q.boundaryParam b = w2) → (1444 : ℝ) ≤ polyArcLen q a b := by
        intro a b ha0 hab hcase
        have hw4re := abs_le.mp hw4_box.1
        rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · obtain ⟨tR, htR, hxR, hyR⟩ := harc_R ha0 hab
            (Or.inr ⟨by rw [hb]; linarith, by rw [ha]; linarith [hw2_box.1]⟩)
          have h1 := dist_boundaryParam_le_polyArcLen q ha0 htR.1
          have h2 := dist_boundaryParam_le_polyArcLen q (le_trans ha0 htR.1) htR.2
          rw [ha] at h1; rw [hb] at h2
          have hadd := polyArcLen_add q a tR b
          have hd1 := hd_w2_gR _ hxR hyR
          have hd2 := dist_comm w4 (q.boundaryParam tR) ▸ hd_w4_gR _ hxR hyR
          linarith
        · obtain ⟨tR, htR, hxR, hyR⟩ := harc_R ha0 hab
            (Or.inl ⟨by rw [ha]; linarith, by rw [hb]; linarith [hw2_box.1]⟩)
          have h1 := dist_boundaryParam_le_polyArcLen q ha0 htR.1
          have h2 := dist_boundaryParam_le_polyArcLen q (le_trans ha0 htR.1) htR.2
          rw [ha] at h1; rw [hb] at h2
          have hadd := polyArcLen_add q a tR b
          have hd1 := hd_w4_gR _ hxR hyR
          have hd2 := dist_comm w2 (q.boundaryParam tR) ▸ hd_w2_gR _ hxR hyR
          linarith
      have hb_2m : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
          (q.boundaryParam a = w2 ∧ q.boundaryParam b = wmax ∨
           q.boundaryParam a = wmax ∧ q.boundaryParam b = w2) → (919 : ℝ) ≤ polyArcLen q a b := by
        intro a b ha0 hab hcase
        have hwmre := abs_le.mp hwmax_box.1
        rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · obtain ⟨tR, htR, hxR, hyR⟩ := harc_R ha0 hab
            (Or.inr ⟨by rw [hb]; linarith, by rw [ha]; linarith [hw2_box.1]⟩)
          have h1 := dist_boundaryParam_le_polyArcLen q ha0 htR.1
          have h2 := dist_boundaryParam_le_polyArcLen q (le_trans ha0 htR.1) htR.2
          rw [ha] at h1; rw [hb] at h2
          have hadd := polyArcLen_add q a tR b
          have hd1 := hd_w2_gR _ hxR hyR
          have hd2 := dist_comm wmax (q.boundaryParam tR) ▸ hd_wm_gR _ hxR hyR
          linarith
        · obtain ⟨tR, htR, hxR, hyR⟩ := harc_R ha0 hab
            (Or.inl ⟨by rw [ha]; linarith, by rw [hb]; linarith [hw2_box.1]⟩)
          have h1 := dist_boundaryParam_le_polyArcLen q ha0 htR.1
          have h2 := dist_boundaryParam_le_polyArcLen q (le_trans ha0 htR.1) htR.2
          rw [ha] at h1; rw [hb] at h2
          have hadd := polyArcLen_add q a tR b
          have hd1 := hd_wm_gR _ hxR hyR
          have hd2 := dist_comm w2 (q.boundaryParam tR) ▸ hd_w2_gR _ hxR hyR
          linarith
      have hb_4m : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
          (q.boundaryParam a = w4 ∧ q.boundaryParam b = wmax ∨
           q.boundaryParam a = wmax ∧ q.boundaryParam b = w4) → (589 : ℝ) ≤ polyArcLen q a b := by
        intro a b ha0 hab hcase
        have h1 := dist_boundaryParam_le_polyArcLen q ha0 hab
        rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb] at h1; linarith
        · rw [ha, hb, dist_comm] at h1; linarith
      -- Sort `(t2, t4, tm)` into the 6 cyclic orders starting and ending at `t0` (`w1`)!
      let ts : Fin 3 → ℝ := ![t2, t4, tm]
      let σ := Tuple.sort ts
      have h01 : ts (σ 0) ≤ ts (σ 1) := Tuple.monotone_sort ts (by decide : (0 : Fin 3) ≤ 1)
      have h12 : ts (σ 1) ≤ ts (σ 2) := Tuple.monotone_sort ts (by decide : (1 : Fin 3) ≤ 2)
      have hts_mem : ∀ i : Fin 3, ts i ∈ Icc t0 (t0 + (m : ℝ)) := fun i ↦ by
        fin_cases i <;> assumption
      have hperim_sum : polyArcLen q t0 (ts (σ 0)) + polyArcLen q (ts (σ 0)) (ts (σ 1)) +
          polyArcLen q (ts (σ 1)) (ts (σ 2)) + polyArcLen q (ts (σ 2)) (t0 + (m : ℝ)) =
          polygonPerimeter q := by
        rw [polyArcLen_add q t0 (ts (σ 0)) (ts (σ 1)), polyArcLen_add q t0 (ts (σ 1)) (ts (σ 2)),
          polyArcLen_add q t0 (ts (σ 2)) (t0 + (m : ℝ)), polyArcLen_period q ht0_mem.1]
      have hperim_q_ge : (4665 : ℝ) ≤ polygonPerimeter q := by
        have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
        have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
        have hne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
        have hWrap : q.boundaryParam (t0 + (m : ℝ)) = w1 := by
          rw [q.periodic_boundaryParam, ht0_eq]
        have ha0 : 0 ≤ t0 := ht0_mem.1
        have hs0 := hts_mem (σ 0); have hs2 := hts_mem (σ 2)
        generalize σ 0 = i0 at hne01 hne02 h01 hs0 hperim_sum
        generalize σ 1 = i1 at hne01 hne12 h01 h12 hperim_sum
        generalize σ 2 = i2 at hne02 hne12 h12 hs2 hperim_sum
        fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
          first
          | contradiction
          | (dsimp only [ts] at h01 h12 hs0 hs2 hperim_sum
             have l1 := hb_12 ha0 hs0.1 ht0_eq ht2_eq
             have l2 := hb_24 (le_trans ha0 hs0.1) h01 (Or.inl ⟨ht2_eq, ht4_eq⟩)
             have l3 := hb_4m (le_trans (le_trans ha0 hs0.1) h01) h12 (Or.inl ⟨ht4_eq, htm_eq⟩)
             have l4 := hb_1m (le_trans (le_trans (le_trans ha0 hs0.1) h01) h12) hs2.2
               (Or.inr ⟨htm_eq, hWrap⟩)
             linarith)
          | (dsimp only [ts] at h01 h12 hs0 hs2 hperim_sum
             have l1 := hb_12 ha0 hs0.1 ht0_eq ht2_eq
             have l2 := hb_2m (le_trans ha0 hs0.1) h01 (Or.inl ⟨ht2_eq, htm_eq⟩)
             have l3 := hb_4m (le_trans (le_trans ha0 hs0.1) h01) h12 (Or.inr ⟨htm_eq, ht4_eq⟩)
             have l4 := hb_14 (le_trans (le_trans (le_trans ha0 hs0.1) h01) h12) hs2.2
               (Or.inr ⟨ht4_eq, hWrap⟩)
             linarith)
          | (dsimp only [ts] at h01 h12 hs0 hs2 hperim_sum
             have l1 := hb_14 ha0 hs0.1 (Or.inl ⟨ht0_eq, ht4_eq⟩)
             have l2 := hb_24 (le_trans ha0 hs0.1) h01 (Or.inr ⟨ht4_eq, ht2_eq⟩)
             have l3 := hb_2m (le_trans (le_trans ha0 hs0.1) h01) h12 (Or.inl ⟨ht2_eq, htm_eq⟩)
             have l4 := hb_1m (le_trans (le_trans (le_trans ha0 hs0.1) h01) h12) hs2.2
               (Or.inr ⟨htm_eq, hWrap⟩)
             linarith)
          | (dsimp only [ts] at h01 h12 hs0 hs2 hperim_sum
             have l1 := hb_14 ha0 hs0.1 (Or.inl ⟨ht0_eq, ht4_eq⟩)
             have l2 := hb_4m (le_trans ha0 hs0.1) h01 (Or.inl ⟨ht4_eq, htm_eq⟩)
             have l3 := hb_2m (le_trans (le_trans ha0 hs0.1) h01) h12 (Or.inr ⟨htm_eq, ht2_eq⟩)
             have l4 := hb_21 (le_trans (le_trans (le_trans ha0 hs0.1) h01) h12) hs2.2 ht2_eq hWrap
             linarith)
          | (dsimp only [ts] at h01 h12 hs0 hs2 hperim_sum
             have l1 := hb_1m ha0 hs0.1 (Or.inl ⟨ht0_eq, htm_eq⟩)
             have l2 := hb_2m (le_trans ha0 hs0.1) h01 (Or.inr ⟨htm_eq, ht2_eq⟩)
             have l3 := hb_24 (le_trans (le_trans ha0 hs0.1) h01) h12 (Or.inl ⟨ht2_eq, ht4_eq⟩)
             have l4 := hb_14 (le_trans (le_trans (le_trans ha0 hs0.1) h01) h12) hs2.2
               (Or.inr ⟨ht4_eq, hWrap⟩)
             linarith)
          | (dsimp only [ts] at h01 h12 hs0 hs2 hperim_sum
             have l1 := hb_1m ha0 hs0.1 (Or.inl ⟨ht0_eq, htm_eq⟩)
             have l2 := hb_4m (le_trans ha0 hs0.1) h01 (Or.inr ⟨htm_eq, ht4_eq⟩)
             have l3 := hb_24 (le_trans (le_trans ha0 hs0.1) h01) h12 (Or.inr ⟨ht4_eq, ht2_eq⟩)
             have l4 := hb_21 (le_trans (le_trans (le_trans ha0 hs0.1) h01) h12) hs2.2 ht2_eq hWrap
             linarith)
      have hdiff := (abs_le.mp hperim_diff).2
      have hR0_le := sec4R0_perimeter_le
      linarith
    refine ⟨hstrict, fun hrh ↦ ?_⟩
    have hmin := (isRelativeHullPoints_iff.mp hrh).2.2.2 sec4R0.numVertices sec4R0.toPolygon
      hR0_ws (by rw [hR0_reg]; exact sec4S_subset_sec4R0)
      (by rw [hR0_reg]; exact sec4R0_subset_relInterior_P.trans (relInterior_subset_region _))
    linarith

/-- **Refutation 4B (`main.tex:551-553`):** because `s_max = (499, 621)` lies strictly in
`polygonRelInterior sec4R0`, for **every** vertex `p` of `sec4P` with `s_max.im < p.im`, the open
segment `openSegment ℝ s_max p` enters `weakRegion sec4R0.toPolygon` (so it cannot lie in the
complement `sec4P \ weakRegion sec4R0.toPolygon`), and for both upper outer vertices of `sec4P`
(`(911, 821)` and `(71, 831)`) the open segment intersects `sec4R0.toPolygon.boundary ℝ`. -/
theorem refute_sec4_slit_segment_in_complement :
    (∀ p ∈ polygonVertices sec4P.toPolygon, (intPt 1 (499, 621)).im < p.im →
      ¬ (openSegment ℝ (intPt 1 (499, 621)) p ⊆
        polygonRegion sec4P \ weakRegion sec4R0.toPolygon)) ∧
    (openSegment ℝ (intPt 1 (499, 621)) (intPt 1 (911, 821)) ∩
      sec4R0.toPolygon.boundary ℝ).Nonempty ∧
    (openSegment ℝ (intPt 1 (499, 621)) (intPt 1 (71, 831)) ∩
      sec4R0.toPolygon.boundary ℝ).Nonempty := by
  have : NeZero sec4R0.numVertices := sec4R0.neZero
  have hR0_reg : weakRegion sec4R0.toPolygon = polygonRegion sec4R0 := by
    rw [polygonRegion_eq]; exact weakRegion_eq_filledHull_of_isSimple sec4R0.isSimple
  refine ⟨?_, ?_, ?_⟩
  · intro p _ hp_im hsub
    have hne : p ≠ intPt 1 (499, 621) := fun h ↦ by rw [h] at hp_im; exact lt_irrefl _ hp_im
    have hopen := isOpen_relInterior sec4R0
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨r, hr, hball⟩ := hopen _ smax_mem_sec4R0_relInterior
    have hdn : 0 < dist p (intPt 1 (499, 621)) := dist_pos.mpr hne
    set t : ℝ := min (1 / 2) (r / (2 * dist p (intPt 1 (499, 621))))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set z : ℂ := AffineMap.lineMap (intPt 1 (499, 621)) p t
    have hz_open : z ∈ openSegment ℝ (intPt 1 (499, 621)) p := by
      refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
      simp [z, AffineMap.lineMap_apply_module]
    have hz_ball : z ∈ Metric.ball (intPt 1 (499, 621)) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : z - intPt 1 (499, 621) = t • (p - intPt 1 (499, 621)) := by
        dsimp [z]
        rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul,
          Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt ht0), ← dist_eq_norm]
      have hle : t ≤ r / (2 * dist p (intPt 1 (499, 621))) := min_le_right _ _
      have hmul : t * (2 * dist p (intPt 1 (499, 621))) ≤ r :=
        (le_div_iff₀ (by positivity)).mp hle
      linarith
    have hz_in : z ∈ polygonRegion sec4R0 := relInterior_subset_region sec4R0 (hball hz_ball)
    exact (hsub hz_open).2 (by rwa [hR0_reg])
  · have hout : intPt 1 (911, 821) ∈ TauCeti.jordanOutside (sec4R0.toPolygon.boundary ℝ) := by
      rw [TauCeti.mem_jordanOutside_iff, ← polygonRegion_eq, sec4R0_relInterior_eq.2]
      rintro ((h | h) | h)
      · rw [sec4T1_chars.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec4T1_v, sec4T1_rot, cross2D_eq] at he; simp [sec4T1Coords] at he; linarith
      · rw [sec4T2_chars.2.1] at h; have he := h ⟨3, by decide⟩
        rw [sec4T2_v, sec4T2_rot, cross2D_eq] at he; simp [sec4T2Coords] at he; linarith
      · rw [sec4T3_chars.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec4T3_v, sec4T3_rot, cross2D_eq] at he; simp [sec4T3Coords] at he; linarith
    obtain ⟨w, hw_seg, hw_bd⟩ := segment_inter_nonempty_of_mem_jordanInside_of_mem_jordanOutside
      (isJordanCurve_boundary sec4R0)
      (by rw [← polygonRelInterior_eq]; exact smax_mem_sec4R0_relInterior) hout
    obtain ⟨t, ht, rfl⟩ := hw_seg
    have ht0 : t ≠ 0 := by
      rintro rfl; simp only [AffineMap.lineMap_apply_zero] at hw_bd
      exact Set.disjoint_left.mp (disjoint_relInterior_boundary sec4R0)
        smax_mem_sec4R0_relInterior hw_bd
    have ht1 : t ≠ 1 := by
      rintro rfl; simp only [AffineMap.lineMap_apply_one] at hw_bd
      exact (TauCeti.mem_jordanOutside_iff.mp hout)
        (by rw [← polygonRegion_eq]; exact boundary_subset_region sec4R0 hw_bd)
    refine ⟨AffineMap.lineMap (intPt 1 (499, 621)) (intPt 1 (911, 821)) t, ?_, hw_bd⟩
    refine ⟨1 - t, t, by linarith [lt_of_le_of_ne ht.2 ht1],
      lt_of_le_of_ne ht.1 (Ne.symm ht0), by ring, ?_⟩
    simp [AffineMap.lineMap_apply_module]
  · have hout : intPt 1 (71, 831) ∈ TauCeti.jordanOutside (sec4R0.toPolygon.boundary ℝ) := by
      rw [TauCeti.mem_jordanOutside_iff, ← polygonRegion_eq, sec4R0_relInterior_eq.2]
      rintro ((h | h) | h)
      · rw [sec4T1_chars.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec4T1_v, sec4T1_rot, cross2D_eq] at he; simp [sec4T1Coords] at he; linarith
      · rw [sec4T2_chars.2.1] at h; have he := h ⟨3, by decide⟩
        rw [sec4T2_v, sec4T2_rot, cross2D_eq] at he; simp [sec4T2Coords] at he; linarith
      · rw [sec4T3_chars.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec4T3_v, sec4T3_rot, cross2D_eq] at he; simp [sec4T3Coords] at he; linarith
    obtain ⟨w, hw_seg, hw_bd⟩ := segment_inter_nonempty_of_mem_jordanInside_of_mem_jordanOutside
      (isJordanCurve_boundary sec4R0)
      (by rw [← polygonRelInterior_eq]; exact smax_mem_sec4R0_relInterior) hout
    obtain ⟨t, ht, rfl⟩ := hw_seg
    have ht0 : t ≠ 0 := by
      rintro rfl; simp only [AffineMap.lineMap_apply_zero] at hw_bd
      exact Set.disjoint_left.mp (disjoint_relInterior_boundary sec4R0)
        smax_mem_sec4R0_relInterior hw_bd
    have ht1 : t ≠ 1 := by
      rintro rfl; simp only [AffineMap.lineMap_apply_one] at hw_bd
      exact (TauCeti.mem_jordanOutside_iff.mp hout)
        (by rw [← polygonRegion_eq]; exact boundary_subset_region sec4R0 hw_bd)
    refine ⟨AffineMap.lineMap (intPt 1 (499, 621)) (intPt 1 (71, 831)) t, ?_, hw_bd⟩
    refine ⟨1 - t, t, by linarith [lt_of_le_of_ne ht.2 ht1],
      lt_of_le_of_ne ht.1 (Ne.symm ht0), by ring, ?_⟩
    simp [AffineMap.lineMap_apply_module]

end Papers.arxiv_2411_10043
