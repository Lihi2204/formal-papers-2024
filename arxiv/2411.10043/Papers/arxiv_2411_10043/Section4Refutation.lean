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
2. **Refutation 4B (`main.tex:551-553`)**: for **every** valid weakly simple competitor `R` with
   `polygonPerimeter R ≤ polygonPerimeter sec4R0.toPolygon` (non-vacuously inhabited by `sec4R0`,
   and satisfied by **every** `R` with `IsRelativeHullPoints sec4S sec4P R`), `s_max ∈
   weakRelInterior R`, so no upper vertex's open segment from `s_max` lies in `sec4P \
   weakRegion R` and both upper outer segments cross `R.boundary ℝ`.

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
    sec4B.toPolygon (finRotate sec4B.numVertices i) = intPt 1 (sec4BCoords ((i.val + 1) % 8)) := by
  rw [sec4B_v, finRotate_val_of_eq (n := sec4B.numVertices) (m := 8) rfl]
private theorem sec4D1_v (i : Fin sec4D1.numVertices) :
    sec4D1.toPolygon i = intPt 1 (sec4D1Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 3 ↦ sec4D1Coords k.val) i
private theorem sec4D1_rot (i : Fin sec4D1.numVertices) : sec4D1.toPolygon
    (finRotate sec4D1.numVertices i) = intPt 1 (sec4D1Coords ((i.val + 1) % 3)) := by
  rw [sec4D1_v, finRotate_val_of_eq (n := sec4D1.numVertices) (m := 3) rfl]
private theorem sec4D2_v (i : Fin sec4D2.numVertices) :
    sec4D2.toPolygon i = intPt 1 (sec4D2Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 3 ↦ sec4D2Coords k.val) i
private theorem sec4D2_rot (i : Fin sec4D2.numVertices) : sec4D2.toPolygon
    (finRotate sec4D2.numVertices i) = intPt 1 (sec4D2Coords ((i.val + 1) % 3)) := by
  rw [sec4D2_v, finRotate_val_of_eq (n := sec4D2.numVertices) (m := 3) rfl]
private theorem sec4P_v (i : Fin sec4P.numVertices) :
    sec4P.toPolygon i = intPt 1 (sec4PCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 10 ↦ sec4PCoords k.val) i
private theorem sec4P_rot (i : Fin sec4P.numVertices) : sec4P.toPolygon
    (finRotate sec4P.numVertices i) = intPt 1 (sec4PCoords ((i.val + 1) % 10)) := by
  rw [sec4P_v, finRotate_val_of_eq (n := sec4P.numVertices) (m := 10) rfl]
private theorem sec4R0_v (i : Fin sec4R0.numVertices) :
    sec4R0.toPolygon i = intPt 1 (sec4R0Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 7 ↦ sec4R0Coords k.val) i
private theorem sec4R0_rot (i : Fin sec4R0.numVertices) : sec4R0.toPolygon
    (finRotate sec4R0.numVertices i) = intPt 1 (sec4R0Coords ((i.val + 1) % 7)) := by
  rw [sec4R0_v, finRotate_val_of_eq (n := sec4R0.numVertices) (m := 7) rfl]
private theorem sec4T1_v (i : Fin sec4T1.numVertices) :
    sec4T1.toPolygon i = intPt 1 (sec4T1Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 3 ↦ sec4T1Coords k.val) i
private theorem sec4T1_rot (i : Fin sec4T1.numVertices) : sec4T1.toPolygon
    (finRotate sec4T1.numVertices i) = intPt 1 (sec4T1Coords ((i.val + 1) % 3)) := by
  rw [sec4T1_v, finRotate_val_of_eq (n := sec4T1.numVertices) (m := 3) rfl]
private theorem sec4T2_v (i : Fin sec4T2.numVertices) :
    sec4T2.toPolygon i = intPt 1 (sec4T2Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 5 ↦ sec4T2Coords k.val) i
private theorem sec4T2_rot (i : Fin sec4T2.numVertices) : sec4T2.toPolygon
    (finRotate sec4T2.numVertices i) = intPt 1 (sec4T2Coords ((i.val + 1) % 5)) := by
  rw [sec4T2_v, finRotate_val_of_eq (n := sec4T2.numVertices) (m := 5) rfl]
private theorem sec4T3_v (i : Fin sec4T3.numVertices) :
    sec4T3.toPolygon i = intPt 1 (sec4T3Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 3 ↦ sec4T3Coords k.val) i
private theorem sec4T3_rot (i : Fin sec4T3.numVertices) : sec4T3.toPolygon
    (finRotate sec4T3.numVertices i) = intPt 1 (sec4T3Coords ((i.val + 1) % 3)) := by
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
  have hB_e : ∀ {j : Fin sec4B.numVertices} {k : Fin sec4P.numVertices} {t : ℝ},
      sec4P.toPolygon k = sec4B.toPolygon j →
      sec4P.toPolygon (finRotate sec4P.numVertices k) =
        sec4B.toPolygon (finRotate sec4B.numVertices j) →
      t ∈ Icc (0 : ℝ) 1 → sec4P.toPolygon.edgePath ℝ k t ∉ polygonRelInterior sec4B :=
    fun h0 h1 ht ↦ edge_notMem_convex_relInterior hB.1 h0 h1 ht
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
  · rw [Set.disjoint_left]; intro z ⟨hzB, hzNot⟩ hzP; rw [Polygon.mem_boundary_iff] at hzP
    obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hzP; have hiv' : iv < 10 := hiv
    have hBe : ∀ (j : Fin sec4B.numVertices),
        sec4PCoords iv = sec4BCoords j.val →
        sec4PCoords ((iv + 1) % 10) = sec4BCoords ((j.val + 1) % 8) →
        sec4P.toPolygon.edgePath ℝ ⟨iv, hiv⟩ t ∈ polygonRelInterior sec4B → False :=
      fun j h0 h1 hz ↦ hB_e (by rw [sec4P_v, sec4B_v, h0]) (by rw [sec4P_rot, sec4B_rot, h1]) ht hz
    interval_cases iv
    · exact hBe ⟨0, by decide⟩ rfl rfl hzB
    · refine hzNot (Or.inl (boundary_subset_region sec4D1 ?_))
      rw [Polygon.edgePath, sec4P_v, sec4P_rot]
      exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
        (by rw [sec4D1_rot]; simp [sec4PCoords, sec4D1Coords])
        (by rw [sec4D1_v]; simp [sec4PCoords, sec4D1Coords]) ht
    · refine hzNot (Or.inl (boundary_subset_region sec4D1 ?_))
      rw [Polygon.edgePath, sec4P_v, sec4P_rot]
      exact edge_eq_boundary_mem_rev (i := ⟨0, by decide⟩)
        (by rw [sec4D1_rot]; simp [sec4PCoords, sec4D1Coords])
        (by rw [sec4D1_v]; simp [sec4PCoords, sec4D1Coords]) ht
    · exact hBe ⟨2, by decide⟩ rfl rfl hzB
    · refine hzNot (Or.inr (boundary_subset_region sec4D2 ?_))
      rw [Polygon.edgePath, sec4P_v, sec4P_rot]
      exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
        (by rw [sec4D2_rot]; simp [sec4PCoords, sec4D2Coords])
        (by rw [sec4D2_v]; simp [sec4PCoords, sec4D2Coords]) ht
    · refine hzNot (Or.inr (boundary_subset_region sec4D2 ?_))
      rw [Polygon.edgePath, sec4P_v, sec4P_rot]
      exact edge_eq_boundary_mem_rev (i := ⟨0, by decide⟩)
        (by rw [sec4D2_rot]; simp [sec4PCoords, sec4D2Coords])
        (by rw [sec4D2_v]; simp [sec4PCoords, sec4D2Coords]) ht
    · exact hBe ⟨4, by decide⟩ rfl rfl hzB
    · exact hBe ⟨5, by decide⟩ rfl rfl hzB
    · exact hBe ⟨6, by decide⟩ rfl rfl hzB
    · exact hBe ⟨7, by decide⟩ rfl rfl hzB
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
        0 < cross2D (intPt 1 (290, 21)) (intPt 1 (310, 11)) y := fun y hy ↦ by
      rw [hB.1] at hy; have h := hy ⟨1, by decide⟩
      rw [sec4B_v, sec4B_rot] at h; simpa [sec4BCoords] using h
    have hU2 : ∀ y ∈ polygonRelInterior sec4B,
        0 < cross2D (intPt 1 (690, 1)) (intPt 1 (710, 12)) y := fun y hy ↦ by
      rw [hB.1] at hy; have h := hy ⟨3, by decide⟩
      rw [sec4B_v, sec4B_rot] at h; simpa [sec4BCoords] using h
    have hbP : ∀ k : Fin 10, intPt 1 (sec4PCoords k.val) ∈ sec4P.toPolygon.boundary ℝ :=
      fun k ↦ by rw [← sec4P_v k]; exact sec4P.toPolygon.apply_mem_boundary ℝ k
    have hbase1 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap (intPt 1 (290, 21)) (intPt 1 (310, 11)) t ∈
          closure (polygonRelInterior sec4B \ D_all) →
        AffineMap.lineMap (intPt 1 (290, 21)) (intPt 1 (310, 11)) t ∈
          sec4P.toPolygon.boundary ℝ := fun ht hcl ↦
      mem_boundary_of_open_base_edge (D := sec4D1)
        (p₀ := intPt 1 (310, 11)) (p₁ := intPt 1 (300, 800)) (p₂ := intPt 1 (290, 21))
        rfl subset_union_left h1.2.1 (by rw [sec4D1_v]; simp [sec4D1Coords])
        (by rw [sec4D1_v]; simp [sec4D1Coords]) (by rw [sec4D1_v]; simp [sec4D1Coords])
        (hbP ⟨3, by decide⟩) (hbP ⟨1, by decide⟩) hU1 hpos1 ht hcl
    have hbase2 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap (intPt 1 (690, 1)) (intPt 1 (710, 12)) t ∈
          closure (polygonRelInterior sec4B \ D_all) →
        AffineMap.lineMap (intPt 1 (690, 1)) (intPt 1 (710, 12)) t ∈
          sec4P.toPolygon.boundary ℝ := fun ht hcl ↦
      mem_boundary_of_open_base_edge (D := sec4D2)
        (p₀ := intPt 1 (710, 12)) (p₁ := intPt 1 (700, 801)) (p₂ := intPt 1 (690, 1))
        rfl subset_union_right h2.2.1 (by rw [sec4D2_v]; simp [sec4D2Coords])
        (by rw [sec4D2_v]; simp [sec4D2Coords]) (by rw [sec4D2_v]; simp [sec4D2Coords])
        (hbP ⟨6, by decide⟩) (hbP ⟨4, by decide⟩) hU2 hpos2 ht hcl
    have hEB : ∀ (k : Fin 8) (i : Fin sec4P.numVertices),
        sec4PCoords i.val = sec4BCoords k.val →
        sec4PCoords ((i.val + 1) % 10) = sec4BCoords ((k.val + 1) % 8) →
        ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
          AffineMap.lineMap (intPt 1 (sec4BCoords k.val))
            (intPt 1 (sec4BCoords ((k.val + 1) % 8))) t ∈ sec4P.toPolygon.boundary ℝ :=
      fun k i h0 h1 {t} ht ↦ edge_eq_boundary_mem (i := i)
        (by rw [sec4P_v, h0]) (by rw [sec4P_rot, h1]) ht
    rcases hsub with ⟨hxBfr, _⟩ | ⟨_, hxDfr⟩
    · have hxB := hB_int.2.2.2 hxBfr; rw [Polygon.mem_boundary_iff] at hxB
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxB; have hiv' : iv < 8 := hiv
      have hcl' := hx.1; rw [Polygon.edgePath, sec4B_v, sec4B_rot] at hcl' ⊢
      interval_cases iv
      · exact hEB ⟨0, by decide⟩ ⟨0, by decide⟩ rfl rfl ht
      · simp only [sec4BCoords] at hcl' ⊢; exact hbase1 ht hcl'
      · exact hEB ⟨2, by decide⟩ ⟨3, by decide⟩ rfl rfl ht
      · simp only [sec4BCoords] at hcl' ⊢; exact hbase2 ht hcl'
      · exact hEB ⟨4, by decide⟩ ⟨6, by decide⟩ rfl rfl ht
      · exact hEB ⟨5, by decide⟩ ⟨7, by decide⟩ rfl rfl ht
      · exact hEB ⟨6, by decide⟩ ⟨8, by decide⟩ rfl rfl ht
      · exact hEB ⟨7, by decide⟩ ⟨9, by decide⟩ rfl rfl ht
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
        · simp only [sec4D1Coords] at hcl' ⊢; exact hbase1 ht hcl'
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
        · simp only [sec4D2Coords] at hcl' ⊢; exact hbase2 ht hcl'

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
  have hc1 : ∀ {z : ℂ}, z ∈ polygonRegion sec4T1 → ∀ i : Fin 3,
      0 ≤ cross2D (intPt 1 (sec4T1Coords i.val))
        (intPt 1 (sec4T1Coords ((i.val + 1) % 3))) z := fun {z} hz i ↦ by
    rw [h1.2.1] at hz; have h := hz ⟨i.val, i.isLt⟩; rwa [sec4T1_v, sec4T1_rot] at h
  have hc2 : ∀ {z : ℂ}, z ∈ polygonRegion sec4T2 → ∀ i : Fin 5,
      0 ≤ cross2D (intPt 1 (sec4T2Coords i.val))
        (intPt 1 (sec4T2Coords ((i.val + 1) % 5))) z := fun {z} hz i ↦ by
    rw [h2.2.1] at hz; have h := hz ⟨i.val, i.isLt⟩; rwa [sec4T2_v, sec4T2_rot] at h
  have hc3 : ∀ {z : ℂ}, z ∈ polygonRegion sec4T3 → ∀ i : Fin 3,
      0 ≤ cross2D (intPt 1 (sec4T3Coords i.val))
        (intPt 1 (sec4T3Coords ((i.val + 1) % 3))) z := fun {z} hz i ↦ by
    rw [h3.2.1] at hz; have h := hz ⟨i.val, i.isLt⟩; rwa [sec4T3_v, sec4T3_rot] at h
  apply union3_relInterior_and_region hi1.2.2.1 hi2.2.2.1 hi3.2.2.1
  · rw [Set.disjoint_right]; intro z hzR; rw [Polygon.mem_boundary_iff] at hzR
    obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hzR; have hiv' : iv < 7 := hiv
    rw [Polygon.edgePath, sec4R0_v, sec4R0_rot, AffineMap.lineMap_apply_module]
    interval_cases iv
    · refine notMem_interior_of_escape_dir hw_dn fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · have he := hc1 h 0; rw [cross2D_eq] at he; simp [sec4R0Coords, sec4T1Coords] at he
        linarith [ht.1, ht.2]
      · have he0 := hc2 h 0; have he4 := hc2 h 4; rw [cross2D_eq] at he0 he4
        simp [sec4R0Coords, sec4T2Coords] at he0 he4; linarith [ht.1, ht.2]
      · have he := hc3 h 2; rw [cross2D_eq] at he; simp [sec4R0Coords, sec4T3Coords] at he
        linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_dn fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · have he0 := hc1 h 0; have he1 := hc1 h 1; rw [cross2D_eq] at he0 he1
        simp [sec4R0Coords, sec4T1Coords] at he0 he1; linarith [ht.1, ht.2]
      · have he := hc2 h 0; rw [cross2D_eq] at he; simp [sec4R0Coords, sec4T2Coords] at he
        linarith [ht.1, ht.2]
      · have he := hc3 h 2; rw [cross2D_eq] at he; simp [sec4R0Coords, sec4T3Coords] at he
        linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_dn fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · have he := hc1 h 1; rw [cross2D_eq] at he; simp [sec4R0Coords, sec4T1Coords] at he
        linarith [ht.1, ht.2]
      · have he := hc2 h 1; rw [cross2D_eq] at he; simp [sec4R0Coords, sec4T2Coords] at he
        linarith [ht.1, ht.2]
      · have he0 := hc3 h 0; have he2 := hc3 h 2; rw [cross2D_eq] at he0 he2
        simp [sec4R0Coords, sec4T3Coords] at he0 he2; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_dn fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · have he := hc1 h 1; rw [cross2D_eq] at he; simp [sec4R0Coords, sec4T1Coords] at he
        linarith [ht.1, ht.2]
      · have he1 := hc2 h 1; have he2 := hc2 h 2; rw [cross2D_eq] at he1 he2
        simp [sec4R0Coords, sec4T2Coords] at he1 he2; linarith [ht.1, ht.2]
      · have he := hc3 h 0; rw [cross2D_eq] at he; simp [sec4R0Coords, sec4T3Coords] at he
        linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_up fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · have he := hc1 h 1; rw [cross2D_eq] at he; simp [sec4R0Coords, sec4T1Coords] at he
        linarith [ht.1, ht.2]
      · have he2 := hc2 h 2; have he3 := hc2 h 3; rw [cross2D_eq] at he2 he3
        simp [sec4R0Coords, sec4T2Coords] at he2 he3; linarith [ht.1, ht.2]
      · have he := hc3 h 1; rw [cross2D_eq] at he; simp [sec4R0Coords, sec4T3Coords] at he
        linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_up fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · have he1 := hc1 h 1; have he2 := hc1 h 2; rw [cross2D_eq] at he1 he2
        simp [sec4R0Coords, sec4T1Coords] at he1 he2; linarith [ht.1, ht.2]
      · have he := hc2 h 3; rw [cross2D_eq] at he; simp [sec4R0Coords, sec4T2Coords] at he
        linarith [ht.1, ht.2]
      · have he1 := hc3 h 1; have he2 := hc3 h 2; rw [cross2D_eq] at he1 he2
        simp [sec4R0Coords, sec4T3Coords] at he1 he2; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_up fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · have he := hc1 h 2; rw [cross2D_eq] at he; simp [sec4R0Coords, sec4T1Coords] at he
        linarith [ht.1, ht.2]
      · have he3 := hc2 h 3; have he4 := hc2 h 4; rw [cross2D_eq] at he3 he4
        simp [sec4R0Coords, sec4T2Coords] at he3 he4; linarith [ht.1, ht.2]
      · have he := hc3 h 2; rw [cross2D_eq] at he; simp [sec4R0Coords, sec4T3Coords] at he
        linarith [ht.1, ht.2]
  · intro x hx
    have hfr := frontier_interior_union3_subset
      (polygonRegion sec4T1) (polygonRegion sec4T2) (polygonRegion sec4T3) hx
    rw [hi1.2.1, hi2.2.1, hi3.2.1] at hfr
    have hxNotInt : x ∉ interior K := by
      have hx2 := hx.2; rwa [interior_interior] at hx2
    have hmemR0 : ∀ k : Fin 7, intPt 1 (sec4R0Coords k.val) ∈ sec4R0.toPolygon.boundary ℝ :=
      fun k ↦ by rw [← sec4R0_v k]; exact sec4R0.toPolygon.apply_mem_boundary ℝ k
    have hdiag1 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap (intPt 1 (300, 801)) (intPt 1 (299, 805)) t ∉ interior K →
        AffineMap.lineMap (intPt 1 (300, 801)) (intPt 1 (299, 805)) t ∈
          sec4R0.toPolygon.boundary ℝ := by
      intro t ht hnot
      by_cases ht0 : t = 0
      · subst ht0; simpa [sec4R0Coords] using hmemR0 ⟨1, by decide⟩
      · by_cases ht1 : t = 1
        · subst ht1; simpa [sec4R0Coords] using hmemR0 ⟨6, by decide⟩
        · exfalso; apply hnot
          have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have htlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
          refine interior_mono subset_union_left (mem_interior_union_of_shared_edge h1.2.1 h2.2.1
            (iA := ⟨1, by decide⟩) (iB := ⟨4, by decide⟩)
            (by rw [sec4T1_v, sec4T2_rot]; simp [sec4T1Coords, sec4T2Coords])
            (by rw [sec4T1_rot, sec4T2_v]; simp [sec4T1Coords, sec4T2Coords]) ?_ ?_)
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 3 := hiv
            rw [sec4T1_v, sec4T1_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv <;>
              first | exact absurd (Fin.ext rfl) hne | (simp [sec4T1Coords]; linarith)
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 5 := hiv
            rw [sec4T2_v, sec4T2_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv <;>
              first | exact absurd (Fin.ext rfl) hne | (simp [sec4T2Coords]; linarith)
    have hdiag2 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap (intPt 1 (700, 802)) (intPt 1 (701, 806)) t ∉ interior K →
        AffineMap.lineMap (intPt 1 (700, 802)) (intPt 1 (701, 806)) t ∈
          sec4R0.toPolygon.boundary ℝ := by
      intro t ht hnot
      by_cases ht0 : t = 0
      · subst ht0; simpa [sec4R0Coords] using hmemR0 ⟨3, by decide⟩
      · by_cases ht1 : t = 1
        · subst ht1; simpa [sec4R0Coords] using hmemR0 ⟨5, by decide⟩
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
            interval_cases iv <;>
              first | exact absurd (Fin.ext rfl) hne | (simp [sec4T2Coords]; linarith)
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 3 := hiv
            rw [sec4T3_v, sec4T3_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv <;>
              first | exact absurd (Fin.ext rfl) hne | (simp [sec4T3Coords]; linarith)
    rcases hfr with (hx1 | hx2) | hx3
    · rw [Polygon.mem_boundary_iff] at hx1
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx1; have hiv' : iv < 3 := hiv
      rw [Polygon.edgePath, sec4T1_v, sec4T1_rot] at hxNotInt ⊢
      interval_cases iv
      · exact edge_eq_boundary_mem (i := ⟨0, by decide⟩) (by rw [sec4R0_v]; simp [sec4R0Coords,
          sec4T1Coords]) (by rw [sec4R0_rot]; simp [sec4R0Coords, sec4T1Coords]) ht
      · simp only [sec4T1Coords] at hxNotInt ⊢; exact hdiag1 ht hxNotInt
      · exact edge_eq_boundary_mem (i := ⟨6, by decide⟩) (by rw [sec4R0_v]; simp [sec4R0Coords,
          sec4T1Coords]) (by rw [sec4R0_rot]; simp [sec4R0Coords, sec4T1Coords]) ht
    · rw [Polygon.mem_boundary_iff] at hx2
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx2; have hiv' : iv < 5 := hiv
      rw [Polygon.edgePath, sec4T2_v, sec4T2_rot] at hxNotInt ⊢
      interval_cases iv
      · exact edge_eq_boundary_mem (i := ⟨1, by decide⟩) (by rw [sec4R0_v]; simp [sec4R0Coords,
          sec4T2Coords]) (by rw [sec4R0_rot]; simp [sec4R0Coords, sec4T2Coords]) ht
      · exact edge_eq_boundary_mem (i := ⟨2, by decide⟩) (by rw [sec4R0_v]; simp [sec4R0Coords,
          sec4T2Coords]) (by rw [sec4R0_rot]; simp [sec4R0Coords, sec4T2Coords]) ht
      · simp only [sec4T2Coords] at hxNotInt ⊢; exact hdiag2 ht hxNotInt
      · exact edge_eq_boundary_mem (i := ⟨5, by decide⟩) (by rw [sec4R0_v]; simp [sec4R0Coords,
          sec4T2Coords]) (by rw [sec4R0_rot]; simp [sec4R0Coords, sec4T2Coords]) ht
      · simp only [sec4T2Coords] at hxNotInt ⊢
        rw [← AffineMap.lineMap_apply_one_sub] at hxNotInt ⊢
        exact hdiag1 ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩ hxNotInt
    · rw [Polygon.mem_boundary_iff] at hx3
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx3; have hiv' : iv < 3 := hiv
      rw [Polygon.edgePath, sec4T3_v, sec4T3_rot] at hxNotInt ⊢
      interval_cases iv
      · exact edge_eq_boundary_mem (i := ⟨3, by decide⟩) (by rw [sec4R0_v]; simp [sec4R0Coords,
          sec4T3Coords]) (by rw [sec4R0_rot]; simp [sec4R0Coords, sec4T3Coords]) ht
      · exact edge_eq_boundary_mem (i := ⟨4, by decide⟩) (by rw [sec4R0_v]; simp [sec4R0Coords,
          sec4T3Coords]) (by rw [sec4R0_rot]; simp [sec4R0Coords, sec4T3Coords]) ht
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
  have hneg_hull : ∀ {D : PlanarSimplePolygon} (a b : ℂ),
      polygonRegion D = convexHull ℝ (polygonVertices D.toPolygon) →
      (∀ j : Fin D.numVertices, cross2D a b (D.toPolygon j) < 0) →
      ∀ z ∈ polygonRegion D, cross2D a b z < 0 := by
    intro D a b hH hverts z hz; rw [hH] at hz
    have hconv : Convex ℝ {y : ℂ | cross2D a b y < 0} := by
      intro x hx y hy s t hs ht hst; have hs' : s = 1 - t := by linarith
      have hc := cross2D_lineMap a b x y t; rw [AffineMap.lineMap_apply_module, ← hs'] at hc
      change cross2D a b x < 0 at hx; change cross2D a b y < 0 at hy
      change cross2D a b (s • x + t • y) < 0; rw [hc]
      rcases eq_or_lt_of_le hs with rfl | hs0
      · have : t = 1 := by linarith
        rw [this]; linarith
      · nlinarith
    refine convexHull_min (fun y hy ↦ ?_) hconv hz
    obtain ⟨j, rfl⟩ := mem_polygonVertices_iff.mp hy; exact hverts j
  have hD1_neg : ∀ {a b : ℂ}, (∀ j : Fin 3, cross2D a b (intPt 1 (sec4D1Coords j.val)) < 0) →
      ∀ z ∈ polygonRegion sec4D1, cross2D a b z < 0 := fun h z ↦
    hneg_hull _ _ sec4D1_chars.2.2 (fun ⟨jv, hjv⟩ ↦ by rw [sec4D1_v]; exact h ⟨jv, hjv⟩) z
  have hD2_neg : ∀ {a b : ℂ}, (∀ j : Fin 3, cross2D a b (intPt 1 (sec4D2Coords j.val)) < 0) →
      ∀ z ∈ polygonRegion sec4D2, cross2D a b z < 0 := fun h z ↦
    hneg_hull _ _ sec4D2_chars.2.2 (fun ⟨jv, hjv⟩ ↦ by rw [sec4D2_v]; exact h ⟨jv, hjv⟩) z
  rintro z ((hz1 | hz2) | hz3)
  · refine ⟨hT1_B hz1, fun hzD ↦ ?_⟩
    have hT : 0 ≤ cross2D (intPt 1 (101, 171)) (intPt 1 (300, 801)) z := by
      rw [sec4T1_chars.2.1] at hz1; have h := hz1 ⟨0, by decide⟩
      rw [sec4T1_v, sec4T1_rot] at h; simpa [sec4T1Coords] using h
    rcases hzD with h | h
    · exact not_lt_of_ge hT (hD1_neg (fun ⟨j, hj⟩ ↦ by
        have hj' : j < 3 := hj; rw [cross2D_eq]
        interval_cases j <;> (simp only [sec4D1Coords, intPt_re, intPt_im]; norm_num)) z h)
    · exact not_lt_of_ge hT (hD2_neg (fun ⟨j, hj⟩ ↦ by
        have hj' : j < 3 := hj; rw [cross2D_eq]
        interval_cases j <;> (simp only [sec4D2Coords, intPt_re, intPt_im]; norm_num)) z h)
  · refine ⟨hT2_B hz2, fun hzD ↦ ?_⟩
    rcases hzD with hD1 | hD2
    · exact not_lt_of_ge (by
        rw [sec4T2_chars.2.1] at hz2; have h := hz2 ⟨0, by decide⟩
        rw [sec4T2_v, sec4T2_rot] at h; simpa [sec4T2Coords] using h)
        (hD1_neg (fun ⟨j, hj⟩ ↦ by
          have hj' : j < 3 := hj; rw [cross2D_eq]
          interval_cases j <;> (simp only [sec4D1Coords, intPt_re, intPt_im]; norm_num)) z hD1)
    · exact not_lt_of_ge (by
        rw [sec4T2_chars.2.1] at hz2; have h := hz2 ⟨1, by decide⟩
        rw [sec4T2_v, sec4T2_rot] at h; simpa [sec4T2Coords] using h)
        (hD2_neg (fun ⟨j, hj⟩ ↦ by
          have hj' : j < 3 := hj; rw [cross2D_eq]
          interval_cases j <;> (simp only [sec4D2Coords, intPt_re, intPt_im]; norm_num)) z hD2)
  · refine ⟨hT3_B hz3, fun hzD ↦ ?_⟩
    have hT : 0 ≤ cross2D (intPt 1 (700, 802)) (intPt 1 (899, 181)) z := by
      rw [sec4T3_chars.2.1] at hz3; have h := hz3 ⟨0, by decide⟩
      rw [sec4T3_v, sec4T3_rot] at h; simpa [sec4T3Coords] using h
    rcases hzD with h | h
    · exact not_lt_of_ge hT (hD1_neg (fun ⟨j, hj⟩ ↦ by
        have hj' : j < 3 := hj; rw [cross2D_eq]
        interval_cases j <;> (simp only [sec4D1Coords, intPt_re, intPt_im]; norm_num)) z h)
    · exact not_lt_of_ge hT (hD2_neg (fun ⟨j, hj⟩ ↦ by
        have hj' : j < 3 := hj; rw [cross2D_eq]
        interval_cases j <;> (simp only [sec4D2Coords, intPt_re, intPt_im]; norm_num)) z h)

private theorem smax_mem_sec4R0_relInterior :
    intPt 1 (499, 621) ∈ polygonRelInterior sec4R0 := by
  rw [sec4R0_relInterior_eq.1]
  refine interior_maximal ((relInterior_subset_region sec4T2).trans
    (subset_union_right.trans subset_union_left)) (isOpen_relInterior sec4T2) ?_
  rw [sec4T2_chars.1]; rintro ⟨iv, hiv⟩; have hiv' : iv < 5 := hiv
  rw [sec4T2_v, sec4T2_rot, cross2D_eq]
  interval_cases iv <;> (simp only [sec4T2Coords, intPt_re, intPt_im]; norm_num)

private theorem sec4S_subset_sec4R0 : sec4S ⊆ polygonRegion sec4R0 := by
  intro x hx; simp only [sec4S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · simpa [sec4R0_v, sec4R0Coords] using vertex_mem_region sec4R0 ⟨0, by decide⟩
  · simpa [sec4R0_v, sec4R0Coords] using vertex_mem_region sec4R0 ⟨4, by decide⟩
  · simpa [sec4R0_v, sec4R0Coords] using vertex_mem_region sec4R0 ⟨2, by decide⟩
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
    intro a b c hc hsq; rw [dist_complex_eq_sqrt, Real.sqrt_le_left hc]
    simpa [intPt_re, intPt_im] using hsq
  let g (k : ℕ) (c : ℝ) := hle (sec4R0Coords k) (sec4R0Coords ((k + 1) % 7)) c
  linarith [g 0 661 (by norm_num) (by simp [sec4R0Coords]; norm_num),
    g 1 796 (by norm_num) (by simp [sec4R0Coords]; norm_num),
    g 2 797 (by norm_num) (by simp [sec4R0Coords]; norm_num),
    g 3 653 (by norm_num) (by simp [sec4R0Coords]; norm_num),
    g 4 656 (by norm_num) (by simp [sec4R0Coords]; norm_num),
    g 5 403 (by norm_num) (by simp [sec4R0Coords]; norm_num),
    g 6 665 (by norm_num) (by simp [sec4R0Coords]; norm_num)]

private theorem sec4_abs_sub_le_of_dist {z p₀ : ℂ} {r : ℝ} (hd : dist z p₀ ≤ r) :
    |z.re - p₀.re| ≤ r ∧ |z.im - p₀.im| ≤ r := by
  have hnorm : ‖z - p₀‖ ≤ r := by rwa [← dist_eq_norm]
  exact ⟨(by rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hnorm),
    (by rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hnorm)⟩

private theorem sec4_gateL_im {z p₀ : ℂ} (hx : z.re = 300)
    (hp₀ : p₀ ∈ polygonRegion sec4P) (hd : dist z p₀ ≤ 1 / 100) : 799 ≤ z.im := by
  by_contra hlt; push Not at hlt
  obtain ⟨hre, him⟩ := sec4_abs_sub_le_of_dist hd; rw [abs_le] at hre him
  have hU1 : ∀ y ∈ polygonRelInterior sec4B,
      0 < cross2D (intPt 1 (290, 21)) (intPt 1 (310, 11)) y := fun y hy ↦ by
    rw [sec4B_chars.1] at hy; have h := hy ⟨1, by decide⟩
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
  obtain ⟨hre, him⟩ := sec4_abs_sub_le_of_dist hd; rw [abs_le] at hre him
  have hU2 : ∀ y ∈ polygonRelInterior sec4B,
      0 < cross2D (intPt 1 (690, 1)) (intPt 1 (710, 12)) y := fun y hy ↦ by
    rw [sec4B_chars.1] at hy; have h := hy ⟨3, by decide⟩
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

private theorem sec4_four_point_perim_ge {m : ℕ} [NeZero m] (q : Polygon ℂ m)
    {w1 w2 w4 wX : ℂ} (hw1 : w1 ∈ q.boundary ℝ) (hw2 : w2 ∈ q.boundary ℝ)
    (hw4 : w4 ∈ q.boundary ℝ) (hwX : wX ∈ q.boundary ℝ)
    {c12 c14 c1X c24 c2X c4X B : ℝ}
    (hb_12 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → q.boundaryParam a = w1 → q.boundaryParam b = w2 →
      c12 ≤ polyArcLen q a b)
    (hb_21 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → q.boundaryParam a = w2 → q.boundaryParam b = w1 →
      c12 ≤ polyArcLen q a b)
    (hb_14 : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (q.boundaryParam a = w1 ∧ q.boundaryParam b = w4 ∨
       q.boundaryParam a = w4 ∧ q.boundaryParam b = w1) → c14 ≤ polyArcLen q a b)
    (hb_1X : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (q.boundaryParam a = w1 ∧ q.boundaryParam b = wX ∨
       q.boundaryParam a = wX ∧ q.boundaryParam b = w1) → c1X ≤ polyArcLen q a b)
    (hb_24 : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (q.boundaryParam a = w2 ∧ q.boundaryParam b = w4 ∨
       q.boundaryParam a = w4 ∧ q.boundaryParam b = w2) → c24 ≤ polyArcLen q a b)
    (hb_2X : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (q.boundaryParam a = w2 ∧ q.boundaryParam b = wX ∨
       q.boundaryParam a = wX ∧ q.boundaryParam b = w2) → c2X ≤ polyArcLen q a b)
    (hb_4X : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (q.boundaryParam a = w4 ∧ q.boundaryParam b = wX ∨
       q.boundaryParam a = wX ∧ q.boundaryParam b = w4) → c4X ≤ polyArcLen q a b)
    (h1 : B ≤ c12 + c24 + c4X + c1X) (h2 : B ≤ c12 + c2X + c4X + c14)
    (h3 : B ≤ c14 + c24 + c2X + c1X) : B ≤ polygonPerimeter q := by
  obtain ⟨t0, ht0_mem, ht0_eq⟩ := exists_param_in_zero_n q hw1
  obtain ⟨t2, ht2_mem, ht2_eq⟩ := exists_param_in_shift q ht0_mem hw2
  obtain ⟨t4, ht4_mem, ht4_eq⟩ := exists_param_in_shift q ht0_mem hw4
  obtain ⟨tX, htX_mem, htX_eq⟩ := exists_param_in_shift q ht0_mem hwX
  let ts : Fin 3 → ℝ := fun i ↦ match i with | 0 => t2 | 1 => t4 | 2 => tX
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
  have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have hne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hWrap : q.boundaryParam (t0 + (m : ℝ)) = w1 := by rw [q.periodic_boundaryParam, ht0_eq]
  have ha0 : 0 ≤ t0 := ht0_mem.1
  have hs0 := hts_mem (σ 0); have hs2 := hts_mem (σ 2)
  generalize σ 0 = i0 at hne01 hne02 h01 hs0 hperim_sum
  generalize σ 1 = i1 at hne01 hne12 h01 h12 hperim_sum
  generalize σ 2 = i2 at hne02 hne12 h12 hs2 hperim_sum
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
    (try contradiction) <;> dsimp only [ts] at h01 h12 hs0 hs2 hperim_sum
  · linarith [hb_12 t0 t2 ha0 hs0.1 ht0_eq ht2_eq,
      hb_24 t2 t4 (ha0.trans hs0.1) h01 (Or.inl ⟨ht2_eq, ht4_eq⟩),
      hb_4X t4 tX ((ha0.trans hs0.1).trans h01) h12 (Or.inl ⟨ht4_eq, htX_eq⟩),
      hb_1X tX (t0 + m) (((ha0.trans hs0.1).trans h01).trans h12) hs2.2
        (Or.inr ⟨htX_eq, hWrap⟩)]
  · linarith [hb_12 t0 t2 ha0 hs0.1 ht0_eq ht2_eq,
      hb_2X t2 tX (ha0.trans hs0.1) h01 (Or.inl ⟨ht2_eq, htX_eq⟩),
      hb_4X tX t4 ((ha0.trans hs0.1).trans h01) h12 (Or.inr ⟨htX_eq, ht4_eq⟩),
      hb_14 t4 (t0 + m) (((ha0.trans hs0.1).trans h01).trans h12) hs2.2
        (Or.inr ⟨ht4_eq, hWrap⟩)]
  · linarith [hb_14 t0 t4 ha0 hs0.1 (Or.inl ⟨ht0_eq, ht4_eq⟩),
      hb_24 t4 t2 (ha0.trans hs0.1) h01 (Or.inr ⟨ht4_eq, ht2_eq⟩),
      hb_2X t2 tX ((ha0.trans hs0.1).trans h01) h12 (Or.inl ⟨ht2_eq, htX_eq⟩),
      hb_1X tX (t0 + m) (((ha0.trans hs0.1).trans h01).trans h12) hs2.2
        (Or.inr ⟨htX_eq, hWrap⟩)]
  · linarith [hb_14 t0 t4 ha0 hs0.1 (Or.inl ⟨ht0_eq, ht4_eq⟩),
      hb_4X t4 tX (ha0.trans hs0.1) h01 (Or.inl ⟨ht4_eq, htX_eq⟩),
      hb_2X tX t2 ((ha0.trans hs0.1).trans h01) h12 (Or.inr ⟨htX_eq, ht2_eq⟩),
      hb_21 t2 (t0 + m) (((ha0.trans hs0.1).trans h01).trans h12) hs2.2 ht2_eq hWrap]
  · linarith [hb_1X t0 tX ha0 hs0.1 (Or.inl ⟨ht0_eq, htX_eq⟩),
      hb_2X tX t2 (ha0.trans hs0.1) h01 (Or.inr ⟨htX_eq, ht2_eq⟩),
      hb_24 t2 t4 ((ha0.trans hs0.1).trans h01) h12 (Or.inl ⟨ht2_eq, ht4_eq⟩),
      hb_14 t4 (t0 + m) (((ha0.trans hs0.1).trans h01).trans h12) hs2.2
        (Or.inr ⟨ht4_eq, hWrap⟩)]
  · linarith [hb_1X t0 tX ha0 hs0.1 (Or.inl ⟨ht0_eq, htX_eq⟩),
      hb_4X tX t4 (ha0.trans hs0.1) h01 (Or.inr ⟨htX_eq, ht4_eq⟩),
      hb_24 t4 t2 ((ha0.trans hs0.1).trans h01) h12 (Or.inr ⟨ht4_eq, ht2_eq⟩),
      hb_21 t2 (t0 + m) (((ha0.trans hs0.1).trans h01).trans h12) hs2.2 ht2_eq hWrap]

private theorem sec4_base_gate_bounds {m : ℕ} [NeZero m] (q : Polygon ℂ m)
    (hnearP : ∀ t : ℝ, ∃ p₀ ∈ polygonRegion sec4P, dist (q.boundaryParam t) p₀ ≤ 1 / 100)
    {w1 w2 w4 : ℂ}
    (hw1_box : w1.re ≤ 101 + 1 / 100 ∧ |w1.im - 171| ≤ 1 / 100)
    (hw2_box : 899 - 1 / 100 ≤ w2.re ∧ |w2.im - 181| ≤ 1 / 100)
    (hw4_box : |w4.re - 501| ≤ 1 / 100 ∧ w4.im ≤ 31 + 1 / 100) :
    (∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ((q.boundaryParam a).re ≤ 300 ∧ 300 ≤ (q.boundaryParam b).re ∨
       (q.boundaryParam b).re ≤ 300 ∧ 300 ≤ (q.boundaryParam a).re) →
      ∃ tL ∈ Icc a b, (q.boundaryParam tL).re = 300 ∧ 799 ≤ (q.boundaryParam tL).im) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ((q.boundaryParam a).re ≤ 700 ∧ 700 ≤ (q.boundaryParam b).re ∨
       (q.boundaryParam b).re ≤ 700 ∧ 700 ≤ (q.boundaryParam a).re) →
      ∃ tR ∈ Icc a b, (q.boundaryParam tR).re = 700 ∧ 800 ≤ (q.boundaryParam tR).im) ∧
    (∀ g : ℂ, g.re = 300 → 799 ≤ g.im → (658 : ℝ) ≤ dist w1 g) ∧
    (∀ g : ℂ, g.re = 700 → 800 ≤ g.im → (650 : ℝ) ≤ dist w2 g) ∧
    (∀ g : ℂ, g.re = 300 → 799 ≤ g.im → (793 : ℝ) ≤ dist w4 g) ∧
    (∀ g : ℂ, g.re = 700 → 800 ≤ g.im → (794 : ℝ) ≤ dist w4 g) ∧
    (∀ g1 g2 : ℂ, g1.re = 300 → g2.re = 700 → (400 : ℝ) ≤ dist g1 g2) := by
  have hcont_re : Continuous (fun t : ℝ ↦ (q.boundaryParam t).re) :=
    Complex.continuous_re.comp q.continuous_boundaryParam
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b _ hab hcr
    obtain ⟨tL, htL, hreL⟩ := exists_crossing_between hab hcont_re.continuousOn hcr
    obtain ⟨p₀, hp₀, hd⟩ := hnearP tL; exact ⟨tL, htL, hreL, sec4_gateL_im hreL hp₀ hd⟩
  · intro a b _ hab hcr
    obtain ⟨tR, htR, hreR⟩ := exists_crossing_between hab hcont_re.continuousOn hcr
    obtain ⟨p₀, hp₀, hd⟩ := hnearP tR; exact ⟨tR, htR, hreR, sec4_gateR_im hreR hp₀ hd⟩
  · intro g hgx hgy; have him := abs_le.mp hw1_box.2
    exact dist_ge_of_deltas (dx := 19899 / 100) (dy := 62799 / 100) (by norm_num) (by norm_num)
      (by norm_num) (by rw [abs_of_nonpos (by linarith [hw1_box.1])]; linarith [hw1_box.1])
      (by rw [abs_of_nonpos (by linarith)]; linarith) (by norm_num)
  · intro g hgx hgy; have him := abs_le.mp hw2_box.2
    exact dist_ge_of_deltas (dx := 19899 / 100) (dy := 61899 / 100) (by norm_num) (by norm_num)
      (by norm_num) (by rw [abs_of_nonneg (by linarith [hw2_box.1])]; linarith [hw2_box.1])
      (by rw [abs_of_nonpos (by linarith)]; linarith) (by norm_num)
  · intro g hgx hgy; have hre := abs_le.mp hw4_box.1
    exact dist_ge_of_deltas (dx := 20099 / 100) (dy := 76799 / 100) (by norm_num) (by norm_num)
      (by norm_num) (by rw [abs_of_nonneg (by linarith)]; linarith)
      (by rw [abs_of_nonpos (by linarith [hw4_box.2])]; linarith [hw4_box.2]) (by norm_num)
  · intro g hgx hgy; have hre := abs_le.mp hw4_box.1
    exact dist_ge_of_deltas (dx := 19899 / 100) (dy := 76899 / 100) (by norm_num) (by norm_num)
      (by norm_num) (by rw [abs_of_nonpos (by linarith)]; linarith)
      (by rw [abs_of_nonpos (by linarith [hw4_box.2])]; linarith [hw4_box.2]) (by norm_num)
  · intro g1 g2 h1 h2
    exact dist_ge_of_deltas (dx := 400) (dy := 0) (by norm_num) (by norm_num) (by norm_num)
      (by rw [abs_of_nonpos (by linarith)]; linarith) (abs_nonneg _) (by norm_num)

private theorem sec4_arc_crossing_1 {m : ℕ} [NeZero m] (q : Polygon ℂ m)
    {x0 : ℝ} {wx wy : ℂ} {c : ℝ}
    (hcross : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ((q.boundaryParam a).re ≤ x0 ∧ x0 ≤ (q.boundaryParam b).re ∨
       (q.boundaryParam b).re ≤ x0 ∧ x0 ≤ (q.boundaryParam a).re) →
      ∃ tg ∈ Icc a b, (q.boundaryParam tg).re = x0 ∧ (c ≤ (q.boundaryParam tg).im))
    {dx dy : ℝ}
    (hdx : ∀ g : ℂ, g.re = x0 → c ≤ g.im → dx ≤ dist wx g)
    (hdy : ∀ g : ℂ, g.re = x0 → c ≤ g.im → dy ≤ dist wy g)
    (hx_side : wx.re ≤ x0) (hy_side : x0 ≤ wy.re) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (q.boundaryParam a = wx ∧ q.boundaryParam b = wy ∨
       q.boundaryParam a = wy ∧ q.boundaryParam b = wx) → dx + dy ≤ polyArcLen q a b := by
  intro a b ha0 hab hcase
  rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨tg, htg, hxg, hyg⟩ := hcross a b ha0 hab
      (Or.inl ⟨by rw [ha]; exact hx_side, by rw [hb]; exact hy_side⟩)
    have h1 := dist_boundaryParam_le_polyArcLen q ha0 htg.1
    have h2 := dist_boundaryParam_le_polyArcLen q (ha0.trans htg.1) htg.2
    rw [ha] at h1; rw [hb] at h2
    linarith [polyArcLen_add q a tg b, hdx _ hxg hyg,
      dist_comm wy (q.boundaryParam tg) ▸ hdy _ hxg hyg]
  · obtain ⟨tg, htg, hxg, hyg⟩ := hcross a b ha0 hab
      (Or.inr ⟨by rw [hb]; exact hx_side, by rw [ha]; exact hy_side⟩)
    have h1 := dist_boundaryParam_le_polyArcLen q ha0 htg.1
    have h2 := dist_boundaryParam_le_polyArcLen q (ha0.trans htg.1) htg.2
    rw [ha] at h1; rw [hb] at h2
    linarith [polyArcLen_add q a tg b, hdy _ hxg hyg,
      dist_comm wx (q.boundaryParam tg) ▸ hdx _ hxg hyg]

private theorem sec4_arc_crossing_2 {m : ℕ} [NeZero m] (q : Polygon ℂ m)
    {wx wy : ℂ}
    (harc_L : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ((q.boundaryParam a).re ≤ 300 ∧ 300 ≤ (q.boundaryParam b).re ∨
       (q.boundaryParam b).re ≤ 300 ∧ 300 ≤ (q.boundaryParam a).re) →
      ∃ tL ∈ Icc a b, (q.boundaryParam tL).re = 300 ∧ 799 ≤ (q.boundaryParam tL).im)
    (harc_R : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ((q.boundaryParam a).re ≤ 700 ∧ 700 ≤ (q.boundaryParam b).re ∨
       (q.boundaryParam b).re ≤ 700 ∧ 700 ≤ (q.boundaryParam a).re) →
      ∃ tR ∈ Icc a b, (q.boundaryParam tR).re = 700 ∧ 800 ≤ (q.boundaryParam tR).im)
    {dx dy : ℝ}
    (hdx : ∀ g : ℂ, g.re = 300 → 799 ≤ g.im → dx ≤ dist wx g)
    (hdy : ∀ g : ℂ, g.re = 700 → 800 ≤ g.im → dy ≤ dist wy g)
    (hLR : ∀ g1 g2 : ℂ, g1.re = 300 → g2.re = 700 → (400 : ℝ) ≤ dist g1 g2)
    (hx_side : wx.re ≤ 300) (hy_side : 700 ≤ wy.re) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (q.boundaryParam a = wx ∧ q.boundaryParam b = wy ∨
       q.boundaryParam a = wy ∧ q.boundaryParam b = wx) → dx + 400 + dy ≤ polyArcLen q a b := by
  intro a b ha0 hab hcase
  rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨tL, htL, hxL, hyL⟩ := harc_L a b ha0 hab
      (Or.inl ⟨by rw [ha]; exact hx_side, by rw [hb]; linarith⟩)
    obtain ⟨tR, htR, hxR, hyR⟩ := harc_R tL b (ha0.trans htL.1) htL.2
      (Or.inl ⟨by linarith, by rw [hb]; exact hy_side⟩)
    have h1 := dist_boundaryParam_le_polyArcLen q ha0 htL.1
    have h2 := dist_boundaryParam_le_polyArcLen q (ha0.trans htL.1) htR.1
    have h3 := dist_boundaryParam_le_polyArcLen q ((ha0.trans htL.1).trans htR.1) htR.2
    rw [ha] at h1; rw [hb] at h3
    linarith [polyArcLen_add q a tL tR, polyArcLen_add q a tR b, hdx _ hxL hyL,
      hLR _ _ hxL hxR, dist_comm wy (q.boundaryParam tR) ▸ hdy _ hxR hyR]
  · obtain ⟨tR, htR, hxR, hyR⟩ := harc_R a b ha0 hab
      (Or.inr ⟨by rw [hb]; linarith, by rw [ha]; exact hy_side⟩)
    obtain ⟨tL, htL, hxL, hyL⟩ := harc_L tR b (ha0.trans htR.1) htR.2
      (Or.inr ⟨by rw [hb]; exact hx_side, by linarith⟩)
    have h1 := dist_boundaryParam_le_polyArcLen q ha0 htR.1
    have h2 := dist_boundaryParam_le_polyArcLen q (ha0.trans htR.1) htL.1
    have h3 := dist_boundaryParam_le_polyArcLen q ((ha0.trans htR.1).trans htL.1) htL.2
    rw [ha] at h1; rw [hb] at h3
    linarith [polyArcLen_add q a tR tL, polyArcLen_add q a tL b, hdy _ hxR hyR,
      dist_comm (q.boundaryParam tL) (q.boundaryParam tR) ▸ hLR _ _ hxL hxR,
      dist_comm wx (q.boundaryParam tL) ▸ hdx _ hxL hyL]

private theorem sec4_not_weakRegion_of_not_B {m : ℕ} {R : Polygon ℂ m}
    (hR_sub : weakRegion R ⊆ polygonRegion sec4P) {v : ℂ}
    (hv : v ∉ polygonRegion sec4B) : v ∉ weakRegion R := fun hm ↦ hv <| by
  rw [sec4P_relInterior_eq.2] at hR_sub
  exact closure_minimal (sdiff_subset.trans (relInterior_subset_region _))
    (isClosed_region sec4B) (hR_sub hm)

private theorem sec4_box_of_near_or_seg {w p v : ℂ}
    (hcase : dist w p ≤ 1 / 100 ∨ w ∈ affineSegment ℝ p v) :
    (min p.re v.re - 1 / 100 ≤ w.re ∧ w.re ≤ max p.re v.re + 1 / 100) ∧
    (min p.im v.im - 1 / 100 ≤ w.im ∧ w.im ≤ max p.im v.im + 1 / 100) := by
  rcases hcase with hd | ⟨t, ht, rfl⟩
  · obtain ⟨hre, him⟩ := sec4_abs_sub_le_of_dist hd; rw [abs_le] at hre him
    exact ⟨⟨by linarith [min_le_left p.re v.re], by linarith [le_max_left p.re v.re]⟩,
      ⟨by linarith [min_le_left p.im v.im], by linarith [le_max_left p.im v.im]⟩⟩
  · rw [show (AffineMap.lineMap p v t).re = (1 - t) * p.re + t * v.re by
        rw [AffineMap.lineMap_apply_module]; simp,
      show (AffineMap.lineMap p v t).im = (1 - t) * p.im + t * v.im by
        rw [AffineMap.lineMap_apply_module]; simp]
    have h1 : (1 - t) * p.re + t * v.re ∈ Icc (min p.re v.re) (max p.re v.re) :=
      ⟨by nlinarith [ht.1, ht.2, min_le_left p.re v.re, min_le_right p.re v.re],
       by nlinarith [ht.1, ht.2, le_max_left p.re v.re, le_max_right p.re v.re]⟩
    have h2 : (1 - t) * p.im + t * v.im ∈ Icc (min p.im v.im) (max p.im v.im) :=
      ⟨by nlinarith [ht.1, ht.2, min_le_left p.im v.im, min_le_right p.im v.im],
       by nlinarith [ht.1, ht.2, le_max_left p.im v.im, le_max_right p.im v.im]⟩
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

private theorem sec4_perturbation_setup {m : ℕ} [NeZero m] {R : Polygon ℂ m}
    (hws : IsWeaklySimple R) (hS_sub : sec4S ⊆ weakRegion R)
    (hR_sub : weakRegion R ⊆ polygonRegion sec4P)
    (extraIn : List ℂ) (hexIn : ∀ u ∈ extraIn, u ∈ weakRelInterior R)
    (extraOut : List ℂ) (hexOut : ∀ v ∈ extraOut, v ∉ weakRegion R) :
    ∃ (q : Polygon ℂ m), q.IsSimple ℝ ∧
      |polygonPerimeter q - polygonPerimeter R| ≤ 1 ∧
      (∀ s ∈ R.boundary ℝ, ∃ w ∈ q.boundary ℝ, dist w s ≤ 1 / 100) ∧
      (∀ u ∈ extraIn, ∀ v ∈ extraOut, ∃ w ∈ q.boundary ℝ, w ∈ affineSegment ℝ u v) ∧
      ∃ w1 ∈ q.boundary ℝ, ∃ w2 ∈ q.boundary ℝ, ∃ w4 ∈ q.boundary ℝ,
        (w1.re ≤ 101 + 1 / 100 ∧ |w1.im - 171| ≤ 1 / 100) ∧
        (899 - 1 / 100 ≤ w2.re ∧ |w2.im - 181| ≤ 1 / 100) ∧
        (|w4.re - 501| ≤ 1 / 100 ∧ w4.im ≤ 31 + 1 / 100) ∧
        (∀ a b : ℝ, 0 ≤ a → a ≤ b →
          ((q.boundaryParam a).re ≤ 300 ∧ 300 ≤ (q.boundaryParam b).re ∨
           (q.boundaryParam b).re ≤ 300 ∧ 300 ≤ (q.boundaryParam a).re) →
          ∃ tL ∈ Icc a b, (q.boundaryParam tL).re = 300 ∧ 799 ≤ (q.boundaryParam tL).im) ∧
        (∀ a b : ℝ, 0 ≤ a → a ≤ b →
          ((q.boundaryParam a).re ≤ 700 ∧ 700 ≤ (q.boundaryParam b).re ∨
           (q.boundaryParam b).re ≤ 700 ∧ 700 ≤ (q.boundaryParam a).re) →
          ∃ tR ∈ Icc a b, (q.boundaryParam tR).re = 700 ∧ 800 ≤ (q.boundaryParam tR).im) ∧
        (∀ g : ℂ, g.re = 300 → 799 ≤ g.im → (658 : ℝ) ≤ dist w1 g) ∧
        (∀ g : ℂ, g.re = 700 → 800 ≤ g.im → (650 : ℝ) ≤ dist w2 g) ∧
        (∀ g : ℂ, g.re = 300 → 799 ≤ g.im → (793 : ℝ) ≤ dist w4 g) ∧
        (∀ g : ℂ, g.re = 700 → 800 ≤ g.im → (794 : ℝ) ≤ dist w4 g) ∧
        (∀ g1 g2 : ℂ, g1.re = 300 → g2.re = 700 → (400 : ℝ) ≤ dist g1 g2) := by
  classical
  set s1 : ℂ := intPt 1 (101, 171); set s2 : ℂ := intPt 1 (899, 181)
  set s4 : ℂ := intPt 1 (501, 31)
  set v1 : ℂ := intPt 1 (0, 171); set v2 : ℂ := intPt 1 (1000, 181)
  set v4 : ℂ := intPt 1 (501, -10)
  have hv1 : v1 ∉ weakRegion R := sec4_not_weakRegion_of_not_B hR_sub fun h ↦ by
    rw [sec4B_chars.2.1] at h; have he := h ⟨7, by decide⟩
    rw [sec4B_v, sec4B_rot, cross2D_eq] at he; simp [v1, sec4BCoords] at he; linarith
  have hv2 : v2 ∉ weakRegion R := sec4_not_weakRegion_of_not_B hR_sub fun h ↦ by
    rw [sec4B_chars.2.1] at h; have he := h ⟨5, by decide⟩
    rw [sec4B_v, sec4B_rot, cross2D_eq] at he; simp [v2, sec4BCoords] at he; linarith
  have hv4 : v4 ∉ weakRegion R := sec4_not_weakRegion_of_not_B hR_sub fun h ↦ by
    rw [sec4B_chars.2.1] at h; have he := h ⟨2, by decide⟩
    rw [sec4B_v, sec4B_rot, cross2D_eq] at he; simp [v4, sec4BCoords] at he; linarith
  let inBase : List ℂ := [s1, s2, s4].filter (fun x ↦ decide (x ∈ weakRelInterior R))
  set ε : ℝ := min (1 / 100) (1 / (2 * ((m : ℝ) + 1)))
  have hεpos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε100 : ε ≤ 1 / 100 := min_le_left _ _
  have h2mε : 2 * (m : ℝ) * ε ≤ 1 := by
    have hpos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
    calc
      2 * (m : ℝ) * ε ≤ 2 * (m : ℝ) * (1 / (2 * ((m : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (2 * (m : ℝ)) / (2 * ((m : ℝ) + 1)) := by ring
      _ ≤ 1 := by rw [div_le_one hpos]; linarith
  obtain ⟨q, hq, _, hperim_diff, hq_near_R, hR_near_q, hqIn, hqOut⟩ :=
    exists_perturbation_for_weaklySimple hws (inBase ++ extraIn) ([v1, v2, v4] ++ extraOut)
      (by intro u hu; simp only [List.mem_append, inBase, List.mem_filter,
            decide_eq_true_eq] at hu
          rcases hu with ⟨_, h⟩ | hu <;> [exact h; exact hexIn u hu])
      (by intro v hv; simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hv
          rcases hv with (rfl | rfl | rfl) | hv <;> first | exact hv1 | exact hv2 | exact hv4 |
            exact hexOut v hv)
      hεpos
  have hJC := isJordanCurve_boundary ⟨m, q, hq⟩
  have hget_w : ∀ (s v : ℂ), s ∈ sec4S → s = s1 ∨ s = s2 ∨ s = s4 → v ∈ [v1, v2, v4] →
      ∃ w ∈ q.boundary ℝ, dist w s ≤ 1 / 100 ∨ w ∈ affineSegment ℝ s v := by
    intro s v hs htag hv
    rcases mem_weakRegion_iff.mp (hS_sub hs) with hbd | hint
    · obtain ⟨w, hw, hd⟩ := hR_near_q s hbd; exact ⟨w, hw, Or.inl (hd.trans hε100)⟩
    · have hs_in : s ∈ inBase ++ extraIn := List.mem_append_left _ <| by
        simp only [inBase, List.mem_filter, decide_eq_true_eq]
        refine ⟨?_, hint⟩; rcases htag with rfl | rfl | rfl <;> simp
      obtain ⟨w, hw_seg, hw_bd⟩ := segment_inter_nonempty_of_mem_jordanInside_of_mem_jordanOutside
        hJC (hqIn s hs_in) (hqOut v (List.mem_append_left _ hv))
      exact ⟨w, hw_bd, Or.inr hw_seg⟩
  obtain ⟨w1, hw1_bd, hw1_case⟩ := hget_w s1 v1 (by simp [sec4S, s1]) (Or.inl rfl) (by simp)
  obtain ⟨w2, hw2_bd, hw2_case⟩ :=
    hget_w s2 v2 (by simp [sec4S, s2]) (Or.inr (Or.inl rfl)) (by simp)
  obtain ⟨w4, hw4_bd, hw4_case⟩ :=
    hget_w s4 v4 (by simp [sec4S, s4]) (Or.inr (Or.inr rfl)) (by simp)
  have hw1_box : w1.re ≤ 101 + 1 / 100 ∧ |w1.im - 171| ≤ 1 / 100 := by
    have hb := sec4_box_of_near_or_seg hw1_case; simp only [s1, v1, intPt_re, intPt_im] at hb
    norm_num at hb
    exact ⟨by linarith [hb.1.2], abs_le.mpr ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩
  have hw2_box : 899 - 1 / 100 ≤ w2.re ∧ |w2.im - 181| ≤ 1 / 100 := by
    have hb := sec4_box_of_near_or_seg hw2_case; simp only [s2, v2, intPt_re, intPt_im] at hb
    norm_num at hb
    exact ⟨by linarith [hb.1.1], abs_le.mpr ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩
  have hw4_box : |w4.re - 501| ≤ 1 / 100 ∧ w4.im ≤ 31 + 1 / 100 := by
    have hb := sec4_box_of_near_or_seg hw4_case; simp only [s4, v4, intPt_re, intPt_im] at hb
    norm_num at hb
    exact ⟨abs_le.mpr ⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩, by linarith [hb.2.2]⟩
  have hnearP : ∀ t : ℝ, ∃ p₀ ∈ polygonRegion sec4P, dist (q.boundaryParam t) p₀ ≤ 1 / 100 := by
    intro t; obtain ⟨p₀, hp₀_R, hd⟩ := hq_near_R _ (q.boundaryParam_mem_boundary t)
    exact ⟨p₀, hR_sub (mem_weakRegion_iff.mpr (Or.inl hp₀_R)), hd.trans hε100⟩
  have hseg : ∀ u ∈ extraIn, ∀ v ∈ extraOut, ∃ w ∈ q.boundary ℝ, w ∈ affineSegment ℝ u v := by
    intro u hu v hv
    obtain ⟨w, hw_seg, hw_bd⟩ := segment_inter_nonempty_of_mem_jordanInside_of_mem_jordanOutside
      hJC (hqIn u (List.mem_append_right _ hu)) (hqOut v (List.mem_append_right _ hv))
    exact ⟨w, hw_bd, hw_seg⟩
  refine ⟨q, hq, hperim_diff.trans h2mε,
    fun s hs ↦ by obtain ⟨w, hw, hd⟩ := hR_near_q s hs; exact ⟨w, hw, hd.trans hε100⟩,
    hseg, w1, hw1_bd, w2, hw2_bd, w4, hw4_bd, hw1_box, hw2_box, hw4_box,
    sec4_base_gate_bounds q hnearP hw1_box hw2_box hw4_box⟩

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
      set smax : ℂ := intPt 1 (499, 621)
      obtain ⟨q, _, hperim_diff, hR_near_q, _, w1, hw1_bd, w2, hw2_bd, w4, hw4_bd,
          hw1_box, hw2_box, hw4_box, harc_L, harc_R, hd_w1_gL, hd_w2_gR, hd_w4_gL,
          hd_w4_gR, hd_gL_gR⟩ :=
        sec4_perturbation_setup hws hS_sub hR_sub [] (by simp) [] (by simp)
      obtain ⟨wmax, hwmax_bd, hwmax_d⟩ := hR_near_q smax hsmax_bd
      obtain ⟨hwmax_re, hwmax_im⟩ := sec4_abs_sub_le_of_dist hwmax_d
      simp only [smax, intPt_re, intPt_im] at hwmax_re hwmax_im
      have hre := abs_le.mp hwmax_re; have him := abs_le.mp hwmax_im
      norm_num at hre him
      have hd_wm_gL : ∀ g : ℂ, g.re = 300 → 799 ≤ g.im → (266 : ℝ) ≤ dist wmax g := fun g hgx hgy ↦
        dist_ge_of_deltas (dx := 19899 / 100) (dy := 17799 / 100) (by norm_num) (by norm_num)
          (by norm_num) (by rw [abs_of_nonneg (by linarith)]; linarith)
          (by rw [abs_of_nonpos (by linarith)]; linarith) (by norm_num)
      have hd_wm_gR : ∀ g : ℂ, g.re = 700 → 800 ≤ g.im → (269 : ℝ) ≤ dist wmax g := fun g hgx hgy ↦
        dist_ge_of_deltas (dx := 20099 / 100) (dy := 17899 / 100) (by norm_num) (by norm_num)
          (by norm_num) (by rw [abs_of_nonpos (by linarith)]; linarith)
          (by rw [abs_of_nonpos (by linarith)]; linarith) (by norm_num)
      have hd_w4_wm : (589 : ℝ) ≤ dist w4 wmax :=
        dist_ge_of_deltas (dx := 0) (dy := 58998 / 100) (by norm_num) (by norm_num) (by norm_num)
          (abs_nonneg _) (by rw [abs_of_nonpos (by linarith [hw4_box.2])]; linarith [hw4_box.2])
          (by norm_num)
      have h4re := abs_le.mp hw4_box.1
      have h12 := sec4_arc_crossing_2 q harc_L harc_R hd_w1_gL hd_w2_gR hd_gL_gR
        (by linarith [hw1_box.1]) (by linarith [hw2_box.1])
      have hb_14 := sec4_arc_crossing_1 q harc_L hd_w1_gL hd_w4_gL
        (by linarith [hw1_box.1]) (by linarith)
      have hb_1m := sec4_arc_crossing_1 q harc_L hd_w1_gL hd_wm_gL
        (by linarith [hw1_box.1]) (by linarith)
      have hb_24 := sec4_arc_crossing_1 q harc_R hd_w4_gR hd_w2_gR
        (by linarith) (by linarith [hw2_box.1])
      have hb_2m := sec4_arc_crossing_1 q harc_R hd_wm_gR hd_w2_gR
        (by linarith) (by linarith [hw2_box.1])
      have hperim_q_ge : (4665 : ℝ) ≤ polygonPerimeter q :=
        sec4_four_point_perim_ge q hw1_bd hw2_bd hw4_bd hwmax_bd
          (c12 := 658 + 400 + 650) (c14 := 658 + 793) (c1X := 658 + 266)
          (c24 := 794 + 650) (c2X := 269 + 650) (c4X := 589)
          (fun a b ha0 hab ha hb ↦ h12 a b ha0 hab (Or.inl ⟨ha, hb⟩))
          (fun a b ha0 hab ha hb ↦ h12 a b ha0 hab (Or.inr ⟨ha, hb⟩))
          hb_14 hb_1m (fun a b ha0 hab h ↦ hb_24 a b ha0 hab h.symm)
          (fun a b ha0 hab h ↦ hb_2m a b ha0 hab h.symm)
          (fun a b ha0 hab h ↦ by
            have hd := dist_boundaryParam_le_polyArcLen q ha0 hab
            rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb] at hd; rw [ha, hb, dist_comm] at hd]
            · linarith
            · linarith)
          (by norm_num) (by norm_num) (by norm_num)
      linarith [(abs_le.mp hperim_diff).2, sec4R0_perimeter_le]
    refine ⟨hstrict, fun hrh ↦ ?_⟩
    have hmin := (isRelativeHullPoints_iff.mp hrh).2.2.2 sec4R0.numVertices sec4R0.toPolygon
      hR0_ws (by rw [hR0_reg]; exact sec4S_subset_sec4R0)
      (by rw [hR0_reg]; exact sec4R0_subset_relInterior_P.trans (relInterior_subset_region _))
    linarith

private theorem sec4_direct_arc_le {m : ℕ} [NeZero m] (q : Polygon ℂ m) {wx wy : ℂ} {c : ℝ}
    (hc : c ≤ dist wx wy) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (q.boundaryParam a = wx ∧ q.boundaryParam b = wy ∨
       q.boundaryParam a = wy ∧ q.boundaryParam b = wx) → c ≤ polyArcLen q a b := by
  intro a b ha0 hab h
  have hd := dist_boundaryParam_le_polyArcLen q ha0 hab
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb] at hd; rw [ha, hb, dist_comm] at hd] <;>
    linarith

private theorem openSegment_inter_weakRelInterior_nonempty {m : ℕ} [NeZero m] {R : Polygon ℂ m}
    (hws : IsWeaklySimple R) {z : ℂ} (hz : z ∈ weakRelInterior R) {p : ℂ} (hp : p ≠ z) :
    (openSegment ℝ z p ∩ weakRelInterior R).Nonempty := by
  have : Fact (0 < (m : ℝ)) := ⟨Nat.cast_pos.mpr (Nat.pos_of_neZero m)⟩
  obtain ⟨hz_not, δ, hδpos, hall⟩ := mem_weakRelInterior_iff.mp hz
  have hcomp : IsCompact (R.boundary ℝ) := by
    rw [← R.range_boundaryParamCircle]; exact isCompact_range R.continuous_boundaryParamCircle
  obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn
    ⟨R ⟨0, Nat.pos_of_neZero m⟩, R.apply_mem_boundary ℝ _⟩
    (continuous_id.dist (continuous_const (y := z))).continuousOn
  have hr : 0 < dist x₀ z := dist_pos.mpr fun hxz ↦ hz_not (hxz ▸ hx₀)
  set ε : ℝ := min δ (dist x₀ z / 4)
  have hεpos : 0 < ε := lt_min hδpos (by positivity)
  obtain ⟨q, hq, hpq⟩ := (isWeaklySimple_iff.mp hws).2 ε hεpos
  have hopen := (isJordanCurve_boundary ⟨m, q, hq⟩).isOpen_jordanInside
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨r', hr', hball⟩ := hopen z (hall q hq fun i ↦ (hpq i).trans (min_le_left _ _))
  have hd : 0 < dist p z := dist_pos.mpr hp
  set t : ℝ := min (1 / 2) (min (dist x₀ z / 4) (r' / 2) / dist p z)
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos (lt_min (by positivity) (by positivity)) hd)
  set w : ℂ := AffineMap.lineMap z p t
  have hw_open : w ∈ openSegment ℝ z p :=
    ⟨1 - t, t, by linarith [min_le_left (1 / 2 : ℝ) (min (dist x₀ z / 4) (r' / 2) / dist p z)],
      ht0, by ring, by simp [w, AffineMap.lineMap_apply_module]⟩
  have hw_dist : dist w z ≤ min (dist x₀ z / 4) (r' / 2) := by
    rw [dist_eq_norm, show w - z = t • (p - z) by
      dsimp [w]; rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul,
        Complex.ofReal_sub, Complex.ofReal_one]; ring,
      norm_smul, Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
    exact (le_div_iff₀ hd).mp (min_le_right _ _)
  have hw_bd_dist : ∀ x ∈ R.boundary ℝ, ε < dist x w := fun x hx ↦ by
    have hxz : dist x₀ z ≤ dist x z := hmin hx
    linarith [hw_dist.trans (min_le_left _ _), dist_triangle x w z,
      min_le_right (α := ℝ) δ (dist x₀ z / 4)]
  have hw_not : w ∉ R.boundary ℝ := fun hmem ↦ by
    have hlt := hw_bd_dist w hmem; rw [dist_self] at hlt; linarith
  exact ⟨w, hw_open, mem_weakRelInterior_of_perturbation hq hw_not hεpos hw_bd_dist hpq
    (hball (Metric.mem_ball.mpr (by linarith [hw_dist.trans (min_le_right _ _)])))⟩

private theorem openSegment_inter_boundary_nonempty {m : ℕ} [NeZero m] {R : Polygon ℂ m}
    (hws : IsWeaklySimple R) {a b : ℂ} (ha : a ∈ weakRelInterior R) (hb : b ∉ weakRegion R) :
    (openSegment ℝ a b ∩ R.boundary ℝ).Nonempty := by
  have : Fact (0 < (m : ℝ)) := ⟨Nat.cast_pos.mpr (Nat.pos_of_neZero m)⟩
  have ha_not : a ∉ R.boundary ℝ := (mem_weakRelInterior_iff.mp ha).1
  have hb_not : b ∉ R.boundary ℝ := fun h ↦ hb (mem_weakRegion_iff.mpr (Or.inl h))
  by_contra hnone
  have hdisj : ∀ p ∈ affineSegment ℝ a b, p ∉ R.boundary ℝ := by
    rintro p ⟨t, ht, rfl⟩ hbd
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact ha_not (by simpa using hbd)
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact hb_not (by simpa using hbd)
      · exact hnone ⟨AffineMap.lineMap a b t, ⟨1 - t, t, by linarith, ht0, by ring,
          by simp [AffineMap.lineMap_apply_module]⟩, hbd⟩
  have hseg_comp : IsCompact (affineSegment ℝ a b) := by
    rw [show affineSegment ℝ a b = (fun t : ℝ ↦ (1 - t) • a + t • b) '' Icc 0 1 from by
      ext x; simp [affineSegment, AffineMap.lineMap_apply_module]]
    exact isCompact_Icc.image (by fun_prop)
  have hbd_comp : IsCompact (R.boundary ℝ) := by
    rw [← R.range_boundaryParamCircle]; exact isCompact_range R.continuous_boundaryParamCircle
  obtain ⟨⟨p₀, x₀⟩, hpx₀, hmin⟩ := (hseg_comp.prod hbd_comp).exists_isMinOn
    ⟨(a, R ⟨0, Nat.pos_of_neZero m⟩),
      ⟨0, ⟨le_rfl, zero_le_one⟩, AffineMap.lineMap_apply_zero _ _⟩, R.apply_mem_boundary ℝ _⟩
    (Continuous.dist continuous_fst continuous_snd).continuousOn
  have hdpos : 0 < dist p₀ x₀ := dist_pos.mpr fun heq ↦ hdisj p₀ hpx₀.1 (heq ▸ hpx₀.2)
  obtain ⟨q, hq, _, _, hq_near_R, _, hqIn, hqOut⟩ :=
    exists_perturbation_for_weaklySimple hws [a] [b]
      (fun u hu ↦ by simp only [List.mem_singleton] at hu; rwa [hu])
      (fun v hv ↦ by simp only [List.mem_singleton] at hv; rwa [hv]) (half_pos hdpos)
  obtain ⟨w, hw_seg, hw_bd⟩ := segment_inter_nonempty_of_mem_jordanInside_of_mem_jordanOutside
    (isJordanCurve_boundary ⟨m, q, hq⟩) (hqIn a (by simp)) (hqOut b (by simp))
  obtain ⟨x, hx_bd, hwx⟩ := hq_near_R w hw_bd
  have hle : dist p₀ x₀ ≤ dist w x := hmin (Set.mk_mem_prod hw_seg hx_bd)
  linarith

private theorem sec4_notMem_top_vertices {m : ℕ} (R : Polygon ℂ m)
    (hws : IsWeaklySimple R) (hS_sub : sec4S ⊆ weakRegion R)
    (hR_sub : weakRegion R ⊆ polygonRegion sec4P)
    (hperim : polygonPerimeter R ≤ polygonPerimeter sec4R0.toPolygon) :
    intPt 1 (911, 821) ∉ weakRegion R ∧ intPt 1 (71, 831) ∉ weakRegion R := by
  classical
  have : NeZero m := ⟨by have := (isWeaklySimple_iff.mp hws).1; omega⟩
  have hR0_le := sec4R0_perimeter_le
  constructor
  · intro hpTopR
    set pTR : ℂ := intPt 1 (911, 821); set vTR : ℂ := intPt 1 (950, 860)
    have hvTR : vTR ∉ weakRegion R := sec4_not_weakRegion_of_not_B hR_sub fun h ↦ by
      rw [sec4B_chars.2.1] at h; have he := h ⟨5, by decide⟩
      rw [sec4B_v, sec4B_rot, cross2D_eq] at he; simp [vTR, sec4BCoords] at he; linarith
    let exIn : List ℂ := [pTR].filter (fun x ↦ decide (x ∈ weakRelInterior R))
    obtain ⟨q, _, hperim_diff, hR_near_q, hseg, w1, hw1_bd, w2, hw2_bd, w4, hw4_bd,
        hw1_box, hw2_box, hw4_box, harc_L, harc_R, hd_w1_gL, hd_w2_gR,
        hd_w4_gL, hd_w4_gR, hd_gL_gR⟩ :=
      sec4_perturbation_setup hws hS_sub hR_sub exIn
        (fun u hu ↦ by simp only [exIn, List.mem_filter, decide_eq_true_eq] at hu; exact hu.2)
        [vTR] (fun v hv ↦ by simp only [List.mem_singleton] at hv; rwa [hv])
    obtain ⟨wTR, hwTR_bd, hwTR_case⟩ : ∃ w ∈ q.boundary ℝ,
        dist w pTR ≤ 1 / 100 ∨ w ∈ affineSegment ℝ pTR vTR := by
      rcases mem_weakRegion_iff.mp hpTopR with hbd | hint
      · obtain ⟨w, hw, hd⟩ := hR_near_q pTR hbd; exact ⟨w, hw, Or.inl hd⟩
      · obtain ⟨w, hw, hseg'⟩ := hseg pTR (by simp [exIn, hint]) vTR (by simp)
        exact ⟨w, hw, Or.inr hseg'⟩
    have hwTR_box : 911 - 1 / 100 ≤ wTR.re ∧ 821 - 1 / 100 ≤ wTR.im := by
      have hb := sec4_box_of_near_or_seg hwTR_case; simp only [pTR, vTR, intPt_re, intPt_im] at hb
      norm_num at hb; exact ⟨by linarith [hb.1.1], by linarith [hb.2.1]⟩
    have hd_wTR_gR : ∀ g : ℂ, g.re = 700 → 800 ≤ g.im → (210 : ℝ) ≤ dist wTR g := fun g hgx _ ↦
      dist_ge_of_deltas (dx := 21099 / 100) (dy := 0) (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_of_nonneg (by linarith [hwTR_box.1])]; linarith [hwTR_box.1])
        (abs_nonneg _) (by norm_num)
    have hd_w2_wTR : (639 : ℝ) ≤ dist w2 wTR := by
      have him := abs_le.mp hw2_box.2
      exact dist_ge_of_deltas (dx := 0) (dy := 63998 / 100) (by norm_num) (by norm_num)
        (by norm_num) (abs_nonneg _)
        (by rw [abs_of_nonpos (by linarith [hwTR_box.2])]; linarith [hwTR_box.2]) (by norm_num)
    have h4re := abs_le.mp hw4_box.1
    have h12 := sec4_arc_crossing_2 q harc_L harc_R hd_w1_gL hd_w2_gR hd_gL_gR
      (by linarith [hw1_box.1]) (by linarith [hw2_box.1])
    have h1TR := sec4_arc_crossing_2 q harc_L harc_R hd_w1_gL hd_wTR_gR hd_gL_gR
      (by linarith [hw1_box.1]) (by linarith [hwTR_box.1])
    have hb_14 := sec4_arc_crossing_1 q harc_L hd_w1_gL hd_w4_gL
      (by linarith [hw1_box.1]) (by linarith)
    have hb_24 := sec4_arc_crossing_1 q harc_R hd_w4_gR hd_w2_gR
      (by linarith) (by linarith [hw2_box.1])
    have hb_4TR := sec4_arc_crossing_1 q harc_R hd_w4_gR hd_wTR_gR
      (by linarith) (by linarith [hwTR_box.1])
    linarith [(abs_le.mp hperim_diff).2, sec4_four_point_perim_ge q hw1_bd hw2_bd hw4_bd hwTR_bd
      (B := 4802) (c12 := 658 + 400 + 650) (c14 := 658 + 793) (c1X := 658 + 400 + 210)
      (c24 := 794 + 650) (c2X := 639) (c4X := 794 + 210)
      (fun a b ha0 hab ha hb ↦ h12 a b ha0 hab (Or.inl ⟨ha, hb⟩))
      (fun a b ha0 hab ha hb ↦ h12 a b ha0 hab (Or.inr ⟨ha, hb⟩))
      hb_14 h1TR (fun a b ha0 hab h ↦ hb_24 a b ha0 hab h.symm)
      (sec4_direct_arc_le q hd_w2_wTR) hb_4TR (by norm_num) (by norm_num) (by norm_num)]
  · intro hpTopL
    set pTL : ℂ := intPt 1 (71, 831); set vTL : ℂ := intPt 1 (30, 870)
    have hvTL : vTL ∉ weakRegion R := sec4_not_weakRegion_of_not_B hR_sub fun h ↦ by
      rw [sec4B_chars.2.1] at h; have he := h ⟨7, by decide⟩
      rw [sec4B_v, sec4B_rot, cross2D_eq] at he; simp [vTL, sec4BCoords] at he; linarith
    let exIn : List ℂ := [pTL].filter (fun x ↦ decide (x ∈ weakRelInterior R))
    obtain ⟨q, _, hperim_diff, hR_near_q, hseg, w1, hw1_bd, w2, hw2_bd, w4, hw4_bd,
        hw1_box, hw2_box, hw4_box, harc_L, harc_R, hd_w1_gL, hd_w2_gR,
        hd_w4_gL, hd_w4_gR, hd_gL_gR⟩ :=
      sec4_perturbation_setup hws hS_sub hR_sub exIn
        (fun u hu ↦ by simp only [exIn, List.mem_filter, decide_eq_true_eq] at hu; exact hu.2)
        [vTL] (fun v hv ↦ by simp only [List.mem_singleton] at hv; rwa [hv])
    obtain ⟨wTL, hwTL_bd, hwTL_case⟩ : ∃ w ∈ q.boundary ℝ,
        dist w pTL ≤ 1 / 100 ∨ w ∈ affineSegment ℝ pTL vTL := by
      rcases mem_weakRegion_iff.mp hpTopL with hbd | hint
      · obtain ⟨w, hw, hd⟩ := hR_near_q pTL hbd; exact ⟨w, hw, Or.inl hd⟩
      · obtain ⟨w, hw, hseg'⟩ := hseg pTL (by simp [exIn, hint]) vTL (by simp)
        exact ⟨w, hw, Or.inr hseg'⟩
    have hwTL_box : wTL.re ≤ 71 + 1 / 100 ∧ 831 - 1 / 100 ≤ wTL.im := by
      have hb := sec4_box_of_near_or_seg hwTL_case; simp only [pTL, vTL, intPt_re, intPt_im] at hb
      norm_num at hb; exact ⟨by linarith [hb.1.2], by linarith [hb.2.1]⟩
    have hd_wTL_gL : ∀ g : ℂ, g.re = 300 → 799 ≤ g.im → (228 : ℝ) ≤ dist wTL g := fun g hgx _ ↦
      dist_ge_of_deltas (dx := 22899 / 100) (dy := 0) (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_of_nonpos (by linarith [hwTL_box.1])]; linarith [hwTL_box.1])
        (abs_nonneg _) (by norm_num)
    have hd_w1_wTL : (659 : ℝ) ≤ dist w1 wTL := by
      have him := abs_le.mp hw1_box.2
      exact dist_ge_of_deltas (dx := 0) (dy := 65998 / 100) (by norm_num) (by norm_num)
        (by norm_num) (abs_nonneg _)
        (by rw [abs_of_nonpos (by linarith [hwTL_box.2])]; linarith [hwTL_box.2]) (by norm_num)
    have h4re := abs_le.mp hw4_box.1
    have h12 := sec4_arc_crossing_2 q harc_L harc_R hd_w1_gL hd_w2_gR hd_gL_gR
      (by linarith [hw1_box.1]) (by linarith [hw2_box.1])
    have h2TL := sec4_arc_crossing_2 q harc_L harc_R hd_wTL_gL hd_w2_gR hd_gL_gR
      (by linarith [hwTL_box.1]) (by linarith [hw2_box.1])
    have hb_14 := sec4_arc_crossing_1 q harc_L hd_w1_gL hd_w4_gL
      (by linarith [hw1_box.1]) (by linarith)
    have hb_24 := sec4_arc_crossing_1 q harc_R hd_w4_gR hd_w2_gR
      (by linarith) (by linarith [hw2_box.1])
    have hb_4TL := sec4_arc_crossing_1 q harc_L hd_wTL_gL hd_w4_gL
      (by linarith [hwTL_box.1]) (by linarith)
    linarith [(abs_le.mp hperim_diff).2, sec4_four_point_perim_ge q hw1_bd hw2_bd hw4_bd hwTL_bd
      (B := 4832) (c12 := 658 + 400 + 650) (c14 := 658 + 793) (c1X := 659)
      (c24 := 794 + 650) (c2X := 228 + 400 + 650) (c4X := 228 + 793)
      (fun a b ha0 hab ha hb ↦ h12 a b ha0 hab (Or.inl ⟨ha, hb⟩))
      (fun a b ha0 hab ha hb ↦ h12 a b ha0 hab (Or.inr ⟨ha, hb⟩))
      hb_14 (sec4_direct_arc_le q hd_w1_wTL) (fun a b ha0 hab h ↦ hb_24 a b ha0 hab h.symm)
      (fun a b ha0 hab h ↦ h2TL a b ha0 hab h.symm) (fun a b ha0 hab h ↦ hb_4TL a b ha0 hab h.symm)
      (by norm_num) (by norm_num) (by norm_num)]

/-- **Refutation 4B (`main.tex:551-553`):** for **every** valid weakly simple competitor `R`
with `polygonPerimeter R ≤ polygonPerimeter sec4R0.toPolygon` (non-vacuously inhabited by `sec4R0`
itself, and in particular satisfied by **every** `R` satisfying `IsRelativeHullPoints sec4S sec4P
R`), the unique maximum-`y` point `s_max = (499, 621)` lies strictly in `weakRelInterior R`.
Consequently, for **every** vertex `p` of `sec4P` with `s_max.im < p.im`, the open segment
`openSegment ℝ s_max p` enters `weakRelInterior R` (so it cannot lie in `sec4P \ weakRegion R`),
and for both upper outer vertices of `sec4P` (`(911, 821)` and `(71, 831)`) the open segment
intersects `R.boundary ℝ`. -/
theorem refute_sec4_slit_segment_in_complement :
    (IsWeaklySimple sec4R0.toPolygon ∧
      sec4S ⊆ weakRegion sec4R0.toPolygon ∧
      weakRegion sec4R0.toPolygon ⊆ polygonRegion sec4P) ∧
    (∀ (m : ℕ) (R : Polygon ℂ m),
      IsWeaklySimple R →
      sec4S ⊆ weakRegion R →
      weakRegion R ⊆ polygonRegion sec4P →
      polygonPerimeter R ≤ polygonPerimeter sec4R0.toPolygon →
      intPt 1 (499, 621) ∈ weakRelInterior R ∧
      (∀ p ∈ polygonVertices sec4P.toPolygon, (intPt 1 (499, 621)).im < p.im →
        ¬ (openSegment ℝ (intPt 1 (499, 621)) p ⊆
          polygonRegion sec4P \ weakRegion R) ∧
        (openSegment ℝ (intPt 1 (499, 621)) p ∩ weakRelInterior R).Nonempty) ∧
      (openSegment ℝ (intPt 1 (499, 621)) (intPt 1 (911, 821)) ∩ R.boundary ℝ).Nonempty ∧
      (openSegment ℝ (intPt 1 (499, 621)) (intPt 1 (71, 831)) ∩ R.boundary ℝ).Nonempty) ∧
    (∀ (m : ℕ) (R : Polygon ℂ m),
      IsRelativeHullPoints sec4S sec4P R →
      intPt 1 (499, 621) ∈ weakRelInterior R ∧
      (∀ p ∈ polygonVertices sec4P.toPolygon, (intPt 1 (499, 621)).im < p.im →
        ¬ (openSegment ℝ (intPt 1 (499, 621)) p ⊆
          polygonRegion sec4P \ weakRegion R) ∧
        (openSegment ℝ (intPt 1 (499, 621)) p ∩ weakRelInterior R).Nonempty) ∧
      (openSegment ℝ (intPt 1 (499, 621)) (intPt 1 (911, 821)) ∩ R.boundary ℝ).Nonempty ∧
      (openSegment ℝ (intPt 1 (499, 621)) (intPt 1 (71, 831)) ∩ R.boundary ℝ).Nonempty) := by
  have hR0_ws : IsWeaklySimple sec4R0.toPolygon := isWeaklySimple_of_isSimple sec4R0.isSimple
  have hR0_reg : weakRegion sec4R0.toPolygon = polygonRegion sec4R0 := by
    have : NeZero sec4R0.numVertices := sec4R0.neZero
    rw [polygonRegion_eq]; exact weakRegion_eq_filledHull_of_isSimple sec4R0.isSimple
  have hR0_feas : IsWeaklySimple sec4R0.toPolygon ∧
      sec4S ⊆ weakRegion sec4R0.toPolygon ∧
      weakRegion sec4R0.toPolygon ⊆ polygonRegion sec4P :=
    ⟨hR0_ws, by rw [hR0_reg]; exact sec4S_subset_sec4R0,
      by rw [hR0_reg]; exact sec4R0_subset_relInterior_P.trans (relInterior_subset_region _)⟩
  have hbound : ∀ (m : ℕ) (R : Polygon ℂ m),
      IsWeaklySimple R → sec4S ⊆ weakRegion R → weakRegion R ⊆ polygonRegion sec4P →
      polygonPerimeter R ≤ polygonPerimeter sec4R0.toPolygon →
      intPt 1 (499, 621) ∈ weakRelInterior R ∧
      (∀ p ∈ polygonVertices sec4P.toPolygon, (intPt 1 (499, 621)).im < p.im →
        ¬ (openSegment ℝ (intPt 1 (499, 621)) p ⊆ polygonRegion sec4P \ weakRegion R) ∧
        (openSegment ℝ (intPt 1 (499, 621)) p ∩ weakRelInterior R).Nonempty) ∧
      (openSegment ℝ (intPt 1 (499, 621)) (intPt 1 (911, 821)) ∩ R.boundary ℝ).Nonempty ∧
      (openSegment ℝ (intPt 1 (499, 621)) (intPt 1 (71, 831)) ∩ R.boundary ℝ).Nonempty := by
    intro m R hws hS_sub hR_sub hperim
    have : NeZero m := ⟨by have := (isWeaklySimple_iff.mp hws).1; omega⟩
    have hsmax_not_bd : intPt 1 (499, 621) ∉ R.boundary ℝ := fun hbd ↦ by
      linarith [(refute_sec4_maxY_on_relativeHull.2.2.2.2.2 m R hws hS_sub hR_sub hbd).1]
    have hsmax_int : intPt 1 (499, 621) ∈ weakRelInterior R :=
      (mem_weakRegion_iff.mp (hS_sub (by simp [sec4S]))).resolve_left hsmax_not_bd
    have hnot_top := sec4_notMem_top_vertices R hws hS_sub hR_sub hperim
    refine ⟨hsmax_int, fun p _ hp_im ↦ ?_,
      openSegment_inter_boundary_nonempty hws hsmax_int hnot_top.1,
      openSegment_inter_boundary_nonempty hws hsmax_int hnot_top.2⟩
    have hp_ne : p ≠ intPt 1 (499, 621) := fun h ↦ by rw [h] at hp_im; exact lt_irrefl _ hp_im
    obtain ⟨w, hw_seg, hw_int⟩ := openSegment_inter_weakRelInterior_nonempty hws hsmax_int hp_ne
    exact ⟨fun hsub ↦ (hsub hw_seg).2 (mem_weakRegion_iff.mpr (Or.inr hw_int)),
      ⟨w, hw_seg, hw_int⟩⟩
  refine ⟨hR0_feas, hbound, fun m R hrh ↦ ?_⟩
  obtain ⟨hws, hS_sub, hR_sub, hmin⟩ := isRelativeHullPoints_iff.mp hrh
  exact hbound m R hws hS_sub hR_sub (hmin sec4R0.numVertices sec4R0.toPolygon
    hR0_feas.1 hR0_feas.2.1 hR0_feas.2.2)

end Papers.arxiv_2411_10043
