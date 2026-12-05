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

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3 Counterexample 3B: Zero Bridges vs. `Q ⊆ CH(P)` (`arXiv:2411.10043`)

This module formalizes an unconditional, general-position counterexample refuting the bridge-count
characterization claimed in Section 3 of Chhabra and Inkulu (`arXiv:2411.10043`,
`main.tex`, line 358): *"In case (ii), there are no bridges on
`bd(CH(P ∪ Q))`; this signifies `Q` belongs to a pocket of `P`, that is, `Q` is contained in
`CH(P)`."*

## Main definitions

- `sec3bP`, `sec3bQ`: 4-vertex chevron and 6-vertex toothed polygon in strict general position with
  `IsAlongside sec3bP sec3bQ` and `sec3bP ⊆ interior (CH(sec3bQ))`.

## Main results

- `refute_sec3_zero_bridges_implies_Q_subset_CH_P`: disproof of `main.tex:358`.
-/

public section

namespace Papers.arxiv_2411_10043

open Set

/-! ### Part 2: Refutation 3B (`main.tex:358`) — zero bridges does not imply `Q ⊆ CH(P)` -/

/-- Vertices of the 4-vertex chevron `sec3bP` (`D = 1`). -/
@[expose]
def sec3bPCoords : ℕ → ℤ × ℤ
  | 0 => (-5, 11) | 1 => (4, -1) | 2 => (1, 10) | _ => (8, 22)

/-- Vertices of `CH(sec3bP)`. -/
@[expose]
def sec3bPHullCoords : ℕ → ℤ × ℤ
  | 0 => (-5, 11) | 1 => (4, -1) | _ => (8, 22)

/-- Vertices of the pocket triangle of `sec3bP`. -/
@[expose]
def sec3bPPocketCoords : ℕ → ℤ × ℤ
  | 0 => (4, -1) | 1 => (8, 22) | _ => (1, 10)

/-- Vertices of the 6-vertex toothed polygon `sec3bQ` enclosing `sec3bP` in `CH(sec3bQ)`. -/
@[expose]
def sec3bQCoords : ℕ → ℤ × ℤ
  | 0 => (-30, -20) | 1 => (40, -21) | 2 => (11, 40)
  | 3 => (10, 12) | 4 => (3, 9) | _ => (6, -2)

/-- Vertices of `CH(sec3bQ)`. -/
@[expose]
def sec3bQHullCoords : ℕ → ℤ × ℤ
  | 0 => (-30, -20) | 1 => (40, -21) | _ => (11, 40)

/-- Convex triangle `Q₁` of `sec3bQ`. -/
@[expose]
def sec3bQ1Coords : ℕ → ℤ × ℤ
  | 0 => (-30, -20) | 1 => (40, -21) | _ => (6, -2)

/-- Convex quad `Q₂` of `sec3bQ`. -/
@[expose]
def sec3bQ2Coords : ℕ → ℤ × ℤ
  | 0 => (6, -2) | 1 => (40, -21) | 2 => (10, 12) | _ => (3, 9)

/-- Convex triangle `Q₃` of `sec3bQ`. -/
@[expose]
def sec3bQ3Coords : ℕ → ℤ × ℤ
  | 0 => (10, 12) | 1 => (40, -21) | _ => (11, 40)

/-- Combined 10-point vertex array `V(sec3bP) ∪ V(sec3bQ)` for general-position verification. -/
@[expose]
def sec3bAllVerts (i : Fin 10) : ℤ × ℤ :=
  if i.val < 4 then sec3bPCoords i.val else sec3bQCoords (i.val - 4)

/-- 4-vertex simple chevron `P` for Refutation 3B. -/
noncomputable def sec3bP : PlanarSimplePolygon :=
  ⟨4, intPolygon 1 (fun i : Fin 4 ↦ sec3bPCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Convex hull triangle `CH(sec3bP)`. -/
noncomputable def sec3bPHull : PlanarSimplePolygon :=
  ⟨3, intPolygon 1 (fun i : Fin 3 ↦ sec3bPHullCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Pocket triangle of `sec3bP`. -/
noncomputable def sec3bPPocket : PlanarSimplePolygon :=
  ⟨3, intPolygon 1 (fun i : Fin 3 ↦ sec3bPPocketCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- 6-vertex toothed simple polygon `Q` for Refutation 3B whose tooth `(3, 9)` enters
`interior (CH(sec3bP))` while `sec3bP ⊆ interior (CH(sec3bQ))`. -/
noncomputable def sec3bQ : PlanarSimplePolygon :=
  ⟨6, intPolygon 1 (fun i : Fin 6 ↦ sec3bQCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Convex hull triangle `CH(sec3bQ)`. -/
noncomputable def sec3bQHull : PlanarSimplePolygon :=
  ⟨3, intPolygon 1 (fun i : Fin 3 ↦ sec3bQHullCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

private noncomputable def sec3bQ1 : PlanarSimplePolygon :=
  ⟨3, intPolygon 1 (fun i : Fin 3 ↦ sec3bQ1Coords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

private noncomputable def sec3bQ2 : PlanarSimplePolygon :=
  ⟨4, intPolygon 1 (fun i : Fin 4 ↦ sec3bQ2Coords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

private noncomputable def sec3bQ3 : PlanarSimplePolygon :=
  ⟨3, intPolygon 1 (fun i : Fin 3 ↦ sec3bQ3Coords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

private theorem sec3bP_v (i : Fin sec3bP.numVertices) :
    sec3bP.toPolygon i = intPt 1 (sec3bPCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 4 ↦ sec3bPCoords k.val) i

private theorem sec3bP_rot (i : Fin sec3bP.numVertices) :
    sec3bP.toPolygon (finRotate sec3bP.numVertices i) =
      intPt 1 (sec3bPCoords ((i.val + 1) % 4)) := by
  rw [sec3bP_v, finRotate_val_of_eq (n := sec3bP.numVertices) (m := 4) rfl]

private theorem sec3bPHull_v (i : Fin sec3bPHull.numVertices) :
    sec3bPHull.toPolygon i = intPt 1 (sec3bPHullCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 3 ↦ sec3bPHullCoords k.val) i

private theorem sec3bPHull_rot (i : Fin sec3bPHull.numVertices) :
    sec3bPHull.toPolygon (finRotate sec3bPHull.numVertices i) =
      intPt 1 (sec3bPHullCoords ((i.val + 1) % 3)) := by
  rw [sec3bPHull_v, finRotate_val_of_eq (n := sec3bPHull.numVertices) (m := 3) rfl]

private theorem sec3bPPocket_v (i : Fin sec3bPPocket.numVertices) :
    sec3bPPocket.toPolygon i = intPt 1 (sec3bPPocketCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 3 ↦ sec3bPPocketCoords k.val) i

private theorem sec3bPPocket_rot (i : Fin sec3bPPocket.numVertices) :
    sec3bPPocket.toPolygon (finRotate sec3bPPocket.numVertices i) =
      intPt 1 (sec3bPPocketCoords ((i.val + 1) % 3)) := by
  rw [sec3bPPocket_v, finRotate_val_of_eq (n := sec3bPPocket.numVertices) (m := 3) rfl]

private theorem sec3bQ_v (i : Fin sec3bQ.numVertices) :
    sec3bQ.toPolygon i = intPt 1 (sec3bQCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 6 ↦ sec3bQCoords k.val) i

private theorem sec3bQ_rot (i : Fin sec3bQ.numVertices) :
    sec3bQ.toPolygon (finRotate sec3bQ.numVertices i) =
      intPt 1 (sec3bQCoords ((i.val + 1) % 6)) := by
  rw [sec3bQ_v, finRotate_val_of_eq (n := sec3bQ.numVertices) (m := 6) rfl]

private theorem sec3bQHull_v (i : Fin sec3bQHull.numVertices) :
    sec3bQHull.toPolygon i = intPt 1 (sec3bQHullCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 3 ↦ sec3bQHullCoords k.val) i

private theorem sec3bQHull_rot (i : Fin sec3bQHull.numVertices) :
    sec3bQHull.toPolygon (finRotate sec3bQHull.numVertices i) =
      intPt 1 (sec3bQHullCoords ((i.val + 1) % 3)) := by
  rw [sec3bQHull_v, finRotate_val_of_eq (n := sec3bQHull.numVertices) (m := 3) rfl]

private theorem sec3bQ1_v (i : Fin sec3bQ1.numVertices) :
    sec3bQ1.toPolygon i = intPt 1 (sec3bQ1Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 3 ↦ sec3bQ1Coords k.val) i

private theorem sec3bQ1_rot (i : Fin sec3bQ1.numVertices) :
    sec3bQ1.toPolygon (finRotate sec3bQ1.numVertices i) =
      intPt 1 (sec3bQ1Coords ((i.val + 1) % 3)) := by
  rw [sec3bQ1_v, finRotate_val_of_eq (n := sec3bQ1.numVertices) (m := 3) rfl]

private theorem sec3bQ2_v (i : Fin sec3bQ2.numVertices) :
    sec3bQ2.toPolygon i = intPt 1 (sec3bQ2Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 4 ↦ sec3bQ2Coords k.val) i

private theorem sec3bQ2_rot (i : Fin sec3bQ2.numVertices) :
    sec3bQ2.toPolygon (finRotate sec3bQ2.numVertices i) =
      intPt 1 (sec3bQ2Coords ((i.val + 1) % 4)) := by
  rw [sec3bQ2_v, finRotate_val_of_eq (n := sec3bQ2.numVertices) (m := 4) rfl]

private theorem sec3bQ3_v (i : Fin sec3bQ3.numVertices) :
    sec3bQ3.toPolygon i = intPt 1 (sec3bQ3Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 3 ↦ sec3bQ3Coords k.val) i

private theorem sec3bQ3_rot (i : Fin sec3bQ3.numVertices) :
    sec3bQ3.toPolygon (finRotate sec3bQ3.numVertices i) =
      intPt 1 (sec3bQ3Coords ((i.val + 1) % 3)) := by
  rw [sec3bQ3_v, finRotate_val_of_eq (n := sec3bQ3.numVertices) (m := 3) rfl]

private theorem sec3bPHull_chars :
    polygonRelInterior sec3bPHull = {z : ℂ | ∀ i : Fin sec3bPHull.numVertices,
      0 < cross2D (sec3bPHull.toPolygon i)
        (sec3bPHull.toPolygon (finRotate sec3bPHull.numVertices i)) z} ∧
    polygonRegion sec3bPHull = {z : ℂ | ∀ i : Fin sec3bPHull.numVertices,
      0 ≤ cross2D (sec3bPHull.toPolygon i)
        (sec3bPHull.toPolygon (finRotate sec3bPHull.numVertices i)) z} ∧
    polygonRegion sec3bPHull = convexHull ℝ (polygonVertices sec3bPHull.toPolygon) :=
  convexPolygon_relInterior_and_region sec3bPHull (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 3 ↦ sec3bPHullCoords k.val)
      (by norm_num) (by decide))

private theorem sec3bPPocket_chars :
    polygonRelInterior sec3bPPocket = {z : ℂ | ∀ i : Fin sec3bPPocket.numVertices,
      0 < cross2D (sec3bPPocket.toPolygon i)
        (sec3bPPocket.toPolygon (finRotate sec3bPPocket.numVertices i)) z} ∧
    polygonRegion sec3bPPocket = {z : ℂ | ∀ i : Fin sec3bPPocket.numVertices,
      0 ≤ cross2D (sec3bPPocket.toPolygon i)
        (sec3bPPocket.toPolygon (finRotate sec3bPPocket.numVertices i)) z} ∧
    polygonRegion sec3bPPocket = convexHull ℝ (polygonVertices sec3bPPocket.toPolygon) :=
  convexPolygon_relInterior_and_region sec3bPPocket (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 3 ↦ sec3bPPocketCoords k.val)
      (by norm_num) (by decide))

private theorem sec3bQHull_chars :
    polygonRelInterior sec3bQHull = {z : ℂ | ∀ i : Fin sec3bQHull.numVertices,
      0 < cross2D (sec3bQHull.toPolygon i)
        (sec3bQHull.toPolygon (finRotate sec3bQHull.numVertices i)) z} ∧
    polygonRegion sec3bQHull = {z : ℂ | ∀ i : Fin sec3bQHull.numVertices,
      0 ≤ cross2D (sec3bQHull.toPolygon i)
        (sec3bQHull.toPolygon (finRotate sec3bQHull.numVertices i)) z} ∧
    polygonRegion sec3bQHull = convexHull ℝ (polygonVertices sec3bQHull.toPolygon) :=
  convexPolygon_relInterior_and_region sec3bQHull (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 3 ↦ sec3bQHullCoords k.val)
      (by norm_num) (by decide))

private theorem sec3bQ1_chars :
    polygonRelInterior sec3bQ1 = {z : ℂ | ∀ i : Fin sec3bQ1.numVertices,
      0 < cross2D (sec3bQ1.toPolygon i)
        (sec3bQ1.toPolygon (finRotate sec3bQ1.numVertices i)) z} ∧
    polygonRegion sec3bQ1 = {z : ℂ | ∀ i : Fin sec3bQ1.numVertices,
      0 ≤ cross2D (sec3bQ1.toPolygon i)
        (sec3bQ1.toPolygon (finRotate sec3bQ1.numVertices i)) z} ∧
    polygonRegion sec3bQ1 = convexHull ℝ (polygonVertices sec3bQ1.toPolygon) :=
  convexPolygon_relInterior_and_region sec3bQ1 (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 3 ↦ sec3bQ1Coords k.val)
      (by norm_num) (by decide))

private theorem sec3bQ2_chars :
    polygonRelInterior sec3bQ2 = {z : ℂ | ∀ i : Fin sec3bQ2.numVertices,
      0 < cross2D (sec3bQ2.toPolygon i)
        (sec3bQ2.toPolygon (finRotate sec3bQ2.numVertices i)) z} ∧
    polygonRegion sec3bQ2 = {z : ℂ | ∀ i : Fin sec3bQ2.numVertices,
      0 ≤ cross2D (sec3bQ2.toPolygon i)
        (sec3bQ2.toPolygon (finRotate sec3bQ2.numVertices i)) z} ∧
    polygonRegion sec3bQ2 = convexHull ℝ (polygonVertices sec3bQ2.toPolygon) :=
  convexPolygon_relInterior_and_region sec3bQ2 (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 4 ↦ sec3bQ2Coords k.val)
      (by norm_num) (by decide))

private theorem sec3bQ3_chars :
    polygonRelInterior sec3bQ3 = {z : ℂ | ∀ i : Fin sec3bQ3.numVertices,
      0 < cross2D (sec3bQ3.toPolygon i)
        (sec3bQ3.toPolygon (finRotate sec3bQ3.numVertices i)) z} ∧
    polygonRegion sec3bQ3 = {z : ℂ | ∀ i : Fin sec3bQ3.numVertices,
      0 ≤ cross2D (sec3bQ3.toPolygon i)
        (sec3bQ3.toPolygon (finRotate sec3bQ3.numVertices i)) z} ∧
    polygonRegion sec3bQ3 = convexHull ℝ (polygonVertices sec3bQ3.toPolygon) :=
  convexPolygon_relInterior_and_region sec3bQ3 (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 3 ↦ sec3bQ3Coords k.val)
      (by norm_num) (by decide))

private theorem sec3bQ_region_eq :
    polygonRelInterior sec3bQ =
      interior (polygonRegion sec3bQ1 ∪ polygonRegion sec3bQ2 ∪ polygonRegion sec3bQ3) ∧
    polygonRegion sec3bQ =
      polygonRegion sec3bQ1 ∪ polygonRegion sec3bQ2 ∪ polygonRegion sec3bQ3 := by
  have h1 := sec3bQ1_chars; have h2 := sec3bQ2_chars; have h3 := sec3bQ3_chars
  have hi1 := convex_interior_frontier_closure h1.1 h1.2.1
  have hi2 := convex_interior_frontier_closure h2.1 h2.2.1
  have hi3 := convex_interior_frontier_closure h3.1 h3.2.1
  set K := polygonRegion sec3bQ1 ∪ polygonRegion sec3bQ2 ∪ polygonRegion sec3bQ3
  have hw_dn : (⟨0, -1⟩ : ℂ) ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
  have hw_rt : (⟨1, 0⟩ : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  have hw_lt : (⟨-1, 0⟩ : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  apply union3_relInterior_and_region hi1.2.2.1 hi2.2.2.1 hi3.2.2.1
  · rw [Set.disjoint_right]
    intro z hzQ
    rw [Polygon.mem_boundary_iff] at hzQ
    obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hzQ; have hiv' : iv < 6 := hiv
    rw [Polygon.edgePath, sec3bQ_v, sec3bQ_rot, AffineMap.lineMap_apply_module]
    interval_cases iv
    · refine notMem_interior_of_escape_dir hw_dn fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨0, by decide⟩
        rw [sec3bQ1_v, sec3bQ1_rot, cross2D_eq] at he
        simp [sec3bQCoords, sec3bQ1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨0, by decide⟩
        rw [sec3bQ2_v, sec3bQ2_rot, cross2D_eq] at he
        simp [sec3bQCoords, sec3bQ2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨0, by decide⟩
        rw [sec3bQ3_v, sec3bQ3_rot, cross2D_eq] at he
        simp [sec3bQCoords, sec3bQ3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_rt fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3bQ1_v, sec3bQ1_rot, cross2D_eq] at he
        simp [sec3bQCoords, sec3bQ1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3bQ2_v, sec3bQ2_rot, cross2D_eq] at he
        simp [sec3bQCoords, sec3bQ2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3bQ3_v, sec3bQ3_rot, cross2D_eq] at he
        simp [sec3bQCoords, sec3bQ3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_lt fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3bQ1_v, sec3bQ1_rot, cross2D_eq] at he
        simp [sec3bQCoords, sec3bQ1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3bQ2_v, sec3bQ2_rot, cross2D_eq] at he
        simp [sec3bQCoords, sec3bQ2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3bQ3_v, sec3bQ3_rot, cross2D_eq] at he
        simp [sec3bQCoords, sec3bQ3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_lt fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3bQ1_v, sec3bQ1_rot, cross2D_eq] at he
        simp [sec3bQCoords, sec3bQ1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3bQ2_v, sec3bQ2_rot, cross2D_eq] at he
        simp [sec3bQCoords, sec3bQ2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3bQ3_v, sec3bQ3_rot, cross2D_eq] at he
        simp [sec3bQCoords, sec3bQ3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_lt fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3bQ1_v, sec3bQ1_rot, cross2D_eq] at he
        simp [sec3bQCoords, sec3bQ1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨3, by decide⟩
        rw [sec3bQ2_v, sec3bQ2_rot, cross2D_eq] at he
        simp [sec3bQCoords, sec3bQ2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3bQ3_v, sec3bQ3_rot, cross2D_eq] at he
        simp [sec3bQCoords, sec3bQ3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_lt fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3bQ1_v, sec3bQ1_rot, cross2D_eq] at he
        simp [sec3bQCoords, sec3bQ1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨3, by decide⟩
        rw [sec3bQ2_v, sec3bQ2_rot, cross2D_eq] at he
        simp [sec3bQCoords, sec3bQ2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3bQ3_v, sec3bQ3_rot, cross2D_eq] at he
        simp [sec3bQCoords, sec3bQ3Coords] at he; linarith [ht.1, ht.2]
  · intro x hx
    have hfr := frontier_interior_union3_subset
      (polygonRegion sec3bQ1) (polygonRegion sec3bQ2) (polygonRegion sec3bQ3) hx
    rw [hi1.2.1, hi2.2.1, hi3.2.1] at hfr
    have hxNotInt : x ∉ interior K := by
      have hx2 := hx.2; rwa [interior_interior] at hx2
    have hdiag1 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap (intPt 1 (40, -21)) (intPt 1 (6, -2)) t ∉ interior K →
        AffineMap.lineMap (intPt 1 (40, -21)) (intPt 1 (6, -2)) t ∈
          sec3bQ.toPolygon.boundary ℝ := by
      intro t ht hnot
      by_cases ht0 : t = 0
      · subst ht0; simp only [AffineMap.lineMap_apply_zero]
        have h := sec3bQ.toPolygon.apply_mem_boundary ℝ ⟨1, by decide⟩
        rw [sec3bQ_v] at h; simpa [sec3bQCoords] using h
      · by_cases ht1 : t = 1
        · subst ht1; simp only [AffineMap.lineMap_apply_one]
          have h := sec3bQ.toPolygon.apply_mem_boundary ℝ ⟨5, by decide⟩
          rw [sec3bQ_v] at h; simpa [sec3bQCoords] using h
        · exfalso; apply hnot
          have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have htlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
          refine interior_mono subset_union_left (mem_interior_union_of_shared_edge h1.2.1 h2.2.1
            (iA := ⟨1, by decide⟩) (iB := ⟨0, by decide⟩)
            (by rw [sec3bQ1_v, sec3bQ2_rot]; simp [sec3bQ1Coords, sec3bQ2Coords])
            (by rw [sec3bQ1_rot, sec3bQ2_v]; simp [sec3bQ1Coords, sec3bQ2Coords]) ?_ ?_)
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 3 := hiv
            rw [sec3bQ1_v, sec3bQ1_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv
            · simp [sec3bQ1Coords]; linarith
            · exact absurd (Fin.ext rfl) hne
            · simp [sec3bQ1Coords]; linarith
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 4 := hiv
            rw [sec3bQ2_v, sec3bQ2_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv
            · exact absurd (Fin.ext rfl) hne
            · simp [sec3bQ2Coords]; linarith
            · simp [sec3bQ2Coords]; linarith
            · simp [sec3bQ2Coords]; linarith
    have hdiag2 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap (intPt 1 (40, -21)) (intPt 1 (10, 12)) t ∉ interior K →
        AffineMap.lineMap (intPt 1 (40, -21)) (intPt 1 (10, 12)) t ∈
          sec3bQ.toPolygon.boundary ℝ := by
      intro t ht hnot
      by_cases ht0 : t = 0
      · subst ht0; simp only [AffineMap.lineMap_apply_zero]
        have h := sec3bQ.toPolygon.apply_mem_boundary ℝ ⟨1, by decide⟩
        rw [sec3bQ_v] at h; simpa [sec3bQCoords] using h
      · by_cases ht1 : t = 1
        · subst ht1; simp only [AffineMap.lineMap_apply_one]
          have h := sec3bQ.toPolygon.apply_mem_boundary ℝ ⟨3, by decide⟩
          rw [sec3bQ_v] at h; simpa [sec3bQCoords] using h
        · exfalso; apply hnot
          have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have htlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
          have hsub : polygonRegion sec3bQ2 ∪ polygonRegion sec3bQ3 ⊆ K :=
            union_subset (subset_union_right.trans subset_union_left) subset_union_right
          refine interior_mono hsub (mem_interior_union_of_shared_edge h2.2.1 h3.2.1
            (iA := ⟨1, by decide⟩) (iB := ⟨0, by decide⟩)
            (by rw [sec3bQ2_v, sec3bQ3_rot]; simp [sec3bQ2Coords, sec3bQ3Coords])
            (by rw [sec3bQ2_rot, sec3bQ3_v]; simp [sec3bQ2Coords, sec3bQ3Coords]) ?_ ?_)
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 4 := hiv
            rw [sec3bQ2_v, sec3bQ2_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv
            · simp [sec3bQ2Coords]; linarith
            · exact absurd (Fin.ext rfl) hne
            · simp [sec3bQ2Coords]; linarith
            · simp [sec3bQ2Coords]; linarith
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 3 := hiv
            rw [sec3bQ3_v, sec3bQ3_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv
            · exact absurd (Fin.ext rfl) hne
            · simp [sec3bQ3Coords]; linarith
            · simp [sec3bQ3Coords]; linarith
    rcases hfr with (hx1 | hx2) | hx3
    · rw [Polygon.mem_boundary_iff] at hx1
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx1; have hiv' : iv < 3 := hiv
      rw [Polygon.edgePath, sec3bQ1_v, sec3bQ1_rot] at hxNotInt ⊢
      interval_cases iv
      · exact edge_eq_boundary_mem (i := ⟨0, by decide⟩)
          (by rw [sec3bQ_v]; simp [sec3bQCoords, sec3bQ1Coords])
          (by rw [sec3bQ_rot]; simp [sec3bQCoords, sec3bQ1Coords]) ht
      · simp only [sec3bQ1Coords] at hxNotInt ⊢; exact hdiag1 ht hxNotInt
      · exact edge_eq_boundary_mem (i := ⟨5, by decide⟩)
          (by rw [sec3bQ_v]; simp [sec3bQCoords, sec3bQ1Coords])
          (by rw [sec3bQ_rot]; simp [sec3bQCoords, sec3bQ1Coords]) ht
    · rw [Polygon.mem_boundary_iff] at hx2
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx2; have hiv' : iv < 4 := hiv
      rw [Polygon.edgePath, sec3bQ2_v, sec3bQ2_rot] at hxNotInt ⊢
      interval_cases iv
      · simp only [sec3bQ2Coords] at hxNotInt ⊢
        rw [← AffineMap.lineMap_apply_one_sub] at hxNotInt ⊢
        exact hdiag1 ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩ hxNotInt
      · simp only [sec3bQ2Coords] at hxNotInt ⊢; exact hdiag2 ht hxNotInt
      · exact edge_eq_boundary_mem (i := ⟨3, by decide⟩)
          (by rw [sec3bQ_v]; simp [sec3bQCoords, sec3bQ2Coords])
          (by rw [sec3bQ_rot]; simp [sec3bQCoords, sec3bQ2Coords]) ht
      · exact edge_eq_boundary_mem (i := ⟨4, by decide⟩)
          (by rw [sec3bQ_v]; simp [sec3bQCoords, sec3bQ2Coords])
          (by rw [sec3bQ_rot]; simp [sec3bQCoords, sec3bQ2Coords]) ht
    · rw [Polygon.mem_boundary_iff] at hx3
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx3; have hiv' : iv < 3 := hiv
      rw [Polygon.edgePath, sec3bQ3_v, sec3bQ3_rot] at hxNotInt ⊢
      interval_cases iv
      · simp only [sec3bQ3Coords] at hxNotInt ⊢
        rw [← AffineMap.lineMap_apply_one_sub] at hxNotInt ⊢
        exact hdiag2 ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩ hxNotInt
      · exact edge_eq_boundary_mem (i := ⟨1, by decide⟩)
          (by rw [sec3bQ_v]; simp [sec3bQCoords, sec3bQ3Coords])
          (by rw [sec3bQ_rot]; simp [sec3bQCoords, sec3bQ3Coords]) ht
      · exact edge_eq_boundary_mem (i := ⟨2, by decide⟩)
          (by rw [sec3bQ_v]; simp [sec3bQCoords, sec3bQ3Coords])
          (by rw [sec3bQ_rot]; simp [sec3bQCoords, sec3bQ3Coords]) ht

private theorem sec3bP_relInterior_eq :
    polygonRelInterior sec3bP =
      polygonRelInterior sec3bPHull \ polygonRegion sec3bPPocket ∧
    polygonRegion sec3bP =
      closure (polygonRelInterior sec3bPHull \ polygonRegion sec3bPPocket) := by
  have hB := sec3bPHull_chars; have hD := sec3bPPocket_chars
  have hB_int := convex_interior_frontier_closure hB.1 hB.2.1
  have hD_int := convex_interior_frontier_closure hD.1 hD.2.1
  apply excisedPolygon_relInterior_and_region (isClosed_region sec3bPPocket)
  · refine ⟨⟨0, 10⟩, ?_, ?_⟩
    · rw [hB.1]; rintro ⟨iv, hiv⟩; have hiv' : iv < 3 := hiv
      rw [sec3bPHull_v, sec3bPHull_rot, cross2D_eq]
      interval_cases iv <;> (simp [sec3bPHullCoords]; norm_num)
    · rw [hD.2.1]; intro h; have h1 := h ⟨1, by decide⟩
      rw [sec3bPPocket_v, sec3bPPocket_rot, cross2D_eq] at h1
      simp [sec3bPPocketCoords] at h1; linarith
  · rw [Set.disjoint_left]
    intro z ⟨hzB, hzNotD⟩ hzP
    rw [Polygon.mem_boundary_iff] at hzP
    obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hzP; have hiv' : iv < 4 := hiv
    interval_cases iv
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨0, by decide⟩) (k := ⟨0, hiv⟩)
        (by rw [sec3bP_v, sec3bPHull_v]; simp [sec3bPCoords, sec3bPHullCoords])
        (by rw [sec3bP_rot, sec3bPHull_rot]; simp [sec3bPCoords, sec3bPHullCoords]) ht hzB
    · exact hzNotD (boundary_subset_region sec3bPPocket
        (by rw [Polygon.edgePath, sec3bP_v, sec3bP_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨2, by decide⟩)
              (by rw [sec3bPPocket_rot]; simp [sec3bPCoords, sec3bPPocketCoords])
              (by rw [sec3bPPocket_v]; simp [sec3bPCoords, sec3bPPocketCoords]) ht))
    · exact hzNotD (boundary_subset_region sec3bPPocket
        (by rw [Polygon.edgePath, sec3bP_v, sec3bP_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
              (by rw [sec3bPPocket_rot]; simp [sec3bPCoords, sec3bPPocketCoords])
              (by rw [sec3bPPocket_v]; simp [sec3bPCoords, sec3bPPocketCoords]) ht))
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨2, by decide⟩) (k := ⟨3, hiv⟩)
        (by rw [sec3bP_v, sec3bPHull_v]; simp [sec3bPCoords, sec3bPHullCoords])
        (by rw [sec3bP_rot, sec3bPHull_rot]; simp [sec3bPCoords, sec3bPHullCoords]) ht hzB
  · intro x hx
    have hsub := frontier_sdiff_subset_of_closed (isOpen_relInterior sec3bPHull)
      (isClosed_region sec3bPPocket) hx
    rw [hD_int.1, hD_int.2.1, hB_int.2.2.1] at hsub
    have hpos : 0 < cross2D (intPt 1 (8, 22)) (intPt 1 (1, 10)) (intPt 1 (4, -1)) := by
      rw [cross2D_eq]; simp; norm_num
    have hU_edge : ∀ y ∈ polygonRelInterior sec3bPHull,
        0 < cross2D (intPt 1 (4, -1)) (intPt 1 (8, 22)) y := by
      intro y hy; rw [hB.1] at hy; have h1 := hy ⟨1, by decide⟩
      rw [sec3bPHull_v, sec3bPHull_rot] at h1; simpa [sec3bPHullCoords] using h1
    have hbase : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap (intPt 1 (4, -1)) (intPt 1 (8, 22)) t ∈
          closure (polygonRelInterior sec3bPHull \ polygonRegion sec3bPPocket) →
        AffineMap.lineMap (intPt 1 (4, -1)) (intPt 1 (8, 22)) t ∈
          sec3bP.toPolygon.boundary ℝ := by
      intro t ht hcl
      by_cases ht0 : t = 0
      · subst ht0; simp only [AffineMap.lineMap_apply_zero]
        have h := sec3bP.toPolygon.apply_mem_boundary ℝ ⟨1, by decide⟩
        rw [sec3bP_v] at h; simpa [sec3bPCoords] using h
      · by_cases ht1 : t = 1
        · subst ht1; simp only [AffineMap.lineMap_apply_one]
          have h := sec3bP.toPolygon.apply_mem_boundary ℝ ⟨3, by decide⟩
          rw [sec3bP_v] at h; simpa [sec3bPCoords] using h
        · exfalso
          have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have htlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
          set W : Set ℂ := {y | 0 < cross2D (intPt 1 (8, 22)) (intPt 1 (1, 10)) y ∧
            0 < cross2D (intPt 1 (1, 10)) (intPt 1 (4, -1)) y}
          have hW_open : IsOpen W :=
            (isOpen_lt continuous_const (continuous_cross2D_right _ _)).inter
              (isOpen_lt continuous_const (continuous_cross2D_right _ _))
          have hW_disj :
              Disjoint W (polygonRelInterior sec3bPHull \ polygonRegion sec3bPPocket) := by
            rw [Set.disjoint_left]; intro y hyW ⟨hyU, hyNot⟩; apply hyNot; rw [hD.2.1]
            rintro ⟨kv, hkv⟩; have hkv' : kv < 3 := hkv
            rw [sec3bPPocket_v, sec3bPPocket_rot]
            interval_cases kv
            · exact le_of_lt (by simpa [sec3bPPocketCoords] using hU_edge y hyU)
            · exact le_of_lt (by simpa [sec3bPPocketCoords] using hyW.1)
            · exact le_of_lt (by simpa [sec3bPPocketCoords] using hyW.2)
          have hxW : AffineMap.lineMap (intPt 1 (4, -1)) (intPt 1 (8, 22)) t ∈ W := by
            constructor <;> (rw [cross2D_lineMap, cross2D_eq, cross2D_eq]; simp; linarith)
          exact notMem_closure_of_open_disjoint hW_open hW_disj hxW hcl
    rcases hsub with ⟨hxBfr, _⟩ | ⟨_, hxDfr⟩
    · have hxB := hB_int.2.2.2 hxBfr
      rw [Polygon.mem_boundary_iff] at hxB
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxB; have hiv' : iv < 3 := hiv
      have hcl' := hx.1; rw [Polygon.edgePath, sec3bPHull_v, sec3bPHull_rot] at hcl' ⊢
      interval_cases iv
      · exact edge_eq_boundary_mem (i := ⟨0, by decide⟩)
          (by rw [sec3bP_v]; simp [sec3bPCoords, sec3bPHullCoords])
          (by rw [sec3bP_rot]; simp [sec3bPCoords, sec3bPHullCoords]) ht
      · simp only [sec3bPHullCoords] at hcl' ⊢; exact hbase ht hcl'
      · exact edge_eq_boundary_mem (i := ⟨3, by decide⟩)
          (by rw [sec3bP_v]; simp [sec3bPCoords, sec3bPHullCoords])
          (by rw [sec3bP_rot]; simp [sec3bPCoords, sec3bPHullCoords]) ht
    · rw [Polygon.mem_boundary_iff] at hxDfr
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxDfr; have hiv' : iv < 3 := hiv
      have hcl' := hx.1; rw [Polygon.edgePath, sec3bPPocket_v, sec3bPPocket_rot] at hcl' ⊢
      interval_cases iv
      · simp only [sec3bPPocketCoords] at hcl' ⊢; exact hbase ht hcl'
      · exact edge_eq_boundary_mem_rev (i := ⟨2, by decide⟩)
          (by rw [sec3bP_rot]; simp [sec3bPCoords, sec3bPPocketCoords])
          (by rw [sec3bP_v]; simp [sec3bPCoords, sec3bPPocketCoords]) ht
      · exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
          (by rw [sec3bP_rot]; simp [sec3bPCoords, sec3bPPocketCoords])
          (by rw [sec3bP_v]; simp [sec3bPCoords, sec3bPPocketCoords]) ht

/-- **Refutation 3B (`main.tex:358`):** on the general-position simple polygons `(sec3bP, sec3bQ)`,
`IsAlongside sec3bP sec3bQ` holds and `CH(sec3bP ∪ sec3bQ)` has **zero bridges** (`∀ p q,
¬ IsBridge sec3bP sec3bQ p q` because `sec3bP ⊆ interior (CH(sec3bQ))`), yet
`¬ (polygonRegion sec3bQ ⊆ convexHull ℝ (polygonRegion sec3bP))`. This directly refutes
`main.tex:358` ("there are no bridges on `bd(CH(P ∪ Q))`; this signifies `Q` belongs to a pocket
of `P`, that is, `Q` is contained in `CH(P)`"). -/
theorem refute_sec3_zero_bridges_implies_Q_subset_CH_P :
    GeneralPosition (polygonVertices sec3bP.toPolygon ∪ polygonVertices sec3bQ.toPolygon) ∧
    IsAlongside sec3bP sec3bQ ∧
    (∀ p q : ℂ, ¬ IsBridge sec3bP sec3bQ p q) ∧
    ¬ (polygonRegion sec3bQ ⊆ convexHull ℝ (polygonRegion sec3bP)) := by
  have hgp :
      GeneralPosition (polygonVertices sec3bP.toPolygon ∪ polygonVertices sec3bQ.toPolygon) := by
    have h := generalPosition_of_intGeneralPositionB (D := 1) (v := sec3bAllVerts)
      (by norm_num) (by decide)
    refine h.mono ?_
    rintro x (hx | hx)
    · obtain ⟨⟨iv, hiv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx; have hiv' : iv < 4 := hiv
      rw [sec3bP_v]; refine ⟨⟨iv, by omega⟩, ?_⟩; simp [sec3bAllVerts, hiv']
    · obtain ⟨⟨iv, hiv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx; have hiv' : iv < 6 := hiv
      rw [sec3bQ_v]; refine ⟨⟨iv + 4, by omega⟩, ?_⟩
      have hnot : ¬ (iv + 4 < 4) := by omega
      simp [sec3bAllVerts, hnot]
  have hCH_P : convexHull ℝ (polygonRegion sec3bP) = polygonRegion sec3bPHull := by
    have hsub : polygonRegion sec3bP ⊆ polygonRegion sec3bPHull := by
      rw [sec3bP_relInterior_eq.2]
      exact closure_minimal (sdiff_subset.trans (relInterior_subset_region _))
        (isClosed_region sec3bPHull)
    apply Subset.antisymm
    · rw [sec3bPHull_chars.2.2]
      exact convexHull_min (by rwa [← sec3bPHull_chars.2.2]) (convex_convexHull ℝ _)
    · rw [sec3bPHull_chars.2.2]; refine convexHull_mono ?_
      intro x hx
      obtain ⟨⟨jv, hjv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx; have hjv' : jv < 3 := hjv
      interval_cases jv
      · have h := vertex_mem_region sec3bP ⟨0, by decide⟩
        rw [sec3bP_v] at h; rw [sec3bPHull_v]; simpa [sec3bPCoords, sec3bPHullCoords] using h
      · have h := vertex_mem_region sec3bP ⟨1, by decide⟩
        rw [sec3bP_v] at h; rw [sec3bPHull_v]; simpa [sec3bPCoords, sec3bPHullCoords] using h
      · have h := vertex_mem_region sec3bP ⟨3, by decide⟩
        rw [sec3bP_v] at h; rw [sec3bPHull_v]; simpa [sec3bPCoords, sec3bPHullCoords] using h
  have hCH_Q : convexHull ℝ (polygonRegion sec3bQ) = polygonRegion sec3bQHull := by
    have hsub : polygonRegion sec3bQ ⊆ polygonRegion sec3bQHull := by
      rw [sec3bQ_region_eq.2, sec3bQHull_chars.2.2]
      refine union_subset (union_subset ?_ ?_) ?_
      · rw [sec3bQ1_chars.2.2]; refine convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ _)
        obtain ⟨⟨jv, hjv⟩, rfl⟩ := mem_polygonVertices_iff.mp hy; have hjv' : jv < 3 := hjv
        rw [← sec3bQHull_chars.2.2, sec3bQHull_chars.2.1]
        rintro ⟨iv, hiv⟩; have hiv' : iv < 3 := hiv
        rw [sec3bQ1_v, sec3bQHull_v, sec3bQHull_rot, cross2D_eq]
        interval_cases jv <;> interval_cases iv <;>
          (simp only [sec3bQ1Coords, sec3bQHullCoords, intPt_re, intPt_im]; norm_num)
      · rw [sec3bQ2_chars.2.2]; refine convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ _)
        obtain ⟨⟨jv, hjv⟩, rfl⟩ := mem_polygonVertices_iff.mp hy; have hjv' : jv < 4 := hjv
        rw [← sec3bQHull_chars.2.2, sec3bQHull_chars.2.1]
        rintro ⟨iv, hiv⟩; have hiv' : iv < 3 := hiv
        rw [sec3bQ2_v, sec3bQHull_v, sec3bQHull_rot, cross2D_eq]
        interval_cases jv <;> interval_cases iv <;>
          (simp only [sec3bQ2Coords, sec3bQHullCoords, intPt_re, intPt_im]; norm_num)
      · rw [sec3bQ3_chars.2.2]; refine convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ _)
        obtain ⟨⟨jv, hjv⟩, rfl⟩ := mem_polygonVertices_iff.mp hy; have hjv' : jv < 3 := hjv
        rw [← sec3bQHull_chars.2.2, sec3bQHull_chars.2.1]
        rintro ⟨iv, hiv⟩; have hiv' : iv < 3 := hiv
        rw [sec3bQ3_v, sec3bQHull_v, sec3bQHull_rot, cross2D_eq]
        interval_cases jv <;> interval_cases iv <;>
          (simp only [sec3bQ3Coords, sec3bQHullCoords, intPt_re, intPt_im]; norm_num)
    apply Subset.antisymm
    · rw [sec3bQHull_chars.2.2]
      exact convexHull_min (by rwa [← sec3bQHull_chars.2.2]) (convex_convexHull ℝ _)
    · rw [sec3bQHull_chars.2.2]; refine convexHull_mono ?_
      intro x hx
      obtain ⟨⟨jv, hjv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx; have hjv' : jv < 3 := hjv
      interval_cases jv
      · have h := vertex_mem_region sec3bQ ⟨0, by decide⟩
        rw [sec3bQ_v] at h; rw [sec3bQHull_v]; simpa [sec3bQCoords, sec3bQHullCoords] using h
      · have h := vertex_mem_region sec3bQ ⟨1, by decide⟩
        rw [sec3bQ_v] at h; rw [sec3bQHull_v]; simpa [sec3bQCoords, sec3bQHullCoords] using h
      · have h := vertex_mem_region sec3bQ ⟨2, by decide⟩
        rw [sec3bQ_v] at h; rw [sec3bQHull_v]; simpa [sec3bQCoords, sec3bQHullCoords] using h
  have hP_in_QHull : polygonRegion sec3bP ⊆ polygonRelInterior sec3bQHull := by
    have h1 : polygonRegion sec3bP ⊆ polygonRegion sec3bPHull := by
      rw [← hCH_P]; exact subset_convexHull ℝ _
    refine h1.trans (region_subset_relInterior_of_vertices sec3bPHull_chars.2.2
      sec3bQHull_chars.1 fun ⟨jv, hjv⟩ ↦ ?_)
    rw [sec3bQHull_chars.1]; rintro ⟨iv, hiv⟩; have hjv' : jv < 3 := hjv; have hiv' : iv < 3 := hiv
    rw [sec3bPHull_v, sec3bQHull_v, sec3bQHull_rot, cross2D_eq]
    interval_cases jv <;> interval_cases iv <;>
      (simp [sec3bPHullCoords, sec3bQHullCoords]; norm_num)
  have hCH_union : convexHull ℝ (polygonRegion sec3bP ∪ polygonRegion sec3bQ) =
      polygonRegion sec3bQHull := by
    apply Subset.antisymm
    · rw [sec3bQHull_chars.2.2]
      refine convexHull_min (union_subset ?_ ?_) (convex_convexHull ℝ _)
      · rw [← sec3bQHull_chars.2.2]; exact hP_in_QHull.trans (relInterior_subset_region _)
      · rw [← sec3bQHull_chars.2.2, ← hCH_Q]; exact subset_convexHull ℝ _
    · rw [← hCH_Q]; exact convexHull_mono subset_union_right
  have hBP_int := convex_interior_frontier_closure sec3bPHull_chars.1 sec3bPHull_chars.2.1
  have hBQ_int := convex_interior_frontier_closure sec3bQHull_chars.1 sec3bQHull_chars.2.1
  refine ⟨hgp, ?_, ?_, ?_⟩
  · rw [isAlongside_iff, hCH_P, hBP_int.1]
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left, sec3bP_relInterior_eq.1, sec3bQ_region_eq.2]
      intro z ⟨hzH, hzNotPock⟩ hzQ
      rw [sec3bPHull_chars.1] at hzH
      have hH0 := hzH ⟨0, by decide⟩; have hH1 := hzH ⟨1, by decide⟩; have hH2 := hzH ⟨2, by decide⟩
      rw [sec3bPHull_v, sec3bPHull_rot, cross2D_eq] at hH0 hH1 hH2
      simp [sec3bPHullCoords] at hH0 hH1 hH2
      have hnot_pock : cross2D (intPt 1 (8, 22)) (intPt 1 (1, 10)) z < 0 ∨
          cross2D (intPt 1 (1, 10)) (intPt 1 (4, -1)) z < 0 := by
        by_contra hall; push Not at hall; apply hzNotPock; rw [sec3bPPocket_chars.2.1]
        rintro ⟨iv, hiv⟩; have hiv' : iv < 3 := hiv
        rw [sec3bPPocket_v, sec3bPPocket_rot, cross2D_eq]
        interval_cases iv
        · simp [sec3bPPocketCoords]; linarith
        · have := hall.1; rw [cross2D_eq] at this; simp [sec3bPPocketCoords] at this ⊢; linarith
        · have := hall.2; rw [cross2D_eq] at this; simp [sec3bPPocketCoords] at this ⊢; linarith
      rcases hzQ with (h1 | h2) | h3
      · rw [sec3bQ1_chars.2.1] at h1
        have ha := h1 ⟨0, by decide⟩; have hb := h1 ⟨1, by decide⟩; have hc := h1 ⟨2, by decide⟩
        rw [sec3bQ1_v, sec3bQ1_rot, cross2D_eq] at ha hb hc
        simp [sec3bQ1Coords] at ha hb hc
        rcases hnot_pock with h | h <;> (rw [cross2D_eq] at h; simp at h; linarith)
      · rw [sec3bQ2_chars.2.1] at h2
        have ha := h2 ⟨0, by decide⟩; have hb := h2 ⟨1, by decide⟩
        have hc := h2 ⟨2, by decide⟩; have hd := h2 ⟨3, by decide⟩
        rw [sec3bQ2_v, sec3bQ2_rot, cross2D_eq] at ha hb hc hd
        simp [sec3bQ2Coords] at ha hb hc hd
        rcases hnot_pock with h | h <;> (rw [cross2D_eq] at h; simp at h; linarith)
      · rw [sec3bQ3_chars.2.1] at h3
        have ha := h3 ⟨0, by decide⟩; have hb := h3 ⟨1, by decide⟩; have hc := h3 ⟨2, by decide⟩
        rw [sec3bQ3_v, sec3bQ3_rot, cross2D_eq] at ha hb hc
        simp [sec3bQ3Coords] at ha hb hc
        rcases hnot_pock with h | h <;> (rw [cross2D_eq] at h; simp at h; linarith)
    · refine ⟨intPt 1 (3, 9), ?_, ?_⟩
      · rw [sec3bPHull_chars.1]; rintro ⟨iv, hiv⟩; have hiv' : iv < 3 := hiv
        rw [sec3bPHull_v, sec3bPHull_rot, cross2D_eq]
        interval_cases iv <;> (simp [sec3bPHullCoords]; norm_num)
      · have h := vertex_mem_region sec3bQ ⟨4, by decide⟩
        rw [sec3bQ_v] at h; simpa [sec3bQCoords] using h
  · intro p q hbr
    have ⟨hpV, _, hseg⟩ := isBridge_iff.mp hbr
    rw [hCH_union, hBQ_int.2.1] at hseg
    have hp_bd : p ∈ sec3bQHull.toPolygon.boundary ℝ := hseg (left_mem_affineSegment ℝ p q)
    obtain ⟨i, rfl⟩ := mem_polygonVertices_iff.mp hpV
    have hp_in : sec3bP.toPolygon i ∈ polygonRelInterior sec3bQHull :=
      hP_in_QHull (vertex_mem_region sec3bP i)
    exact Set.disjoint_left.mp (disjoint_relInterior_boundary sec3bQHull) hp_in hp_bd
  · intro hsub
    rw [hCH_P, sec3bPHull_chars.2.1] at hsub
    have h0 : intPt 1 (-30, -20) ∈ polygonRegion sec3bQ := by
      have h := vertex_mem_region sec3bQ ⟨0, by decide⟩
      rw [sec3bQ_v] at h; simpa [sec3bQCoords] using h
    have he := hsub h0 ⟨0, by decide⟩
    rw [sec3bPHull_v, sec3bPHull_rot, cross2D_eq] at he
    simp [sec3bPHullCoords] at he; linarith

end Papers.arxiv_2411_10043
