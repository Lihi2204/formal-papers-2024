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
# Section 3 J-Hook Pocket Geometry (`arXiv:2411.10043`)

This module constructs the integer-grid J-hook simple polygon `sec3P`, its convex hull `sec3CH`,
its unique pocket `sec3Pocket` with narrow top lid `p₁p₂`, and the strictly enclosed convex kite
`sec3Q`, used in `Section3Competitor` and `Section3Refutation` to refute the Section 3 Case (ii)
farthest-vertex claim of Chhabra and Inkulu (`arXiv:2411.10043`,
`main.tex`, lines 404–405), Lemma 2,
and Theorem 2.

## Main definitions

- `sec3P`, `sec3CH`, `sec3Pocket`, `sec3Q`, `sec3A1`, `sec3A2`, `sec3A3`: integer-grid (`D = 1`)
  planar simple polygons forming the J-hook pocket counterexample.

## Main results

- `sec3_standing_hypotheses_nonvacuous`: unconditional joint inhabitation of Section 3 Case (ii)'s
  general-position, alongside, and pocket-containment hypotheses.
- `sec3_qlow_unique_farthest`: the bottom vertex `q_low = (2502, 5599)` of `sec3Q` uniquely
  maximizes `pointLineDist` from lid line `p₁p₂` among all vertices of `sec3Q`.
-/

public section

namespace Papers.arxiv_2411_10043

open Set

/-! ### Exact integer coordinates (`D = 1`) -/

/-- `ℕ`-indexed vertices of the strictly convex 6-gon `CH(sec3P)`. -/
@[expose]
def sec3CHCoords : ℕ → ℤ × ℤ
  | 0 => (0, 0) | 1 => (10000, -100) | 2 => (10010, 9000)
  | 3 => (7003, 10000) | 4 => (6997, 10001) | _ => (-10, 9005)

/-- `ℕ`-indexed vertices of the 9-vertex J-hook pocket `sec3Pocket`. -/
@[expose]
def sec3PocketCoords : ℕ → ℤ × ℤ
  | 0 => (7003, 10000) | 1 => (6997, 10001) | 2 => (6996, 2004)
  | 3 => (4004, 2002) | 4 => (4003, 8004) | 5 => (996, 8005)
  | 6 => (997, 1997) | 7 => (4002, 1994) | _ => (7004, 1996)

/-- `ℕ`-indexed vertices of the 13-vertex J-hook simple polygon `sec3P`. -/
@[expose]
def sec3PCoords : ℕ → ℤ × ℤ
  | 0 => (0, 0) | 1 => (10000, -100) | 2 => (10010, 9000) | 3 => (7003, 10000)
  | 4 => (7004, 1996) | 5 => (4002, 1994) | 6 => (997, 1997) | 7 => (996, 8005)
  | 8 => (4003, 8004) | 9 => (4004, 2002) | 10 => (6996, 2004) | 11 => (6997, 10001)
  | _ => (-10, 9005)

/-- `ℕ`-indexed vertices of the convex kite `sec3Q` inside the left chamber. -/
@[expose]
def sec3QCoords : ℕ → ℤ × ℤ
  | 0 => (2502, 5599) | 1 => (3999, 6001) | 2 => (2501, 8000) | _ => (1001, 6003)

/-- Convex piece `A₁` (right shaft) of `sec3Pocket`. -/
@[expose]
def sec3A1Coords : ℕ → ℤ × ℤ
  | 0 => (7003, 10000) | 1 => (6997, 10001) | 2 => (6996, 2004) | _ => (7004, 1996)

/-- Convex piece `A₂` (bottom corridor) of `sec3Pocket`. -/
@[expose]
def sec3A2Coords : ℕ → ℤ × ℤ
  | 0 => (7004, 1996) | 1 => (6996, 2004) | 2 => (4004, 2002) | _ => (4002, 1994)

/-- Convex piece `A₃` (left chamber) of `sec3Pocket`. -/
@[expose]
def sec3A3Coords : ℕ → ℤ × ℤ
  | 0 => (997, 1997) | 1 => (4002, 1994) | 2 => (4004, 2002)
  | 3 => (4003, 8004) | _ => (996, 8005)


/-- Combined 17-point vertex array `V(sec3P) ∪ V(sec3Q)` for general-position verification. -/
@[expose]
def sec3AllVerts (i : Fin 17) : ℤ × ℤ :=
  if i.val < 13 then sec3PCoords i.val else sec3QCoords (i.val - 13)

/-! ### Simple polygons and vertex projections -/

/-- Convex hull 6-gon `CH(sec3P)`. -/
noncomputable def sec3CH : PlanarSimplePolygon :=
  ⟨6, intPolygon 1 (fun i : Fin 6 ↦ sec3CHCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- 9-vertex J-hook pocket `P'` of `sec3P` with lid `(6997, 10001)–(7003, 10000)`. -/
noncomputable def sec3Pocket : PlanarSimplePolygon :=
  ⟨9, intPolygon 1 (fun i : Fin 9 ↦ sec3PocketCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- 13-vertex J-hook simple polygon `P` for the Section 3 Case (ii) counterexample. -/
noncomputable def sec3P : PlanarSimplePolygon :=
  ⟨13, intPolygon 1 (fun i : Fin 13 ↦ sec3PCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- 4-vertex strictly convex kite `Q` strictly inside the left chamber of `sec3Pocket`. -/
noncomputable def sec3Q : PlanarSimplePolygon :=
  ⟨4, intPolygon 1 (fun i : Fin 4 ↦ sec3QCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Convex piece `A₁` of `sec3Pocket`. -/
noncomputable def sec3A1 : PlanarSimplePolygon :=
  ⟨4, intPolygon 1 (fun i : Fin 4 ↦ sec3A1Coords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Convex piece `A₂` of `sec3Pocket`. -/
noncomputable def sec3A2 : PlanarSimplePolygon :=
  ⟨4, intPolygon 1 (fun i : Fin 4 ↦ sec3A2Coords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Convex piece `A₃` of `sec3Pocket`. -/
noncomputable def sec3A3 : PlanarSimplePolygon :=
  ⟨5, intPolygon 1 (fun i : Fin 5 ↦ sec3A3Coords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Vertex count of `sec3CH`. -/
theorem sec3CH_numVertices : sec3CH.numVertices = 6 := by rfl

/-- Vertex count of `sec3Pocket`. -/
theorem sec3Pocket_numVertices : sec3Pocket.numVertices = 9 := by rfl

/-- Vertex count of `sec3P`. -/
theorem sec3P_numVertices : sec3P.numVertices = 13 := by rfl

/-- Vertex count of `sec3Q`. -/
theorem sec3Q_numVertices : sec3Q.numVertices = 4 := by rfl

/-- Vertex count of `sec3A1`. -/
theorem sec3A1_numVertices : sec3A1.numVertices = 4 := by rfl

/-- Vertex count of `sec3A2`. -/
theorem sec3A2_numVertices : sec3A2.numVertices = 4 := by rfl

/-- Vertex count of `sec3A3`. -/
theorem sec3A3_numVertices : sec3A3.numVertices = 5 := by rfl

/-- Vertex evaluation for `sec3CH`. -/
theorem sec3CH_v (i : Fin sec3CH.numVertices) :
    sec3CH.toPolygon i = intPt 1 (sec3CHCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 6 ↦ sec3CHCoords k.val) i

/-- Rotated vertex evaluation for `sec3CH`. -/
theorem sec3CH_rot (i : Fin sec3CH.numVertices) :
    sec3CH.toPolygon (finRotate sec3CH.numVertices i) =
      intPt 1 (sec3CHCoords ((i.val + 1) % 6)) := by
  rw [sec3CH_v, finRotate_val_of_eq (n := sec3CH.numVertices) (m := 6) rfl]

/-- Vertex evaluation for `sec3Pocket`. -/
theorem sec3Pocket_v (i : Fin sec3Pocket.numVertices) :
    sec3Pocket.toPolygon i = intPt 1 (sec3PocketCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 9 ↦ sec3PocketCoords k.val) i

/-- Rotated vertex evaluation for `sec3Pocket`. -/
theorem sec3Pocket_rot (i : Fin sec3Pocket.numVertices) :
    sec3Pocket.toPolygon (finRotate sec3Pocket.numVertices i) =
      intPt 1 (sec3PocketCoords ((i.val + 1) % 9)) := by
  rw [sec3Pocket_v, finRotate_val_of_eq (n := sec3Pocket.numVertices) (m := 9) rfl]

/-- Vertex evaluation for `sec3P`. -/
theorem sec3P_v (i : Fin sec3P.numVertices) :
    sec3P.toPolygon i = intPt 1 (sec3PCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 13 ↦ sec3PCoords k.val) i

/-- Rotated vertex evaluation for `sec3P`. -/
theorem sec3P_rot (i : Fin sec3P.numVertices) :
    sec3P.toPolygon (finRotate sec3P.numVertices i) =
      intPt 1 (sec3PCoords ((i.val + 1) % 13)) := by
  rw [sec3P_v, finRotate_val_of_eq (n := sec3P.numVertices) (m := 13) rfl]

/-- Vertex evaluation for `sec3Q`. -/
theorem sec3Q_v (i : Fin sec3Q.numVertices) :
    sec3Q.toPolygon i = intPt 1 (sec3QCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 4 ↦ sec3QCoords k.val) i

/-- Rotated vertex evaluation for `sec3Q`. -/
theorem sec3Q_rot (i : Fin sec3Q.numVertices) :
    sec3Q.toPolygon (finRotate sec3Q.numVertices i) =
      intPt 1 (sec3QCoords ((i.val + 1) % 4)) := by
  rw [sec3Q_v, finRotate_val_of_eq (n := sec3Q.numVertices) (m := 4) rfl]

/-- Vertex evaluation for `sec3A1`. -/
theorem sec3A1_v (i : Fin sec3A1.numVertices) :
    sec3A1.toPolygon i = intPt 1 (sec3A1Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 4 ↦ sec3A1Coords k.val) i

/-- Rotated vertex evaluation for `sec3A1`. -/
theorem sec3A1_rot (i : Fin sec3A1.numVertices) :
    sec3A1.toPolygon (finRotate sec3A1.numVertices i) =
      intPt 1 (sec3A1Coords ((i.val + 1) % 4)) := by
  rw [sec3A1_v, finRotate_val_of_eq (n := sec3A1.numVertices) (m := 4) rfl]

/-- Vertex evaluation for `sec3A2`. -/
theorem sec3A2_v (i : Fin sec3A2.numVertices) :
    sec3A2.toPolygon i = intPt 1 (sec3A2Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 4 ↦ sec3A2Coords k.val) i

/-- Rotated vertex evaluation for `sec3A2`. -/
theorem sec3A2_rot (i : Fin sec3A2.numVertices) :
    sec3A2.toPolygon (finRotate sec3A2.numVertices i) =
      intPt 1 (sec3A2Coords ((i.val + 1) % 4)) := by
  rw [sec3A2_v, finRotate_val_of_eq (n := sec3A2.numVertices) (m := 4) rfl]

/-- Vertex evaluation for `sec3A3`. -/
theorem sec3A3_v (i : Fin sec3A3.numVertices) :
    sec3A3.toPolygon i = intPt 1 (sec3A3Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 5 ↦ sec3A3Coords k.val) i

/-- Rotated vertex evaluation for `sec3A3`. -/
theorem sec3A3_rot (i : Fin sec3A3.numVertices) :
    sec3A3.toPolygon (finRotate sec3A3.numVertices i) =
      intPt 1 (sec3A3Coords ((i.val + 1) % 5)) := by
  rw [sec3A3_v, finRotate_val_of_eq (n := sec3A3.numVertices) (m := 5) rfl]

/-! ### Exact half-plane characterizations of all convex polygons -/

/-- Exact half-plane and convex-hull characterization of `sec3CH`. -/
theorem sec3CH_chars :
    polygonRelInterior sec3CH =
      {z : ℂ | ∀ i : Fin sec3CH.numVertices,
        0 < cross2D (sec3CH.toPolygon i) (sec3CH.toPolygon (finRotate sec3CH.numVertices i)) z} ∧
    polygonRegion sec3CH =
      {z : ℂ | ∀ i : Fin sec3CH.numVertices,
        0 ≤ cross2D (sec3CH.toPolygon i) (sec3CH.toPolygon (finRotate sec3CH.numVertices i)) z} ∧
    polygonRegion sec3CH = convexHull ℝ (polygonVertices sec3CH.toPolygon) :=
  convexPolygon_relInterior_and_region sec3CH (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 6 ↦ sec3CHCoords k.val)
      (by norm_num) (by decide))

/-- Exact half-plane and convex-hull characterization of `sec3Q`. -/
theorem sec3Q_chars :
    polygonRelInterior sec3Q =
      {z : ℂ | ∀ i : Fin sec3Q.numVertices,
        0 < cross2D (sec3Q.toPolygon i) (sec3Q.toPolygon (finRotate sec3Q.numVertices i)) z} ∧
    polygonRegion sec3Q =
      {z : ℂ | ∀ i : Fin sec3Q.numVertices,
        0 ≤ cross2D (sec3Q.toPolygon i) (sec3Q.toPolygon (finRotate sec3Q.numVertices i)) z} ∧
    polygonRegion sec3Q = convexHull ℝ (polygonVertices sec3Q.toPolygon) :=
  convexPolygon_relInterior_and_region sec3Q (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 4 ↦ sec3QCoords k.val)
      (by norm_num) (by decide))

/-- Exact half-plane and convex-hull characterization of `sec3A1`. -/
theorem sec3A1_chars :
    polygonRelInterior sec3A1 =
      {z : ℂ | ∀ i : Fin sec3A1.numVertices,
        0 < cross2D (sec3A1.toPolygon i) (sec3A1.toPolygon (finRotate sec3A1.numVertices i)) z} ∧
    polygonRegion sec3A1 =
      {z : ℂ | ∀ i : Fin sec3A1.numVertices,
        0 ≤ cross2D (sec3A1.toPolygon i) (sec3A1.toPolygon (finRotate sec3A1.numVertices i)) z} ∧
    polygonRegion sec3A1 = convexHull ℝ (polygonVertices sec3A1.toPolygon) :=
  convexPolygon_relInterior_and_region sec3A1 (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 4 ↦ sec3A1Coords k.val)
      (by norm_num) (by decide))

/-- Exact half-plane and convex-hull characterization of `sec3A2`. -/
theorem sec3A2_chars :
    polygonRelInterior sec3A2 =
      {z : ℂ | ∀ i : Fin sec3A2.numVertices,
        0 < cross2D (sec3A2.toPolygon i) (sec3A2.toPolygon (finRotate sec3A2.numVertices i)) z} ∧
    polygonRegion sec3A2 =
      {z : ℂ | ∀ i : Fin sec3A2.numVertices,
        0 ≤ cross2D (sec3A2.toPolygon i) (sec3A2.toPolygon (finRotate sec3A2.numVertices i)) z} ∧
    polygonRegion sec3A2 = convexHull ℝ (polygonVertices sec3A2.toPolygon) :=
  convexPolygon_relInterior_and_region sec3A2 (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 4 ↦ sec3A2Coords k.val)
      (by norm_num) (by decide))

/-- Exact half-plane and convex-hull characterization of `sec3A3`. -/
theorem sec3A3_chars :
    polygonRelInterior sec3A3 =
      {z : ℂ | ∀ i : Fin sec3A3.numVertices,
        0 < cross2D (sec3A3.toPolygon i) (sec3A3.toPolygon (finRotate sec3A3.numVertices i)) z} ∧
    polygonRegion sec3A3 =
      {z : ℂ | ∀ i : Fin sec3A3.numVertices,
        0 ≤ cross2D (sec3A3.toPolygon i) (sec3A3.toPolygon (finRotate sec3A3.numVertices i)) z} ∧
    polygonRegion sec3A3 = convexHull ℝ (polygonVertices sec3A3.toPolygon) :=
  convexPolygon_relInterior_and_region sec3A3 (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 5 ↦ sec3A3Coords k.val)
      (by norm_num) (by decide))


/-! ### Exact 3-piece convex decomposition of `sec3Pocket` and `sec3E` -/

/-- Exact region and relative-interior characterization of `sec3Pocket` as `A₁ ∪ A₂ ∪ A₃`. -/
theorem sec3Pocket_relInterior_eq :
    polygonRelInterior sec3Pocket =
      interior (polygonRegion sec3A1 ∪ polygonRegion sec3A2 ∪ polygonRegion sec3A3) ∧
    polygonRegion sec3Pocket =
      polygonRegion sec3A1 ∪ polygonRegion sec3A2 ∪ polygonRegion sec3A3 := by
  have h1 := sec3A1_chars
  have h2 := sec3A2_chars
  have h3 := sec3A3_chars
  have hi1 := convex_interior_frontier_closure h1.1 h1.2.1
  have hi2 := convex_interior_frontier_closure h2.1 h2.2.1
  have hi3 := convex_interior_frontier_closure h3.1 h3.2.1
  set K := polygonRegion sec3A1 ∪ polygonRegion sec3A2 ∪ polygonRegion sec3A3
  have hw_up : (⟨0, 1⟩ : ℂ) ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
  have hw_dn : (⟨0, -1⟩ : ℂ) ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
  apply union3_relInterior_and_region hi1.2.2.1 hi2.2.2.1 hi3.2.2.1
  · rw [Set.disjoint_right]
    intro z hzP
    rw [Polygon.mem_boundary_iff] at hzP
    obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hzP
    have hiv' : iv < 9 := hiv
    rw [Polygon.edgePath, sec3Pocket_v, sec3Pocket_rot, AffineMap.lineMap_apply_module]
    interval_cases iv
    · refine notMem_interior_of_escape_dir hw_up fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨0, by decide⟩
        rw [sec3A1_v, sec3A1_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3A2_v, sec3A2_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨3, by decide⟩
        rw [sec3A3_v, sec3A3_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_up fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3A1_v, sec3A1_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3A2_v, sec3A2_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3A3_v, sec3A3_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_up fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3A1_v, sec3A1_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3A2_v, sec3A2_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3A3_v, sec3A3_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_up fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3A1_v, sec3A1_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3A2_v, sec3A2_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3A3_v, sec3A3_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_up fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3A1_v, sec3A1_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3A2_v, sec3A2_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨3, by decide⟩
        rw [sec3A3_v, sec3A3_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_dn fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3A1_v, sec3A1_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3A2_v, sec3A2_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨4, by decide⟩
        rw [sec3A3_v, sec3A3_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_dn fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3A1_v, sec3A1_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he2 := h ⟨2, by decide⟩; have he3 := h ⟨3, by decide⟩
        rw [sec3A2_v, sec3A2_rot, cross2D_eq] at he2 he3
        simp [sec3PocketCoords, sec3A2Coords] at he2 he3; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨0, by decide⟩
        rw [sec3A3_v, sec3A3_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_dn fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3A1_v, sec3A1_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨3, by decide⟩
        rw [sec3A2_v, sec3A2_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3A3_v, sec3A3_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_up fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨3, by decide⟩
        rw [sec3A1_v, sec3A1_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨0, by decide⟩
        rw [sec3A2_v, sec3A2_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3A3_v, sec3A3_rot, cross2D_eq] at he
        simp [sec3PocketCoords, sec3A3Coords] at he; linarith [ht.1, ht.2]
  · intro x hx
    have hfr := frontier_interior_union3_subset
      (polygonRegion sec3A1) (polygonRegion sec3A2) (polygonRegion sec3A3) hx
    rw [hi1.2.1, hi2.2.1, hi3.2.1] at hfr
    have hxNotInt : x ∉ interior K := by
      have hx2 := hx.2; rwa [interior_interior] at hx2
    have hdiag1_bd : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap (intPt 1 (6996, 2004)) (intPt 1 (7004, 1996)) t ∉ interior K →
        AffineMap.lineMap (intPt 1 (6996, 2004)) (intPt 1 (7004, 1996)) t ∈
          sec3Pocket.toPolygon.boundary ℝ := by
      intro t ht hnot
      by_cases ht0 : t = 0
      · subst ht0; simp only [AffineMap.lineMap_apply_zero]
        have h := sec3Pocket.toPolygon.apply_mem_boundary ℝ ⟨2, by decide⟩
        rw [sec3Pocket_v] at h; simpa [sec3PocketCoords] using h
      · by_cases ht1 : t = 1
        · subst ht1; simp only [AffineMap.lineMap_apply_one]
          have h := sec3Pocket.toPolygon.apply_mem_boundary ℝ ⟨8, by decide⟩
          rw [sec3Pocket_v] at h; simpa [sec3PocketCoords] using h
        · exfalso; apply hnot
          have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have htlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
          refine interior_mono subset_union_left (mem_interior_union_of_shared_edge h1.2.1 h2.2.1
            (iA := ⟨2, by decide⟩) (iB := ⟨0, by decide⟩)
            (by rw [sec3A1_v, sec3A2_rot]; simp [sec3A1Coords, sec3A2Coords])
            (by rw [sec3A1_rot, sec3A2_v]; simp [sec3A1Coords, sec3A2Coords]) ?_ ?_)
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 4 := hiv
            rw [sec3A1_v, sec3A1_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv
            · simp [sec3A1Coords]; linarith
            · simp [sec3A1Coords]; linarith
            · exact absurd (Fin.ext rfl) hne
            · simp [sec3A1Coords]; linarith
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 4 := hiv
            rw [sec3A2_v, sec3A2_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv
            · exact absurd (Fin.ext rfl) hne
            · simp [sec3A2Coords]; linarith
            · simp [sec3A2Coords]; linarith
            · simp [sec3A2Coords]; linarith
    have hdiag2_bd : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap (intPt 1 (4004, 2002)) (intPt 1 (4002, 1994)) t ∉ interior K →
        AffineMap.lineMap (intPt 1 (4004, 2002)) (intPt 1 (4002, 1994)) t ∈
          sec3Pocket.toPolygon.boundary ℝ := by
      intro t ht hnot
      by_cases ht0 : t = 0
      · subst ht0; simp only [AffineMap.lineMap_apply_zero]
        have h := sec3Pocket.toPolygon.apply_mem_boundary ℝ ⟨3, by decide⟩
        rw [sec3Pocket_v] at h; simpa [sec3PocketCoords] using h
      · by_cases ht1 : t = 1
        · subst ht1; simp only [AffineMap.lineMap_apply_one]
          have h := sec3Pocket.toPolygon.apply_mem_boundary ℝ ⟨7, by decide⟩
          rw [sec3Pocket_v] at h; simpa [sec3PocketCoords] using h
        · exfalso; apply hnot
          have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have htlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
          have hsub : polygonRegion sec3A2 ∪ polygonRegion sec3A3 ⊆ K :=
            union_subset (subset_union_right.trans subset_union_left) subset_union_right
          refine interior_mono hsub (mem_interior_union_of_shared_edge h2.2.1 h3.2.1
            (iA := ⟨2, by decide⟩) (iB := ⟨1, by decide⟩)
            (by rw [sec3A2_v, sec3A3_rot]; simp [sec3A2Coords, sec3A3Coords])
            (by rw [sec3A2_rot, sec3A3_v]; simp [sec3A2Coords, sec3A3Coords]) ?_ ?_)
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 4 := hiv
            rw [sec3A2_v, sec3A2_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv
            · simp [sec3A2Coords]; linarith
            · simp [sec3A2Coords]; linarith
            · exact absurd (Fin.ext rfl) hne
            · simp [sec3A2Coords]; linarith
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 5 := hiv
            rw [sec3A3_v, sec3A3_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv
            · simp [sec3A3Coords]; linarith
            · exact absurd (Fin.ext rfl) hne
            · simp [sec3A3Coords]; linarith
            · simp [sec3A3Coords]; linarith
            · simp [sec3A3Coords]; linarith
    rcases hfr with (hx1 | hx2) | hx3
    · rw [Polygon.mem_boundary_iff] at hx1
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx1; have hiv' : iv < 4 := hiv
      rw [Polygon.edgePath, sec3A1_v, sec3A1_rot] at hxNotInt ⊢
      interval_cases iv
      · exact edge_eq_boundary_mem (i := ⟨0, by decide⟩)
          (by rw [sec3Pocket_v]; simp [sec3PocketCoords, sec3A1Coords])
          (by rw [sec3Pocket_rot]; simp [sec3PocketCoords, sec3A1Coords]) ht
      · exact edge_eq_boundary_mem (i := ⟨1, by decide⟩)
          (by rw [sec3Pocket_v]; simp [sec3PocketCoords, sec3A1Coords])
          (by rw [sec3Pocket_rot]; simp [sec3PocketCoords, sec3A1Coords]) ht
      · simp only [sec3A1Coords] at hxNotInt ⊢; exact hdiag1_bd ht hxNotInt
      · exact edge_eq_boundary_mem (i := ⟨8, by decide⟩)
          (by rw [sec3Pocket_v]; simp [sec3PocketCoords, sec3A1Coords])
          (by rw [sec3Pocket_rot]; simp [sec3PocketCoords, sec3A1Coords]) ht
    · rw [Polygon.mem_boundary_iff] at hx2
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx2; have hiv' : iv < 4 := hiv
      rw [Polygon.edgePath, sec3A2_v, sec3A2_rot] at hxNotInt ⊢
      interval_cases iv
      · simp only [sec3A2Coords] at hxNotInt ⊢
        rw [← AffineMap.lineMap_apply_one_sub] at hxNotInt ⊢
        exact hdiag1_bd ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩ hxNotInt
      · exact edge_eq_boundary_mem (i := ⟨2, by decide⟩)
          (by rw [sec3Pocket_v]; simp [sec3PocketCoords, sec3A2Coords])
          (by rw [sec3Pocket_rot]; simp [sec3PocketCoords, sec3A2Coords]) ht
      · simp only [sec3A2Coords] at hxNotInt ⊢; exact hdiag2_bd ht hxNotInt
      · exact edge_eq_boundary_mem (i := ⟨7, by decide⟩)
          (by rw [sec3Pocket_v]; simp [sec3PocketCoords, sec3A2Coords])
          (by rw [sec3Pocket_rot]; simp [sec3PocketCoords, sec3A2Coords]) ht
    · rw [Polygon.mem_boundary_iff] at hx3
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx3; have hiv' : iv < 5 := hiv
      rw [Polygon.edgePath, sec3A3_v, sec3A3_rot] at hxNotInt ⊢
      interval_cases iv
      · exact edge_eq_boundary_mem (i := ⟨6, by decide⟩)
          (by rw [sec3Pocket_v]; simp [sec3PocketCoords, sec3A3Coords])
          (by rw [sec3Pocket_rot]; simp [sec3PocketCoords, sec3A3Coords]) ht
      · simp only [sec3A3Coords] at hxNotInt ⊢
        rw [← AffineMap.lineMap_apply_one_sub] at hxNotInt ⊢
        exact hdiag2_bd ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩ hxNotInt
      · exact edge_eq_boundary_mem (i := ⟨3, by decide⟩)
          (by rw [sec3Pocket_v]; simp [sec3PocketCoords, sec3A3Coords])
          (by rw [sec3Pocket_rot]; simp [sec3PocketCoords, sec3A3Coords]) ht
      · exact edge_eq_boundary_mem (i := ⟨4, by decide⟩)
          (by rw [sec3Pocket_v]; simp [sec3PocketCoords, sec3A3Coords])
          (by rw [sec3Pocket_rot]; simp [sec3PocketCoords, sec3A3Coords]) ht
      · exact edge_eq_boundary_mem (i := ⟨5, by decide⟩)
          (by rw [sec3Pocket_v]; simp [sec3PocketCoords, sec3A3Coords])
          (by rw [sec3Pocket_rot]; simp [sec3PocketCoords, sec3A3Coords]) ht

/-! ### Exact Jordan-interior characterizations of `sec3P` and `sec3R0` -/

/-- Open-lid exclusion helper: points strictly inside the three non-lid half-planes of a bounding
quad `Q ⊆ D` cannot lie in `closure (polygonRelInterior sec3CH \ D)`. -/
theorem open_lid_notMem_closure_sdiff {D : Set ℂ} {Q : PlanarSimplePolygon}
    (hQ4 : Q.numVertices = 4)
    (hQ_sub : polygonRegion Q ⊆ D)
    (hQ_R : polygonRegion Q = {z : ℂ | ∀ i : Fin Q.numVertices,
      0 ≤ cross2D (Q.toPolygon i) (Q.toPolygon (finRotate Q.numVertices i)) z})
    {p0 p1 p2 p3 : ℂ}
    (hp0 : Q.toPolygon ⟨0, by omega⟩ = p0) (hp1 : Q.toPolygon ⟨1, by omega⟩ = p1)
    (hp2 : Q.toPolygon ⟨2, by omega⟩ = p2) (hp3 : Q.toPolygon ⟨3, by omega⟩ = p3)
    (hCH_lid : ∀ y ∈ polygonRelInterior sec3CH, 0 < cross2D p0 p1 y)
    {x : ℂ} (h1 : 0 < cross2D p1 p2 x) (h2 : 0 < cross2D p2 p3 x) (h3 : 0 < cross2D p3 p0 x) :
    x ∉ closure (polygonRelInterior sec3CH \ D) := by
  set W : Set ℂ := {y | 0 < cross2D p1 p2 y ∧ 0 < cross2D p2 p3 y ∧ 0 < cross2D p3 p0 y}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const (continuous_cross2D_right p1 p2)).inter
      ((isOpen_lt continuous_const (continuous_cross2D_right p2 p3)).inter
        (isOpen_lt continuous_const (continuous_cross2D_right p3 p0)))
  have hW_disj : Disjoint W (polygonRelInterior sec3CH \ D) := by
    rw [Set.disjoint_left]
    intro y hyW ⟨hyCH, hyNot⟩
    apply hyNot; apply hQ_sub; rw [hQ_R]
    cases Q with
    | mk nv poly hsim =>
      dsimp only at hQ4 hp0 hp1 hp2 hp3 ⊢; subst hQ4
      intro k; fin_cases k
      · change 0 ≤ cross2D (poly ⟨0, by decide⟩) (poly ⟨1, by decide⟩) y
        rw [hp0, hp1]; exact le_of_lt (hCH_lid y hyCH)
      · change 0 ≤ cross2D (poly ⟨1, by decide⟩) (poly ⟨2, by decide⟩) y
        rw [hp1, hp2]; exact le_of_lt hyW.1
      · change 0 ≤ cross2D (poly ⟨2, by decide⟩) (poly ⟨3, by decide⟩) y
        rw [hp2, hp3]; exact le_of_lt hyW.2.1
      · change 0 ≤ cross2D (poly ⟨3, by decide⟩) (poly ⟨0, by decide⟩) y
        rw [hp3, hp0]; exact le_of_lt hyW.2.2
  exact notMem_closure_of_open_disjoint hW_open hW_disj ⟨h1, h2, h3⟩

/-- Exact Jordan interior and closed region of `sec3P` (`sec3CH \ sec3Pocket`). -/
theorem sec3P_relInterior_eq :
    polygonRelInterior sec3P = polygonRelInterior sec3CH \ polygonRegion sec3Pocket ∧
    polygonRegion sec3P = closure (polygonRelInterior sec3CH \ polygonRegion sec3Pocket) := by
  have hB := sec3CH_chars
  have hB_int := convex_interior_frontier_closure hB.1 hB.2.1
  have hP' := sec3Pocket_relInterior_eq
  have hA1 := sec3A1_chars
  have hP'_fr : frontier (polygonRegion sec3Pocket) ⊆ sec3Pocket.toPolygon.boundary ℝ := by
    rw [frontier, (isClosed_region sec3Pocket).closure_eq]
    intro x ⟨hxR, hxNot⟩
    rw [← relInterior_union_boundary] at hxR
    refine hxR.resolve_left fun hxInt ↦ hxNot ?_
    exact interior_maximal (relInterior_subset_region _) (isOpen_relInterior _) hxInt
  apply excisedPolygon_relInterior_and_region (isClosed_region sec3Pocket)
  · refine ⟨⟨5000, 5000⟩, ?_, ?_⟩
    · rw [hB.1]
      rintro ⟨iv, hiv⟩; have hiv' : iv < 6 := hiv
      rw [sec3CH_v, sec3CH_rot, cross2D_eq]
      interval_cases iv <;> (simp [sec3CHCoords]; norm_num)
    · rw [hP'.2]; rintro ((h | h) | h)
      · rw [sec3A1_chars.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3A1_v, sec3A1_rot, cross2D_eq] at he; simp [sec3A1Coords] at he; linarith
      · rw [sec3A2_chars.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3A2_v, sec3A2_rot, cross2D_eq] at he; simp [sec3A2Coords] at he; linarith
      · rw [sec3A3_chars.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3A3_v, sec3A3_rot, cross2D_eq] at he; simp [sec3A3Coords] at he; linarith
  · rw [Set.disjoint_left]
    intro z ⟨hzB, hzNot⟩ hzP
    rw [Polygon.mem_boundary_iff] at hzP
    obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hzP; have hiv' : iv < 13 := hiv
    interval_cases iv
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨0, by decide⟩) (k := ⟨0, hiv⟩)
        (by rw [sec3P_v, sec3CH_v]; simp [sec3PCoords, sec3CHCoords])
        (by rw [sec3P_rot, sec3CH_rot]; simp [sec3PCoords, sec3CHCoords]) ht hzB
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨1, by decide⟩) (k := ⟨1, hiv⟩)
        (by rw [sec3P_v, sec3CH_v]; simp [sec3PCoords, sec3CHCoords])
        (by rw [sec3P_rot, sec3CH_rot]; simp [sec3PCoords, sec3CHCoords]) ht hzB
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨2, by decide⟩) (k := ⟨2, hiv⟩)
        (by rw [sec3P_v, sec3CH_v]; simp [sec3PCoords, sec3CHCoords])
        (by rw [sec3P_rot, sec3CH_rot]; simp [sec3PCoords, sec3CHCoords]) ht hzB
    · exact hzNot (boundary_subset_region sec3Pocket
        (by rw [Polygon.edgePath, sec3P_v, sec3P_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨8, by decide⟩)
              (by rw [sec3Pocket_rot]; simp [sec3PCoords, sec3PocketCoords])
              (by rw [sec3Pocket_v]; simp [sec3PCoords, sec3PocketCoords]) ht))
    · exact hzNot (boundary_subset_region sec3Pocket
        (by rw [Polygon.edgePath, sec3P_v, sec3P_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨7, by decide⟩)
              (by rw [sec3Pocket_rot]; simp [sec3PCoords, sec3PocketCoords])
              (by rw [sec3Pocket_v]; simp [sec3PCoords, sec3PocketCoords]) ht))
    · exact hzNot (boundary_subset_region sec3Pocket
        (by rw [Polygon.edgePath, sec3P_v, sec3P_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨6, by decide⟩)
              (by rw [sec3Pocket_rot]; simp [sec3PCoords, sec3PocketCoords])
              (by rw [sec3Pocket_v]; simp [sec3PCoords, sec3PocketCoords]) ht))
    · exact hzNot (boundary_subset_region sec3Pocket
        (by rw [Polygon.edgePath, sec3P_v, sec3P_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨5, by decide⟩)
              (by rw [sec3Pocket_rot]; simp [sec3PCoords, sec3PocketCoords])
              (by rw [sec3Pocket_v]; simp [sec3PCoords, sec3PocketCoords]) ht))
    · exact hzNot (boundary_subset_region sec3Pocket
        (by rw [Polygon.edgePath, sec3P_v, sec3P_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨4, by decide⟩)
              (by rw [sec3Pocket_rot]; simp [sec3PCoords, sec3PocketCoords])
              (by rw [sec3Pocket_v]; simp [sec3PCoords, sec3PocketCoords]) ht))
    · exact hzNot (boundary_subset_region sec3Pocket
        (by rw [Polygon.edgePath, sec3P_v, sec3P_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨3, by decide⟩)
              (by rw [sec3Pocket_rot]; simp [sec3PCoords, sec3PocketCoords])
              (by rw [sec3Pocket_v]; simp [sec3PCoords, sec3PocketCoords]) ht))
    · exact hzNot (boundary_subset_region sec3Pocket
        (by rw [Polygon.edgePath, sec3P_v, sec3P_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨2, by decide⟩)
              (by rw [sec3Pocket_rot]; simp [sec3PCoords, sec3PocketCoords])
              (by rw [sec3Pocket_v]; simp [sec3PCoords, sec3PocketCoords]) ht))
    · exact hzNot (boundary_subset_region sec3Pocket
        (by rw [Polygon.edgePath, sec3P_v, sec3P_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
              (by rw [sec3Pocket_rot]; simp [sec3PCoords, sec3PocketCoords])
              (by rw [sec3Pocket_v]; simp [sec3PCoords, sec3PocketCoords]) ht))
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨4, by decide⟩) (k := ⟨11, hiv⟩)
        (by rw [sec3P_v, sec3CH_v]; simp [sec3PCoords, sec3CHCoords])
        (by rw [sec3P_rot, sec3CH_rot]; simp [sec3PCoords, sec3CHCoords]) ht hzB
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨5, by decide⟩) (k := ⟨12, hiv⟩)
        (by rw [sec3P_v, sec3CH_v]; simp [sec3PCoords, sec3CHCoords])
        (by rw [sec3P_rot, sec3CH_rot]; simp [sec3PCoords, sec3CHCoords]) ht hzB
  · intro x hx
    have hsub := frontier_sdiff_subset_of_closed (isOpen_relInterior sec3CH)
      (isClosed_region sec3Pocket) hx
    have hCH_lid : ∀ y ∈ polygonRelInterior sec3CH,
        0 < cross2D (intPt 1 (7003, 10000)) (intPt 1 (6997, 10001)) y := by
      intro y hy; rw [hB.1] at hy; have h3 := hy ⟨3, by decide⟩
      rw [sec3CH_v, sec3CH_rot] at h3; simpa [sec3CHCoords] using h3
    have hlid_bd : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap (intPt 1 (7003, 10000)) (intPt 1 (6997, 10001)) t ∈
          closure (polygonRelInterior sec3CH \ polygonRegion sec3Pocket) →
        AffineMap.lineMap (intPt 1 (7003, 10000)) (intPt 1 (6997, 10001)) t ∈
          sec3P.toPolygon.boundary ℝ := by
      intro t ht hcl
      by_cases ht0 : t = 0
      · subst ht0; simp only [AffineMap.lineMap_apply_zero]
        have h := sec3P.toPolygon.apply_mem_boundary ℝ ⟨3, by decide⟩
        rw [sec3P_v] at h; simpa [sec3PCoords] using h
      · by_cases ht1 : t = 1
        · subst ht1; simp only [AffineMap.lineMap_apply_one]
          have h := sec3P.toPolygon.apply_mem_boundary ℝ ⟨11, by decide⟩
          rw [sec3P_v] at h; simpa [sec3PCoords] using h
        · exfalso
          have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have htlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
          refine open_lid_notMem_closure_sdiff (Q := sec3A1)
            (p0 := intPt 1 (7003, 10000)) (p1 := intPt 1 (6997, 10001))
            (p2 := intPt 1 (6996, 2004)) (p3 := intPt 1 (7004, 1996))
            rfl (by rw [hP'.2]; exact subset_union_left.trans subset_union_left) hA1.2.1
            (by rw [sec3A1_v]; simp [sec3A1Coords]) (by rw [sec3A1_v]; simp [sec3A1Coords])
            (by rw [sec3A1_v]; simp [sec3A1Coords]) (by rw [sec3A1_v]; simp [sec3A1Coords])
            hCH_lid ?_ ?_ ?_ hcl <;>
            (rw [cross2D_lineMap, cross2D_eq, cross2D_eq]; simp; linarith)
    rcases hsub with ⟨hxBfr, _⟩ | ⟨_, hxDfr⟩
    · have hxB := hB_int.2.2.2 hxBfr
      rw [Polygon.mem_boundary_iff] at hxB
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxB; have hiv' : iv < 6 := hiv
      have hcl' := hx.1
      rw [Polygon.edgePath, sec3CH_v, sec3CH_rot] at hcl' ⊢
      interval_cases iv
      · exact edge_eq_boundary_mem (i := ⟨0, by decide⟩)
          (by rw [sec3P_v]; simp [sec3PCoords, sec3CHCoords])
          (by rw [sec3P_rot]; simp [sec3PCoords, sec3CHCoords]) ht
      · exact edge_eq_boundary_mem (i := ⟨1, by decide⟩)
          (by rw [sec3P_v]; simp [sec3PCoords, sec3CHCoords])
          (by rw [sec3P_rot]; simp [sec3PCoords, sec3CHCoords]) ht
      · exact edge_eq_boundary_mem (i := ⟨2, by decide⟩)
          (by rw [sec3P_v]; simp [sec3PCoords, sec3CHCoords])
          (by rw [sec3P_rot]; simp [sec3PCoords, sec3CHCoords]) ht
      · simp only [sec3CHCoords] at hcl' ⊢; exact hlid_bd ht hcl'
      · exact edge_eq_boundary_mem (i := ⟨11, by decide⟩)
          (by rw [sec3P_v]; simp [sec3PCoords, sec3CHCoords])
          (by rw [sec3P_rot]; simp [sec3PCoords, sec3CHCoords]) ht
      · exact edge_eq_boundary_mem (i := ⟨12, by decide⟩)
          (by rw [sec3P_v]; simp [sec3PCoords, sec3CHCoords])
          (by rw [sec3P_rot]; simp [sec3PCoords, sec3CHCoords]) ht
    · have hxP' := hP'_fr hxDfr
      rw [Polygon.mem_boundary_iff] at hxP'
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxP'; have hiv' : iv < 9 := hiv
      have hcl' := hx.1
      rw [Polygon.edgePath, sec3Pocket_v, sec3Pocket_rot] at hcl' ⊢
      interval_cases iv
      · simp only [sec3PocketCoords] at hcl' ⊢; exact hlid_bd ht hcl'
      · exact edge_eq_boundary_mem_rev (i := ⟨10, by decide⟩)
          (by rw [sec3P_rot]; simp [sec3PCoords, sec3PocketCoords])
          (by rw [sec3P_v]; simp [sec3PCoords, sec3PocketCoords]) ht
      · exact edge_eq_boundary_mem_rev (i := ⟨9, by decide⟩)
          (by rw [sec3P_rot]; simp [sec3PCoords, sec3PocketCoords])
          (by rw [sec3P_v]; simp [sec3PCoords, sec3PocketCoords]) ht
      · exact edge_eq_boundary_mem_rev (i := ⟨8, by decide⟩)
          (by rw [sec3P_rot]; simp [sec3PCoords, sec3PocketCoords])
          (by rw [sec3P_v]; simp [sec3PCoords, sec3PocketCoords]) ht
      · exact edge_eq_boundary_mem_rev (i := ⟨7, by decide⟩)
          (by rw [sec3P_rot]; simp [sec3PCoords, sec3PocketCoords])
          (by rw [sec3P_v]; simp [sec3PCoords, sec3PocketCoords]) ht
      · exact edge_eq_boundary_mem_rev (i := ⟨6, by decide⟩)
          (by rw [sec3P_rot]; simp [sec3PCoords, sec3PocketCoords])
          (by rw [sec3P_v]; simp [sec3PCoords, sec3PocketCoords]) ht
      · exact edge_eq_boundary_mem_rev (i := ⟨5, by decide⟩)
          (by rw [sec3P_rot]; simp [sec3PCoords, sec3PocketCoords])
          (by rw [sec3P_v]; simp [sec3PCoords, sec3PocketCoords]) ht
      · exact edge_eq_boundary_mem_rev (i := ⟨4, by decide⟩)
          (by rw [sec3P_rot]; simp [sec3PCoords, sec3PocketCoords])
          (by rw [sec3P_v]; simp [sec3PCoords, sec3PocketCoords]) ht
      · exact edge_eq_boundary_mem_rev (i := ⟨3, by decide⟩)
          (by rw [sec3P_rot]; simp [sec3PCoords, sec3PocketCoords])
          (by rw [sec3P_v]; simp [sec3PCoords, sec3PocketCoords]) ht

/-! ### Standing hypotheses, farthest-vertex uniqueness, and competitor validity -/

/-- Exact convex hull of `sec3P` equals `sec3CH`. -/
theorem sec3P_convexHull_eq :
    convexHull ℝ (polygonRegion sec3P) = polygonRegion sec3CH := by
  have hB := sec3CH_chars
  have hsub : polygonRegion sec3P ⊆ polygonRegion sec3CH := by
    rw [sec3P_relInterior_eq.2]
    exact closure_minimal (sdiff_subset.trans (relInterior_subset_region _))
      (isClosed_region sec3CH)
  apply Subset.antisymm
  · rw [hB.2.2]
    exact convexHull_min (by rwa [← hB.2.2]) (convex_convexHull ℝ _)
  · rw [hB.2.2]
    refine convexHull_mono ?_
    intro x hx
    obtain ⟨⟨jv, hjv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx; have hjv' : jv < 6 := hjv
    interval_cases jv
    · have h := vertex_mem_region sec3P ⟨0, by decide⟩
      rw [sec3P_v] at h; rw [sec3CH_v]; simpa [sec3PCoords, sec3CHCoords] using h
    · have h := vertex_mem_region sec3P ⟨1, by decide⟩
      rw [sec3P_v] at h; rw [sec3CH_v]; simpa [sec3PCoords, sec3CHCoords] using h
    · have h := vertex_mem_region sec3P ⟨2, by decide⟩
      rw [sec3P_v] at h; rw [sec3CH_v]; simpa [sec3PCoords, sec3CHCoords] using h
    · have h := vertex_mem_region sec3P ⟨3, by decide⟩
      rw [sec3P_v] at h; rw [sec3CH_v]; simpa [sec3PCoords, sec3CHCoords] using h
    · have h := vertex_mem_region sec3P ⟨11, by decide⟩
      rw [sec3P_v] at h; rw [sec3CH_v]; simpa [sec3PCoords, sec3CHCoords] using h
    · have h := vertex_mem_region sec3P ⟨12, by decide⟩
      rw [sec3P_v] at h; rw [sec3CH_v]; simpa [sec3PCoords, sec3CHCoords] using h

/-- `sec3Pocket` is a genuine pocket of `sec3P` with lid `p₁p₂ = (6997, 10001)–(7003, 10000)`. -/
theorem sec3_isPocket :
    IsPocketWithLid sec3P sec3Pocket (intPt 1 (6997, 10001)) (intPt 1 (7003, 10000)) := by
  have hB := sec3CH_chars
  have hB_int := convex_interior_frontier_closure hB.1 hB.2.1
  have hP' := sec3Pocket_relInterior_eq
  rw [isPocketWithLid_iff, sec3P_convexHull_eq, hB_int.2.1]
  refine ⟨?_,
    mem_polygonVertices_iff.mpr ⟨⟨11, by decide⟩, by rw [sec3P_v]; simp [sec3PCoords]⟩,
    mem_polygonVertices_iff.mpr ⟨⟨3, by decide⟩, by rw [sec3P_v]; simp [sec3PCoords]⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this
  · rintro _ ⟨t, ht, rfl⟩
    exact edge_eq_boundary_mem_rev (i := ⟨3, by decide⟩)
      (by rw [sec3CH_rot]; simp [sec3CHCoords]) (by rw [sec3CH_v]; simp [sec3CHCoords]) ht
  · intro hsub
    have hmid := hsub ⟨1 / 2, by norm_num, rfl⟩
    rw [sec3P_relInterior_eq.2] at hmid
    have hCH_lid : ∀ y ∈ polygonRelInterior sec3CH,
        0 < cross2D (intPt 1 (7003, 10000)) (intPt 1 (6997, 10001)) y := by
      intro y hy; rw [hB.1] at hy; have h3 := hy ⟨3, by decide⟩
      rw [sec3CH_v, sec3CH_rot] at h3; simpa [sec3CHCoords] using h3
    refine open_lid_notMem_closure_sdiff (Q := sec3A1)
      (p0 := intPt 1 (7003, 10000)) (p1 := intPt 1 (6997, 10001))
      (p2 := intPt 1 (6996, 2004)) (p3 := intPt 1 (7004, 1996))
      rfl (by rw [hP'.2]; exact subset_union_left.trans subset_union_left) sec3A1_chars.2.1
      (by rw [sec3A1_v]; simp [sec3A1Coords]) (by rw [sec3A1_v]; simp [sec3A1Coords])
      (by rw [sec3A1_v]; simp [sec3A1Coords]) (by rw [sec3A1_v]; simp [sec3A1Coords])
      hCH_lid ?_ ?_ ?_ hmid <;>
      (rw [cross2D_lineMap, cross2D_eq, cross2D_eq]; simp; norm_num)
  · rintro _ ⟨t, ht, rfl⟩
    exact edge_eq_boundary_mem_rev (i := ⟨0, by decide⟩)
      (by rw [sec3Pocket_rot]; simp [sec3PocketCoords])
      (by rw [sec3Pocket_v]; simp [sec3PocketCoords]) ht
  · intro x hx
    rw [Polygon.mem_boundary_iff] at hx
    obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx; have hiv' : iv < 9 := hiv
    rw [Polygon.edgePath, sec3Pocket_v, sec3Pocket_rot]
    interval_cases iv
    · left; rw [affineSegment_comm]; exact ⟨t, ht, by simp [sec3PocketCoords]⟩
    · right; exact edge_eq_boundary_mem_rev (i := ⟨10, by decide⟩)
        (by rw [sec3P_rot]; simp [sec3PCoords, sec3PocketCoords])
        (by rw [sec3P_v]; simp [sec3PCoords, sec3PocketCoords]) ht
    · right; exact edge_eq_boundary_mem_rev (i := ⟨9, by decide⟩)
        (by rw [sec3P_rot]; simp [sec3PCoords, sec3PocketCoords])
        (by rw [sec3P_v]; simp [sec3PCoords, sec3PocketCoords]) ht
    · right; exact edge_eq_boundary_mem_rev (i := ⟨8, by decide⟩)
        (by rw [sec3P_rot]; simp [sec3PCoords, sec3PocketCoords])
        (by rw [sec3P_v]; simp [sec3PCoords, sec3PocketCoords]) ht
    · right; exact edge_eq_boundary_mem_rev (i := ⟨7, by decide⟩)
        (by rw [sec3P_rot]; simp [sec3PCoords, sec3PocketCoords])
        (by rw [sec3P_v]; simp [sec3PCoords, sec3PocketCoords]) ht
    · right; exact edge_eq_boundary_mem_rev (i := ⟨6, by decide⟩)
        (by rw [sec3P_rot]; simp [sec3PCoords, sec3PocketCoords])
        (by rw [sec3P_v]; simp [sec3PCoords, sec3PocketCoords]) ht
    · right; exact edge_eq_boundary_mem_rev (i := ⟨5, by decide⟩)
        (by rw [sec3P_rot]; simp [sec3PCoords, sec3PocketCoords])
        (by rw [sec3P_v]; simp [sec3PCoords, sec3PocketCoords]) ht
    · right; exact edge_eq_boundary_mem_rev (i := ⟨4, by decide⟩)
        (by rw [sec3P_rot]; simp [sec3PCoords, sec3PocketCoords])
        (by rw [sec3P_v]; simp [sec3PCoords, sec3PocketCoords]) ht
    · right; exact edge_eq_boundary_mem_rev (i := ⟨3, by decide⟩)
        (by rw [sec3P_rot]; simp [sec3PCoords, sec3PocketCoords])
        (by rw [sec3P_v]; simp [sec3PCoords, sec3PocketCoords]) ht
  · intro z hz
    constructor
    · have hsubK : polygonRegion sec3Pocket ⊆ polygonRegion sec3CH := by
        rw [hP'.2, hB.2.2]
        refine union_subset (union_subset ?_ ?_) ?_
        · rw [sec3A1_chars.2.2]
          refine convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ _)
          obtain ⟨⟨jv, hjv⟩, rfl⟩ := mem_polygonVertices_iff.mp hy; have hjv' : jv < 4 := hjv
          rw [← hB.2.2, hB.2.1]; rintro ⟨iv, hiv⟩; have hiv' : iv < 6 := hiv
          rw [sec3A1_v, sec3CH_v, sec3CH_rot, cross2D_eq]
          interval_cases jv <;> interval_cases iv <;>
            (simp only [sec3A1Coords, sec3CHCoords, intPt_re, intPt_im]; norm_num)
        · rw [sec3A2_chars.2.2]
          refine convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ _)
          obtain ⟨⟨jv, hjv⟩, rfl⟩ := mem_polygonVertices_iff.mp hy; have hjv' : jv < 4 := hjv
          rw [← hB.2.2, hB.2.1]; rintro ⟨iv, hiv⟩; have hiv' : iv < 6 := hiv
          rw [sec3A2_v, sec3CH_v, sec3CH_rot, cross2D_eq]
          interval_cases jv <;> interval_cases iv <;>
            (simp only [sec3A2Coords, sec3CHCoords, intPt_re, intPt_im]; norm_num)
        · rw [sec3A3_chars.2.2]
          refine convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ _)
          obtain ⟨⟨jv, hjv⟩, rfl⟩ := mem_polygonVertices_iff.mp hy; have hjv' : jv < 5 := hjv
          rw [← hB.2.2, hB.2.1]; rintro ⟨iv, hiv⟩; have hiv' : iv < 6 := hiv
          rw [sec3A3_v, sec3CH_v, sec3CH_rot, cross2D_eq]
          interval_cases jv <;> interval_cases iv <;>
            (simp only [sec3A3Coords, sec3CHCoords, intPt_re, intPt_im]; norm_num)
      exact hsubK (relInterior_subset_region _ hz)
    · intro hzP
      rw [sec3P_relInterior_eq.2] at hzP
      have hdisj : Disjoint (polygonRelInterior sec3Pocket)
          (polygonRelInterior sec3CH \ polygonRegion sec3Pocket) :=
        Set.disjoint_left.mpr fun y hy1 hy2 ↦ hy2.2 (relInterior_subset_region _ hy1)
      exact notMem_closure_of_open_disjoint (isOpen_relInterior _) hdisj hz hzP

/-- `sec3Q` lies strictly inside `polygonRelInterior sec3Pocket`. -/
theorem sec3_Q_in_pocket : polygonRegion sec3Q ⊆ polygonRelInterior sec3Pocket := by
  have hQ_in_A3 : polygonRegion sec3Q ⊆ polygonRelInterior sec3A3 := by
    refine region_subset_relInterior_of_vertices sec3Q_chars.2.2 sec3A3_chars.1 fun ⟨jv, hjv⟩ ↦ ?_
    rw [sec3A3_chars.1]
    rintro ⟨iv, hiv⟩; have hjv' : jv < 4 := hjv; have hiv' : iv < 5 := hiv
    rw [sec3Q_v, sec3A3_v, sec3A3_rot, cross2D_eq]
    interval_cases jv <;> interval_cases iv <;> (simp [sec3QCoords, sec3A3Coords]; norm_num)
  rw [sec3Pocket_relInterior_eq.1]
  exact hQ_in_A3.trans (interior_maximal ((relInterior_subset_region sec3A3).trans
    subset_union_right) (isOpen_relInterior sec3A3))

/-- `V(sec3P) ∪ V(sec3Q)` satisfies strict `GeneralPosition`. -/
theorem sec3_generalPosition :
    GeneralPosition (polygonVertices sec3P.toPolygon ∪ polygonVertices sec3Q.toPolygon) := by
  have hgp := generalPosition_of_intGeneralPositionB (D := 1) (v := sec3AllVerts)
    (by norm_num) (by decide)
  refine hgp.mono ?_
  rintro x (hx | hx)
  · obtain ⟨⟨iv, hiv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx; have hiv' : iv < 13 := hiv
    rw [sec3P_v]
    refine ⟨⟨iv, by omega⟩, ?_⟩
    simp [sec3AllVerts, hiv']
  · obtain ⟨⟨iv, hiv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx; have hiv' : iv < 4 := hiv
    rw [sec3Q_v]
    refine ⟨⟨iv + 13, by omega⟩, ?_⟩
    have hnot : ¬ (iv + 13 < 13) := by omega
    simp [sec3AllVerts, hnot]

/-- `sec3Q` is placed alongside `sec3P` (`main.tex:322`). -/
theorem sec3_isAlongside : IsAlongside sec3P sec3Q := by
  rw [isAlongside_iff, sec3P_convexHull_eq]
  have hB_int := convex_interior_frontier_closure sec3CH_chars.1 sec3CH_chars.2.1
  rw [hB_int.1]
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro z hzP hzQ
    rw [sec3P_relInterior_eq.1] at hzP
    exact hzP.2 (relInterior_subset_region _ (sec3_Q_in_pocket hzQ))
  · refine ⟨intPt 1 (2502, 5599), ?_, ?_⟩
    · rw [sec3CH_chars.1]
      rintro ⟨iv, hiv⟩; have hiv' : iv < 6 := hiv
      rw [sec3CH_v, sec3CH_rot, cross2D_eq]
      interval_cases iv <;> (simp [sec3CHCoords]; norm_num)
    · have h := vertex_mem_region sec3Q ⟨0, by decide⟩
      rw [sec3Q_v] at h; simpa [sec3QCoords] using h

/-- **Unconditional non-vacuity of Section 3 Case (ii) standing hypotheses (`main.tex:322, 403`):**
there exist planar simple polygons `P, Q, P'` in strict `GeneralPosition (V(P) ∪ V(Q))` with
`IsAlongside P Q`, `IsPocketWithLid P P' p₁ p₂`, and `polygonRegion Q ⊆ polygonRelInterior P'`. -/
theorem sec3_standing_hypotheses_nonvacuous :
    ∃ (P Q P' : PlanarSimplePolygon) (p₁ p₂ : ℂ),
      GeneralPosition (polygonVertices P.toPolygon ∪ polygonVertices Q.toPolygon) ∧
      IsAlongside P Q ∧
      IsPocketWithLid P P' p₁ p₂ ∧
      polygonRegion Q ⊆ polygonRelInterior P' :=
  ⟨sec3P, sec3Q, sec3Pocket, intPt 1 (6997, 10001), intPt 1 (7003, 10000),
    sec3_generalPosition, sec3_isAlongside, sec3_isPocket, sec3_Q_in_pocket⟩

/-- `q_low = (2502, 5599)` is a vertex of `sec3Q` and **uniquely** maximizes `pointLineDist` from
the lid line `p₁p₂ = (6997, 10001)–(7003, 10000)` over all vertices of `sec3Q` (`main.tex:404`). -/
theorem sec3_qlow_unique_farthest :
    intPt 1 (2502, 5599) ∈ polygonVertices sec3Q.toPolygon ∧
    ∀ q ∈ polygonVertices sec3Q.toPolygon, q ≠ intPt 1 (2502, 5599) →
      pointLineDist q (intPt 1 (6997, 10001)) (intPt 1 (7003, 10000)) <
        pointLineDist (intPt 1 (2502, 5599)) (intPt 1 (6997, 10001)) (intPt 1 (7003, 10000)) := by
  refine ⟨mem_polygonVertices_iff.mpr ⟨⟨0, by decide⟩, by rw [sec3Q_v]; simp [sec3QCoords]⟩, ?_⟩
  intro q hq hne
  obtain ⟨⟨iv, hiv⟩, rfl⟩ := mem_polygonVertices_iff.mp hq; have hiv' : iv < 4 := hiv
  rw [sec3Q_v] at hne ⊢
  have hne_lid : intPt 1 (6997, 10001) ≠ intPt 1 (7003, 10000) := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [pointLineDist_lt_pointLineDist_iff hne_lid]
  interval_cases iv
  · exact absurd (by simp [sec3QCoords]) hne
  · rw [cross2D_eq, cross2D_eq]; simp only [sec3QCoords, intPt_re, intPt_im]; norm_num
  · rw [cross2D_eq, cross2D_eq]; simp only [sec3QCoords, intPt_re, intPt_im]; norm_num
  · rw [cross2D_eq, cross2D_eq]; simp only [sec3QCoords, intPt_re, intPt_im]; norm_num

/-! ### Public coordinate projection and region-bound API lemmas -/

/-- Coordinate `0` of `sec3CH`. -/
theorem sec3CHCoords_0 : sec3CHCoords 0 = (0, 0) := by rfl
/-- Coordinate `1` of `sec3CH`. -/
theorem sec3CHCoords_1 : sec3CHCoords 1 = (10000, -100) := by rfl
/-- Coordinate `2` of `sec3CH`. -/
theorem sec3CHCoords_2 : sec3CHCoords 2 = (10010, 9000) := by rfl
/-- Coordinate `3` of `sec3CH`. -/
theorem sec3CHCoords_3 : sec3CHCoords 3 = (7003, 10000) := by rfl
/-- Coordinate `4` of `sec3CH`. -/
theorem sec3CHCoords_4 : sec3CHCoords 4 = (6997, 10001) := by rfl
/-- Coordinate `5` of `sec3CH`. -/
theorem sec3CHCoords_5 : sec3CHCoords 5 = (-10, 9005) := by rfl

/-- Coordinate `0` of `sec3A1`. -/
theorem sec3A1Coords_0 : sec3A1Coords 0 = (7003, 10000) := by rfl
/-- Coordinate `1` of `sec3A1`. -/
theorem sec3A1Coords_1 : sec3A1Coords 1 = (6997, 10001) := by rfl
/-- Coordinate `2` of `sec3A1`. -/
theorem sec3A1Coords_2 : sec3A1Coords 2 = (6996, 2004) := by rfl
/-- Coordinate `3` of `sec3A1`. -/
theorem sec3A1Coords_3 : sec3A1Coords 3 = (7004, 1996) := by rfl

/-- Coordinate `0` of `sec3A2`. -/
theorem sec3A2Coords_0 : sec3A2Coords 0 = (7004, 1996) := by rfl
/-- Coordinate `1` of `sec3A2`. -/
theorem sec3A2Coords_1 : sec3A2Coords 1 = (6996, 2004) := by rfl
/-- Coordinate `2` of `sec3A2`. -/
theorem sec3A2Coords_2 : sec3A2Coords 2 = (4004, 2002) := by rfl
/-- Coordinate `3` of `sec3A2`. -/
theorem sec3A2Coords_3 : sec3A2Coords 3 = (4002, 1994) := by rfl

/-- Coordinate `0` of `sec3A3`. -/
theorem sec3A3Coords_0 : sec3A3Coords 0 = (997, 1997) := by rfl
/-- Coordinate `1` of `sec3A3`. -/
theorem sec3A3Coords_1 : sec3A3Coords 1 = (4002, 1994) := by rfl
/-- Coordinate `2` of `sec3A3`. -/
theorem sec3A3Coords_2 : sec3A3Coords 2 = (4004, 2002) := by rfl
/-- Coordinate `3` of `sec3A3`. -/
theorem sec3A3Coords_3 : sec3A3Coords 3 = (4003, 8004) := by rfl
/-- Coordinate `4` of `sec3A3`. -/
theorem sec3A3Coords_4 : sec3A3Coords 4 = (996, 8005) := by rfl

/-- Coordinate `0` of `sec3Q`. -/
theorem sec3QCoords_0 : sec3QCoords 0 = (2502, 5599) := by rfl
/-- Coordinate `1` of `sec3Q`. -/
theorem sec3QCoords_1 : sec3QCoords 1 = (3999, 6001) := by rfl
/-- Coordinate `2` of `sec3Q`. -/
theorem sec3QCoords_2 : sec3QCoords 2 = (2501, 8000) := by rfl
/-- Coordinate `3` of `sec3Q`. -/
theorem sec3QCoords_3 : sec3QCoords 3 = (1001, 6003) := by rfl

/-- Any point in the box `[900, 7050] × [1900, 8100]` lies in `polygonRelInterior sec3CH`. -/
theorem mem_sec3CH_relInt_of_box {p : ℂ}
    (hx1 : 900 ≤ p.re) (hx2 : p.re ≤ 7050) (hy1 : 1900 ≤ p.im) (hy2 : p.im ≤ 8100) :
    p ∈ polygonRelInterior sec3CH := by
  rw [sec3CH_chars.1]
  rintro ⟨iv, hiv⟩; have hiv' : iv < 6 := hiv
  rw [sec3CH_v, sec3CH_rot, cross2D_eq]
  interval_cases iv <;> (simp [sec3CHCoords]; linarith)

/-- Any point in the vertical shaft box `[6975, 7025] × [1900, 9992]` lies in
`polygonRelInterior sec3CH`. -/
theorem mem_sec3CH_relInt_of_shaft {p : ℂ}
    (hx1 : 6975 ≤ p.re) (hx2 : p.re ≤ 7025) (hy1 : 1900 ≤ p.im) (hy2 : p.im ≤ 9992) :
    p ∈ polygonRelInterior sec3CH := by
  rw [sec3CH_chars.1]
  rintro ⟨iv, hiv⟩; have hiv' : iv < 6 := hiv
  rw [sec3CH_v, sec3CH_rot, cross2D_eq]
  interval_cases iv <;> (simp [sec3CHCoords]; linarith)

/-- Axis-aligned bounding box of the shaft piece `sec3A1`. -/
theorem sec3A1_bounds {p : ℂ} (hp : p ∈ polygonRegion sec3A1) :
    6996 ≤ p.re ∧ p.re ≤ 7004 ∧ 1996 ≤ p.im ∧ p.im ≤ 10001 := by
  rw [sec3A1_chars.2.1] at hp
  have h0 := hp ⟨0, by decide⟩; have h1 := hp ⟨1, by decide⟩
  have h2 := hp ⟨2, by decide⟩; have h3 := hp ⟨3, by decide⟩
  rw [sec3A1_v, sec3A1_rot, cross2D_eq] at h0 h1 h2 h3
  simp [sec3A1Coords] at h0 h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Axis-aligned bounding box of the bottom-corridor piece `sec3A2`. -/
theorem sec3A2_bounds {p : ℂ} (hp : p ∈ polygonRegion sec3A2) :
    4002 ≤ p.re ∧ p.re ≤ 7004 ∧ 1994 ≤ p.im ∧ p.im ≤ 2004 := by
  rw [sec3A2_chars.2.1] at hp
  have h0 := hp ⟨0, by decide⟩; have h1 := hp ⟨1, by decide⟩
  have h2 := hp ⟨2, by decide⟩; have h3 := hp ⟨3, by decide⟩
  rw [sec3A2_v, sec3A2_rot, cross2D_eq] at h0 h1 h2 h3
  simp [sec3A2Coords] at h0 h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Axis-aligned bounding box of the left-chamber piece `sec3A3`. -/
theorem sec3A3_bounds {p : ℂ} (hp : p ∈ polygonRegion sec3A3) :
    996 ≤ p.re ∧ p.re ≤ 4004 ∧ 1994 ≤ p.im ∧ p.im ≤ 8005 := by
  rw [sec3A3_chars.2.1] at hp
  have h0 := hp ⟨0, by decide⟩; have h1 := hp ⟨1, by decide⟩
  have h2 := hp ⟨2, by decide⟩; have h3 := hp ⟨3, by decide⟩; have h4 := hp ⟨4, by decide⟩
  rw [sec3A3_v, sec3A3_rot, cross2D_eq] at h0 h1 h2 h3 h4
  simp [sec3A3Coords] at h0 h1 h2 h3 h4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end Papers.arxiv_2411_10043
