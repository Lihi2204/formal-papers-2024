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

public import Papers.arxiv_2411_10043.Section3Geometry

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3 Valid Simple Competitor `sec3R0` (`arXiv:2411.10043`)

This module constructs the 13-vertex valid simple competitor `sec3R0` (obtained by excising the
9-vertex excavation `sec3E` from `sec3CH`) for the Section 3 J-hook pocket counterexample in
`Section3Geometry`, proving that `sec3R0` satisfies all feasibility conditions of
`IsRelativeHullAlongside sec3P sec3Q` with Euclidean perimeter at most `74348`.

## Main definitions

- `sec3E`, `sec3R0`: simple excavation and feasible competitor polygon avoiding `q_low`.

## Main results

- `sec3R0_valid`: `sec3R0` satisfies all feasibility conditions of
  `IsRelativeHullAlongside sec3P sec3Q`.
- `sec3R0_perimeter_le`: `polygonPerimeter sec3R0.toPolygon ≤ 74348`.
-/

public section

namespace Papers.arxiv_2411_10043

open Set

/-- `ℕ`-indexed vertices of the 9-vertex simple excavation `sec3E` defining `sec3R0`. -/
@[expose]
def sec3ECoords : ℕ → ℤ × ℤ
  | 0 => (7003, 10000) | 1 => (6997, 10001) | 2 => (6996, 2004)
  | 3 => (4004, 2002) | 4 => (3999, 6001) | 5 => (2501, 8000)
  | 6 => (1001, 6003) | 7 => (4003, 1998) | _ => (7000, 2000)

/-- `ℕ`-indexed vertices of the 13-vertex simple competitor `sec3R0` (`CH(P) \ sec3E`). -/
@[expose]
def sec3R0Coords : ℕ → ℤ × ℤ
  | 0 => (0, 0) | 1 => (10000, -100) | 2 => (10010, 9000) | 3 => (7003, 10000)
  | 4 => (7000, 2000) | 5 => (4003, 1998) | 6 => (1001, 6003) | 7 => (2501, 8000)
  | 8 => (3999, 6001) | 9 => (4004, 2002) | 10 => (6996, 2004) | 11 => (6997, 10001)
  | _ => (-10, 9005)

/-- Convex piece `E₁` (excavation right shaft) of `sec3E`. -/
@[expose]
def sec3E1Coords : ℕ → ℤ × ℤ
  | 0 => (7003, 10000) | 1 => (6997, 10001) | 2 => (6996, 2004) | _ => (7000, 2000)

/-- Convex piece `E₂` (excavation bottom corridor) of `sec3E`. -/
@[expose]
def sec3E2Coords : ℕ → ℤ × ℤ
  | 0 => (7000, 2000) | 1 => (6996, 2004) | 2 => (4004, 2002) | _ => (4003, 1998)

/-- Convex piece `E₃` (excavation chamber hull containing `sec3Q`) of `sec3E`. -/
@[expose]
def sec3E3Coords : ℕ → ℤ × ℤ
  | 0 => (4003, 1998) | 1 => (4004, 2002) | 2 => (3999, 6001)
  | 3 => (2501, 8000) | _ => (1001, 6003)

/-- 9-vertex simple excavation `E` inside `sec3Pocket` enclosing `sec3Q`. -/
noncomputable def sec3E : PlanarSimplePolygon :=
  ⟨9, intPolygon 1 (fun i : Fin 9 ↦ sec3ECoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- 13-vertex valid simple competitor `R₀` avoiding `q_low` (`perimeter ≤ 74348`). -/
noncomputable def sec3R0 : PlanarSimplePolygon :=
  ⟨13, intPolygon 1 (fun i : Fin 13 ↦ sec3R0Coords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Convex piece `E₁` of `sec3E`. -/
noncomputable def sec3E1 : PlanarSimplePolygon :=
  ⟨4, intPolygon 1 (fun i : Fin 4 ↦ sec3E1Coords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Convex piece `E₂` of `sec3E`. -/
noncomputable def sec3E2 : PlanarSimplePolygon :=
  ⟨4, intPolygon 1 (fun i : Fin 4 ↦ sec3E2Coords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Convex piece `E₃` of `sec3E`. -/
noncomputable def sec3E3 : PlanarSimplePolygon :=
  ⟨5, intPolygon 1 (fun i : Fin 5 ↦ sec3E3Coords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩


private theorem sec3E_v (i : Fin sec3E.numVertices) :
    sec3E.toPolygon i = intPt 1 (sec3ECoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 9 ↦ sec3ECoords k.val) i

private theorem sec3E_rot (i : Fin sec3E.numVertices) :
    sec3E.toPolygon (finRotate sec3E.numVertices i) =
      intPt 1 (sec3ECoords ((i.val + 1) % 9)) := by
  rw [sec3E_v, finRotate_val_of_eq (n := sec3E.numVertices) (m := 9) rfl]

private theorem sec3R0_v (i : Fin sec3R0.numVertices) :
    sec3R0.toPolygon i = intPt 1 (sec3R0Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 13 ↦ sec3R0Coords k.val) i

private theorem sec3R0_rot (i : Fin sec3R0.numVertices) :
    sec3R0.toPolygon (finRotate sec3R0.numVertices i) =
      intPt 1 (sec3R0Coords ((i.val + 1) % 13)) := by
  rw [sec3R0_v, finRotate_val_of_eq (n := sec3R0.numVertices) (m := 13) rfl]

private theorem sec3E1_v (i : Fin sec3E1.numVertices) :
    sec3E1.toPolygon i = intPt 1 (sec3E1Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 4 ↦ sec3E1Coords k.val) i

private theorem sec3E1_rot (i : Fin sec3E1.numVertices) :
    sec3E1.toPolygon (finRotate sec3E1.numVertices i) =
      intPt 1 (sec3E1Coords ((i.val + 1) % 4)) := by
  rw [sec3E1_v, finRotate_val_of_eq (n := sec3E1.numVertices) (m := 4) rfl]

private theorem sec3E2_v (i : Fin sec3E2.numVertices) :
    sec3E2.toPolygon i = intPt 1 (sec3E2Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 4 ↦ sec3E2Coords k.val) i

private theorem sec3E2_rot (i : Fin sec3E2.numVertices) :
    sec3E2.toPolygon (finRotate sec3E2.numVertices i) =
      intPt 1 (sec3E2Coords ((i.val + 1) % 4)) := by
  rw [sec3E2_v, finRotate_val_of_eq (n := sec3E2.numVertices) (m := 4) rfl]

private theorem sec3E3_v (i : Fin sec3E3.numVertices) :
    sec3E3.toPolygon i = intPt 1 (sec3E3Coords i.val) :=
  intPolygon_apply 1 (fun k : Fin 5 ↦ sec3E3Coords k.val) i

private theorem sec3E3_rot (i : Fin sec3E3.numVertices) :
    sec3E3.toPolygon (finRotate sec3E3.numVertices i) =
      intPt 1 (sec3E3Coords ((i.val + 1) % 5)) := by
  rw [sec3E3_v, finRotate_val_of_eq (n := sec3E3.numVertices) (m := 5) rfl]


private theorem sec3E1_chars :
    polygonRelInterior sec3E1 =
      {z : ℂ | ∀ i : Fin sec3E1.numVertices,
        0 < cross2D (sec3E1.toPolygon i) (sec3E1.toPolygon (finRotate sec3E1.numVertices i)) z} ∧
    polygonRegion sec3E1 =
      {z : ℂ | ∀ i : Fin sec3E1.numVertices,
        0 ≤ cross2D (sec3E1.toPolygon i) (sec3E1.toPolygon (finRotate sec3E1.numVertices i)) z} ∧
    polygonRegion sec3E1 = convexHull ℝ (polygonVertices sec3E1.toPolygon) :=
  convexPolygon_relInterior_and_region sec3E1 (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 4 ↦ sec3E1Coords k.val)
      (by norm_num) (by decide))

private theorem sec3E2_chars :
    polygonRelInterior sec3E2 =
      {z : ℂ | ∀ i : Fin sec3E2.numVertices,
        0 < cross2D (sec3E2.toPolygon i) (sec3E2.toPolygon (finRotate sec3E2.numVertices i)) z} ∧
    polygonRegion sec3E2 =
      {z : ℂ | ∀ i : Fin sec3E2.numVertices,
        0 ≤ cross2D (sec3E2.toPolygon i) (sec3E2.toPolygon (finRotate sec3E2.numVertices i)) z} ∧
    polygonRegion sec3E2 = convexHull ℝ (polygonVertices sec3E2.toPolygon) :=
  convexPolygon_relInterior_and_region sec3E2 (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 4 ↦ sec3E2Coords k.val)
      (by norm_num) (by decide))

private theorem sec3E3_chars :
    polygonRelInterior sec3E3 =
      {z : ℂ | ∀ i : Fin sec3E3.numVertices,
        0 < cross2D (sec3E3.toPolygon i) (sec3E3.toPolygon (finRotate sec3E3.numVertices i)) z} ∧
    polygonRegion sec3E3 =
      {z : ℂ | ∀ i : Fin sec3E3.numVertices,
        0 ≤ cross2D (sec3E3.toPolygon i) (sec3E3.toPolygon (finRotate sec3E3.numVertices i)) z} ∧
    polygonRegion sec3E3 = convexHull ℝ (polygonVertices sec3E3.toPolygon) :=
  convexPolygon_relInterior_and_region sec3E3 (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 5 ↦ sec3E3Coords k.val)
      (by norm_num) (by decide))


private theorem sec3E_relInterior_eq :
    polygonRelInterior sec3E =
      interior (polygonRegion sec3E1 ∪ polygonRegion sec3E2 ∪ polygonRegion sec3E3) ∧
    polygonRegion sec3E =
      polygonRegion sec3E1 ∪ polygonRegion sec3E2 ∪ polygonRegion sec3E3 := by
  have h1 := sec3E1_chars
  have h2 := sec3E2_chars
  have h3 := sec3E3_chars
  have hi1 := convex_interior_frontier_closure h1.1 h1.2.1
  have hi2 := convex_interior_frontier_closure h2.1 h2.2.1
  have hi3 := convex_interior_frontier_closure h3.1 h3.2.1
  set K := polygonRegion sec3E1 ∪ polygonRegion sec3E2 ∪ polygonRegion sec3E3
  have hw_up : (⟨0, 1⟩ : ℂ) ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
  have hw_dn : (⟨0, -1⟩ : ℂ) ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
  apply union3_relInterior_and_region hi1.2.2.1 hi2.2.2.1 hi3.2.2.1
  · rw [Set.disjoint_right]
    intro z hzE
    rw [Polygon.mem_boundary_iff] at hzE
    obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hzE
    have hiv' : iv < 9 := hiv
    rw [Polygon.edgePath, sec3E_v, sec3E_rot, AffineMap.lineMap_apply_module]
    interval_cases iv
    · refine notMem_interior_of_escape_dir hw_up fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨0, by decide⟩
        rw [sec3E1_v, sec3E1_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3E2_v, sec3E2_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3E3_v, sec3E3_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_up fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3E1_v, sec3E1_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3E2_v, sec3E2_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3E3_v, sec3E3_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_up fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3E1_v, sec3E1_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3E2_v, sec3E2_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3E3_v, sec3E3_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_up fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3E1_v, sec3E1_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3E2_v, sec3E2_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3E3_v, sec3E3_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_up fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3E1_v, sec3E1_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3E2_v, sec3E2_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3E3_v, sec3E3_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_up fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3E1_v, sec3E1_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3E2_v, sec3E2_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨3, by decide⟩
        rw [sec3E3_v, sec3E3_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_dn fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3E1_v, sec3E1_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he2 := h ⟨2, by decide⟩; have he3 := h ⟨3, by decide⟩
        rw [sec3E2_v, sec3E2_rot, cross2D_eq] at he2 he3
        simp [sec3ECoords, sec3E2Coords] at he2 he3; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨4, by decide⟩
        rw [sec3E3_v, sec3E3_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_dn fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨2, by decide⟩
        rw [sec3E1_v, sec3E1_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he := h ⟨3, by decide⟩
        rw [sec3E2_v, sec3E2_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E2Coords] at he; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨0, by decide⟩
        rw [sec3E3_v, sec3E3_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E3Coords] at he; linarith [ht.1, ht.2]
    · refine notMem_interior_of_escape_dir hw_dn fun δ hδ _ hmem ↦ ?_
      rcases hmem with (h | h) | h
      · rw [h1.2.1] at h; have he := h ⟨3, by decide⟩
        rw [sec3E1_v, sec3E1_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E1Coords] at he; linarith [ht.1, ht.2]
      · rw [h2.2.1] at h; have he0 := h ⟨0, by decide⟩; have he3 := h ⟨3, by decide⟩
        rw [sec3E2_v, sec3E2_rot, cross2D_eq] at he0 he3
        simp [sec3ECoords, sec3E2Coords] at he0 he3; linarith [ht.1, ht.2]
      · rw [h3.2.1] at h; have he := h ⟨1, by decide⟩
        rw [sec3E3_v, sec3E3_rot, cross2D_eq] at he
        simp [sec3ECoords, sec3E3Coords] at he; linarith [ht.1, ht.2]
  · intro x hx
    have hfr := frontier_interior_union3_subset
      (polygonRegion sec3E1) (polygonRegion sec3E2) (polygonRegion sec3E3) hx
    rw [hi1.2.1, hi2.2.1, hi3.2.1] at hfr
    have hxNotInt : x ∉ interior K := by
      have hx2 := hx.2; rwa [interior_interior] at hx2
    have hdiag1_bd : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap (intPt 1 (6996, 2004)) (intPt 1 (7000, 2000)) t ∉ interior K →
        AffineMap.lineMap (intPt 1 (6996, 2004)) (intPt 1 (7000, 2000)) t ∈
          sec3E.toPolygon.boundary ℝ := by
      intro t ht hnot
      by_cases ht0 : t = 0
      · subst ht0; simp only [AffineMap.lineMap_apply_zero]
        have h := sec3E.toPolygon.apply_mem_boundary ℝ ⟨2, by decide⟩
        rw [sec3E_v] at h; simpa [sec3ECoords] using h
      · by_cases ht1 : t = 1
        · subst ht1; simp only [AffineMap.lineMap_apply_one]
          have h := sec3E.toPolygon.apply_mem_boundary ℝ ⟨8, by decide⟩
          rw [sec3E_v] at h; simpa [sec3ECoords] using h
        · exfalso; apply hnot
          have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have htlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
          refine interior_mono subset_union_left (mem_interior_union_of_shared_edge h1.2.1 h2.2.1
            (iA := ⟨2, by decide⟩) (iB := ⟨0, by decide⟩)
            (by rw [sec3E1_v, sec3E2_rot]; simp [sec3E1Coords, sec3E2Coords])
            (by rw [sec3E1_rot, sec3E2_v]; simp [sec3E1Coords, sec3E2Coords]) ?_ ?_)
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 4 := hiv
            rw [sec3E1_v, sec3E1_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv
            · simp [sec3E1Coords]; linarith
            · simp [sec3E1Coords]; linarith
            · exact absurd (Fin.ext rfl) hne
            · simp [sec3E1Coords]; linarith
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 4 := hiv
            rw [sec3E2_v, sec3E2_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv
            · exact absurd (Fin.ext rfl) hne
            · simp [sec3E2Coords]; linarith
            · simp [sec3E2Coords]; linarith
            · simp [sec3E2Coords]; linarith
    have hdiag2_bd : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap (intPt 1 (4004, 2002)) (intPt 1 (4003, 1998)) t ∉ interior K →
        AffineMap.lineMap (intPt 1 (4004, 2002)) (intPt 1 (4003, 1998)) t ∈
          sec3E.toPolygon.boundary ℝ := by
      intro t ht hnot
      by_cases ht0 : t = 0
      · subst ht0; simp only [AffineMap.lineMap_apply_zero]
        have h := sec3E.toPolygon.apply_mem_boundary ℝ ⟨3, by decide⟩
        rw [sec3E_v] at h; simpa [sec3ECoords] using h
      · by_cases ht1 : t = 1
        · subst ht1; simp only [AffineMap.lineMap_apply_one]
          have h := sec3E.toPolygon.apply_mem_boundary ℝ ⟨7, by decide⟩
          rw [sec3E_v] at h; simpa [sec3ECoords] using h
        · exfalso; apply hnot
          have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have htlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
          have hsub : polygonRegion sec3E2 ∪ polygonRegion sec3E3 ⊆ K :=
            union_subset (subset_union_right.trans subset_union_left) subset_union_right
          refine interior_mono hsub (mem_interior_union_of_shared_edge h2.2.1 h3.2.1
            (iA := ⟨2, by decide⟩) (iB := ⟨0, by decide⟩)
            (by rw [sec3E2_v, sec3E3_rot]; simp [sec3E2Coords, sec3E3Coords])
            (by rw [sec3E2_rot, sec3E3_v]; simp [sec3E2Coords, sec3E3Coords]) ?_ ?_)
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 4 := hiv
            rw [sec3E2_v, sec3E2_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv
            · simp [sec3E2Coords]; linarith
            · simp [sec3E2Coords]; linarith
            · exact absurd (Fin.ext rfl) hne
            · simp [sec3E2Coords]; linarith
          · rintro ⟨iv, hiv⟩ hne; have hiv' : iv < 5 := hiv
            rw [sec3E3_v, sec3E3_rot, cross2D_lineMap, cross2D_eq, cross2D_eq]
            interval_cases iv
            · exact absurd (Fin.ext rfl) hne
            · simp [sec3E3Coords]; linarith
            · simp [sec3E3Coords]; linarith
            · simp [sec3E3Coords]; linarith
            · simp [sec3E3Coords]; linarith
    rcases hfr with (hx1 | hx2) | hx3
    · rw [Polygon.mem_boundary_iff] at hx1
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx1; have hiv' : iv < 4 := hiv
      rw [Polygon.edgePath, sec3E1_v, sec3E1_rot] at hxNotInt ⊢
      interval_cases iv
      · exact edge_eq_boundary_mem (i := ⟨0, by decide⟩)
          (by rw [sec3E_v]; simp [sec3ECoords, sec3E1Coords])
          (by rw [sec3E_rot]; simp [sec3ECoords, sec3E1Coords]) ht
      · exact edge_eq_boundary_mem (i := ⟨1, by decide⟩)
          (by rw [sec3E_v]; simp [sec3ECoords, sec3E1Coords])
          (by rw [sec3E_rot]; simp [sec3ECoords, sec3E1Coords]) ht
      · simp only [sec3E1Coords] at hxNotInt ⊢; exact hdiag1_bd ht hxNotInt
      · exact edge_eq_boundary_mem (i := ⟨8, by decide⟩)
          (by rw [sec3E_v]; simp [sec3ECoords, sec3E1Coords])
          (by rw [sec3E_rot]; simp [sec3ECoords, sec3E1Coords]) ht
    · rw [Polygon.mem_boundary_iff] at hx2
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx2; have hiv' : iv < 4 := hiv
      rw [Polygon.edgePath, sec3E2_v, sec3E2_rot] at hxNotInt ⊢
      interval_cases iv
      · simp only [sec3E2Coords] at hxNotInt ⊢
        rw [← AffineMap.lineMap_apply_one_sub] at hxNotInt ⊢
        exact hdiag1_bd ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩ hxNotInt
      · exact edge_eq_boundary_mem (i := ⟨2, by decide⟩)
          (by rw [sec3E_v]; simp [sec3ECoords, sec3E2Coords])
          (by rw [sec3E_rot]; simp [sec3ECoords, sec3E2Coords]) ht
      · simp only [sec3E2Coords] at hxNotInt ⊢; exact hdiag2_bd ht hxNotInt
      · exact edge_eq_boundary_mem (i := ⟨7, by decide⟩)
          (by rw [sec3E_v]; simp [sec3ECoords, sec3E2Coords])
          (by rw [sec3E_rot]; simp [sec3ECoords, sec3E2Coords]) ht
    · rw [Polygon.mem_boundary_iff] at hx3
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx3; have hiv' : iv < 5 := hiv
      rw [Polygon.edgePath, sec3E3_v, sec3E3_rot] at hxNotInt ⊢
      interval_cases iv
      · simp only [sec3E3Coords] at hxNotInt ⊢
        rw [← AffineMap.lineMap_apply_one_sub] at hxNotInt ⊢
        exact hdiag2_bd ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩ hxNotInt
      · exact edge_eq_boundary_mem (i := ⟨3, by decide⟩)
          (by rw [sec3E_v]; simp [sec3ECoords, sec3E3Coords])
          (by rw [sec3E_rot]; simp [sec3ECoords, sec3E3Coords]) ht
      · exact edge_eq_boundary_mem (i := ⟨4, by decide⟩)
          (by rw [sec3E_v]; simp [sec3ECoords, sec3E3Coords])
          (by rw [sec3E_rot]; simp [sec3ECoords, sec3E3Coords]) ht
      · exact edge_eq_boundary_mem (i := ⟨5, by decide⟩)
          (by rw [sec3E_v]; simp [sec3ECoords, sec3E3Coords])
          (by rw [sec3E_rot]; simp [sec3ECoords, sec3E3Coords]) ht
      · exact edge_eq_boundary_mem (i := ⟨6, by decide⟩)
          (by rw [sec3E_v]; simp [sec3ECoords, sec3E3Coords])
          (by rw [sec3E_rot]; simp [sec3ECoords, sec3E3Coords]) ht


private theorem sec3R0_relInterior_eq :
    polygonRelInterior sec3R0 = polygonRelInterior sec3CH \ polygonRegion sec3E ∧
    polygonRegion sec3R0 = closure (polygonRelInterior sec3CH \ polygonRegion sec3E) := by
  have hB := sec3CH_chars
  have hB_int := convex_interior_frontier_closure hB.1 hB.2.1
  have hE := sec3E_relInterior_eq
  have hE1 := sec3E1_chars
  have hE_fr : frontier (polygonRegion sec3E) ⊆ sec3E.toPolygon.boundary ℝ := by
    rw [frontier, (isClosed_region sec3E).closure_eq]
    intro x ⟨hxR, hxNot⟩
    rw [← relInterior_union_boundary] at hxR
    refine hxR.resolve_left fun hxInt ↦ hxNot ?_
    exact interior_maximal (relInterior_subset_region _) (isOpen_relInterior _) hxInt
  apply excisedPolygon_relInterior_and_region (isClosed_region sec3E)
  · refine ⟨⟨5000, 5000⟩, mem_sec3CH_relInt_of_box (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), ?_⟩
    rw [hE.2]; rintro ((h | h) | h)
    · rw [sec3E1_chars.2.1] at h; have he := h ⟨1, by decide⟩
      rw [sec3E1_v, sec3E1_rot, cross2D_eq] at he; simp [sec3E1Coords] at he; linarith
    · rw [sec3E2_chars.2.1] at h; have he := h ⟨1, by decide⟩
      rw [sec3E2_v, sec3E2_rot, cross2D_eq] at he; simp [sec3E2Coords] at he; linarith
    · rw [sec3E3_chars.2.1] at h; have he := h ⟨1, by decide⟩
      rw [sec3E3_v, sec3E3_rot, cross2D_eq] at he; simp [sec3E3Coords] at he; linarith
  · rw [Set.disjoint_left]
    intro z ⟨hzB, hzNot⟩ hzR
    rw [Polygon.mem_boundary_iff] at hzR
    obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hzR; have hiv' : iv < 13 := hiv
    interval_cases iv
    · exact edge_notMem_convex_relInterior hB.1
        (j := ⟨0, by rw [sec3CH_numVertices]; decide⟩) (k := ⟨0, hiv⟩)
        (by rw [sec3R0_v, sec3CH_v]; simp [sec3R0Coords, sec3CHCoords_0])
        (by rw [sec3R0_rot, sec3CH_rot]; simp [sec3R0Coords, sec3CHCoords_1]) ht hzB
    · exact edge_notMem_convex_relInterior hB.1
        (j := ⟨1, by rw [sec3CH_numVertices]; decide⟩) (k := ⟨1, hiv⟩)
        (by rw [sec3R0_v, sec3CH_v]; simp [sec3R0Coords, sec3CHCoords_1])
        (by rw [sec3R0_rot, sec3CH_rot]; simp [sec3R0Coords, sec3CHCoords_2]) ht hzB
    · exact edge_notMem_convex_relInterior hB.1
        (j := ⟨2, by rw [sec3CH_numVertices]; decide⟩) (k := ⟨2, hiv⟩)
        (by rw [sec3R0_v, sec3CH_v]; simp [sec3R0Coords, sec3CHCoords_2])
        (by rw [sec3R0_rot, sec3CH_rot]; simp [sec3R0Coords, sec3CHCoords_3]) ht hzB
    · exact hzNot (boundary_subset_region sec3E
        (by rw [Polygon.edgePath, sec3R0_v, sec3R0_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨8, by decide⟩)
              (by rw [sec3E_rot]; simp [sec3R0Coords, sec3ECoords])
              (by rw [sec3E_v]; simp [sec3R0Coords, sec3ECoords]) ht))
    · exact hzNot (boundary_subset_region sec3E
        (by rw [Polygon.edgePath, sec3R0_v, sec3R0_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨7, by decide⟩)
              (by rw [sec3E_rot]; simp [sec3R0Coords, sec3ECoords])
              (by rw [sec3E_v]; simp [sec3R0Coords, sec3ECoords]) ht))
    · exact hzNot (boundary_subset_region sec3E
        (by rw [Polygon.edgePath, sec3R0_v, sec3R0_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨6, by decide⟩)
              (by rw [sec3E_rot]; simp [sec3R0Coords, sec3ECoords])
              (by rw [sec3E_v]; simp [sec3R0Coords, sec3ECoords]) ht))
    · exact hzNot (boundary_subset_region sec3E
        (by rw [Polygon.edgePath, sec3R0_v, sec3R0_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨5, by decide⟩)
              (by rw [sec3E_rot]; simp [sec3R0Coords, sec3ECoords])
              (by rw [sec3E_v]; simp [sec3R0Coords, sec3ECoords]) ht))
    · exact hzNot (boundary_subset_region sec3E
        (by rw [Polygon.edgePath, sec3R0_v, sec3R0_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨4, by decide⟩)
              (by rw [sec3E_rot]; simp [sec3R0Coords, sec3ECoords])
              (by rw [sec3E_v]; simp [sec3R0Coords, sec3ECoords]) ht))
    · exact hzNot (boundary_subset_region sec3E
        (by rw [Polygon.edgePath, sec3R0_v, sec3R0_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨3, by decide⟩)
              (by rw [sec3E_rot]; simp [sec3R0Coords, sec3ECoords])
              (by rw [sec3E_v]; simp [sec3R0Coords, sec3ECoords]) ht))
    · exact hzNot (boundary_subset_region sec3E
        (by rw [Polygon.edgePath, sec3R0_v, sec3R0_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨2, by decide⟩)
              (by rw [sec3E_rot]; simp [sec3R0Coords, sec3ECoords])
              (by rw [sec3E_v]; simp [sec3R0Coords, sec3ECoords]) ht))
    · exact hzNot (boundary_subset_region sec3E
        (by rw [Polygon.edgePath, sec3R0_v, sec3R0_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
              (by rw [sec3E_rot]; simp [sec3R0Coords, sec3ECoords])
              (by rw [sec3E_v]; simp [sec3R0Coords, sec3ECoords]) ht))
    · exact edge_notMem_convex_relInterior hB.1
        (j := ⟨4, by rw [sec3CH_numVertices]; decide⟩) (k := ⟨11, hiv⟩)
        (by rw [sec3R0_v, sec3CH_v]; simp [sec3R0Coords, sec3CHCoords_4])
        (by rw [sec3R0_rot, sec3CH_rot]; simp [sec3R0Coords, sec3CHCoords_5]) ht hzB
    · exact edge_notMem_convex_relInterior hB.1
        (j := ⟨5, by rw [sec3CH_numVertices]; decide⟩) (k := ⟨12, hiv⟩)
        (by rw [sec3R0_v, sec3CH_v]; simp [sec3R0Coords, sec3CHCoords_5])
        (by rw [sec3R0_rot, sec3CH_rot]; simp [sec3R0Coords, sec3CHCoords_0]) ht hzB
  · intro x hx
    have hsub := frontier_sdiff_subset_of_closed (isOpen_relInterior sec3CH)
      (isClosed_region sec3E) hx
    have hCH_lid : ∀ y ∈ polygonRelInterior sec3CH,
        0 < cross2D (intPt 1 (7003, 10000)) (intPt 1 (6997, 10001)) y := by
      intro y hy; rw [hB.1] at hy; have h3 := hy ⟨3, by rw [sec3CH_numVertices]; decide⟩
      rw [sec3CH_v, sec3CH_rot] at h3; simpa [sec3CHCoords_3, sec3CHCoords_4] using h3
    have hlid_bd : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap (intPt 1 (7003, 10000)) (intPt 1 (6997, 10001)) t ∈
          closure (polygonRelInterior sec3CH \ polygonRegion sec3E) →
        AffineMap.lineMap (intPt 1 (7003, 10000)) (intPt 1 (6997, 10001)) t ∈
          sec3R0.toPolygon.boundary ℝ := by
      intro t ht hcl
      by_cases ht0 : t = 0
      · subst ht0; simp only [AffineMap.lineMap_apply_zero]
        have h := sec3R0.toPolygon.apply_mem_boundary ℝ ⟨3, by decide⟩
        rw [sec3R0_v] at h; simpa [sec3R0Coords] using h
      · by_cases ht1 : t = 1
        · subst ht1; simp only [AffineMap.lineMap_apply_one]
          have h := sec3R0.toPolygon.apply_mem_boundary ℝ ⟨11, by decide⟩
          rw [sec3R0_v] at h; simpa [sec3R0Coords] using h
        · exfalso
          have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have htlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
          refine open_lid_notMem_closure_sdiff (Q := sec3E1)
            (p0 := intPt 1 (7003, 10000)) (p1 := intPt 1 (6997, 10001))
            (p2 := intPt 1 (6996, 2004)) (p3 := intPt 1 (7000, 2000))
            rfl (by rw [hE.2]; exact subset_union_left.trans subset_union_left) hE1.2.1
            (by rw [sec3E1_v]; simp [sec3E1Coords]) (by rw [sec3E1_v]; simp [sec3E1Coords])
            (by rw [sec3E1_v]; simp [sec3E1Coords]) (by rw [sec3E1_v]; simp [sec3E1Coords])
            hCH_lid ?_ ?_ ?_ hcl <;>
            (rw [cross2D_lineMap, cross2D_eq, cross2D_eq]; simp; linarith)
    rcases hsub with ⟨hxBfr, _⟩ | ⟨_, hxDfr⟩
    · have hxB := hB_int.2.2.2 hxBfr
      rw [Polygon.mem_boundary_iff] at hxB
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxB; have hiv' : iv < 6 := sec3CH_numVertices ▸ hiv
      have hcl' := hx.1
      rw [Polygon.edgePath, sec3CH_v, sec3CH_rot] at hcl' ⊢
      interval_cases iv
      · exact edge_eq_boundary_mem (i := ⟨0, by decide⟩)
          (by rw [sec3R0_v]; simp [sec3R0Coords, sec3CHCoords_0])
          (by rw [sec3R0_rot]; simp [sec3R0Coords, sec3CHCoords_1]) ht
      · exact edge_eq_boundary_mem (i := ⟨1, by decide⟩)
          (by rw [sec3R0_v]; simp [sec3R0Coords, sec3CHCoords_1])
          (by rw [sec3R0_rot]; simp [sec3R0Coords, sec3CHCoords_2]) ht
      · exact edge_eq_boundary_mem (i := ⟨2, by decide⟩)
          (by rw [sec3R0_v]; simp [sec3R0Coords, sec3CHCoords_2])
          (by rw [sec3R0_rot]; simp [sec3R0Coords, sec3CHCoords_3]) ht
      · simp only [Nat.reduceAdd, Nat.reduceMod, sec3CHCoords_3, sec3CHCoords_4] at hcl' ⊢
        exact hlid_bd ht hcl'
      · exact edge_eq_boundary_mem (i := ⟨11, by decide⟩)
          (by rw [sec3R0_v]; simp [sec3R0Coords, sec3CHCoords_4])
          (by rw [sec3R0_rot]; simp [sec3R0Coords, sec3CHCoords_5]) ht
      · exact edge_eq_boundary_mem (i := ⟨12, by decide⟩)
          (by rw [sec3R0_v]; simp [sec3R0Coords, sec3CHCoords_5])
          (by rw [sec3R0_rot]; simp [sec3R0Coords, sec3CHCoords_0]) ht
    · have hxE := hE_fr hxDfr
      rw [Polygon.mem_boundary_iff] at hxE
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxE; have hiv' : iv < 9 := hiv
      have hcl' := hx.1
      rw [Polygon.edgePath, sec3E_v, sec3E_rot] at hcl' ⊢
      interval_cases iv
      · simp only [sec3ECoords] at hcl' ⊢; exact hlid_bd ht hcl'
      · exact edge_eq_boundary_mem_rev (i := ⟨10, by decide⟩)
          (by rw [sec3R0_rot]; simp [sec3R0Coords, sec3ECoords])
          (by rw [sec3R0_v]; simp [sec3R0Coords, sec3ECoords]) ht
      · exact edge_eq_boundary_mem_rev (i := ⟨9, by decide⟩)
          (by rw [sec3R0_rot]; simp [sec3R0Coords, sec3ECoords])
          (by rw [sec3R0_v]; simp [sec3R0Coords, sec3ECoords]) ht
      · exact edge_eq_boundary_mem_rev (i := ⟨8, by decide⟩)
          (by rw [sec3R0_rot]; simp [sec3R0Coords, sec3ECoords])
          (by rw [sec3R0_v]; simp [sec3R0Coords, sec3ECoords]) ht
      · exact edge_eq_boundary_mem_rev (i := ⟨7, by decide⟩)
          (by rw [sec3R0_rot]; simp [sec3R0Coords, sec3ECoords])
          (by rw [sec3R0_v]; simp [sec3R0Coords, sec3ECoords]) ht
      · exact edge_eq_boundary_mem_rev (i := ⟨6, by decide⟩)
          (by rw [sec3R0_rot]; simp [sec3R0Coords, sec3ECoords])
          (by rw [sec3R0_v]; simp [sec3R0Coords, sec3ECoords]) ht
      · exact edge_eq_boundary_mem_rev (i := ⟨5, by decide⟩)
          (by rw [sec3R0_rot]; simp [sec3R0Coords, sec3ECoords])
          (by rw [sec3R0_v]; simp [sec3R0Coords, sec3ECoords]) ht
      · exact edge_eq_boundary_mem_rev (i := ⟨4, by decide⟩)
          (by rw [sec3R0_rot]; simp [sec3R0Coords, sec3ECoords])
          (by rw [sec3R0_v]; simp [sec3R0Coords, sec3ECoords]) ht
      · exact edge_eq_boundary_mem_rev (i := ⟨3, by decide⟩)
          (by rw [sec3R0_rot]; simp [sec3R0Coords, sec3ECoords])
          (by rw [sec3R0_v]; simp [sec3R0Coords, sec3ECoords]) ht


/-- The simple 13-gon `sec3R0` satisfies all feasibility conditions of
`IsRelativeHullAlongside sec3P sec3Q`. -/
theorem sec3R0_valid :
    IsWeaklySimple sec3R0.toPolygon ∧
    polygonRegion sec3P ⊆ weakRegion sec3R0.toPolygon ∧
    polygonRelInterior sec3P ⊆ weakRelInterior sec3R0.toPolygon ∧
    weakRegion sec3R0.toPolygon ⊆ convexHull ℝ (polygonRegion sec3P) ∧
    Disjoint (weakRegion sec3R0.toPolygon) (polygonRelInterior sec3Q) := by
  have : NeZero sec3R0.numVertices := sec3R0.neZero
  have hws : IsWeaklySimple sec3R0.toPolygon := isWeaklySimple_of_isSimple sec3R0.isSimple
  have hwr : weakRegion sec3R0.toPolygon = polygonRegion sec3R0 := by
    rw [polygonRegion_eq]; exact weakRegion_eq_filledHull_of_isSimple sec3R0.isSimple
  have hwi : weakRelInterior sec3R0.toPolygon = polygonRelInterior sec3R0 := by
    rw [polygonRelInterior_eq]; exact weakRelInterior_eq_jordanInside_of_isSimple sec3R0.isSimple
  have hE_sub_P' : polygonRegion sec3E ⊆ polygonRegion sec3Pocket := by
    rw [sec3E_relInterior_eq.2, sec3Pocket_relInterior_eq.2]
    refine union_subset (union_subset ?_ ?_) ?_
    · refine subset_union_left.trans subset_union_left |>.trans' ?_
      rw [sec3E1_chars.2.2, sec3A1_chars.2.2]
      refine convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ _)
      obtain ⟨⟨jv, hjv⟩, rfl⟩ := mem_polygonVertices_iff.mp hy; have hjv' : jv < 4 := hjv
      rw [← sec3A1_chars.2.2, sec3A1_chars.2.1]
      rintro ⟨iv, hiv⟩; have hiv' : iv < 4 := sec3A1_numVertices ▸ hiv
      rw [sec3E1_v, sec3A1_v, sec3A1_rot, cross2D_eq]
      interval_cases jv <;> interval_cases iv <;>
        (simp only [Nat.reduceAdd, Nat.reduceMod, sec3E1Coords, sec3A1Coords_0, sec3A1Coords_1,
          sec3A1Coords_2, sec3A1Coords_3, intPt_re, intPt_im]; norm_num)
    · refine (subset_union_right.trans subset_union_left).trans' ?_
      rw [sec3E2_chars.2.2, sec3A2_chars.2.2]
      refine convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ _)
      obtain ⟨⟨jv, hjv⟩, rfl⟩ := mem_polygonVertices_iff.mp hy; have hjv' : jv < 4 := hjv
      rw [← sec3A2_chars.2.2, sec3A2_chars.2.1]
      rintro ⟨iv, hiv⟩; have hiv' : iv < 4 := sec3A2_numVertices ▸ hiv
      rw [sec3E2_v, sec3A2_v, sec3A2_rot, cross2D_eq]
      interval_cases jv <;> interval_cases iv <;>
        (simp only [Nat.reduceAdd, Nat.reduceMod, sec3E2Coords, sec3A2Coords_0, sec3A2Coords_1,
          sec3A2Coords_2, sec3A2Coords_3, intPt_re, intPt_im]; norm_num)
    · refine subset_union_right.trans' ?_
      rw [sec3E3_chars.2.2, sec3A3_chars.2.2]
      refine convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ _)
      obtain ⟨⟨jv, hjv⟩, rfl⟩ := mem_polygonVertices_iff.mp hy; have hjv' : jv < 5 := hjv
      rw [← sec3A3_chars.2.2, sec3A3_chars.2.1]
      rintro ⟨iv, hiv⟩; have hiv' : iv < 5 := sec3A3_numVertices ▸ hiv
      rw [sec3E3_v, sec3A3_v, sec3A3_rot, cross2D_eq]
      interval_cases jv <;> interval_cases iv <;>
        (simp only [Nat.reduceAdd, Nat.reduceMod, sec3E3Coords, sec3A3Coords_0, sec3A3Coords_1,
          sec3A3Coords_2, sec3A3Coords_3, sec3A3Coords_4, intPt_re, intPt_im]; norm_num)
  have hQ_sub_E : polygonRegion sec3Q ⊆ polygonRegion sec3E := by
    rw [sec3E_relInterior_eq.2]
    refine subset_union_right.trans' ?_
    rw [sec3Q_chars.2.2, sec3E3_chars.2.2]
    refine convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ _)
    obtain ⟨⟨jv, hjv⟩, rfl⟩ := mem_polygonVertices_iff.mp hy
    have hjv' : jv < 4 := sec3Q_numVertices ▸ hjv
    rw [← sec3E3_chars.2.2, sec3E3_chars.2.1]; rintro ⟨iv, hiv⟩; have hiv' : iv < 5 := hiv
    rw [sec3Q_v, sec3E3_v, sec3E3_rot, cross2D_eq]
    interval_cases jv <;> interval_cases iv <;>
      (simp only [Nat.reduceAdd, Nat.reduceMod, sec3QCoords_0, sec3QCoords_1, sec3QCoords_2,
        sec3QCoords_3, sec3E3Coords, intPt_re, intPt_im]; norm_num)
  refine ⟨hws, ?_, ?_, ?_, ?_⟩
  · rw [hwr, sec3P_relInterior_eq.2, sec3R0_relInterior_eq.2]
    exact closure_mono (sdiff_subset_sdiff Subset.rfl hE_sub_P')
  · rw [hwi, sec3P_relInterior_eq.1, sec3R0_relInterior_eq.1]
    exact sdiff_subset_sdiff Subset.rfl hE_sub_P'
  · rw [hwr, sec3P_convexHull_eq, sec3R0_relInterior_eq.2]
    exact closure_minimal (sdiff_subset.trans (relInterior_subset_region _))
      (isClosed_region sec3CH)
  · rw [hwr, sec3R0_relInterior_eq.2, Set.disjoint_right]
    intro z hzQ hzR0
    have hdisj : Disjoint (polygonRelInterior sec3Q)
        (polygonRelInterior sec3CH \ polygonRegion sec3E) :=
      Set.disjoint_left.mpr fun y hyQ hyR ↦ hyR.2 (hQ_sub_E (relInterior_subset_region _ hyQ))
    exact notMem_closure_of_open_disjoint (isOpen_relInterior sec3Q) hdisj hzQ hzR0

/-- Explicit rational upper bound on the Euclidean perimeter of `sec3R0`. -/
theorem sec3R0_perimeter_le : polygonPerimeter sec3R0.toPolygon ≤ 74348 := by
  rw [polygonPerimeter_eq]
  have hsum : ∑ i : Fin sec3R0.numVertices,
      dist (sec3R0.toPolygon i) (sec3R0.toPolygon (finRotate sec3R0.numVertices i)) =
      ∑ k ∈ Finset.range 13,
        dist (intPt 1 (sec3R0Coords k)) (intPt 1 (sec3R0Coords ((k + 1) % 13))) := by
    have heq : sec3R0.numVertices = 13 := rfl
    rw [← Fin.sum_univ_eq_sum_range (n := 13) (fun k ↦
      dist (intPt 1 (sec3R0Coords k)) (intPt 1 (sec3R0Coords ((k + 1) % 13))))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sec3R0_v, sec3R0_rot]
  rw [hsum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hle : ∀ (a b : ℤ × ℤ) (c : ℝ), 0 ≤ c →
      ((a.1 : ℝ) - (b.1 : ℝ)) ^ 2 + ((a.2 : ℝ) - (b.2 : ℝ)) ^ 2 ≤ c ^ 2 →
      dist (intPt 1 a) (intPt 1 b) ≤ c := by
    intro a b c hc hsq
    rw [dist_complex_eq_sqrt, Real.sqrt_le_left hc]
    simpa [intPt_re, intPt_im] using hsq
  have e0 : dist (intPt 1 (sec3R0Coords 0)) (intPt 1 (sec3R0Coords 1)) ≤ 10001 :=
    hle _ _ _ (by norm_num) (by simp [sec3R0Coords]; norm_num)
  have e1 : dist (intPt 1 (sec3R0Coords 1)) (intPt 1 (sec3R0Coords 2)) ≤ 9101 :=
    hle _ _ _ (by norm_num) (by simp [sec3R0Coords]; norm_num)
  have e2 : dist (intPt 1 (sec3R0Coords 2)) (intPt 1 (sec3R0Coords 3)) ≤ 3169 :=
    hle _ _ _ (by norm_num) (by simp [sec3R0Coords]; norm_num)
  have e3 : dist (intPt 1 (sec3R0Coords 3)) (intPt 1 (sec3R0Coords 4)) ≤ 8001 :=
    hle _ _ _ (by norm_num) (by simp [sec3R0Coords]; norm_num)
  have e4 : dist (intPt 1 (sec3R0Coords 4)) (intPt 1 (sec3R0Coords 5)) ≤ 2998 :=
    hle _ _ _ (by norm_num) (by simp [sec3R0Coords]; norm_num)
  have e5 : dist (intPt 1 (sec3R0Coords 5)) (intPt 1 (sec3R0Coords 6)) ≤ 5006 :=
    hle _ _ _ (by norm_num) (by simp [sec3R0Coords]; norm_num)
  have e6 : dist (intPt 1 (sec3R0Coords 6)) (intPt 1 (sec3R0Coords 7)) ≤ 2498 :=
    hle _ _ _ (by norm_num) (by simp [sec3R0Coords]; norm_num)
  have e7 : dist (intPt 1 (sec3R0Coords 7)) (intPt 1 (sec3R0Coords 8)) ≤ 2499 :=
    hle _ _ _ (by norm_num) (by simp [sec3R0Coords]; norm_num)
  have e8 : dist (intPt 1 (sec3R0Coords 8)) (intPt 1 (sec3R0Coords 9)) ≤ 4000 :=
    hle _ _ _ (by norm_num) (by simp [sec3R0Coords]; norm_num)
  have e9 : dist (intPt 1 (sec3R0Coords 9)) (intPt 1 (sec3R0Coords 10)) ≤ 2993 :=
    hle _ _ _ (by norm_num) (by simp [sec3R0Coords]; norm_num)
  have e10 : dist (intPt 1 (sec3R0Coords 10)) (intPt 1 (sec3R0Coords 11)) ≤ 7998 :=
    hle _ _ _ (by norm_num) (by simp [sec3R0Coords]; norm_num)
  have e11 : dist (intPt 1 (sec3R0Coords 11)) (intPt 1 (sec3R0Coords 12)) ≤ 7078 :=
    hle _ _ _ (by norm_num) (by simp [sec3R0Coords]; norm_num)
  have e12 : dist (intPt 1 (sec3R0Coords 12)) (intPt 1 (sec3R0Coords 0)) ≤ 9006 :=
    hle _ _ _ (by norm_num) (by simp [sec3R0Coords]; norm_num)
  norm_num at *
  linarith

end Papers.arxiv_2411_10043
