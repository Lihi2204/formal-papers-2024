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

public import Papers.arxiv_2411_10043.Section2Refutation

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2 Counterexample 2C: Cross-Pocket Contamination (`arXiv:2411.10043`)

This module formalizes an unconditional, general-position counterexample refuting the key
locality claim of Section 2 (`main.tex`, lines 251–259, 275):
*"Significantly, no part of this section of `bd(Q)` from `q₁` to `q₁'` can be in any other pocket
of `P`."*

We construct a 6-vertex two-pocket simple polygon `sec2TwoPocketP` strictly inside a 13-vertex
three-notch simple polygon `sec2TwoPocketQ` in strict `GeneralPosition (V(P₂) ∪ V(Q₂))`. Starting
the CCW scan of `bd(Q₂)` at the valid upper-half-plane vertex `r = 5` (`(13, 19)`), the first
intersection with the top pocket lid occurs at step `t₁ = 1` and the last intersection at step
`t₂ = 12`, while the intermediate step `s = 6` (`t₁ < s < t₂`) enters the relative interior of
the second (left) pocket `sec2LeftPocket`.

## Main definitions

- `sec2TwoPocketP`, `sec2LeftPocket`, `sec2TopPocket`, `sec2TwoPocketQ`: concrete rational-grid
  (`D = 10`) simple polygons in strict general position.

## Main results

- `refute_sec2_ccw_arc_disjoint_other_pockets`: disproof of `main.tex:259` under all standing
  Section 2 hypotheses.
-/

public section

namespace Papers.arxiv_2411_10043

open Set

/-- Scaled coordinates (`D = 10`) of the convex hull quad `CH(P₂)`. -/
@[expose]
def sec2P2HullCoords : ℕ → ℤ × ℤ
  | 0 => (0, 0) | 1 => (200, -10) | 2 => (190, 100) | _ => (10, 110)

/-- Scaled coordinates (`D = 10`) of the 6-vertex two-pocket polygon `P₂` (CCW). -/
@[expose]
def sec2P2Coords : ℕ → ℤ × ℤ
  | 0 => (0, 0) | 1 => (200, -10) | 2 => (190, 100)
  | 3 => (100, 69) | 4 => (10, 110) | _ => (40, 50)

/-- Scaled coordinates (`D = 10`) of the left pocket `P₀'` of `P₂`. -/
@[expose]
def sec2LeftPocketCoords : ℕ → ℤ × ℤ
  | 0 => (0, 0) | 1 => (40, 50) | _ => (10, 110)

/-- Scaled coordinates (`D = 10`) of the top pocket `P₁'` of `P₂`. -/
@[expose]
def sec2TopPocketCoords : ℕ → ℤ × ℤ
  | 0 => (10, 110) | 1 => (100, 69) | _ => (190, 100)

/-- Scaled coordinates (`D = 10`) of the outer convex 10-gon `B₂` enclosing `P₂`. -/
@[expose]
def sec2Q2OuterCoords : ℕ → ℤ × ℤ
  | 0 => (-40, -70) | 1 => (260, -60) | 2 => (250, 121) | 3 => (170, 170) | 4 => (130, 190)
  | 5 => (80, 200) | 6 => (41, 180) | 7 => (-20, 140) | 8 => (-50, 80) | _ => (-60, 30)

/-- Scaled coordinates (`D = 10`) of the right top notch triangle `D_R` dipping into `P₁'`. -/
@[expose]
def sec2NotchRCoords : ℕ → ℤ × ℤ
  | 0 => (130, 190) | 1 => (150, 90) | _ => (170, 170)

/-- Scaled coordinates (`D = 10`) of the left top notch triangle `D_L` dipping into `P₁'`. -/
@[expose]
def sec2NotchLCoords : ℕ → ℤ × ℤ
  | 0 => (41, 180) | 1 => (70, 96) | _ => (80, 200)

/-- Scaled coordinates (`D = 10`) of the left-side notch triangle `D_left` dipping into `P₀'`. -/
@[expose]
def sec2NotchLeftCoords : ℕ → ℤ × ℤ
  | 0 => (-60, 30) | 1 => (22, 62) | _ => (-50, 80)

/-- Scaled coordinates (`D = 10`) of the 13-vertex simple polygon `Q₂` (CCW) enclosing `P₂`. -/
@[expose]
def sec2TwoPocketQCoords : ℕ → ℤ × ℤ
  | 0 => (-40, -70) | 1 => (260, -60) | 2 => (250, 121) | 3 => (170, 170)
  | 4 => (150, 90) | 5 => (130, 190) | 6 => (80, 200) | 7 => (70, 96)
  | 8 => (41, 180) | 9 => (-20, 140) | 10 => (-50, 80) | 11 => (22, 62) | _ => (-60, 30)

/-- Combined 19-point array `V(P₂) ∪ V(Q₂)` for kernel general-position verification. -/
@[expose]
def sec2PairCVerts (i : Fin 19) : ℤ × ℤ :=
  match i.val with
  | 0 => (0, 0) | 1 => (200, -10) | 2 => (190, 100) | 3 => (100, 69)
  | 4 => (10, 110) | 5 => (40, 50) | 6 => (-40, -70) | 7 => (260, -60)
  | 8 => (250, 121) | 9 => (170, 170) | 10 => (150, 90) | 11 => (130, 190)
  | 12 => (80, 200) | 13 => (70, 96) | 14 => (41, 180) | 15 => (-20, 140)
  | 16 => (-50, 80) | 17 => (22, 62) | _ => (-60, 30)

/-- Two-pocket simple polygon `P₂` (`D = 10`). -/
noncomputable def sec2TwoPocketP : PlanarSimplePolygon :=
  ⟨6, intPolygon 10 (fun i : Fin 6 ↦ sec2P2Coords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Convex hull quad `CH(P₂)`. -/
noncomputable def sec2P2Hull : PlanarSimplePolygon :=
  ⟨4, intPolygon 10 (fun i : Fin 4 ↦ sec2P2HullCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Left pocket `P₀'` of `sec2TwoPocketP`. -/
noncomputable def sec2LeftPocket : PlanarSimplePolygon :=
  ⟨3, intPolygon 10 (fun i : Fin 3 ↦ sec2LeftPocketCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Top pocket `P₁'` of `sec2TwoPocketP`. -/
noncomputable def sec2TopPocket : PlanarSimplePolygon :=
  ⟨3, intPolygon 10 (fun i : Fin 3 ↦ sec2TopPocketCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Outer convex 10-gon `B₂` of `sec2TwoPocketQ`. -/
noncomputable def sec2Q2Outer : PlanarSimplePolygon :=
  ⟨10, intPolygon 10 (fun i : Fin 10 ↦ sec2Q2OuterCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Right top notch triangle `D_R` of `sec2TwoPocketQ`. -/
noncomputable def sec2NotchR : PlanarSimplePolygon :=
  ⟨3, intPolygon 10 (fun i : Fin 3 ↦ sec2NotchRCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Left top notch triangle `D_L` of `sec2TwoPocketQ`. -/
noncomputable def sec2NotchL : PlanarSimplePolygon :=
  ⟨3, intPolygon 10 (fun i : Fin 3 ↦ sec2NotchLCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Left-side notch triangle `D_left` of `sec2TwoPocketQ`. -/
noncomputable def sec2NotchLeft : PlanarSimplePolygon :=
  ⟨3, intPolygon 10 (fun i : Fin 3 ↦ sec2NotchLeftCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- 13-vertex three-notch simple polygon `Q₂` strictly enclosing `sec2TwoPocketP`. -/
noncomputable def sec2TwoPocketQ : PlanarSimplePolygon :=
  ⟨13, intPolygon 10 (fun i : Fin 13 ↦ sec2TwoPocketQCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

private theorem sec2TwoPocketP_v (i : Fin sec2TwoPocketP.numVertices) :
    sec2TwoPocketP.toPolygon i = intPt 10 (sec2P2Coords i.val) :=
  intPolygon_apply 10 (fun k : Fin 6 ↦ sec2P2Coords k.val) i

private theorem sec2TwoPocketP_rot (i : Fin sec2TwoPocketP.numVertices) :
    sec2TwoPocketP.toPolygon (finRotate sec2TwoPocketP.numVertices i) =
      intPt 10 (sec2P2Coords ((i.val + 1) % 6)) := by
  rw [sec2TwoPocketP_v, finRotate_val_of_eq (n := sec2TwoPocketP.numVertices) (m := 6) rfl]

private theorem sec2P2Hull_v (i : Fin sec2P2Hull.numVertices) :
    sec2P2Hull.toPolygon i = intPt 10 (sec2P2HullCoords i.val) :=
  intPolygon_apply 10 (fun k : Fin 4 ↦ sec2P2HullCoords k.val) i

private theorem sec2P2Hull_rot (i : Fin sec2P2Hull.numVertices) :
    sec2P2Hull.toPolygon (finRotate sec2P2Hull.numVertices i) =
      intPt 10 (sec2P2HullCoords ((i.val + 1) % 4)) := by
  rw [sec2P2Hull_v, finRotate_val_of_eq (n := sec2P2Hull.numVertices) (m := 4) rfl]

private theorem sec2LeftPocket_v (i : Fin sec2LeftPocket.numVertices) :
    sec2LeftPocket.toPolygon i = intPt 10 (sec2LeftPocketCoords i.val) :=
  intPolygon_apply 10 (fun k : Fin 3 ↦ sec2LeftPocketCoords k.val) i

private theorem sec2LeftPocket_rot (i : Fin sec2LeftPocket.numVertices) :
    sec2LeftPocket.toPolygon (finRotate sec2LeftPocket.numVertices i) =
      intPt 10 (sec2LeftPocketCoords ((i.val + 1) % 3)) := by
  rw [sec2LeftPocket_v, finRotate_val_of_eq (n := sec2LeftPocket.numVertices) (m := 3) rfl]

private theorem sec2TopPocket_v (i : Fin sec2TopPocket.numVertices) :
    sec2TopPocket.toPolygon i = intPt 10 (sec2TopPocketCoords i.val) :=
  intPolygon_apply 10 (fun k : Fin 3 ↦ sec2TopPocketCoords k.val) i

private theorem sec2TopPocket_rot (i : Fin sec2TopPocket.numVertices) :
    sec2TopPocket.toPolygon (finRotate sec2TopPocket.numVertices i) =
      intPt 10 (sec2TopPocketCoords ((i.val + 1) % 3)) := by
  rw [sec2TopPocket_v, finRotate_val_of_eq (n := sec2TopPocket.numVertices) (m := 3) rfl]

private theorem sec2Q2Outer_v (i : Fin sec2Q2Outer.numVertices) :
    sec2Q2Outer.toPolygon i = intPt 10 (sec2Q2OuterCoords i.val) :=
  intPolygon_apply 10 (fun k : Fin 10 ↦ sec2Q2OuterCoords k.val) i

private theorem sec2Q2Outer_rot (i : Fin sec2Q2Outer.numVertices) :
    sec2Q2Outer.toPolygon (finRotate sec2Q2Outer.numVertices i) =
      intPt 10 (sec2Q2OuterCoords ((i.val + 1) % 10)) := by
  rw [sec2Q2Outer_v, finRotate_val_of_eq (n := sec2Q2Outer.numVertices) (m := 10) rfl]

private theorem sec2NotchR_v (i : Fin sec2NotchR.numVertices) :
    sec2NotchR.toPolygon i = intPt 10 (sec2NotchRCoords i.val) :=
  intPolygon_apply 10 (fun k : Fin 3 ↦ sec2NotchRCoords k.val) i

private theorem sec2NotchR_rot (i : Fin sec2NotchR.numVertices) :
    sec2NotchR.toPolygon (finRotate sec2NotchR.numVertices i) =
      intPt 10 (sec2NotchRCoords ((i.val + 1) % 3)) := by
  rw [sec2NotchR_v, finRotate_val_of_eq (n := sec2NotchR.numVertices) (m := 3) rfl]

private theorem sec2NotchL_v (i : Fin sec2NotchL.numVertices) :
    sec2NotchL.toPolygon i = intPt 10 (sec2NotchLCoords i.val) :=
  intPolygon_apply 10 (fun k : Fin 3 ↦ sec2NotchLCoords k.val) i

private theorem sec2NotchL_rot (i : Fin sec2NotchL.numVertices) :
    sec2NotchL.toPolygon (finRotate sec2NotchL.numVertices i) =
      intPt 10 (sec2NotchLCoords ((i.val + 1) % 3)) := by
  rw [sec2NotchL_v, finRotate_val_of_eq (n := sec2NotchL.numVertices) (m := 3) rfl]

private theorem sec2NotchLeft_v (i : Fin sec2NotchLeft.numVertices) :
    sec2NotchLeft.toPolygon i = intPt 10 (sec2NotchLeftCoords i.val) :=
  intPolygon_apply 10 (fun k : Fin 3 ↦ sec2NotchLeftCoords k.val) i

private theorem sec2NotchLeft_rot (i : Fin sec2NotchLeft.numVertices) :
    sec2NotchLeft.toPolygon (finRotate sec2NotchLeft.numVertices i) =
      intPt 10 (sec2NotchLeftCoords ((i.val + 1) % 3)) := by
  rw [sec2NotchLeft_v, finRotate_val_of_eq (n := sec2NotchLeft.numVertices) (m := 3) rfl]

private theorem sec2TwoPocketQ_v (i : Fin sec2TwoPocketQ.numVertices) :
    sec2TwoPocketQ.toPolygon i = intPt 10 (sec2TwoPocketQCoords i.val) :=
  intPolygon_apply 10 (fun k : Fin 13 ↦ sec2TwoPocketQCoords k.val) i

private theorem sec2TwoPocketQ_rot (i : Fin sec2TwoPocketQ.numVertices) :
    sec2TwoPocketQ.toPolygon (finRotate sec2TwoPocketQ.numVertices i) =
      intPt 10 (sec2TwoPocketQCoords ((i.val + 1) % 13)) := by
  rw [sec2TwoPocketQ_v, finRotate_val_of_eq (n := sec2TwoPocketQ.numVertices) (m := 13) rfl]

private theorem sec2P2Hull_chars :
    polygonRelInterior sec2P2Hull =
      {z : ℂ | ∀ i : Fin sec2P2Hull.numVertices,
        0 < cross2D (sec2P2Hull.toPolygon i)
          (sec2P2Hull.toPolygon (finRotate sec2P2Hull.numVertices i)) z} ∧
    polygonRegion sec2P2Hull =
      {z : ℂ | ∀ i : Fin sec2P2Hull.numVertices,
        0 ≤ cross2D (sec2P2Hull.toPolygon i)
          (sec2P2Hull.toPolygon (finRotate sec2P2Hull.numVertices i)) z} ∧
    polygonRegion sec2P2Hull = convexHull ℝ (polygonVertices sec2P2Hull.toPolygon) :=
  convexPolygon_relInterior_and_region sec2P2Hull (by decide)
    (ccw_intPolygon_of_check (D := 10) (v := fun k : Fin 4 ↦ sec2P2HullCoords k.val)
      (by norm_num) (by decide))

private theorem sec2LeftPocket_chars :
    polygonRelInterior sec2LeftPocket =
      {z : ℂ | ∀ i : Fin sec2LeftPocket.numVertices,
        0 < cross2D (sec2LeftPocket.toPolygon i)
          (sec2LeftPocket.toPolygon (finRotate sec2LeftPocket.numVertices i)) z} ∧
    polygonRegion sec2LeftPocket =
      {z : ℂ | ∀ i : Fin sec2LeftPocket.numVertices,
        0 ≤ cross2D (sec2LeftPocket.toPolygon i)
          (sec2LeftPocket.toPolygon (finRotate sec2LeftPocket.numVertices i)) z} ∧
    polygonRegion sec2LeftPocket = convexHull ℝ (polygonVertices sec2LeftPocket.toPolygon) :=
  convexPolygon_relInterior_and_region sec2LeftPocket (by decide)
    (ccw_intPolygon_of_check (D := 10) (v := fun k : Fin 3 ↦ sec2LeftPocketCoords k.val)
      (by norm_num) (by decide))

private theorem sec2TopPocket_chars :
    polygonRelInterior sec2TopPocket =
      {z : ℂ | ∀ i : Fin sec2TopPocket.numVertices,
        0 < cross2D (sec2TopPocket.toPolygon i)
          (sec2TopPocket.toPolygon (finRotate sec2TopPocket.numVertices i)) z} ∧
    polygonRegion sec2TopPocket =
      {z : ℂ | ∀ i : Fin sec2TopPocket.numVertices,
        0 ≤ cross2D (sec2TopPocket.toPolygon i)
          (sec2TopPocket.toPolygon (finRotate sec2TopPocket.numVertices i)) z} ∧
    polygonRegion sec2TopPocket = convexHull ℝ (polygonVertices sec2TopPocket.toPolygon) :=
  convexPolygon_relInterior_and_region sec2TopPocket (by decide)
    (ccw_intPolygon_of_check (D := 10) (v := fun k : Fin 3 ↦ sec2TopPocketCoords k.val)
      (by norm_num) (by decide))

private theorem sec2Q2Outer_chars :
    polygonRelInterior sec2Q2Outer =
      {z : ℂ | ∀ i : Fin sec2Q2Outer.numVertices,
        0 < cross2D (sec2Q2Outer.toPolygon i)
          (sec2Q2Outer.toPolygon (finRotate sec2Q2Outer.numVertices i)) z} ∧
    polygonRegion sec2Q2Outer =
      {z : ℂ | ∀ i : Fin sec2Q2Outer.numVertices,
        0 ≤ cross2D (sec2Q2Outer.toPolygon i)
          (sec2Q2Outer.toPolygon (finRotate sec2Q2Outer.numVertices i)) z} ∧
    polygonRegion sec2Q2Outer = convexHull ℝ (polygonVertices sec2Q2Outer.toPolygon) :=
  convexPolygon_relInterior_and_region sec2Q2Outer (by decide)
    (ccw_intPolygon_of_check (D := 10) (v := fun k : Fin 10 ↦ sec2Q2OuterCoords k.val)
      (by norm_num) (by decide))

private theorem sec2NotchR_chars :
    polygonRelInterior sec2NotchR =
      {z : ℂ | ∀ i : Fin sec2NotchR.numVertices,
        0 < cross2D (sec2NotchR.toPolygon i)
          (sec2NotchR.toPolygon (finRotate sec2NotchR.numVertices i)) z} ∧
    polygonRegion sec2NotchR =
      {z : ℂ | ∀ i : Fin sec2NotchR.numVertices,
        0 ≤ cross2D (sec2NotchR.toPolygon i)
          (sec2NotchR.toPolygon (finRotate sec2NotchR.numVertices i)) z} ∧
    polygonRegion sec2NotchR = convexHull ℝ (polygonVertices sec2NotchR.toPolygon) :=
  convexPolygon_relInterior_and_region sec2NotchR (by decide)
    (ccw_intPolygon_of_check (D := 10) (v := fun k : Fin 3 ↦ sec2NotchRCoords k.val)
      (by norm_num) (by decide))

private theorem sec2NotchL_chars :
    polygonRelInterior sec2NotchL =
      {z : ℂ | ∀ i : Fin sec2NotchL.numVertices,
        0 < cross2D (sec2NotchL.toPolygon i)
          (sec2NotchL.toPolygon (finRotate sec2NotchL.numVertices i)) z} ∧
    polygonRegion sec2NotchL =
      {z : ℂ | ∀ i : Fin sec2NotchL.numVertices,
        0 ≤ cross2D (sec2NotchL.toPolygon i)
          (sec2NotchL.toPolygon (finRotate sec2NotchL.numVertices i)) z} ∧
    polygonRegion sec2NotchL = convexHull ℝ (polygonVertices sec2NotchL.toPolygon) :=
  convexPolygon_relInterior_and_region sec2NotchL (by decide)
    (ccw_intPolygon_of_check (D := 10) (v := fun k : Fin 3 ↦ sec2NotchLCoords k.val)
      (by norm_num) (by decide))

private theorem sec2NotchLeft_chars :
    polygonRelInterior sec2NotchLeft =
      {z : ℂ | ∀ i : Fin sec2NotchLeft.numVertices,
        0 < cross2D (sec2NotchLeft.toPolygon i)
          (sec2NotchLeft.toPolygon (finRotate sec2NotchLeft.numVertices i)) z} ∧
    polygonRegion sec2NotchLeft =
      {z : ℂ | ∀ i : Fin sec2NotchLeft.numVertices,
        0 ≤ cross2D (sec2NotchLeft.toPolygon i)
          (sec2NotchLeft.toPolygon (finRotate sec2NotchLeft.numVertices i)) z} ∧
    polygonRegion sec2NotchLeft = convexHull ℝ (polygonVertices sec2NotchLeft.toPolygon) :=
  convexPolygon_relInterior_and_region sec2NotchLeft (by decide)
    (ccw_intPolygon_of_check (D := 10) (v := fun k : Fin 3 ↦ sec2NotchLeftCoords k.val)
      (by norm_num) (by decide))

private theorem sec2TwoPocketP_relInterior_eq :
    polygonRelInterior sec2TwoPocketP =
      polygonRelInterior sec2P2Hull \
        (polygonRegion sec2TopPocket ∪ polygonRegion sec2LeftPocket) ∧
    polygonRegion sec2TwoPocketP =
      closure (polygonRelInterior sec2P2Hull \
        (polygonRegion sec2TopPocket ∪ polygonRegion sec2LeftPocket)) := by
  have hB := sec2P2Hull_chars
  have hT := sec2TopPocket_chars
  have hL := sec2LeftPocket_chars
  have hB_int := convex_interior_frontier_closure hB.1 hB.2.1
  have hT_int := convex_interior_frontier_closure hT.1 hT.2.1
  have hL_int := convex_interior_frontier_closure hL.1 hL.2.1
  set D_all := polygonRegion sec2TopPocket ∪ polygonRegion sec2LeftPocket
  have hD_closed : IsClosed D_all :=
    (isClosed_region sec2TopPocket).union (isClosed_region sec2LeftPocket)
  apply excisedPolygon_relInterior_and_region hD_closed
  · refine ⟨⟨10, 2⟩, ?_, ?_⟩
    · rw [hB.1]
      rintro ⟨iv, hiv⟩; have hiv' : iv < 4 := hiv
      rw [sec2P2Hull_v, sec2P2Hull_rot, cross2D_eq]
      interval_cases iv <;> (simp [sec2P2HullCoords]; norm_num)
    · rintro (h | h)
      · rw [hT.2.1] at h; have h0 := h ⟨0, by decide⟩
        rw [sec2TopPocket_v, sec2TopPocket_rot, cross2D_eq] at h0
        simp [sec2TopPocketCoords] at h0; linarith
      · rw [hL.2.1] at h; have h0 := h ⟨0, by decide⟩
        rw [sec2LeftPocket_v, sec2LeftPocket_rot, cross2D_eq] at h0
        simp [sec2LeftPocketCoords] at h0; linarith
  · rw [Set.disjoint_left]
    intro z ⟨hzB, hzNot⟩ hzP
    rw [Polygon.mem_boundary_iff] at hzP
    obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hzP
    have hiv' : iv < 6 := hiv
    interval_cases iv
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨0, by decide⟩) (k := ⟨0, hiv⟩)
        (by rw [sec2TwoPocketP_v, sec2P2Hull_v]; rfl)
        (by rw [sec2TwoPocketP_rot, sec2P2Hull_rot]; rfl) ht hzB
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨1, by decide⟩) (k := ⟨1, hiv⟩)
        (by rw [sec2TwoPocketP_v, sec2P2Hull_v]; rfl)
        (by rw [sec2TwoPocketP_rot, sec2P2Hull_rot]; rfl) ht hzB
    · exact hzNot (Or.inl (boundary_subset_region sec2TopPocket
        (by rw [Polygon.edgePath, sec2TwoPocketP_v, sec2TwoPocketP_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
              (by rw [sec2TopPocket_rot]; rfl) (by rw [sec2TopPocket_v]; rfl) ht)))
    · exact hzNot (Or.inl (boundary_subset_region sec2TopPocket
        (by rw [Polygon.edgePath, sec2TwoPocketP_v, sec2TwoPocketP_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨0, by decide⟩)
              (by rw [sec2TopPocket_rot]; rfl) (by rw [sec2TopPocket_v]; rfl) ht)))
    · exact hzNot (Or.inr (boundary_subset_region sec2LeftPocket
        (by rw [Polygon.edgePath, sec2TwoPocketP_v, sec2TwoPocketP_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
              (by rw [sec2LeftPocket_rot]; rfl) (by rw [sec2LeftPocket_v]; rfl) ht)))
    · exact hzNot (Or.inr (boundary_subset_region sec2LeftPocket
        (by rw [Polygon.edgePath, sec2TwoPocketP_v, sec2TwoPocketP_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨0, by decide⟩)
              (by rw [sec2LeftPocket_rot]; simp [sec2P2Coords, sec2LeftPocketCoords])
              (by rw [sec2LeftPocket_v]; simp [sec2P2Coords, sec2LeftPocketCoords]) ht)))
  · intro x hx
    have hsub := frontier_sdiff_subset_of_closed (isOpen_relInterior sec2P2Hull) hD_closed hx
    have hD_fr : frontier D_all ⊆
        sec2TopPocket.toPolygon.boundary ℝ ∪ sec2LeftPocket.toPolygon.boundary ℝ := by
      have h1 := frontier_union_subset (polygonRegion sec2TopPocket) (polygonRegion sec2LeftPocket)
      rw [hT_int.2.1, hL_int.2.1] at h1
      exact h1.trans (union_subset_union inter_subset_left inter_subset_right)
    have hposT : 0 < cross2D (intPt 10 (10, 110)) (intPt 10 (100, 69)) (intPt 10 (190, 100)) := by
      rw [cross2D_eq]; simp; norm_num
    have hposL : 0 < cross2D (intPt 10 (0, 0)) (intPt 10 (40, 50)) (intPt 10 (10, 110)) := by
      rw [cross2D_eq]; simp; norm_num
    have hUT : ∀ y ∈ polygonRelInterior sec2P2Hull,
        0 < cross2D (intPt 10 (190, 100)) (intPt 10 (10, 110)) y := by
      intro y hy; rw [hB.1] at hy; have h2 := hy ⟨2, by decide⟩
      rw [sec2P2Hull_v, sec2P2Hull_rot] at h2; exact h2
    have hUL : ∀ y ∈ polygonRelInterior sec2P2Hull,
        0 < cross2D (intPt 10 (10, 110)) (intPt 10 (0, 0)) y := by
      intro y hy; rw [hB.1] at hy; have h3 := hy ⟨3, by decide⟩
      rw [sec2P2Hull_v, sec2P2Hull_rot] at h3; exact h3
    have hb4 : intPt 10 (10, 110) ∈ sec2TwoPocketP.toPolygon.boundary ℝ := by
      have h := sec2TwoPocketP.toPolygon.apply_mem_boundary ℝ ⟨4, by decide⟩
      rw [sec2TwoPocketP_v] at h; simpa [sec2P2Coords] using h
    have hb2 : intPt 10 (190, 100) ∈ sec2TwoPocketP.toPolygon.boundary ℝ := by
      have h := sec2TwoPocketP.toPolygon.apply_mem_boundary ℝ ⟨2, by decide⟩
      rw [sec2TwoPocketP_v] at h; simpa [sec2P2Coords] using h
    have hb0 : intPt 10 (0, 0) ∈ sec2TwoPocketP.toPolygon.boundary ℝ := by
      have h := sec2TwoPocketP.toPolygon.apply_mem_boundary ℝ ⟨0, by decide⟩
      rw [sec2TwoPocketP_v] at h; simpa [sec2P2Coords] using h
    rcases hsub with ⟨hxBfr, _⟩ | ⟨_, hxDfr⟩
    · have hxB := hB_int.2.2.2 hxBfr
      rw [Polygon.mem_boundary_iff] at hxB
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxB
      have hiv' : iv < 4 := hiv
      interval_cases iv
      · rw [Polygon.edgePath, sec2P2Hull_v, sec2P2Hull_rot]
        exact edge_eq_boundary_mem (i := ⟨0, by decide⟩)
          (by rw [sec2TwoPocketP_v]; simp [sec2P2Coords, sec2P2HullCoords])
          (by rw [sec2TwoPocketP_rot]; simp [sec2P2Coords, sec2P2HullCoords]) ht
      · rw [Polygon.edgePath, sec2P2Hull_v, sec2P2Hull_rot]
        exact edge_eq_boundary_mem (i := ⟨1, by decide⟩)
          (by rw [sec2TwoPocketP_v]; simp [sec2P2Coords, sec2P2HullCoords])
          (by rw [sec2TwoPocketP_rot]; simp [sec2P2Coords, sec2P2HullCoords]) ht
      · have hcl' := hx.1
        rw [Polygon.edgePath, sec2P2Hull_v, sec2P2Hull_rot] at hcl' ⊢
        simp only [sec2P2HullCoords] at hcl' ⊢
        exact mem_boundary_of_open_base_edge (D := sec2TopPocket)
          (p₀ := intPt 10 (10, 110)) (p₁ := intPt 10 (100, 69)) (p₂ := intPt 10 (190, 100))
          rfl subset_union_left hT.2.1
          (by rw [sec2TopPocket_v]; simp [sec2TopPocketCoords])
          (by rw [sec2TopPocket_v]; simp [sec2TopPocketCoords])
          (by rw [sec2TopPocket_v]; simp [sec2TopPocketCoords])
          hb4 hb2 hUT hposT ht hcl'
      · have hcl' := hx.1
        rw [Polygon.edgePath, sec2P2Hull_v, sec2P2Hull_rot] at hcl' ⊢
        simp only [sec2P2HullCoords] at hcl' ⊢
        exact mem_boundary_of_open_base_edge (D := sec2LeftPocket)
          (p₀ := intPt 10 (0, 0)) (p₁ := intPt 10 (40, 50)) (p₂ := intPt 10 (10, 110))
          rfl subset_union_right hL.2.1
          (by rw [sec2LeftPocket_v]; simp [sec2LeftPocketCoords])
          (by rw [sec2LeftPocket_v]; simp [sec2LeftPocketCoords])
          (by rw [sec2LeftPocket_v]; simp [sec2LeftPocketCoords])
          hb0 hb4 hUL hposL ht hcl'
    · rcases hD_fr hxDfr with hxT | hxL
      · rw [Polygon.mem_boundary_iff] at hxT
        obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxT
        have hiv' : iv < 3 := hiv
        interval_cases iv
        · rw [Polygon.edgePath, sec2TopPocket_v, sec2TopPocket_rot]
          exact edge_eq_boundary_mem_rev (i := ⟨3, by decide⟩)
            (by rw [sec2TwoPocketP_rot]; simp [sec2P2Coords, sec2TopPocketCoords])
            (by rw [sec2TwoPocketP_v]; simp [sec2P2Coords, sec2TopPocketCoords]) ht
        · rw [Polygon.edgePath, sec2TopPocket_v, sec2TopPocket_rot]
          exact edge_eq_boundary_mem_rev (i := ⟨2, by decide⟩)
            (by rw [sec2TwoPocketP_rot]; simp [sec2P2Coords, sec2TopPocketCoords])
            (by rw [sec2TwoPocketP_v]; simp [sec2P2Coords, sec2TopPocketCoords]) ht
        · have hcl' := hx.1
          rw [Polygon.edgePath, sec2TopPocket_v, sec2TopPocket_rot] at hcl' ⊢
          simp only [sec2TopPocketCoords] at hcl' ⊢
          exact mem_boundary_of_open_base_edge (D := sec2TopPocket)
            (p₀ := intPt 10 (10, 110)) (p₁ := intPt 10 (100, 69)) (p₂ := intPt 10 (190, 100))
            rfl subset_union_left hT.2.1
            (by rw [sec2TopPocket_v]; simp [sec2TopPocketCoords])
            (by rw [sec2TopPocket_v]; simp [sec2TopPocketCoords])
            (by rw [sec2TopPocket_v]; simp [sec2TopPocketCoords])
            hb4 hb2 hUT hposT ht hcl'
      · rw [Polygon.mem_boundary_iff] at hxL
        obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxL
        have hiv' : iv < 3 := hiv
        interval_cases iv
        · rw [Polygon.edgePath, sec2LeftPocket_v, sec2LeftPocket_rot]
          exact edge_eq_boundary_mem_rev (i := ⟨5, by decide⟩)
            (by rw [sec2TwoPocketP_rot]; simp [sec2P2Coords, sec2LeftPocketCoords])
            (by rw [sec2TwoPocketP_v]; simp [sec2P2Coords, sec2LeftPocketCoords]) ht
        · rw [Polygon.edgePath, sec2LeftPocket_v, sec2LeftPocket_rot]
          exact edge_eq_boundary_mem_rev (i := ⟨4, by decide⟩)
            (by rw [sec2TwoPocketP_rot]; simp [sec2P2Coords, sec2LeftPocketCoords])
            (by rw [sec2TwoPocketP_v]; simp [sec2P2Coords, sec2LeftPocketCoords]) ht
        · have hcl' := hx.1
          rw [Polygon.edgePath, sec2LeftPocket_v, sec2LeftPocket_rot] at hcl' ⊢
          simp only [sec2LeftPocketCoords] at hcl' ⊢
          exact mem_boundary_of_open_base_edge (D := sec2LeftPocket)
            (p₀ := intPt 10 (0, 0)) (p₁ := intPt 10 (40, 50)) (p₂ := intPt 10 (10, 110))
            rfl subset_union_right hL.2.1
            (by rw [sec2LeftPocket_v]; simp [sec2LeftPocketCoords])
            (by rw [sec2LeftPocket_v]; simp [sec2LeftPocketCoords])
            (by rw [sec2LeftPocket_v]; simp [sec2LeftPocketCoords])
            hb0 hb4 hUL hposL ht hcl'

private theorem sec2TwoPocketQ_relInterior_eq :
    polygonRelInterior sec2TwoPocketQ =
      polygonRelInterior sec2Q2Outer \
        (polygonRegion sec2NotchR ∪ polygonRegion sec2NotchL ∪ polygonRegion sec2NotchLeft) ∧
    polygonRegion sec2TwoPocketQ =
      closure (polygonRelInterior sec2Q2Outer \
        (polygonRegion sec2NotchR ∪ polygonRegion sec2NotchL ∪ polygonRegion sec2NotchLeft)) := by
  have hB := sec2Q2Outer_chars
  have hR := sec2NotchR_chars
  have hL := sec2NotchL_chars
  have hS := sec2NotchLeft_chars
  have hB_int := convex_interior_frontier_closure hB.1 hB.2.1
  have hR_int := convex_interior_frontier_closure hR.1 hR.2.1
  have hL_int := convex_interior_frontier_closure hL.1 hL.2.1
  have hS_int := convex_interior_frontier_closure hS.1 hS.2.1
  set D_all := polygonRegion sec2NotchR ∪ polygonRegion sec2NotchL ∪ polygonRegion sec2NotchLeft
  have hD_closed : IsClosed D_all :=
    ((isClosed_region sec2NotchR).union (isClosed_region sec2NotchL)).union
      (isClosed_region sec2NotchLeft)
  apply excisedPolygon_relInterior_and_region hD_closed
  · refine ⟨⟨10, 2⟩, ?_, ?_⟩
    · rw [hB.1]
      rintro ⟨iv, hiv⟩; have hiv' : iv < 10 := hiv
      rw [sec2Q2Outer_v, sec2Q2Outer_rot, cross2D_eq]
      interval_cases iv <;> (simp [sec2Q2OuterCoords]; norm_num)
    · rintro ((h | h) | h)
      · rw [hR.2.1] at h; have h0 := h ⟨0, by decide⟩
        rw [sec2NotchR_v, sec2NotchR_rot, cross2D_eq] at h0
        simp [sec2NotchRCoords] at h0; linarith
      · rw [hL.2.1] at h; have h0 := h ⟨1, by decide⟩
        rw [sec2NotchL_v, sec2NotchL_rot, cross2D_eq] at h0
        simp [sec2NotchLCoords] at h0; linarith
      · rw [hS.2.1] at h; have h0 := h ⟨0, by decide⟩
        rw [sec2NotchLeft_v, sec2NotchLeft_rot, cross2D_eq] at h0
        simp [sec2NotchLeftCoords] at h0; linarith
  · rw [Set.disjoint_left]
    intro z ⟨hzB, hzNot⟩ hzQ
    rw [Polygon.mem_boundary_iff] at hzQ
    obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hzQ
    have hiv' : iv < 13 := hiv
    interval_cases iv
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨0, by decide⟩) (k := ⟨0, hiv⟩)
        (by rw [sec2TwoPocketQ_v, sec2Q2Outer_v]; rfl)
        (by rw [sec2TwoPocketQ_rot, sec2Q2Outer_rot]; rfl) ht hzB
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨1, by decide⟩) (k := ⟨1, hiv⟩)
        (by rw [sec2TwoPocketQ_v, sec2Q2Outer_v]; rfl)
        (by rw [sec2TwoPocketQ_rot, sec2Q2Outer_rot]; rfl) ht hzB
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨2, by decide⟩) (k := ⟨2, hiv⟩)
        (by rw [sec2TwoPocketQ_v, sec2Q2Outer_v]; rfl)
        (by rw [sec2TwoPocketQ_rot, sec2Q2Outer_rot]; rfl) ht hzB
    · exact hzNot (Or.inl (Or.inl (boundary_subset_region sec2NotchR
        (by rw [Polygon.edgePath, sec2TwoPocketQ_v, sec2TwoPocketQ_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
              (by rw [sec2NotchR_rot]; rfl) (by rw [sec2NotchR_v]; rfl) ht))))
    · exact hzNot (Or.inl (Or.inl (boundary_subset_region sec2NotchR
        (by rw [Polygon.edgePath, sec2TwoPocketQ_v, sec2TwoPocketQ_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨0, by decide⟩)
              (by rw [sec2NotchR_rot]; rfl) (by rw [sec2NotchR_v]; rfl) ht))))
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨4, by decide⟩) (k := ⟨5, hiv⟩)
        (by rw [sec2TwoPocketQ_v, sec2Q2Outer_v]; rfl)
        (by rw [sec2TwoPocketQ_rot, sec2Q2Outer_rot]; rfl) ht hzB
    · exact hzNot (Or.inl (Or.inr (boundary_subset_region sec2NotchL
        (by rw [Polygon.edgePath, sec2TwoPocketQ_v, sec2TwoPocketQ_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
              (by rw [sec2NotchL_rot]; rfl) (by rw [sec2NotchL_v]; rfl) ht))))
    · exact hzNot (Or.inl (Or.inr (boundary_subset_region sec2NotchL
        (by rw [Polygon.edgePath, sec2TwoPocketQ_v, sec2TwoPocketQ_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨0, by decide⟩)
              (by rw [sec2NotchL_rot]; rfl) (by rw [sec2NotchL_v]; rfl) ht))))
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨6, by decide⟩) (k := ⟨8, hiv⟩)
        (by rw [sec2TwoPocketQ_v, sec2Q2Outer_v]; rfl)
        (by rw [sec2TwoPocketQ_rot, sec2Q2Outer_rot]; rfl) ht hzB
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨7, by decide⟩) (k := ⟨9, hiv⟩)
        (by rw [sec2TwoPocketQ_v, sec2Q2Outer_v]; rfl)
        (by rw [sec2TwoPocketQ_rot, sec2Q2Outer_rot]; rfl) ht hzB
    · exact hzNot (Or.inr (boundary_subset_region sec2NotchLeft
        (by rw [Polygon.edgePath, sec2TwoPocketQ_v, sec2TwoPocketQ_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
              (by rw [sec2NotchLeft_rot]; rfl) (by rw [sec2NotchLeft_v]; rfl) ht)))
    · exact hzNot (Or.inr (boundary_subset_region sec2NotchLeft
        (by rw [Polygon.edgePath, sec2TwoPocketQ_v, sec2TwoPocketQ_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨0, by decide⟩)
              (by rw [sec2NotchLeft_rot]; rfl) (by rw [sec2NotchLeft_v]; rfl) ht)))
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨9, by decide⟩) (k := ⟨12, hiv⟩)
        (by rw [sec2TwoPocketQ_v, sec2Q2Outer_v]; simp [sec2TwoPocketQCoords, sec2Q2OuterCoords])
        (by rw [sec2TwoPocketQ_rot, sec2Q2Outer_rot]
            simp [sec2TwoPocketQCoords, sec2Q2OuterCoords]) ht hzB
  · intro x hx
    have hsub := frontier_sdiff_subset_of_closed (isOpen_relInterior sec2Q2Outer) hD_closed hx
    have hD_fr : frontier D_all ⊆
        (sec2NotchR.toPolygon.boundary ℝ ∪ sec2NotchL.toPolygon.boundary ℝ) ∪
        sec2NotchLeft.toPolygon.boundary ℝ := by
      have h1 := (frontier_union_subset
        (polygonRegion sec2NotchR ∪ polygonRegion sec2NotchL) (polygonRegion sec2NotchLeft)).trans
        (union_subset_union inter_subset_left inter_subset_right)
      have h2 := (frontier_union_subset (polygonRegion sec2NotchR) (polygonRegion sec2NotchL)).trans
        (union_subset_union inter_subset_left inter_subset_right)
      rw [hR_int.2.1, hL_int.2.1] at h2
      rw [hS_int.2.1] at h1
      exact h1.trans (union_subset_union_left _ h2)
    have hposR : 0 < cross2D (intPt 10 (130, 190)) (intPt 10 (150, 90)) (intPt 10 (170, 170)) := by
      rw [cross2D_eq]; simp; norm_num
    have hposL : 0 < cross2D (intPt 10 (41, 180)) (intPt 10 (70, 96)) (intPt 10 (80, 200)) := by
      rw [cross2D_eq]; simp; norm_num
    have hposS : 0 < cross2D (intPt 10 (-60, 30)) (intPt 10 (22, 62)) (intPt 10 (-50, 80)) := by
      rw [cross2D_eq]; simp; norm_num
    have hUR : ∀ y ∈ polygonRelInterior sec2Q2Outer,
        0 < cross2D (intPt 10 (170, 170)) (intPt 10 (130, 190)) y := by
      intro y hy; rw [hB.1] at hy; have h3 := hy ⟨3, by decide⟩
      rw [sec2Q2Outer_v, sec2Q2Outer_rot] at h3; exact h3
    have hUL : ∀ y ∈ polygonRelInterior sec2Q2Outer,
        0 < cross2D (intPt 10 (80, 200)) (intPt 10 (41, 180)) y := by
      intro y hy; rw [hB.1] at hy; have h5 := hy ⟨5, by decide⟩
      rw [sec2Q2Outer_v, sec2Q2Outer_rot] at h5; exact h5
    have hUS : ∀ y ∈ polygonRelInterior sec2Q2Outer,
        0 < cross2D (intPt 10 (-50, 80)) (intPt 10 (-60, 30)) y := by
      intro y hy; rw [hB.1] at hy; have h8 := hy ⟨8, by decide⟩
      rw [sec2Q2Outer_v, sec2Q2Outer_rot] at h8; exact h8
    have hbq3 : intPt 10 (170, 170) ∈ sec2TwoPocketQ.toPolygon.boundary ℝ := by
      have h := sec2TwoPocketQ.toPolygon.apply_mem_boundary ℝ ⟨3, by decide⟩
      rw [sec2TwoPocketQ_v] at h; simpa [sec2TwoPocketQCoords] using h
    have hbq5 : intPt 10 (130, 190) ∈ sec2TwoPocketQ.toPolygon.boundary ℝ := by
      have h := sec2TwoPocketQ.toPolygon.apply_mem_boundary ℝ ⟨5, by decide⟩
      rw [sec2TwoPocketQ_v] at h; simpa [sec2TwoPocketQCoords] using h
    have hbq6 : intPt 10 (80, 200) ∈ sec2TwoPocketQ.toPolygon.boundary ℝ := by
      have h := sec2TwoPocketQ.toPolygon.apply_mem_boundary ℝ ⟨6, by decide⟩
      rw [sec2TwoPocketQ_v] at h; simpa [sec2TwoPocketQCoords] using h
    have hbq8 : intPt 10 (41, 180) ∈ sec2TwoPocketQ.toPolygon.boundary ℝ := by
      have h := sec2TwoPocketQ.toPolygon.apply_mem_boundary ℝ ⟨8, by decide⟩
      rw [sec2TwoPocketQ_v] at h; simpa [sec2TwoPocketQCoords] using h
    have hbq10 : intPt 10 (-50, 80) ∈ sec2TwoPocketQ.toPolygon.boundary ℝ := by
      have h := sec2TwoPocketQ.toPolygon.apply_mem_boundary ℝ ⟨10, by decide⟩
      rw [sec2TwoPocketQ_v] at h; simpa [sec2TwoPocketQCoords] using h
    have hbq12 : intPt 10 (-60, 30) ∈ sec2TwoPocketQ.toPolygon.boundary ℝ := by
      have h := sec2TwoPocketQ.toPolygon.apply_mem_boundary ℝ ⟨12, by decide⟩
      rw [sec2TwoPocketQ_v] at h; simpa [sec2TwoPocketQCoords] using h
    rcases hsub with ⟨hxBfr, _⟩ | ⟨_, hxDfr⟩
    · have hxB := hB_int.2.2.2 hxBfr
      rw [Polygon.mem_boundary_iff] at hxB
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxB
      have hiv' : iv < 10 := hiv
      interval_cases iv
      · rw [Polygon.edgePath, sec2Q2Outer_v, sec2Q2Outer_rot]
        exact edge_eq_boundary_mem (i := ⟨0, by decide⟩)
          (by rw [sec2TwoPocketQ_v]; simp [sec2TwoPocketQCoords, sec2Q2OuterCoords])
          (by rw [sec2TwoPocketQ_rot]; simp [sec2TwoPocketQCoords, sec2Q2OuterCoords]) ht
      · rw [Polygon.edgePath, sec2Q2Outer_v, sec2Q2Outer_rot]
        exact edge_eq_boundary_mem (i := ⟨1, by decide⟩)
          (by rw [sec2TwoPocketQ_v]; simp [sec2TwoPocketQCoords, sec2Q2OuterCoords])
          (by rw [sec2TwoPocketQ_rot]; simp [sec2TwoPocketQCoords, sec2Q2OuterCoords]) ht
      · rw [Polygon.edgePath, sec2Q2Outer_v, sec2Q2Outer_rot]
        exact edge_eq_boundary_mem (i := ⟨2, by decide⟩)
          (by rw [sec2TwoPocketQ_v]; simp [sec2TwoPocketQCoords, sec2Q2OuterCoords])
          (by rw [sec2TwoPocketQ_rot]; simp [sec2TwoPocketQCoords, sec2Q2OuterCoords]) ht
      · have hcl' := hx.1
        rw [Polygon.edgePath, sec2Q2Outer_v, sec2Q2Outer_rot] at hcl' ⊢
        simp only [sec2Q2OuterCoords] at hcl' ⊢
        exact mem_boundary_of_open_base_edge (D := sec2NotchR)
          (p₀ := intPt 10 (130, 190)) (p₁ := intPt 10 (150, 90)) (p₂ := intPt 10 (170, 170))
          rfl (subset_union_left.trans subset_union_left) hR.2.1
          (by rw [sec2NotchR_v]; simp [sec2NotchRCoords])
          (by rw [sec2NotchR_v]; simp [sec2NotchRCoords])
          (by rw [sec2NotchR_v]; simp [sec2NotchRCoords])
          hbq5 hbq3 hUR hposR ht hcl'
      · rw [Polygon.edgePath, sec2Q2Outer_v, sec2Q2Outer_rot]
        exact edge_eq_boundary_mem (i := ⟨5, by decide⟩)
          (by rw [sec2TwoPocketQ_v]; simp [sec2TwoPocketQCoords, sec2Q2OuterCoords])
          (by rw [sec2TwoPocketQ_rot]; simp [sec2TwoPocketQCoords, sec2Q2OuterCoords]) ht
      · have hcl' := hx.1
        rw [Polygon.edgePath, sec2Q2Outer_v, sec2Q2Outer_rot] at hcl' ⊢
        simp only [sec2Q2OuterCoords] at hcl' ⊢
        exact mem_boundary_of_open_base_edge (D := sec2NotchL)
          (p₀ := intPt 10 (41, 180)) (p₁ := intPt 10 (70, 96)) (p₂ := intPt 10 (80, 200))
          rfl (subset_union_right.trans subset_union_left) hL.2.1
          (by rw [sec2NotchL_v]; simp [sec2NotchLCoords])
          (by rw [sec2NotchL_v]; simp [sec2NotchLCoords])
          (by rw [sec2NotchL_v]; simp [sec2NotchLCoords])
          hbq8 hbq6 hUL hposL ht hcl'
      · rw [Polygon.edgePath, sec2Q2Outer_v, sec2Q2Outer_rot]
        exact edge_eq_boundary_mem (i := ⟨8, by decide⟩)
          (by rw [sec2TwoPocketQ_v]; simp [sec2TwoPocketQCoords, sec2Q2OuterCoords])
          (by rw [sec2TwoPocketQ_rot]; simp [sec2TwoPocketQCoords, sec2Q2OuterCoords]) ht
      · rw [Polygon.edgePath, sec2Q2Outer_v, sec2Q2Outer_rot]
        exact edge_eq_boundary_mem (i := ⟨9, by decide⟩)
          (by rw [sec2TwoPocketQ_v]; simp [sec2TwoPocketQCoords, sec2Q2OuterCoords])
          (by rw [sec2TwoPocketQ_rot]; simp [sec2TwoPocketQCoords, sec2Q2OuterCoords]) ht
      · have hcl' := hx.1
        rw [Polygon.edgePath, sec2Q2Outer_v, sec2Q2Outer_rot] at hcl' ⊢
        simp only [sec2Q2OuterCoords] at hcl' ⊢
        exact mem_boundary_of_open_base_edge (D := sec2NotchLeft)
          (p₀ := intPt 10 (-60, 30)) (p₁ := intPt 10 (22, 62)) (p₂ := intPt 10 (-50, 80))
          rfl subset_union_right hS.2.1
          (by rw [sec2NotchLeft_v]; simp [sec2NotchLeftCoords])
          (by rw [sec2NotchLeft_v]; simp [sec2NotchLeftCoords])
          (by rw [sec2NotchLeft_v]; simp [sec2NotchLeftCoords])
          hbq12 hbq10 hUS hposS ht hcl'
      · rw [Polygon.edgePath, sec2Q2Outer_v, sec2Q2Outer_rot]
        exact edge_eq_boundary_mem (i := ⟨12, by decide⟩)
          (by rw [sec2TwoPocketQ_v]; simp [sec2TwoPocketQCoords, sec2Q2OuterCoords])
          (by rw [sec2TwoPocketQ_rot]; simp [sec2TwoPocketQCoords, sec2Q2OuterCoords]) ht
    · rcases hD_fr hxDfr with (hxR | hxL) | hxS
      · rw [Polygon.mem_boundary_iff] at hxR
        obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxR
        have hiv' : iv < 3 := hiv
        interval_cases iv
        · rw [Polygon.edgePath, sec2NotchR_v, sec2NotchR_rot]
          exact edge_eq_boundary_mem_rev (i := ⟨4, by decide⟩)
            (by rw [sec2TwoPocketQ_rot]; simp [sec2TwoPocketQCoords, sec2NotchRCoords])
            (by rw [sec2TwoPocketQ_v]; simp [sec2TwoPocketQCoords, sec2NotchRCoords]) ht
        · rw [Polygon.edgePath, sec2NotchR_v, sec2NotchR_rot]
          exact edge_eq_boundary_mem_rev (i := ⟨3, by decide⟩)
            (by rw [sec2TwoPocketQ_rot]; simp [sec2TwoPocketQCoords, sec2NotchRCoords])
            (by rw [sec2TwoPocketQ_v]; simp [sec2TwoPocketQCoords, sec2NotchRCoords]) ht
        · have hcl' := hx.1
          rw [Polygon.edgePath, sec2NotchR_v, sec2NotchR_rot] at hcl' ⊢
          simp only [sec2NotchRCoords] at hcl' ⊢
          exact mem_boundary_of_open_base_edge (D := sec2NotchR)
            (p₀ := intPt 10 (130, 190)) (p₁ := intPt 10 (150, 90)) (p₂ := intPt 10 (170, 170))
            rfl (subset_union_left.trans subset_union_left) hR.2.1
            (by rw [sec2NotchR_v]; simp [sec2NotchRCoords])
            (by rw [sec2NotchR_v]; simp [sec2NotchRCoords])
            (by rw [sec2NotchR_v]; simp [sec2NotchRCoords])
            hbq5 hbq3 hUR hposR ht hcl'
      · rw [Polygon.mem_boundary_iff] at hxL
        obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxL
        have hiv' : iv < 3 := hiv
        interval_cases iv
        · rw [Polygon.edgePath, sec2NotchL_v, sec2NotchL_rot]
          exact edge_eq_boundary_mem_rev (i := ⟨7, by decide⟩)
            (by rw [sec2TwoPocketQ_rot]; simp [sec2TwoPocketQCoords, sec2NotchLCoords])
            (by rw [sec2TwoPocketQ_v]; simp [sec2TwoPocketQCoords, sec2NotchLCoords]) ht
        · rw [Polygon.edgePath, sec2NotchL_v, sec2NotchL_rot]
          exact edge_eq_boundary_mem_rev (i := ⟨6, by decide⟩)
            (by rw [sec2TwoPocketQ_rot]; simp [sec2TwoPocketQCoords, sec2NotchLCoords])
            (by rw [sec2TwoPocketQ_v]; simp [sec2TwoPocketQCoords, sec2NotchLCoords]) ht
        · have hcl' := hx.1
          rw [Polygon.edgePath, sec2NotchL_v, sec2NotchL_rot] at hcl' ⊢
          simp only [sec2NotchLCoords] at hcl' ⊢
          exact mem_boundary_of_open_base_edge (D := sec2NotchL)
            (p₀ := intPt 10 (41, 180)) (p₁ := intPt 10 (70, 96)) (p₂ := intPt 10 (80, 200))
            rfl (subset_union_right.trans subset_union_left) hL.2.1
            (by rw [sec2NotchL_v]; simp [sec2NotchLCoords])
            (by rw [sec2NotchL_v]; simp [sec2NotchLCoords])
            (by rw [sec2NotchL_v]; simp [sec2NotchLCoords])
            hbq8 hbq6 hUL hposL ht hcl'
      · rw [Polygon.mem_boundary_iff] at hxS
        obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxS
        have hiv' : iv < 3 := hiv
        interval_cases iv
        · rw [Polygon.edgePath, sec2NotchLeft_v, sec2NotchLeft_rot]
          exact edge_eq_boundary_mem_rev (i := ⟨11, by decide⟩)
            (by rw [sec2TwoPocketQ_rot]; simp [sec2TwoPocketQCoords, sec2NotchLeftCoords])
            (by rw [sec2TwoPocketQ_v]; simp [sec2TwoPocketQCoords, sec2NotchLeftCoords]) ht
        · rw [Polygon.edgePath, sec2NotchLeft_v, sec2NotchLeft_rot]
          exact edge_eq_boundary_mem_rev (i := ⟨10, by decide⟩)
            (by rw [sec2TwoPocketQ_rot]; simp [sec2TwoPocketQCoords, sec2NotchLeftCoords])
            (by rw [sec2TwoPocketQ_v]; simp [sec2TwoPocketQCoords, sec2NotchLeftCoords]) ht
        · have hcl' := hx.1
          rw [Polygon.edgePath, sec2NotchLeft_v, sec2NotchLeft_rot] at hcl' ⊢
          simp only [sec2NotchLeftCoords] at hcl' ⊢
          exact mem_boundary_of_open_base_edge (D := sec2NotchLeft)
            (p₀ := intPt 10 (-60, 30)) (p₁ := intPt 10 (22, 62)) (p₂ := intPt 10 (-50, 80))
            rfl subset_union_right hS.2.1
            (by rw [sec2NotchLeft_v]; simp [sec2NotchLeftCoords])
            (by rw [sec2NotchLeft_v]; simp [sec2NotchLeftCoords])
            (by rw [sec2NotchLeft_v]; simp [sec2NotchLeftCoords])
            hbq12 hbq10 hUS hposS ht hcl'

private theorem sec2TwoPocketP_convexHull_eq :
    convexHull ℝ (polygonRegion sec2TwoPocketP) = polygonRegion sec2P2Hull := by
  have hB := sec2P2Hull_chars
  have hsub : polygonRegion sec2TwoPocketP ⊆ polygonRegion sec2P2Hull := by
    rw [sec2TwoPocketP_relInterior_eq.2]
    exact closure_minimal (sdiff_subset.trans (relInterior_subset_region _))
      (isClosed_region sec2P2Hull)
  apply Subset.antisymm
  · rw [hB.2.2]
    exact convexHull_min (by rwa [← hB.2.2]) (convex_convexHull ℝ _)
  · rw [hB.2.2]
    refine convexHull_mono ?_
    intro x hx
    obtain ⟨⟨jv, hjv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx
    have hjv' : jv < 4 := hjv
    interval_cases jv
    · have h := vertex_mem_region sec2TwoPocketP ⟨0, by decide⟩
      rw [sec2TwoPocketP_v] at h; rw [sec2P2Hull_v]
      simpa [sec2P2Coords, sec2P2HullCoords] using h
    · have h := vertex_mem_region sec2TwoPocketP ⟨1, by decide⟩
      rw [sec2TwoPocketP_v] at h; rw [sec2P2Hull_v]
      simpa [sec2P2Coords, sec2P2HullCoords] using h
    · have h := vertex_mem_region sec2TwoPocketP ⟨2, by decide⟩
      rw [sec2TwoPocketP_v] at h; rw [sec2P2Hull_v]
      simpa [sec2P2Coords, sec2P2HullCoords] using h
    · have h := vertex_mem_region sec2TwoPocketP ⟨4, by decide⟩
      rw [sec2TwoPocketP_v] at h; rw [sec2P2Hull_v]
      simpa [sec2P2Coords, sec2P2HullCoords] using h

/-- **Refutation 2C (`main.tex:251, 259`):** on the general-position simple polygons
`sec2TwoPocketP ⊂ rint(sec2TwoPocketQ)`, `sec2TwoPocketP` has two distinct pockets (`sec2TopPocket`
and `sec2LeftPocket`) and `sec2TwoPocketQ` has a vertex `r = 5` (`(13, 19)`) strictly in the
half-plane defined by the top lid `p₁p₂` not containing `sec2TopPocket`. In CCW traversal of
`bd(Q₂)` starting at `r = 5`, the first lid-hitting step is `t₁ = 1` (edge `6`) and the last
lid-hitting step is `t₂ = 12` (edge `4`), while the intermediate step `s = 6` (edge `11`, strictly
between `t₁` and `t₂`) visits the vertex `(2.2, 6.2) ∈ polygonRelInterior sec2LeftPocket`. This
directly refutes `main.tex:259` ("no part of this section of `bd(Q)` from `q₁` to `q₁'` can be in
any other pocket of `P`"). -/
theorem refute_sec2_ccw_arc_disjoint_other_pockets :
    GeneralPosition
      (polygonVertices sec2TwoPocketP.toPolygon ∪ polygonVertices sec2TwoPocketQ.toPolygon) ∧
    polygonRegion sec2TwoPocketP ⊆ polygonRelInterior sec2TwoPocketQ ∧
    IsPocketWithLid sec2TwoPocketP sec2TopPocket (intPt 10 (10, 110)) (intPt 10 (190, 100)) ∧
    IsPocketWithLid sec2TwoPocketP sec2LeftPocket (intPt 10 (0, 0)) (intPt 10 (10, 110)) ∧
    Disjoint (polygonRelInterior sec2TopPocket) (polygonRelInterior sec2LeftPocket) ∧
    ∃ (r t₁ t₂ s : Fin sec2TwoPocketQ.numVertices),
      0 < cross2D (intPt 10 (10, 110)) (intPt 10 (190, 100)) (sec2TwoPocketQ.toPolygon r) ∧
      IsFirstLidHitStep sec2TwoPocketQ r (intPt 10 (10, 110)) (intPt 10 (190, 100)) t₁ ∧
      IsLastLidHitStep sec2TwoPocketQ r (intPt 10 (10, 110)) (intPt 10 (190, 100)) t₂ ∧
      (t₁ : ℕ) < (s : ℕ) ∧ (s : ℕ) < (t₂ : ℕ) ∧
      (sec2TwoPocketQ.toPolygon.edgeSet ℝ (cyclicEdgeIdx sec2TwoPocketQ.numVertices r s) ∩
        polygonRelInterior sec2LeftPocket).Nonempty ∧
      ¬ Disjoint (sec2TwoPocketQ.toPolygon.edgeSet ℝ
          (cyclicEdgeIdx sec2TwoPocketQ.numVertices r s))
        (polygonRelInterior sec2LeftPocket) := by
  have hgp : GeneralPosition
      (polygonVertices sec2TwoPocketP.toPolygon ∪ polygonVertices sec2TwoPocketQ.toPolygon) := by
    have h := generalPosition_of_intGeneralPositionB (D := 10) (v := sec2PairCVerts)
      (by norm_num) (by decide)
    refine h.mono ?_
    rintro x (hx | hx)
    · obtain ⟨⟨iv, hiv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx
      have hiv' : iv < 6 := hiv; rw [sec2TwoPocketP_v]
      interval_cases iv <;>
        [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩;
         exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩]
    · obtain ⟨⟨iv, hiv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx
      have hiv' : iv < 13 := hiv; rw [sec2TwoPocketQ_v]
      interval_cases iv <;>
        [exact ⟨6, rfl⟩; exact ⟨7, rfl⟩; exact ⟨8, rfl⟩; exact ⟨9, rfl⟩;
         exact ⟨10, rfl⟩; exact ⟨11, rfl⟩; exact ⟨12, rfl⟩; exact ⟨13, rfl⟩;
         exact ⟨14, rfl⟩; exact ⟨15, rfl⟩; exact ⟨16, rfl⟩; exact ⟨17, rfl⟩;
         exact ⟨18, rfl⟩]
  have hUT : ∀ y ∈ polygonRelInterior sec2P2Hull,
      0 < cross2D (intPt 10 (190, 100)) (intPt 10 (10, 110)) y := by
    intro y hy; rw [sec2P2Hull_chars.1] at hy; have h2 := hy ⟨2, by decide⟩
    rw [sec2P2Hull_v, sec2P2Hull_rot] at h2; exact h2
  have hUL : ∀ y ∈ polygonRelInterior sec2P2Hull,
      0 < cross2D (intPt 10 (10, 110)) (intPt 10 (0, 0)) y := by
    intro y hy; rw [sec2P2Hull_chars.1] at hy; have h3 := hy ⟨3, by decide⟩
    rw [sec2P2Hull_v, sec2P2Hull_rot] at h3; exact h3
  have hP_sub_Q : polygonRegion sec2TwoPocketP ⊆ polygonRelInterior sec2TwoPocketQ := by
    rw [sec2TwoPocketQ_relInterior_eq.1]
    intro z hzP
    constructor
    · have hsub : polygonRegion sec2TwoPocketP ⊆ polygonRegion sec2P2Hull := by
        rw [← sec2TwoPocketP_convexHull_eq]; exact subset_convexHull ℝ _
      have hHull_in : polygonRegion sec2P2Hull ⊆ polygonRelInterior sec2Q2Outer := by
        refine region_subset_relInterior_of_vertices
          sec2P2Hull_chars.2.2 sec2Q2Outer_chars.1 fun ⟨jv, hjv⟩ ↦ ?_
        rw [sec2Q2Outer_chars.1]
        rintro ⟨iv, hiv⟩
        have hjv' : jv < 4 := hjv; have hiv' : iv < 10 := hiv
        rw [sec2P2Hull_v, sec2Q2Outer_v, sec2Q2Outer_rot, cross2D_eq]
        interval_cases jv <;> interval_cases iv <;>
          (simp [sec2P2HullCoords, sec2Q2OuterCoords]; norm_num)
      exact hHull_in (hsub hzP)
    · rintro ((hzR | hzL) | hzS)
      · have hsub := triangle_subset_open_wedge sec2NotchR_chars.2.2
          (a := intPt 10 (10, 110)) (b := intPt 10 (100, 69)) (c := intPt 10 (190, 100))
          (fun ⟨jv, hjv⟩ ↦ by
            have hjv' : jv < 3 := hjv; rw [sec2NotchR_v]
            interval_cases jv <;>
              (constructor <;> (rw [cross2D_eq]; simp [sec2NotchRCoords]; norm_num)))
        rw [sec2TwoPocketP_relInterior_eq.2] at hzP
        exact notMem_closure_sdiff_of_open_wedge (D := sec2TopPocket)
          (p₀ := intPt 10 (10, 110)) (p₁ := intPt 10 (100, 69)) (p₂ := intPt 10 (190, 100))
          rfl subset_union_left sec2TopPocket_chars.2.1
          (by rw [sec2TopPocket_v]; simp [sec2TopPocketCoords])
          (by rw [sec2TopPocket_v]; simp [sec2TopPocketCoords])
          (by rw [sec2TopPocket_v]; simp [sec2TopPocketCoords]) hUT (hsub hzR).1 (hsub hzR).2 hzP
      · have hsub := triangle_subset_open_wedge sec2NotchL_chars.2.2
          (a := intPt 10 (10, 110)) (b := intPt 10 (100, 69)) (c := intPt 10 (190, 100))
          (fun ⟨jv, hjv⟩ ↦ by
            have hjv' : jv < 3 := hjv; rw [sec2NotchL_v]
            interval_cases jv <;>
              (constructor <;> (rw [cross2D_eq]; simp [sec2NotchLCoords]; norm_num)))
        rw [sec2TwoPocketP_relInterior_eq.2] at hzP
        exact notMem_closure_sdiff_of_open_wedge (D := sec2TopPocket)
          (p₀ := intPt 10 (10, 110)) (p₁ := intPt 10 (100, 69)) (p₂ := intPt 10 (190, 100))
          rfl subset_union_left sec2TopPocket_chars.2.1
          (by rw [sec2TopPocket_v]; simp [sec2TopPocketCoords])
          (by rw [sec2TopPocket_v]; simp [sec2TopPocketCoords])
          (by rw [sec2TopPocket_v]; simp [sec2TopPocketCoords]) hUT (hsub hzL).1 (hsub hzL).2 hzP
      · have hsub := triangle_subset_open_wedge sec2NotchLeft_chars.2.2
          (a := intPt 10 (0, 0)) (b := intPt 10 (40, 50)) (c := intPt 10 (10, 110))
          (fun ⟨jv, hjv⟩ ↦ by
            have hjv' : jv < 3 := hjv; rw [sec2NotchLeft_v]
            interval_cases jv <;>
              (constructor <;> (rw [cross2D_eq]; simp [sec2NotchLeftCoords]; norm_num)))
        rw [sec2TwoPocketP_relInterior_eq.2] at hzP
        exact notMem_closure_sdiff_of_open_wedge (D := sec2LeftPocket)
          (p₀ := intPt 10 (0, 0)) (p₁ := intPt 10 (40, 50)) (p₂ := intPt 10 (10, 110))
          rfl subset_union_right sec2LeftPocket_chars.2.1
          (by rw [sec2LeftPocket_v]; simp [sec2LeftPocketCoords])
          (by rw [sec2LeftPocket_v]; simp [sec2LeftPocketCoords])
          (by rw [sec2LeftPocket_v]; simp [sec2LeftPocketCoords]) hUL (hsub hzS).1 (hsub hzS).2 hzP
  have hB_int := convex_interior_frontier_closure sec2P2Hull_chars.1 sec2P2Hull_chars.2.1
  have hpock_top : IsPocketWithLid sec2TwoPocketP sec2TopPocket
      (intPt 10 (10, 110)) (intPt 10 (190, 100)) := by
    rw [isPocketWithLid_iff, sec2TwoPocketP_convexHull_eq, hB_int.2.1]
    refine ⟨?_,
      mem_polygonVertices_iff.mpr ⟨⟨4, by decide⟩,
        by rw [sec2TwoPocketP_v]; simp [sec2P2Coords]⟩,
      mem_polygonVertices_iff.mpr ⟨⟨2, by decide⟩,
        by rw [sec2TwoPocketP_v]; simp [sec2P2Coords]⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    · rintro _ ⟨t, ht, rfl⟩
      exact edge_eq_boundary_mem_rev (i := ⟨2, by decide⟩)
        (by rw [sec2P2Hull_rot]; simp [sec2P2HullCoords])
        (by rw [sec2P2Hull_v]; simp [sec2P2HullCoords]) ht
    · intro hsub
      have hmid := hsub ⟨1 / 2, by norm_num, rfl⟩
      rw [sec2TwoPocketP_relInterior_eq.2] at hmid
      refine notMem_closure_sdiff_of_open_wedge (D := sec2TopPocket)
        (p₀ := intPt 10 (10, 110)) (p₁ := intPt 10 (100, 69)) (p₂ := intPt 10 (190, 100))
        rfl subset_union_left sec2TopPocket_chars.2.1
        (by rw [sec2TopPocket_v]; simp [sec2TopPocketCoords])
        (by rw [sec2TopPocket_v]; simp [sec2TopPocketCoords])
        (by rw [sec2TopPocket_v]; simp [sec2TopPocketCoords]) hUT ?_ ?_ hmid <;>
        (rw [cross2D_lineMap, cross2D_eq, cross2D_eq]; simp; norm_num)
    · rintro _ ⟨t, ht, rfl⟩
      exact edge_eq_boundary_mem_rev (i := ⟨2, by decide⟩)
        (by rw [sec2TopPocket_rot]; simp [sec2TopPocketCoords])
        (by rw [sec2TopPocket_v]; simp [sec2TopPocketCoords]) ht
    · intro x hx
      rw [Polygon.mem_boundary_iff] at hx
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx
      have hiv' : iv < 3 := hiv
      interval_cases iv
      · right; rw [Polygon.edgePath, sec2TopPocket_v, sec2TopPocket_rot]
        exact edge_eq_boundary_mem_rev (i := ⟨3, by decide⟩)
          (by rw [sec2TwoPocketP_rot]; simp [sec2P2Coords, sec2TopPocketCoords])
          (by rw [sec2TwoPocketP_v]; simp [sec2P2Coords, sec2TopPocketCoords]) ht
      · right; rw [Polygon.edgePath, sec2TopPocket_v, sec2TopPocket_rot]
        exact edge_eq_boundary_mem_rev (i := ⟨2, by decide⟩)
          (by rw [sec2TwoPocketP_rot]; simp [sec2P2Coords, sec2TopPocketCoords])
          (by rw [sec2TwoPocketP_v]; simp [sec2P2Coords, sec2TopPocketCoords]) ht
      · left; rw [Polygon.edgePath, sec2TopPocket_v, sec2TopPocket_rot, affineSegment_comm]
        exact ⟨t, ht, by simp [sec2TopPocketCoords]⟩
    · intro z hz
      constructor
      · rw [sec2P2Hull_chars.2.1]; rw [sec2TopPocket_chars.1] at hz
        have h0 := hz ⟨0, by decide⟩; have h1 := hz ⟨1, by decide⟩; have h2 := hz ⟨2, by decide⟩
        rw [sec2TopPocket_v, sec2TopPocket_rot, cross2D_eq] at h0 h1 h2
        simp [sec2TopPocketCoords] at h0 h1 h2
        rintro ⟨iv, hiv⟩; have hiv' : iv < 4 := hiv
        rw [sec2P2Hull_v, sec2P2Hull_rot, cross2D_eq]
        interval_cases iv <;> (simp [sec2P2HullCoords]; linarith)
      · intro hzP
        rw [sec2TwoPocketP_relInterior_eq.2] at hzP
        have hdisj : Disjoint (polygonRelInterior sec2TopPocket)
            (polygonRelInterior sec2P2Hull \
              (polygonRegion sec2TopPocket ∪ polygonRegion sec2LeftPocket)) :=
          Set.disjoint_left.mpr fun y hy1 hy2 ↦ hy2.2 (Or.inl (relInterior_subset_region _ hy1))
        exact notMem_closure_of_open_disjoint (isOpen_relInterior _) hdisj hz hzP
  have hpock_left : IsPocketWithLid sec2TwoPocketP sec2LeftPocket
      (intPt 10 (0, 0)) (intPt 10 (10, 110)) := by
    rw [isPocketWithLid_iff, sec2TwoPocketP_convexHull_eq, hB_int.2.1]
    refine ⟨?_,
      mem_polygonVertices_iff.mpr ⟨⟨0, by decide⟩,
        by rw [sec2TwoPocketP_v]; simp [sec2P2Coords]⟩,
      mem_polygonVertices_iff.mpr ⟨⟨4, by decide⟩,
        by rw [sec2TwoPocketP_v]; simp [sec2P2Coords]⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg Complex.re h; simp at this
    · rintro _ ⟨t, ht, rfl⟩
      exact edge_eq_boundary_mem_rev (i := ⟨3, by decide⟩)
        (by rw [sec2P2Hull_rot]; simp [sec2P2HullCoords])
        (by rw [sec2P2Hull_v]; simp [sec2P2HullCoords]) ht
    · intro hsub
      have hmid := hsub ⟨1 / 2, by norm_num, rfl⟩
      rw [sec2TwoPocketP_relInterior_eq.2] at hmid
      refine notMem_closure_sdiff_of_open_wedge (D := sec2LeftPocket)
        (p₀ := intPt 10 (0, 0)) (p₁ := intPt 10 (40, 50)) (p₂ := intPt 10 (10, 110))
        rfl subset_union_right sec2LeftPocket_chars.2.1
        (by rw [sec2LeftPocket_v]; simp [sec2LeftPocketCoords])
        (by rw [sec2LeftPocket_v]; simp [sec2LeftPocketCoords])
        (by rw [sec2LeftPocket_v]; simp [sec2LeftPocketCoords]) hUL ?_ ?_ hmid <;>
        (rw [cross2D_lineMap, cross2D_eq, cross2D_eq]; simp; norm_num)
    · rintro _ ⟨t, ht, rfl⟩
      exact edge_eq_boundary_mem_rev (i := ⟨2, by decide⟩)
        (by rw [sec2LeftPocket_rot]; simp [sec2LeftPocketCoords])
        (by rw [sec2LeftPocket_v]; simp [sec2LeftPocketCoords]) ht
    · intro x hx
      rw [Polygon.mem_boundary_iff] at hx
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx
      have hiv' : iv < 3 := hiv
      interval_cases iv
      · right; rw [Polygon.edgePath, sec2LeftPocket_v, sec2LeftPocket_rot]
        exact edge_eq_boundary_mem_rev (i := ⟨5, by decide⟩)
          (by rw [sec2TwoPocketP_rot]; simp [sec2P2Coords, sec2LeftPocketCoords])
          (by rw [sec2TwoPocketP_v]; simp [sec2P2Coords, sec2LeftPocketCoords]) ht
      · right; rw [Polygon.edgePath, sec2LeftPocket_v, sec2LeftPocket_rot]
        exact edge_eq_boundary_mem_rev (i := ⟨4, by decide⟩)
          (by rw [sec2TwoPocketP_rot]; simp [sec2P2Coords, sec2LeftPocketCoords])
          (by rw [sec2TwoPocketP_v]; simp [sec2P2Coords, sec2LeftPocketCoords]) ht
      · left; rw [Polygon.edgePath, sec2LeftPocket_v, sec2LeftPocket_rot, affineSegment_comm]
        exact ⟨t, ht, by simp [sec2LeftPocketCoords]⟩
    · intro z hz
      constructor
      · rw [sec2P2Hull_chars.2.1]; rw [sec2LeftPocket_chars.1] at hz
        have h0 := hz ⟨0, by decide⟩; have h1 := hz ⟨1, by decide⟩; have h2 := hz ⟨2, by decide⟩
        rw [sec2LeftPocket_v, sec2LeftPocket_rot, cross2D_eq] at h0 h1 h2
        simp [sec2LeftPocketCoords] at h0 h1 h2
        rintro ⟨iv, hiv⟩; have hiv' : iv < 4 := hiv
        rw [sec2P2Hull_v, sec2P2Hull_rot, cross2D_eq]
        interval_cases iv <;> (simp [sec2P2HullCoords]; linarith)
      · intro hzP
        rw [sec2TwoPocketP_relInterior_eq.2] at hzP
        have hdisj : Disjoint (polygonRelInterior sec2LeftPocket)
            (polygonRelInterior sec2P2Hull \
              (polygonRegion sec2TopPocket ∪ polygonRegion sec2LeftPocket)) :=
          Set.disjoint_left.mpr fun y hy1 hy2 ↦ hy2.2 (Or.inr (relInterior_subset_region _ hy1))
        exact notMem_closure_of_open_disjoint (isOpen_relInterior _) hdisj hz hzP
  have hpocks_disj : Disjoint (polygonRelInterior sec2TopPocket)
      (polygonRelInterior sec2LeftPocket) := by
    rw [Set.disjoint_left]
    intro z hzT hzL
    rw [sec2TopPocket_chars.1] at hzT
    rw [sec2LeftPocket_chars.1] at hzL
    have hT0 := hzT ⟨0, by decide⟩; have hT2 := hzT ⟨2, by decide⟩
    have hL1 := hzL ⟨1, by decide⟩; have hL2 := hzL ⟨2, by decide⟩
    rw [sec2TopPocket_v, sec2TopPocket_rot, cross2D_eq] at hT0 hT2
    rw [sec2LeftPocket_v, sec2LeftPocket_rot, cross2D_eq] at hL1 hL2
    simp [sec2TopPocketCoords, sec2LeftPocketCoords] at hT0 hT2 hL1 hL2
    linarith
  refine ⟨hgp, hP_sub_Q, hpock_top, hpock_left, hpocks_disj,
    ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨12, by decide⟩, ⟨6, by decide⟩, ?_, ?_, ?_,
    by decide, by decide, ?_⟩
  · rw [sec2TwoPocketQ_v, cross2D_eq]; simp [sec2TwoPocketQCoords]; norm_num
  · rw [isFirstLidHitStep_iff]
    refine ⟨?_, ?_⟩
    · have hidx : cyclicEdgeIdx sec2TwoPocketQ.numVertices ⟨5, by decide⟩ ⟨1, by decide⟩ =
          ⟨6, by decide⟩ := Fin.ext (by change (5 + 1) % 13 = 6; decide)
      rw [hidx]
      refine ⟨⟨6683 / 941, 10032 / 941⟩, ?_, ?_⟩
      · refine ⟨845 / 941, by norm_num, ?_⟩
        rw [sec2TwoPocketQ_rot, sec2TwoPocketQ_v, AffineMap.lineMap_apply_module]
        apply Complex.ext <;> (simp [sec2TwoPocketQCoords]; norm_num)
      · refine ⟨319 / 941, by norm_num, ?_⟩
        rw [AffineMap.lineMap_apply_module]
        apply Complex.ext <;> (simp [intPt_re, intPt_im]; norm_num)
    · rintro ⟨sv, hsv⟩ hs
      dsimp only at hs
      have hsv0 : sv = 0 := by omega
      have hidx : cyclicEdgeIdx sec2TwoPocketQ.numVertices ⟨5, by decide⟩ ⟨sv, hsv⟩ =
          ⟨5, by decide⟩ := Fin.ext (by change (5 + sv) % 13 = 5; rw [hsv0])
      rw [hidx]
      exact edgeSet_disjoint_affineSegment_of_check (D := 10) (a := (130, 190)) (b := (80, 200))
        (by norm_num) (by rw [sec2TwoPocketQ_v]; simp [sec2TwoPocketQCoords])
        (by rw [sec2TwoPocketQ_rot]; simp [sec2TwoPocketQCoords]) (by decide)
  · rw [isLastLidHitStep_iff]
    refine ⟨?_, ?_⟩
    · have hidx : cyclicEdgeIdx sec2TwoPocketQ.numVertices ⟨5, by decide⟩ ⟨12, by decide⟩ =
          ⟨4, by decide⟩ := Fin.ext (by change (5 + 12) % 13 = 4; decide)
      rw [hidx]
      refine ⟨⟨1313 / 89, 911 / 89⟩, ?_, ?_⟩
      · refine ⟨11 / 89, by norm_num, ?_⟩
        rw [sec2TwoPocketQ_rot, sec2TwoPocketQ_v, AffineMap.lineMap_apply_module]
        apply Complex.ext <;> (simp [sec2TwoPocketQCoords]; norm_num)
      · refine ⟨68 / 89, by norm_num, ?_⟩
        rw [AffineMap.lineMap_apply_module]
        apply Complex.ext <;> (simp [intPt_re, intPt_im]; norm_num)
    · rintro ⟨sv, hsv⟩ hs
      dsimp only at hs
      have hsv' : sv < 13 := hsv
      omega
  · have hidx : cyclicEdgeIdx sec2TwoPocketQ.numVertices ⟨5, by decide⟩ ⟨6, by decide⟩ =
        ⟨11, by decide⟩ := Fin.ext (by change (5 + 6) % 13 = 11; decide)
    have hne : (sec2TwoPocketQ.toPolygon.edgeSet ℝ
        (cyclicEdgeIdx sec2TwoPocketQ.numVertices ⟨5, by decide⟩ ⟨6, by decide⟩) ∩
        polygonRelInterior sec2LeftPocket).Nonempty := by
      rw [hidx]
      refine ⟨intPt 10 (22, 62), ?_, ?_⟩
      · rw [Polygon.edgeSet]
        have h11 : sec2TwoPocketQ.toPolygon ⟨11, by decide⟩ = intPt 10 (22, 62) := by
          rw [sec2TwoPocketQ_v]; simp [sec2TwoPocketQCoords]
        rw [h11]
        exact left_mem_affineSegment ℝ _ _
      · rw [sec2LeftPocket_chars.1]
        rintro ⟨iv, hiv⟩; have hiv' : iv < 3 := hiv
        rw [sec2LeftPocket_v, sec2LeftPocket_rot, cross2D_eq]
        interval_cases iv <;> (simp [sec2LeftPocketCoords]; norm_num)
    exact ⟨hne, Set.not_disjoint_iff_nonempty_inter.mpr hne⟩

end Papers.arxiv_2411_10043
