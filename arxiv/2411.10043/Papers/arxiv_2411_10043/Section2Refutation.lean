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
# Section 2 Counterexamples 2A and 2B (`arXiv:2411.10043`)

This module formalizes unconditional, general-position counterexamples refuting the first two core
geometric and algorithmic claims in Section 2 of Chhabra and Inkulu (`arXiv:2411.10043`,
`main.tex`, lines 228–263), which directly affect Theorem 1
(`\label{proof:simpinsimp}`, `main.tex:289-291`) and Section 3 Lemma 1 (`\label{lem:caseianal}`,
`main.tex:379-382`):

1. **Literal `P'' = P' \ rint(Q)` inversion (`main.tex:228-229`)**: for a simple chevron `P`
   strictly inside a convex polygon `Q` (`P ⊂ rint(Q)`), the pocket lid `p₁p₂` intersects
   `rint(Q)` and the paper's literal `P' \ rint(Q)` is empty.
2. **Initial cone invariant failure (`main.tex:233, 251-263`)**: even when repairing `P''` to
   `P' ∩ Q`, for a simple chevron `P` strictly inside a single-dent simple polygon `Q`, **every**
   vertex `r` of `Q` in the half-plane not containing pocket `P'` yields (under CCW traversal of
   `bd(Q)`) a first lid intersection `q₁` for which the initial cone segment `p₁q₁` strictly exits
   `Q` (and hence exits `P' ∩ Q`), violating the Asano et al. cone invariant of `main.tex:233, 263`.

## Main definitions

- `cyclicEdgeIdx`, `IsFirstLidHitStep`, `IsLastLidHitStep`: exact cyclic CCW scan of `bd(Q)`
  starting at vertex `r` for the first and last edges intersecting lid `p₁p₂` (`main.tex:252-257`).
- `sec2Chevron`, `sec2ChevronPocket`, `sec2EnclosingBox`, `sec2DentedQ`: concrete integer-grid
  simple polygons in strict general position for refutations 2A and 2B.

## Main results

- `sec2_standing_hypotheses_nonvacuous`: unconditional joint inhabitation of Section 2's standing
  general-position and containment hypotheses.
- `refute_sec2_literal_emptiness`: disproof of `main.tex:228-229`.
- `refute_sec2_initial_cone_invariant`: disproof of `main.tex:233, 251-263` for all valid start
  vertices `r`.
-/

public section

namespace Papers.arxiv_2411_10043

open Set

/-! ### Exact CCW edge scan along `bd(Q)` starting at vertex `r` (`main.tex:251-257`) -/

/-- Edge index visited at step `t` (`0 ≤ t < n`) when traversing `bd(Q)` starting at vertex `r` in
cyclic order (`r, r + 1, ..., r + n - 1`). -/
@[expose]
def cyclicEdgeIdx (n : ℕ) (r : Fin n) (t : Fin n) : Fin n :=
  ⟨((r : ℕ) + (t : ℕ)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩

/-- `t` is the first step in a cyclic traversal of `bd(Q)` starting at `r` whose edge intersects
the lid segment `affineSegment ℝ p₁ p₂` (`main.tex:252, 256`). -/
def IsFirstLidHitStep (Q : PlanarSimplePolygon) (r : Fin Q.numVertices)
    (p₁ p₂ : ℂ) (t : Fin Q.numVertices) : Prop :=
  (Q.toPolygon.edgeSet ℝ (cyclicEdgeIdx Q.numVertices r t) ∩ affineSegment ℝ p₁ p₂).Nonempty ∧
  ∀ s : Fin Q.numVertices, (s : ℕ) < (t : ℕ) →
    Disjoint (Q.toPolygon.edgeSet ℝ (cyclicEdgeIdx Q.numVertices r s)) (affineSegment ℝ p₁ p₂)

/-- `t` is the last step in a cyclic traversal of `bd(Q)` starting at `r` whose edge intersects
the lid segment `affineSegment ℝ p₁ p₂` (`main.tex:252, 257`). -/
def IsLastLidHitStep (Q : PlanarSimplePolygon) (r : Fin Q.numVertices)
    (p₁ p₂ : ℂ) (t : Fin Q.numVertices) : Prop :=
  (Q.toPolygon.edgeSet ℝ (cyclicEdgeIdx Q.numVertices r t) ∩ affineSegment ℝ p₁ p₂).Nonempty ∧
  ∀ s : Fin Q.numVertices, (t : ℕ) < (s : ℕ) →
    Disjoint (Q.toPolygon.edgeSet ℝ (cyclicEdgeIdx Q.numVertices r s)) (affineSegment ℝ p₁ p₂)

/-- Characterization of `IsFirstLidHitStep`. -/
theorem isFirstLidHitStep_iff {Q : PlanarSimplePolygon} {r : Fin Q.numVertices}
    {p₁ p₂ : ℂ} {t : Fin Q.numVertices} :
    IsFirstLidHitStep Q r p₁ p₂ t ↔
      (Q.toPolygon.edgeSet ℝ (cyclicEdgeIdx Q.numVertices r t) ∩ affineSegment ℝ p₁ p₂).Nonempty ∧
      ∀ s : Fin Q.numVertices, (s : ℕ) < (t : ℕ) →
        Disjoint (Q.toPolygon.edgeSet ℝ (cyclicEdgeIdx Q.numVertices r s))
          (affineSegment ℝ p₁ p₂) :=
  Iff.rfl

/-- Characterization of `IsLastLidHitStep`. -/
theorem isLastLidHitStep_iff {Q : PlanarSimplePolygon} {r : Fin Q.numVertices}
    {p₁ p₂ : ℂ} {t : Fin Q.numVertices} :
    IsLastLidHitStep Q r p₁ p₂ t ↔
      (Q.toPolygon.edgeSet ℝ (cyclicEdgeIdx Q.numVertices r t) ∩ affineSegment ℝ p₁ p₂).Nonempty ∧
      ∀ s : Fin Q.numVertices, (t : ℕ) < (s : ℕ) →
        Disjoint (Q.toPolygon.edgeSet ℝ (cyclicEdgeIdx Q.numVertices r s))
          (affineSegment ℝ p₁ p₂) :=
  Iff.rfl

/-! ### Counterexamples 2A & 2B: Chevron `P₁` inside `Q_box` and `Q_dent` (`D = 1`) -/

/-- `ℕ`-indexed coordinates (`D = 1`) of the 4-vertex CCW chevron `P₁`. -/
@[expose]
def sec2ChevronCoords : ℕ → ℤ × ℤ
  | 0 => (10, -10) | 1 => (20, 1) | 2 => (9, -3) | _ => (0, 0)

/-- `ℕ`-indexed coordinates (`D = 1`) of the convex hull triangle `CH(P₁)`. -/
@[expose]
def sec2ChevronHullCoords : ℕ → ℤ × ℤ
  | 0 => (10, -10) | 1 => (20, 1) | _ => (0, 0)

/-- `ℕ`-indexed coordinates (`D = 1`) of the pocket `P₁'` with lid `(0,0)–(20,1)`. -/
@[expose]
def sec2ChevronPocketCoords : ℕ → ℤ × ℤ
  | 0 => (0, 0) | 1 => (9, -3) | _ => (20, 1)

/-- `ℕ`-indexed coordinates (`D = 1`) of the enclosing convex quad `Q_box`. -/
@[expose]
def sec2BoxCoords : ℕ → ℤ × ℤ
  | 0 => (-5, -15) | 1 => (25, -14) | 2 => (24, 6) | _ => (-4, 5)

/-- `ℕ`-indexed coordinates (`D = 1`) of the convex outer hull `B_dent` of `Q_dent`. -/
@[expose]
def sec2DentHullCoords : ℕ → ℤ × ℤ
  | 0 => (-5, -15) | 1 => (25, -14) | 2 => (24, 6)
  | 3 => (14, 8) | 4 => (5, 7) | _ => (-4, 5)

/-- `ℕ`-indexed coordinates (`D = 1`) of the excised triangular dent `D_dent` in `Q_dent`. -/
@[expose]
def sec2DentTriCoords : ℕ → ℤ × ℤ
  | 0 => (5, 7) | 1 => (11, -1) | _ => (14, 8)

/-- `ℕ`-indexed coordinates (`D = 1`) of the 7-vertex single-dent polygon `Q_dent` (CCW). -/
@[expose]
def sec2DentedQCoords : ℕ → ℤ × ℤ
  | 0 => (-5, -15) | 1 => (25, -14) | 2 => (24, 6) | 3 => (14, 8)
  | 4 => (11, -1) | 5 => (5, 7) | _ => (-4, 5)

/-- Combined 8-point array `V(P₁) ∪ V(Q_box)` for kernel general-position verification. -/
@[expose]
def sec2PairAVerts (i : Fin 8) : ℤ × ℤ :=
  match i.val with
  | 0 => (10, -10) | 1 => (20, 1) | 2 => (9, -3) | 3 => (0, 0)
  | 4 => (-5, -15) | 5 => (25, -14) | 6 => (24, 6) | _ => (-4, 5)

/-- Combined 11-point array `V(P₁) ∪ V(Q_dent)` for kernel general-position verification. -/
@[expose]
def sec2PairBVerts (i : Fin 11) : ℤ × ℤ :=
  match i.val with
  | 0 => (10, -10) | 1 => (20, 1) | 2 => (9, -3) | 3 => (0, 0)
  | 4 => (-5, -15) | 5 => (25, -14) | 6 => (24, 6) | 7 => (14, 8)
  | 8 => (11, -1) | 9 => (5, 7) | _ => (-4, 5)

/-- Simple polygon `P₁`: 4-vertex chevron with top lid `(0,0)–(20,1)`. -/
noncomputable def sec2Chevron : PlanarSimplePolygon :=
  ⟨4, intPolygon 1 (fun i : Fin 4 ↦ sec2ChevronCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Convex hull triangle `CH(P₁)`. -/
noncomputable def sec2ChevronHull : PlanarSimplePolygon :=
  ⟨3, intPolygon 1 (fun i : Fin 3 ↦ sec2ChevronHullCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Unique pocket `P₁'` of `sec2Chevron` with lid `(0,0)–(20,1)`. -/
noncomputable def sec2ChevronPocket : PlanarSimplePolygon :=
  ⟨3, intPolygon 1 (fun i : Fin 3 ↦ sec2ChevronPocketCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Simple convex polygon `Q_box` enclosing `sec2Chevron` and its entire pocket. -/
noncomputable def sec2EnclosingBox : PlanarSimplePolygon :=
  ⟨4, intPolygon 1 (fun i : Fin 4 ↦ sec2BoxCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Convex outer hull `B_dent` of `sec2DentedQ`. -/
noncomputable def sec2DentHull : PlanarSimplePolygon :=
  ⟨6, intPolygon 1 (fun i : Fin 6 ↦ sec2DentHullCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- Excised triangular dent `D_dent` of `sec2DentedQ`. -/
noncomputable def sec2DentTri : PlanarSimplePolygon :=
  ⟨3, intPolygon 1 (fun i : Fin 3 ↦ sec2DentTriCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

/-- 7-vertex dented simple polygon `Q_dent` strictly enclosing `sec2Chevron` while dipping into
`sec2ChevronPocket`. -/
noncomputable def sec2DentedQ : PlanarSimplePolygon :=
  ⟨7, intPolygon 1 (fun i : Fin 7 ↦ sec2DentedQCoords i.val),
    isSimple_of_intPolygonSimpleB (by norm_num) (by decide)⟩

private theorem sec2Chevron_v (i : Fin sec2Chevron.numVertices) :
    sec2Chevron.toPolygon i = intPt 1 (sec2ChevronCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 4 ↦ sec2ChevronCoords k.val) i

private theorem sec2Chevron_rot (i : Fin sec2Chevron.numVertices) :
    sec2Chevron.toPolygon (finRotate sec2Chevron.numVertices i) =
      intPt 1 (sec2ChevronCoords ((i.val + 1) % 4)) := by
  rw [sec2Chevron_v, finRotate_val_of_eq (n := sec2Chevron.numVertices) (m := 4) rfl]

private theorem sec2ChevronHull_v (i : Fin sec2ChevronHull.numVertices) :
    sec2ChevronHull.toPolygon i = intPt 1 (sec2ChevronHullCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 3 ↦ sec2ChevronHullCoords k.val) i

private theorem sec2ChevronHull_rot (i : Fin sec2ChevronHull.numVertices) :
    sec2ChevronHull.toPolygon (finRotate sec2ChevronHull.numVertices i) =
      intPt 1 (sec2ChevronHullCoords ((i.val + 1) % 3)) := by
  rw [sec2ChevronHull_v, finRotate_val_of_eq (n := sec2ChevronHull.numVertices) (m := 3) rfl]

private theorem sec2ChevronPocket_v (i : Fin sec2ChevronPocket.numVertices) :
    sec2ChevronPocket.toPolygon i = intPt 1 (sec2ChevronPocketCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 3 ↦ sec2ChevronPocketCoords k.val) i

private theorem sec2ChevronPocket_rot (i : Fin sec2ChevronPocket.numVertices) :
    sec2ChevronPocket.toPolygon (finRotate sec2ChevronPocket.numVertices i) =
      intPt 1 (sec2ChevronPocketCoords ((i.val + 1) % 3)) := by
  rw [sec2ChevronPocket_v, finRotate_val_of_eq (n := sec2ChevronPocket.numVertices) (m := 3) rfl]

private theorem sec2EnclosingBox_v (i : Fin sec2EnclosingBox.numVertices) :
    sec2EnclosingBox.toPolygon i = intPt 1 (sec2BoxCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 4 ↦ sec2BoxCoords k.val) i

private theorem sec2EnclosingBox_rot (i : Fin sec2EnclosingBox.numVertices) :
    sec2EnclosingBox.toPolygon (finRotate sec2EnclosingBox.numVertices i) =
      intPt 1 (sec2BoxCoords ((i.val + 1) % 4)) := by
  rw [sec2EnclosingBox_v, finRotate_val_of_eq (n := sec2EnclosingBox.numVertices) (m := 4) rfl]

private theorem sec2DentHull_v (i : Fin sec2DentHull.numVertices) :
    sec2DentHull.toPolygon i = intPt 1 (sec2DentHullCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 6 ↦ sec2DentHullCoords k.val) i

private theorem sec2DentHull_rot (i : Fin sec2DentHull.numVertices) :
    sec2DentHull.toPolygon (finRotate sec2DentHull.numVertices i) =
      intPt 1 (sec2DentHullCoords ((i.val + 1) % 6)) := by
  rw [sec2DentHull_v, finRotate_val_of_eq (n := sec2DentHull.numVertices) (m := 6) rfl]

private theorem sec2DentTri_v (i : Fin sec2DentTri.numVertices) :
    sec2DentTri.toPolygon i = intPt 1 (sec2DentTriCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 3 ↦ sec2DentTriCoords k.val) i

private theorem sec2DentTri_rot (i : Fin sec2DentTri.numVertices) :
    sec2DentTri.toPolygon (finRotate sec2DentTri.numVertices i) =
      intPt 1 (sec2DentTriCoords ((i.val + 1) % 3)) := by
  rw [sec2DentTri_v, finRotate_val_of_eq (n := sec2DentTri.numVertices) (m := 3) rfl]

private theorem sec2DentedQ_v (i : Fin sec2DentedQ.numVertices) :
    sec2DentedQ.toPolygon i = intPt 1 (sec2DentedQCoords i.val) :=
  intPolygon_apply 1 (fun k : Fin 7 ↦ sec2DentedQCoords k.val) i

private theorem sec2DentedQ_rot (i : Fin sec2DentedQ.numVertices) :
    sec2DentedQ.toPolygon (finRotate sec2DentedQ.numVertices i) =
      intPt 1 (sec2DentedQCoords ((i.val + 1) % 7)) := by
  rw [sec2DentedQ_v, finRotate_val_of_eq (n := sec2DentedQ.numVertices) (m := 7) rfl]

private theorem sec2ChevronHull_chars :
    polygonRelInterior sec2ChevronHull =
      {z : ℂ | ∀ i : Fin sec2ChevronHull.numVertices,
        0 < cross2D (sec2ChevronHull.toPolygon i)
          (sec2ChevronHull.toPolygon (finRotate sec2ChevronHull.numVertices i)) z} ∧
    polygonRegion sec2ChevronHull =
      {z : ℂ | ∀ i : Fin sec2ChevronHull.numVertices,
        0 ≤ cross2D (sec2ChevronHull.toPolygon i)
          (sec2ChevronHull.toPolygon (finRotate sec2ChevronHull.numVertices i)) z} ∧
    polygonRegion sec2ChevronHull = convexHull ℝ (polygonVertices sec2ChevronHull.toPolygon) :=
  convexPolygon_relInterior_and_region sec2ChevronHull (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 3 ↦ sec2ChevronHullCoords k.val)
      (by norm_num) (by decide))

private theorem sec2ChevronPocket_chars :
    polygonRelInterior sec2ChevronPocket =
      {z : ℂ | ∀ i : Fin sec2ChevronPocket.numVertices,
        0 < cross2D (sec2ChevronPocket.toPolygon i)
          (sec2ChevronPocket.toPolygon (finRotate sec2ChevronPocket.numVertices i)) z} ∧
    polygonRegion sec2ChevronPocket =
      {z : ℂ | ∀ i : Fin sec2ChevronPocket.numVertices,
        0 ≤ cross2D (sec2ChevronPocket.toPolygon i)
          (sec2ChevronPocket.toPolygon (finRotate sec2ChevronPocket.numVertices i)) z} ∧
    polygonRegion sec2ChevronPocket =
      convexHull ℝ (polygonVertices sec2ChevronPocket.toPolygon) :=
  convexPolygon_relInterior_and_region sec2ChevronPocket (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 3 ↦ sec2ChevronPocketCoords k.val)
      (by norm_num) (by decide))

private theorem sec2EnclosingBox_chars :
    polygonRelInterior sec2EnclosingBox =
      {z : ℂ | ∀ i : Fin sec2EnclosingBox.numVertices,
        0 < cross2D (sec2EnclosingBox.toPolygon i)
          (sec2EnclosingBox.toPolygon (finRotate sec2EnclosingBox.numVertices i)) z} ∧
    polygonRegion sec2EnclosingBox =
      {z : ℂ | ∀ i : Fin sec2EnclosingBox.numVertices,
        0 ≤ cross2D (sec2EnclosingBox.toPolygon i)
          (sec2EnclosingBox.toPolygon (finRotate sec2EnclosingBox.numVertices i)) z} ∧
    polygonRegion sec2EnclosingBox = convexHull ℝ (polygonVertices sec2EnclosingBox.toPolygon) :=
  convexPolygon_relInterior_and_region sec2EnclosingBox (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 4 ↦ sec2BoxCoords k.val)
      (by norm_num) (by decide))

private theorem sec2DentHull_chars :
    polygonRelInterior sec2DentHull =
      {z : ℂ | ∀ i : Fin sec2DentHull.numVertices,
        0 < cross2D (sec2DentHull.toPolygon i)
          (sec2DentHull.toPolygon (finRotate sec2DentHull.numVertices i)) z} ∧
    polygonRegion sec2DentHull =
      {z : ℂ | ∀ i : Fin sec2DentHull.numVertices,
        0 ≤ cross2D (sec2DentHull.toPolygon i)
          (sec2DentHull.toPolygon (finRotate sec2DentHull.numVertices i)) z} ∧
    polygonRegion sec2DentHull = convexHull ℝ (polygonVertices sec2DentHull.toPolygon) :=
  convexPolygon_relInterior_and_region sec2DentHull (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 6 ↦ sec2DentHullCoords k.val)
      (by norm_num) (by decide))

private theorem sec2DentTri_chars :
    polygonRelInterior sec2DentTri =
      {z : ℂ | ∀ i : Fin sec2DentTri.numVertices,
        0 < cross2D (sec2DentTri.toPolygon i)
          (sec2DentTri.toPolygon (finRotate sec2DentTri.numVertices i)) z} ∧
    polygonRegion sec2DentTri =
      {z : ℂ | ∀ i : Fin sec2DentTri.numVertices,
        0 ≤ cross2D (sec2DentTri.toPolygon i)
          (sec2DentTri.toPolygon (finRotate sec2DentTri.numVertices i)) z} ∧
    polygonRegion sec2DentTri = convexHull ℝ (polygonVertices sec2DentTri.toPolygon) :=
  convexPolygon_relInterior_and_region sec2DentTri (by decide)
    (ccw_intPolygon_of_check (D := 1) (v := fun k : Fin 3 ↦ sec2DentTriCoords k.val)
      (by norm_num) (by decide))

private theorem sec2Chevron_relInterior_eq :
    polygonRelInterior sec2Chevron =
      polygonRelInterior sec2ChevronHull \ polygonRegion sec2ChevronPocket ∧
    polygonRegion sec2Chevron =
      closure (polygonRelInterior sec2ChevronHull \ polygonRegion sec2ChevronPocket) := by
  have hB := sec2ChevronHull_chars
  have hD := sec2ChevronPocket_chars
  have hD_int := convex_interior_frontier_closure hD.1 hD.2.1
  have hB_int := convex_interior_frontier_closure hB.1 hB.2.1
  apply excisedPolygon_relInterior_and_region (isClosed_region sec2ChevronPocket)
  · refine ⟨⟨10, -5⟩, ?_, ?_⟩
    · rw [hB.1]
      rintro ⟨iv, hiv⟩
      have hiv' : iv < 3 := hiv
      rw [sec2ChevronHull_v, sec2ChevronHull_rot, cross2D_eq]
      interval_cases iv <;> (simp [sec2ChevronHullCoords]; norm_num)
    · rw [hD.2.1]; intro h; have h0 := h ⟨0, by decide⟩
      rw [sec2ChevronPocket_v, sec2ChevronPocket_rot, cross2D_eq] at h0
      simp [sec2ChevronPocketCoords] at h0; linarith
  · rw [Set.disjoint_left]
    intro z ⟨hzB, hzNotD⟩ hzP
    rw [Polygon.mem_boundary_iff] at hzP
    obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hzP
    have hiv' : iv < 4 := hiv
    interval_cases iv
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨0, by decide⟩) (k := ⟨0, hiv⟩)
        (by rw [sec2Chevron_v, sec2ChevronHull_v]; rfl)
        (by rw [sec2Chevron_rot, sec2ChevronHull_rot]; rfl) ht hzB
    · exact hzNotD (boundary_subset_region sec2ChevronPocket
        (by rw [Polygon.edgePath, sec2Chevron_v, sec2Chevron_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
              (by rw [sec2ChevronPocket_rot]; rfl) (by rw [sec2ChevronPocket_v]; rfl) ht))
    · exact hzNotD (boundary_subset_region sec2ChevronPocket
        (by rw [Polygon.edgePath, sec2Chevron_v, sec2Chevron_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨0, by decide⟩)
              (by rw [sec2ChevronPocket_rot]; rfl) (by rw [sec2ChevronPocket_v]; rfl) ht))
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨2, by decide⟩) (k := ⟨3, hiv⟩)
        (by rw [sec2Chevron_v, sec2ChevronHull_v]; simp [sec2ChevronCoords, sec2ChevronHullCoords])
        (by rw [sec2Chevron_rot, sec2ChevronHull_rot]
            simp [sec2ChevronCoords, sec2ChevronHullCoords]) ht hzB
  · intro x hx
    have hsub := frontier_sdiff_subset_of_closed (isOpen_relInterior sec2ChevronHull)
      (isClosed_region sec2ChevronPocket) hx
    rw [hD_int.1, hD_int.2.1, hB_int.2.2.1] at hsub
    have hpos_tri : 0 < cross2D (intPt 1 (0, 0)) (intPt 1 (9, -3)) (intPt 1 (20, 1)) := by
      rw [cross2D_eq]; simp; norm_num
    have hU_edge : ∀ y ∈ polygonRelInterior sec2ChevronHull,
        0 < cross2D (intPt 1 (20, 1)) (intPt 1 (0, 0)) y := by
      intro y hy; rw [hB.1] at hy; have h1 := hy ⟨1, by decide⟩
      rw [sec2ChevronHull_v, sec2ChevronHull_rot] at h1; exact h1
    have hb3 : intPt 1 (0, 0) ∈ sec2Chevron.toPolygon.boundary ℝ := by
      have h := sec2Chevron.toPolygon.apply_mem_boundary ℝ ⟨3, by decide⟩
      rw [sec2Chevron_v] at h; simpa [sec2ChevronCoords] using h
    have hb1 : intPt 1 (20, 1) ∈ sec2Chevron.toPolygon.boundary ℝ := by
      have h := sec2Chevron.toPolygon.apply_mem_boundary ℝ ⟨1, by decide⟩
      rw [sec2Chevron_v] at h; simpa [sec2ChevronCoords] using h
    rcases hsub with ⟨hxBfr, _⟩ | ⟨_, hxDfr⟩
    · have hxB := hB_int.2.2.2 hxBfr
      rw [Polygon.mem_boundary_iff] at hxB
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxB
      have hiv' : iv < 3 := hiv
      interval_cases iv
      · rw [Polygon.edgePath, sec2ChevronHull_v, sec2ChevronHull_rot]
        exact edge_eq_boundary_mem (i := ⟨0, by decide⟩)
          (by rw [sec2Chevron_v]; simp [sec2ChevronCoords, sec2ChevronHullCoords])
          (by rw [sec2Chevron_rot]; simp [sec2ChevronCoords, sec2ChevronHullCoords]) ht
      · have hcl' := hx.1
        rw [Polygon.edgePath, sec2ChevronHull_v, sec2ChevronHull_rot] at hcl' ⊢
        simp only [sec2ChevronHullCoords] at hcl' ⊢
        exact mem_boundary_of_open_base_edge (D := sec2ChevronPocket)
          (p₀ := intPt 1 (0, 0)) (p₁ := intPt 1 (9, -3)) (p₂ := intPt 1 (20, 1)) rfl Subset.rfl
          hD.2.1 (by rw [sec2ChevronPocket_v]; simp [sec2ChevronPocketCoords])
          (by rw [sec2ChevronPocket_v]; simp [sec2ChevronPocketCoords])
          (by rw [sec2ChevronPocket_v]; simp [sec2ChevronPocketCoords])
          hb3 hb1 hU_edge hpos_tri ht hcl'
      · rw [Polygon.edgePath, sec2ChevronHull_v, sec2ChevronHull_rot]
        exact edge_eq_boundary_mem (i := ⟨3, by decide⟩)
          (by rw [sec2Chevron_v]; simp [sec2ChevronCoords, sec2ChevronHullCoords])
          (by rw [sec2Chevron_rot]; simp [sec2ChevronCoords, sec2ChevronHullCoords]) ht
    · rw [Polygon.mem_boundary_iff] at hxDfr
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxDfr
      have hiv' : iv < 3 := hiv
      interval_cases iv
      · rw [Polygon.edgePath, sec2ChevronPocket_v, sec2ChevronPocket_rot]
        exact edge_eq_boundary_mem_rev (i := ⟨2, by decide⟩)
          (by rw [sec2Chevron_rot]; simp [sec2ChevronCoords, sec2ChevronPocketCoords])
          (by rw [sec2Chevron_v]; simp [sec2ChevronCoords, sec2ChevronPocketCoords]) ht
      · rw [Polygon.edgePath, sec2ChevronPocket_v, sec2ChevronPocket_rot]
        exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
          (by rw [sec2Chevron_rot]; simp [sec2ChevronCoords, sec2ChevronPocketCoords])
          (by rw [sec2Chevron_v]; simp [sec2ChevronCoords, sec2ChevronPocketCoords]) ht
      · have hcl' := hx.1
        rw [Polygon.edgePath, sec2ChevronPocket_v, sec2ChevronPocket_rot] at hcl' ⊢
        simp only [sec2ChevronPocketCoords] at hcl' ⊢
        exact mem_boundary_of_open_base_edge (D := sec2ChevronPocket)
          (p₀ := intPt 1 (0, 0)) (p₁ := intPt 1 (9, -3)) (p₂ := intPt 1 (20, 1)) rfl Subset.rfl
          hD.2.1 (by rw [sec2ChevronPocket_v]; simp [sec2ChevronPocketCoords])
          (by rw [sec2ChevronPocket_v]; simp [sec2ChevronPocketCoords])
          (by rw [sec2ChevronPocket_v]; simp [sec2ChevronPocketCoords])
          hb3 hb1 hU_edge hpos_tri ht hcl'

private theorem sec2Chevron_convexHull_eq :
    convexHull ℝ (polygonRegion sec2Chevron) = polygonRegion sec2ChevronHull := by
  have hB := sec2ChevronHull_chars
  have hsub : polygonRegion sec2Chevron ⊆ polygonRegion sec2ChevronHull := by
    rw [sec2Chevron_relInterior_eq.2]
    exact closure_minimal (sdiff_subset.trans (relInterior_subset_region _))
      (isClosed_region sec2ChevronHull)
  apply Subset.antisymm
  · rw [hB.2.2]
    exact convexHull_min (by rwa [← hB.2.2]) (convex_convexHull ℝ _)
  · rw [hB.2.2]
    refine convexHull_mono ?_
    intro x hx
    obtain ⟨⟨jv, hjv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx
    have hjv' : jv < 3 := hjv
    interval_cases jv
    · have h := vertex_mem_region sec2Chevron ⟨0, by decide⟩
      rw [sec2Chevron_v] at h; rw [sec2ChevronHull_v]
      simpa [sec2ChevronCoords, sec2ChevronHullCoords] using h
    · have h := vertex_mem_region sec2Chevron ⟨1, by decide⟩
      rw [sec2Chevron_v] at h; rw [sec2ChevronHull_v]
      simpa [sec2ChevronCoords, sec2ChevronHullCoords] using h
    · have h := vertex_mem_region sec2Chevron ⟨3, by decide⟩
      rw [sec2Chevron_v] at h; rw [sec2ChevronHull_v]
      simpa [sec2ChevronCoords, sec2ChevronHullCoords] using h

private theorem sec2Chevron_isPocket :
    IsPocketWithLid sec2Chevron sec2ChevronPocket (intPt 1 (0, 0)) (intPt 1 (20, 1)) := by
  have hB := sec2ChevronHull_chars
  have hB_int := convex_interior_frontier_closure hB.1 hB.2.1
  have hD := sec2ChevronPocket_chars
  rw [isPocketWithLid_iff, sec2Chevron_convexHull_eq, hB_int.2.1]
  refine ⟨?_,
    mem_polygonVertices_iff.mpr ⟨⟨3, by decide⟩, by rw [sec2Chevron_v]; simp [sec2ChevronCoords]⟩,
    mem_polygonVertices_iff.mpr ⟨⟨1, by decide⟩, by rw [sec2Chevron_v]; simp [sec2ChevronCoords]⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this
  · rintro _ ⟨t, ht, rfl⟩
    exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
      (by rw [sec2ChevronHull_rot]; simp [sec2ChevronHullCoords])
      (by rw [sec2ChevronHull_v]; simp [sec2ChevronHullCoords]) ht
  · intro hsub
    have hmid := hsub ⟨1 / 2, by norm_num, rfl⟩
    rw [sec2Chevron_relInterior_eq.2] at hmid
    have hU_edge : ∀ y ∈ polygonRelInterior sec2ChevronHull,
        0 < cross2D (intPt 1 (20, 1)) (intPt 1 (0, 0)) y := by
      intro y hy; rw [hB.1] at hy; have h1 := hy ⟨1, by decide⟩
      rw [sec2ChevronHull_v, sec2ChevronHull_rot] at h1; exact h1
    refine notMem_closure_sdiff_of_open_wedge (D := sec2ChevronPocket)
      (p₀ := intPt 1 (0, 0)) (p₁ := intPt 1 (9, -3)) (p₂ := intPt 1 (20, 1)) rfl Subset.rfl hD.2.1
      (by rw [sec2ChevronPocket_v]; simp [sec2ChevronPocketCoords])
      (by rw [sec2ChevronPocket_v]; simp [sec2ChevronPocketCoords])
      (by rw [sec2ChevronPocket_v]; simp [sec2ChevronPocketCoords]) hU_edge ?_ ?_ hmid <;>
      (rw [cross2D_lineMap, cross2D_eq, cross2D_eq]; simp; norm_num)
  · rintro _ ⟨t, ht, rfl⟩
    exact edge_eq_boundary_mem_rev (i := ⟨2, by decide⟩)
      (by rw [sec2ChevronPocket_rot]; simp [sec2ChevronPocketCoords])
      (by rw [sec2ChevronPocket_v]; simp [sec2ChevronPocketCoords]) ht
  · intro x hx
    rw [Polygon.mem_boundary_iff] at hx
    obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hx
    have hiv' : iv < 3 := hiv
    interval_cases iv
    · right; rw [Polygon.edgePath, sec2ChevronPocket_v, sec2ChevronPocket_rot]
      exact edge_eq_boundary_mem_rev (i := ⟨2, by decide⟩)
        (by rw [sec2Chevron_rot]; simp [sec2ChevronCoords, sec2ChevronPocketCoords])
        (by rw [sec2Chevron_v]; simp [sec2ChevronCoords, sec2ChevronPocketCoords]) ht
    · right; rw [Polygon.edgePath, sec2ChevronPocket_v, sec2ChevronPocket_rot]
      exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
        (by rw [sec2Chevron_rot]; simp [sec2ChevronCoords, sec2ChevronPocketCoords])
        (by rw [sec2Chevron_v]; simp [sec2ChevronCoords, sec2ChevronPocketCoords]) ht
    · left; rw [Polygon.edgePath, sec2ChevronPocket_v, sec2ChevronPocket_rot, affineSegment_comm]
      exact ⟨t, ht, by simp [sec2ChevronPocketCoords]⟩
  · intro z hz
    constructor
    · rw [hB.2.1]; rw [hD.1] at hz
      have h0 := hz ⟨0, by decide⟩; have h1 := hz ⟨1, by decide⟩; have h2 := hz ⟨2, by decide⟩
      rw [sec2ChevronPocket_v, sec2ChevronPocket_rot, cross2D_eq] at h0 h1 h2
      simp [sec2ChevronPocketCoords] at h0 h1 h2
      rintro ⟨iv, hiv⟩; have hiv' : iv < 3 := hiv
      rw [sec2ChevronHull_v, sec2ChevronHull_rot, cross2D_eq]
      interval_cases iv <;> (simp [sec2ChevronHullCoords]; linarith)
    · intro hzP
      rw [sec2Chevron_relInterior_eq.2] at hzP
      have hdisj : Disjoint (polygonRelInterior sec2ChevronPocket)
          (polygonRelInterior sec2ChevronHull \ polygonRegion sec2ChevronPocket) :=
        Set.disjoint_left.mpr fun y hy1 hy2 ↦ hy2.2 (relInterior_subset_region _ hy1)
      exact notMem_closure_of_open_disjoint (isOpen_relInterior _) hdisj hz hzP

/-- **Unconditional non-vacuity of Section 2's standing hypotheses (`main.tex:216, 221`):**
there exist planar simple polygons `P, Q` in strict `GeneralPosition (V(P) ∪ V(Q))` with
`polygonRegion P ⊆ polygonRelInterior Q` and a genuine pocket `P'` with lid `p₁ p₂`. -/
theorem sec2_standing_hypotheses_nonvacuous :
    ∃ (P Q P' : PlanarSimplePolygon) (p₁ p₂ : ℂ),
      GeneralPosition (polygonVertices P.toPolygon ∪ polygonVertices Q.toPolygon) ∧
      polygonRegion P ⊆ polygonRelInterior Q ∧
      IsPocketWithLid P P' p₁ p₂ := by
  refine ⟨sec2Chevron, sec2EnclosingBox, sec2ChevronPocket,
    intPt 1 (0, 0), intPt 1 (20, 1), ?_, ?_, sec2Chevron_isPocket⟩
  · have hgp := generalPosition_of_intGeneralPositionB (D := 1) (v := sec2PairAVerts)
      (by norm_num) (by decide)
    refine hgp.mono ?_
    rintro x (hx | hx)
    · obtain ⟨⟨iv, hiv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx
      have hiv' : iv < 4 := hiv
      rw [sec2Chevron_v]
      interval_cases iv
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · obtain ⟨⟨iv, hiv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx
      have hiv' : iv < 4 := hiv
      rw [sec2EnclosingBox_v]
      interval_cases iv
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
  · have hsub : polygonRegion sec2Chevron ⊆ polygonRegion sec2ChevronHull := by
      rw [← sec2Chevron_convexHull_eq]; exact subset_convexHull ℝ _
    refine hsub.trans (region_subset_relInterior_of_vertices
      sec2ChevronHull_chars.2.2 sec2EnclosingBox_chars.1 fun ⟨jv, hjv⟩ ↦ ?_)
    rw [sec2EnclosingBox_chars.1]
    rintro ⟨iv, hiv⟩
    have hjv' : jv < 3 := hjv
    have hiv' : iv < 4 := hiv
    rw [sec2ChevronHull_v, sec2EnclosingBox_v, sec2EnclosingBox_rot, cross2D_eq]
    interval_cases jv <;> interval_cases iv <;>
      (simp [sec2ChevronHullCoords, sec2BoxCoords]; norm_num)

/-- **Refutation 2A (`main.tex:228-229`):** on the general-position simple polygons
`sec2Chevron ⊂ rint(sec2EnclosingBox)`, the pocket lid `p₁p₂` intersects `rint(Q)` (so
`main.tex:228` enters the `Otherwise` branch) while the paper's literal `P'' = P' \ rint(Q)`
(`main.tex:229`) is empty, even though `P' ⊆ rint(Q)` and the lid itself lies in `P' ∩ Q`. -/
theorem refute_sec2_literal_emptiness :
    GeneralPosition
      (polygonVertices sec2Chevron.toPolygon ∪ polygonVertices sec2EnclosingBox.toPolygon) ∧
    polygonRegion sec2Chevron ⊆ polygonRelInterior sec2EnclosingBox ∧
    IsPocketWithLid sec2Chevron sec2ChevronPocket (intPt 1 (0, 0)) (intPt 1 (20, 1)) ∧
    (affineSegment ℝ (intPt 1 (0, 0)) (intPt 1 (20, 1)) ∩
      polygonRelInterior sec2EnclosingBox).Nonempty ∧
    polygonRegion sec2ChevronPocket \ polygonRelInterior sec2EnclosingBox = ∅ ∧
    ¬ (polygonRegion sec2ChevronPocket \ polygonRelInterior sec2EnclosingBox).Nonempty := by
  have hP_sub_Q : polygonRegion sec2ChevronHull ⊆ polygonRelInterior sec2EnclosingBox := by
    refine region_subset_relInterior_of_vertices
      sec2ChevronHull_chars.2.2 sec2EnclosingBox_chars.1 fun ⟨jv, hjv⟩ ↦ ?_
    rw [sec2EnclosingBox_chars.1]
    rintro ⟨iv, hiv⟩
    have hjv' : jv < 3 := hjv; have hiv' : iv < 4 := hiv
    rw [sec2ChevronHull_v, sec2EnclosingBox_v, sec2EnclosingBox_rot, cross2D_eq]
    interval_cases jv <;> interval_cases iv <;>
      (simp [sec2ChevronHullCoords, sec2BoxCoords]; norm_num)
  have hP'_sub_Q : polygonRegion sec2ChevronPocket ⊆ polygonRelInterior sec2EnclosingBox := by
    refine region_subset_relInterior_of_vertices
      sec2ChevronPocket_chars.2.2 sec2EnclosingBox_chars.1 fun ⟨jv, hjv⟩ ↦ ?_
    rw [sec2EnclosingBox_chars.1]
    rintro ⟨iv, hiv⟩
    have hjv' : jv < 3 := hjv; have hiv' : iv < 4 := hiv
    rw [sec2ChevronPocket_v, sec2EnclosingBox_v, sec2EnclosingBox_rot, cross2D_eq]
    interval_cases jv <;> interval_cases iv <;>
      (simp [sec2ChevronPocketCoords, sec2BoxCoords]; norm_num)
  have hgp : GeneralPosition
      (polygonVertices sec2Chevron.toPolygon ∪ polygonVertices sec2EnclosingBox.toPolygon) := by
    have h := generalPosition_of_intGeneralPositionB (D := 1) (v := sec2PairAVerts)
      (by norm_num) (by decide)
    refine h.mono ?_
    rintro x (hx | hx)
    · obtain ⟨⟨iv, hiv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx
      have hiv' : iv < 4 := hiv; rw [sec2Chevron_v]
      interval_cases iv <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]
    · obtain ⟨⟨iv, hiv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx
      have hiv' : iv < 4 := hiv; rw [sec2EnclosingBox_v]
      interval_cases iv <;> [exact ⟨4, rfl⟩; exact ⟨5, rfl⟩; exact ⟨6, rfl⟩; exact ⟨7, rfl⟩]
  refine ⟨hgp, ?_, sec2Chevron_isPocket, ?_, Set.sdiff_eq_empty.mpr hP'_sub_Q,
    Set.not_nonempty_iff_eq_empty.mpr (Set.sdiff_eq_empty.mpr hP'_sub_Q)⟩
  · have : polygonRegion sec2Chevron ⊆ polygonRegion sec2ChevronHull := by
      rw [← sec2Chevron_convexHull_eq]; exact subset_convexHull ℝ _
    exact this.trans hP_sub_Q
  · refine ⟨intPt 1 (0, 0), left_mem_affineSegment ℝ _ _, hP'_sub_Q ?_⟩
    have h := vertex_mem_region sec2ChevronPocket ⟨0, by decide⟩
    rw [sec2ChevronPocket_v] at h; simpa [sec2ChevronPocketCoords] using h

private theorem sec2DentedQ_relInterior_eq :
    polygonRelInterior sec2DentedQ =
      polygonRelInterior sec2DentHull \ polygonRegion sec2DentTri ∧
    polygonRegion sec2DentedQ =
      closure (polygonRelInterior sec2DentHull \ polygonRegion sec2DentTri) := by
  have hB := sec2DentHull_chars
  have hD := sec2DentTri_chars
  have hD_int := convex_interior_frontier_closure hD.1 hD.2.1
  have hB_int := convex_interior_frontier_closure hB.1 hB.2.1
  apply excisedPolygon_relInterior_and_region (isClosed_region sec2DentTri)
  · refine ⟨⟨0, -5⟩, ?_, ?_⟩
    · rw [hB.1]
      rintro ⟨iv, hiv⟩; have hiv' : iv < 6 := hiv
      rw [sec2DentHull_v, sec2DentHull_rot, cross2D_eq]
      interval_cases iv <;> (simp [sec2DentHullCoords]; norm_num)
    · rw [hD.2.1]; intro h; have h0 := h ⟨0, by decide⟩
      rw [sec2DentTri_v, sec2DentTri_rot, cross2D_eq] at h0
      simp [sec2DentTriCoords] at h0; linarith
  · rw [Set.disjoint_left]
    intro z ⟨hzB, hzNotD⟩ hzQ
    rw [Polygon.mem_boundary_iff] at hzQ
    obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hzQ
    have hiv' : iv < 7 := hiv
    interval_cases iv
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨0, by decide⟩) (k := ⟨0, hiv⟩)
        (by rw [sec2DentedQ_v, sec2DentHull_v]; rfl)
        (by rw [sec2DentedQ_rot, sec2DentHull_rot]; rfl) ht hzB
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨1, by decide⟩) (k := ⟨1, hiv⟩)
        (by rw [sec2DentedQ_v, sec2DentHull_v]; rfl)
        (by rw [sec2DentedQ_rot, sec2DentHull_rot]; rfl) ht hzB
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨2, by decide⟩) (k := ⟨2, hiv⟩)
        (by rw [sec2DentedQ_v, sec2DentHull_v]; rfl)
        (by rw [sec2DentedQ_rot, sec2DentHull_rot]; rfl) ht hzB
    · exact hzNotD (boundary_subset_region sec2DentTri
        (by rw [Polygon.edgePath, sec2DentedQ_v, sec2DentedQ_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨1, by decide⟩)
              (by rw [sec2DentTri_rot]; rfl) (by rw [sec2DentTri_v]; rfl) ht))
    · exact hzNotD (boundary_subset_region sec2DentTri
        (by rw [Polygon.edgePath, sec2DentedQ_v, sec2DentedQ_rot]
            exact edge_eq_boundary_mem_rev (i := ⟨0, by decide⟩)
              (by rw [sec2DentTri_rot]; rfl) (by rw [sec2DentTri_v]; rfl) ht))
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨4, by decide⟩) (k := ⟨5, hiv⟩)
        (by rw [sec2DentedQ_v, sec2DentHull_v]; rfl)
        (by rw [sec2DentedQ_rot, sec2DentHull_rot]; rfl) ht hzB
    · exact edge_notMem_convex_relInterior hB.1 (j := ⟨5, by decide⟩) (k := ⟨6, hiv⟩)
        (by rw [sec2DentedQ_v, sec2DentHull_v]; simp [sec2DentedQCoords, sec2DentHullCoords])
        (by rw [sec2DentedQ_rot, sec2DentHull_rot]
            simp [sec2DentedQCoords, sec2DentHullCoords]) ht hzB
  · intro x hx
    have hsub := frontier_sdiff_subset_of_closed (isOpen_relInterior sec2DentHull)
      (isClosed_region sec2DentTri) hx
    rw [hD_int.1, hD_int.2.1, hB_int.2.2.1] at hsub
    have hpos_tri : 0 < cross2D (intPt 1 (5, 7)) (intPt 1 (11, -1)) (intPt 1 (14, 8)) := by
      rw [cross2D_eq]; simp; norm_num
    have hU_edge : ∀ y ∈ polygonRelInterior sec2DentHull,
        0 < cross2D (intPt 1 (14, 8)) (intPt 1 (5, 7)) y := by
      intro y hy; rw [hB.1] at hy; have h3 := hy ⟨3, by decide⟩
      rw [sec2DentHull_v, sec2DentHull_rot] at h3; exact h3
    have hbq5 : intPt 1 (5, 7) ∈ sec2DentedQ.toPolygon.boundary ℝ := by
      have h := sec2DentedQ.toPolygon.apply_mem_boundary ℝ ⟨5, by decide⟩
      rw [sec2DentedQ_v] at h; simpa [sec2DentedQCoords] using h
    have hbq3 : intPt 1 (14, 8) ∈ sec2DentedQ.toPolygon.boundary ℝ := by
      have h := sec2DentedQ.toPolygon.apply_mem_boundary ℝ ⟨3, by decide⟩
      rw [sec2DentedQ_v] at h; simpa [sec2DentedQCoords] using h
    rcases hsub with ⟨hxBfr, _⟩ | ⟨_, hxDfr⟩
    · have hxB := hB_int.2.2.2 hxBfr
      rw [Polygon.mem_boundary_iff] at hxB
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxB
      have hiv' : iv < 6 := hiv
      interval_cases iv
      · rw [Polygon.edgePath, sec2DentHull_v, sec2DentHull_rot]
        exact edge_eq_boundary_mem (i := ⟨0, by decide⟩)
          (by rw [sec2DentedQ_v]; simp [sec2DentedQCoords, sec2DentHullCoords])
          (by rw [sec2DentedQ_rot]; simp [sec2DentedQCoords, sec2DentHullCoords]) ht
      · rw [Polygon.edgePath, sec2DentHull_v, sec2DentHull_rot]
        exact edge_eq_boundary_mem (i := ⟨1, by decide⟩)
          (by rw [sec2DentedQ_v]; simp [sec2DentedQCoords, sec2DentHullCoords])
          (by rw [sec2DentedQ_rot]; simp [sec2DentedQCoords, sec2DentHullCoords]) ht
      · rw [Polygon.edgePath, sec2DentHull_v, sec2DentHull_rot]
        exact edge_eq_boundary_mem (i := ⟨2, by decide⟩)
          (by rw [sec2DentedQ_v]; simp [sec2DentedQCoords, sec2DentHullCoords])
          (by rw [sec2DentedQ_rot]; simp [sec2DentedQCoords, sec2DentHullCoords]) ht
      · have hcl' := hx.1
        rw [Polygon.edgePath, sec2DentHull_v, sec2DentHull_rot] at hcl' ⊢
        simp only [sec2DentHullCoords] at hcl' ⊢
        exact mem_boundary_of_open_base_edge (D := sec2DentTri)
          (p₀ := intPt 1 (5, 7)) (p₁ := intPt 1 (11, -1)) (p₂ := intPt 1 (14, 8)) rfl Subset.rfl
          hD.2.1 (by rw [sec2DentTri_v]; simp [sec2DentTriCoords])
          (by rw [sec2DentTri_v]; simp [sec2DentTriCoords])
          (by rw [sec2DentTri_v]; simp [sec2DentTriCoords])
          hbq5 hbq3 hU_edge hpos_tri ht hcl'
      · rw [Polygon.edgePath, sec2DentHull_v, sec2DentHull_rot]
        exact edge_eq_boundary_mem (i := ⟨5, by decide⟩)
          (by rw [sec2DentedQ_v]; simp [sec2DentedQCoords, sec2DentHullCoords])
          (by rw [sec2DentedQ_rot]; simp [sec2DentedQCoords, sec2DentHullCoords]) ht
      · rw [Polygon.edgePath, sec2DentHull_v, sec2DentHull_rot]
        exact edge_eq_boundary_mem (i := ⟨6, by decide⟩)
          (by rw [sec2DentedQ_v]; simp [sec2DentedQCoords, sec2DentHullCoords])
          (by rw [sec2DentedQ_rot]; simp [sec2DentedQCoords, sec2DentHullCoords]) ht
    · rw [Polygon.mem_boundary_iff] at hxDfr
      obtain ⟨⟨iv, hiv⟩, t, ht, rfl⟩ := hxDfr
      have hiv' : iv < 3 := hiv
      interval_cases iv
      · rw [Polygon.edgePath, sec2DentTri_v, sec2DentTri_rot]
        exact edge_eq_boundary_mem_rev (i := ⟨4, by decide⟩)
          (by rw [sec2DentedQ_rot]; simp [sec2DentedQCoords, sec2DentTriCoords])
          (by rw [sec2DentedQ_v]; simp [sec2DentedQCoords, sec2DentTriCoords]) ht
      · rw [Polygon.edgePath, sec2DentTri_v, sec2DentTri_rot]
        exact edge_eq_boundary_mem_rev (i := ⟨3, by decide⟩)
          (by rw [sec2DentedQ_rot]; simp [sec2DentedQCoords, sec2DentTriCoords])
          (by rw [sec2DentedQ_v]; simp [sec2DentedQCoords, sec2DentTriCoords]) ht
      · have hcl' := hx.1
        rw [Polygon.edgePath, sec2DentTri_v, sec2DentTri_rot] at hcl' ⊢
        simp only [sec2DentTriCoords] at hcl' ⊢
        exact mem_boundary_of_open_base_edge (D := sec2DentTri)
          (p₀ := intPt 1 (5, 7)) (p₁ := intPt 1 (11, -1)) (p₂ := intPt 1 (14, 8)) rfl Subset.rfl
          hD.2.1 (by rw [sec2DentTri_v]; simp [sec2DentTriCoords])
          (by rw [sec2DentTri_v]; simp [sec2DentTriCoords])
          (by rw [sec2DentTri_v]; simp [sec2DentTriCoords])
          hbq5 hbq3 hU_edge hpos_tri ht hcl'

/-- **Refutation 2B (`main.tex:233, 251-263`):** on the general-position simple polygons
`sec2Chevron ⊂ rint(sec2DentedQ)`, for **every** vertex `r` of `sec2DentedQ` located in the open
half-plane defined by lid `p₁p₂` not containing pocket `P₁'`, the first CCW lid intersection `q₁`
found by `main.tex:251-256` satisfies `¬ (affineSegment ℝ p₁ q₁ ⊆ polygonRegion sec2DentedQ)`.
Consequently `p₁q₁ ⊈ P₁' ∩ Q`, violating the Asano et al. initial cone invariant of
`main.tex:233, 263` regardless of which valid start vertex `r` is chosen. -/
theorem refute_sec2_initial_cone_invariant :
    GeneralPosition
      (polygonVertices sec2Chevron.toPolygon ∪ polygonVertices sec2DentedQ.toPolygon) ∧
    polygonRegion sec2Chevron ⊆ polygonRelInterior sec2DentedQ ∧
    IsPocketWithLid sec2Chevron sec2ChevronPocket (intPt 1 (0, 0)) (intPt 1 (20, 1)) ∧
    ∀ (r : Fin sec2DentedQ.numVertices),
      0 < cross2D (intPt 1 (0, 0)) (intPt 1 (20, 1)) (sec2DentedQ.toPolygon r) →
      ∀ (t : Fin sec2DentedQ.numVertices) (q₁ : ℂ),
        IsFirstLidHitStep sec2DentedQ r (intPt 1 (0, 0)) (intPt 1 (20, 1)) t →
        q₁ ∈ sec2DentedQ.toPolygon.edgeSet ℝ (cyclicEdgeIdx sec2DentedQ.numVertices r t) →
        q₁ ∈ affineSegment ℝ (intPt 1 (0, 0)) (intPt 1 (20, 1)) →
        ¬ (affineSegment ℝ (intPt 1 (0, 0)) q₁ ⊆ polygonRegion sec2DentedQ) := by
  have hgp : GeneralPosition
      (polygonVertices sec2Chevron.toPolygon ∪ polygonVertices sec2DentedQ.toPolygon) := by
    have h := generalPosition_of_intGeneralPositionB (D := 1) (v := sec2PairBVerts)
      (by norm_num) (by decide)
    refine h.mono ?_
    rintro x (hx | hx)
    · obtain ⟨⟨iv, hiv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx
      have hiv' : iv < 4 := hiv; rw [sec2Chevron_v]
      interval_cases iv <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]
    · obtain ⟨⟨iv, hiv⟩, rfl⟩ := mem_polygonVertices_iff.mp hx
      have hiv' : iv < 7 := hiv; rw [sec2DentedQ_v]
      interval_cases iv <;>
        [exact ⟨4, rfl⟩; exact ⟨5, rfl⟩; exact ⟨6, rfl⟩; exact ⟨7, rfl⟩;
         exact ⟨8, rfl⟩; exact ⟨9, rfl⟩; exact ⟨10, rfl⟩]
  have hP_sub_Q : polygonRegion sec2Chevron ⊆ polygonRelInterior sec2DentedQ := by
    rw [sec2DentedQ_relInterior_eq.1]
    intro z hzP
    constructor
    · have hsub : polygonRegion sec2Chevron ⊆ polygonRegion sec2ChevronHull := by
        rw [← sec2Chevron_convexHull_eq]; exact subset_convexHull ℝ _
      have hHull_in : polygonRegion sec2ChevronHull ⊆ polygonRelInterior sec2DentHull := by
        refine region_subset_relInterior_of_vertices
          sec2ChevronHull_chars.2.2 sec2DentHull_chars.1 fun ⟨jv, hjv⟩ ↦ ?_
        rw [sec2DentHull_chars.1]
        rintro ⟨iv, hiv⟩
        have hjv' : jv < 3 := hjv; have hiv' : iv < 6 := hiv
        rw [sec2ChevronHull_v, sec2DentHull_v, sec2DentHull_rot, cross2D_eq]
        interval_cases jv <;> interval_cases iv <;>
          (simp [sec2ChevronHullCoords, sec2DentHullCoords]; norm_num)
      exact hHull_in (hsub hzP)
    · intro hzD
      have hD_above := triangle_subset_open_wedge sec2DentTri_chars.2.2
        (a := intPt 1 (0, 0)) (b := intPt 1 (9, -3)) (c := intPt 1 (20, 1)) (fun ⟨jv, hjv⟩ ↦ by
          have hjv' : jv < 3 := hjv
          rw [sec2DentTri_v]
          interval_cases jv <;>
            (constructor <;> (rw [cross2D_eq]; simp [sec2DentTriCoords]; norm_num)))
      have hU_edge : ∀ y ∈ polygonRelInterior sec2ChevronHull,
          0 < cross2D (intPt 1 (20, 1)) (intPt 1 (0, 0)) y := by
        intro y hy; rw [sec2ChevronHull_chars.1] at hy; have h1 := hy ⟨1, by decide⟩
        rw [sec2ChevronHull_v, sec2ChevronHull_rot] at h1; exact h1
      rw [sec2Chevron_relInterior_eq.2] at hzP
      exact notMem_closure_sdiff_of_open_wedge (D := sec2ChevronPocket) rfl Subset.rfl
        sec2ChevronPocket_chars.2.1
        (by rw [sec2ChevronPocket_v]; rfl) (by rw [sec2ChevronPocket_v]; rfl)
        (by rw [sec2ChevronPocket_v]; rfl) hU_edge (hD_above hzD).1 (hD_above hzD).2 hzP
  have hdisj_edge : ∀ e : Fin sec2DentedQ.numVertices, e.val ≠ 3 → e.val ≠ 4 →
      Disjoint (sec2DentedQ.toPolygon.edgeSet ℝ e)
        (affineSegment ℝ (intPt 1 (0, 0)) (intPt 1 (20, 1))) := by
    rintro ⟨ev, hev⟩ he3 he4
    have hev' : ev < 7 := hev
    interval_cases ev
    · exact edgeSet_disjoint_affineSegment_of_check (D := 1) (a := (-5, -15)) (b := (25, -14))
        (by norm_num) (by rw [sec2DentedQ_v]; simp [sec2DentedQCoords])
        (by rw [sec2DentedQ_rot]; simp [sec2DentedQCoords]) (by decide)
    · exact edgeSet_disjoint_affineSegment_of_check (D := 1) (a := (25, -14)) (b := (24, 6))
        (by norm_num) (by rw [sec2DentedQ_v]; simp [sec2DentedQCoords])
        (by rw [sec2DentedQ_rot]; simp [sec2DentedQCoords]) (by decide)
    · exact edgeSet_disjoint_affineSegment_of_check (D := 1) (a := (24, 6)) (b := (14, 8))
        (by norm_num) (by rw [sec2DentedQ_v]; simp [sec2DentedQCoords])
        (by rw [sec2DentedQ_rot]; simp [sec2DentedQCoords]) (by decide)
    · exact absurd rfl he3
    · exact absurd rfl he4
    · exact edgeSet_disjoint_affineSegment_of_check (D := 1) (a := (5, 7)) (b := (-4, 5))
        (by norm_num) (by rw [sec2DentedQ_v]; simp [sec2DentedQCoords])
        (by rw [sec2DentedQ_rot]; simp [sec2DentedQCoords]) (by decide)
    · exact edgeSet_disjoint_affineSegment_of_check (D := 1) (a := (-4, 5)) (b := (-5, -15))
        (by norm_num) (by rw [sec2DentedQ_v]; simp [sec2DentedQCoords])
        (by rw [sec2DentedQ_rot]; simp [sec2DentedQCoords]) (by decide)
  have hhit3 : (sec2DentedQ.toPolygon.edgeSet ℝ ⟨3, by decide⟩ ∩
      affineSegment ℝ (intPt 1 (0, 0)) (intPt 1 (20, 1))).Nonempty := by
    refine ⟨⟨680 / 59, 34 / 59⟩, ?_, ?_⟩
    · refine ⟨146 / 177, by norm_num, ?_⟩
      rw [sec2DentedQ_rot, sec2DentedQ_v, AffineMap.lineMap_apply_module]
      apply Complex.ext <;> (simp [sec2DentedQCoords]; norm_num)
    · refine ⟨34 / 59, by norm_num, ?_⟩
      rw [AffineMap.lineMap_apply_module]
      apply Complex.ext
      · simp; norm_num
      · simp
  refine ⟨hgp, hP_sub_Q, sec2Chevron_isPocket, ?_⟩
  rintro ⟨rv, hrv⟩ hr ⟨tv, htv⟩ q₁ hfirst hq1_e hq1_lid hseg_sub
  have hrv' : rv < 7 := hrv
  have htv' : tv < 7 := htv
  have hedge_val : (cyclicEdgeIdx sec2DentedQ.numVertices ⟨rv, hrv⟩ ⟨tv, htv⟩).val = 3 := by
    have hnot_other :
        (cyclicEdgeIdx sec2DentedQ.numVertices ⟨rv, hrv⟩ ⟨tv, htv⟩).val = 3 ∨
        (cyclicEdgeIdx sec2DentedQ.numVertices ⟨rv, hrv⟩ ⟨tv, htv⟩).val = 4 := by
      by_contra hneither
      push Not at hneither
      exact Set.not_disjoint_iff_nonempty_inter.mpr hfirst.1
        (hdisj_edge _ hneither.1 hneither.2)
    rcases hnot_other with h3 | h4
    · exact h3
    · exfalso
      have hmod : (rv + tv) % 7 = 4 := h4
      interval_cases rv
      · rw [sec2DentedQ_v, cross2D_eq] at hr; simp [sec2DentedQCoords] at hr; linarith
      · rw [sec2DentedQ_v, cross2D_eq] at hr; simp [sec2DentedQCoords] at hr; linarith
      · have htv2 : tv = 2 := by omega
        have hstep1 := hfirst.2 ⟨1, by decide⟩ (show (1 : ℕ) < tv by omega)
        have heq1 : cyclicEdgeIdx sec2DentedQ.numVertices ⟨2, hrv⟩ ⟨1, by decide⟩ =
            ⟨3, by decide⟩ := Fin.ext (by change (2 + 1) % 7 = 3; decide)
        rw [heq1] at hstep1
        exact Set.not_disjoint_iff_nonempty_inter.mpr hhit3 hstep1
      · have htv1 : tv = 1 := by omega
        have hstep0 := hfirst.2 ⟨0, by decide⟩ (show (0 : ℕ) < tv by omega)
        have heq0 : cyclicEdgeIdx sec2DentedQ.numVertices ⟨3, hrv⟩ ⟨0, by decide⟩ =
            ⟨3, by decide⟩ := Fin.ext (by change (3 + 0) % 7 = 3; decide)
        rw [heq0] at hstep0
        exact Set.not_disjoint_iff_nonempty_inter.mpr hhit3 hstep0
      · rw [sec2DentedQ_v, cross2D_eq] at hr; simp [sec2DentedQCoords] at hr; linarith
      · have htv6 : tv = 6 := by omega
        have hstep5 := hfirst.2 ⟨5, by decide⟩ (show (5 : ℕ) < tv by omega)
        have heq5 : cyclicEdgeIdx sec2DentedQ.numVertices ⟨5, hrv⟩ ⟨5, by decide⟩ =
            ⟨3, by decide⟩ := Fin.ext (by change (5 + 5) % 7 = 3; decide)
        rw [heq5] at hstep5
        exact Set.not_disjoint_iff_nonempty_inter.mpr hhit3 hstep5
      · have htv5 : tv = 5 := by omega
        have hstep4 := hfirst.2 ⟨4, by decide⟩ (show (4 : ℕ) < tv by omega)
        have heq4 : cyclicEdgeIdx sec2DentedQ.numVertices ⟨6, hrv⟩ ⟨4, by decide⟩ =
            ⟨3, by decide⟩ := Fin.ext (by change (6 + 4) % 7 = 3; decide)
        rw [heq4] at hstep4
        exact Set.not_disjoint_iff_nonempty_inter.mpr hhit3 hstep4
  have hedge_eq3 : cyclicEdgeIdx sec2DentedQ.numVertices ⟨rv, hrv⟩ ⟨tv, htv⟩ = ⟨3, by decide⟩ :=
    Fin.ext hedge_val
  rw [hedge_eq3] at hq1_e
  obtain ⟨u, _, hu_eq⟩ := hq1_e
  obtain ⟨v, _, hv_eq⟩ := hq1_lid
  rw [sec2DentedQ_rot, sec2DentedQ_v] at hu_eq
  have hre_u := congrArg Complex.re hu_eq
  have him_u := congrArg Complex.im hu_eq
  have hre_v := congrArg Complex.re hv_eq
  have him_v := congrArg Complex.im hv_eq
  simp only [AffineMap.lineMap_apply_module, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, sec2DentedQCoords, intPt_re, intPt_im] at hre_u him_u hre_v him_v
  have hq1_eq : q₁ = ⟨680 / 59, 34 / 59⟩ := by
    apply Complex.ext <;> (dsimp; linarith)
  set m : ℂ := ⟨21 / 2, 21 / 40⟩
  have hm_seg : m ∈ affineSegment ℝ (intPt 1 (0, 0)) q₁ := by
    refine ⟨1239 / 1360, by norm_num, ?_⟩
    rw [hq1_eq, AffineMap.lineMap_apply_module]
    apply Complex.ext <;> (simp [m, intPt_re, intPt_im]; norm_num)
  have hm_Q : m ∈ polygonRegion sec2DentedQ := hseg_sub hm_seg
  have hm_dent : m ∈ polygonRelInterior sec2DentTri := by
    rw [sec2DentTri_chars.1]
    rintro ⟨iv, hiv⟩; have hiv' : iv < 3 := hiv
    rw [sec2DentTri_v, sec2DentTri_rot, cross2D_eq]
    interval_cases iv <;> (simp [m, sec2DentTriCoords]; norm_num)
  rw [sec2DentedQ_relInterior_eq.2] at hm_Q
  have hdisj : Disjoint (polygonRelInterior sec2DentTri)
      (polygonRelInterior sec2DentHull \ polygonRegion sec2DentTri) :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ hy2.2 (relInterior_subset_region _ hy1)
  exact notMem_closure_of_open_disjoint (isOpen_relInterior _) hdisj hm_dent hm_Q

end Papers.arxiv_2411_10043
