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

public import Papers.arxiv_2411_10043.JarvisAndBridges

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Papers.arxiv_2411_10043.PolygonRegions

/-!
# Unconditional Non-Vacuity Witnesses for Upstream Subroutines (`arXiv:2411.10043`)

This module provides unconditional joint-hypothesis non-vacuity witnesses under standard Lean
axioms for the upstream algorithms, geometric predicates, and embedded-tree structures proved in
`Papers.arxiv_2411_10043.JarvisAndBridges`.

## Main results

- `jarvis_hypotheses_nonvacuous`: exhibits a general-position `3`-point array satisfying the joint
  hypotheses of `jarvisNext_isClockwiseHullEdge` and `jarvisMachine_executes`.
- `extreme_vertex_hypotheses_nonvacuous`: exhibits a simple triangle, strict extreme vertex, and
  weakly simple container satisfying `IsStrictExtremePoint` and `extreme_vertex_mem_boundary`.
- `bridgeCount_hypotheses_nonvacuous`: exhibits two disjoint simple triangles enclosed in a
  bounding simple `4`-gon with exactly `2` bridges, satisfying the joint hypotheses of
  `not_alternating_four_on_hull_of_disjoint` and `bridgeCount_eq_zero_or_two`.
- `embeddedTree_hypotheses_nonvacuous`: exhibits a `3`-vertex `EmbeddedTree` with `2 ≤ |V|` and
  distinct directed darts, satisfying the hypotheses of `embeddedTree_tourPerm_transitive` and
  `eulerTourMachine_executes`.
-/

public section

namespace Papers.arxiv_2411_10043

open Set

private theorem nat_one_pos : (0 : ℝ) < (1 : ℕ) := by norm_num

/-! ### Non-vacuity witness for Jarvis march and strict extreme vertices -/

private def witTriCoords : Fin 3 → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (3, 1)
  | 2 => (1, 4)

private noncomputable def witTriPoly : PlanarSimplePolygon where
  numVertices := 3
  neZero := inferInstance
  toPolygon := intPolygon 1 witTriCoords
  isSimple := isSimple_of_intPolygonSimpleB nat_one_pos (by decide)

private theorem witTriPoly_apply (i : Fin witTriPoly.numVertices) :
    witTriPoly.toPolygon i = intPt 1 (witTriCoords ⟨i.1, i.isLt⟩) := by
  change (intPolygon 1 witTriCoords) ⟨i.1, i.isLt⟩ = _
  rw [intPolygon_apply]

private theorem witTriCoords_inj :
    Function.Injective (fun i : Fin 3 ↦ intPt 1 (witTriCoords i)) := by
  intro a b h
  have hre : (intPt 1 (witTriCoords a)).re = (intPt 1 (witTriCoords b)).re :=
    congrArg Complex.re h
  rw [intPt_re, intPt_re] at hre
  fin_cases a <;> fin_cases b <;>
    first | rfl | (dsimp only [witTriCoords] at hre; norm_num at hre)

private theorem witTriCoords_gp :
    GeneralPosition (Set.range fun i : Fin 3 ↦ intPt 1 (witTriCoords i)) :=
  generalPosition_of_intGeneralPositionB nat_one_pos (by decide)

private theorem witTriCoords_supported0 :
    IsSupportedVertex (fun i : Fin 3 ↦ intPt 1 (witTriCoords i)) ⟨0, by decide⟩ := by
  rw [isSupportedVertex_iff]
  refine ⟨1, one_ne_zero, fun k ↦ ?_⟩
  rw [star_one, mul_one, Complex.sub_re, intPt_re, intPt_re]
  fin_cases k <;> dsimp only [witTriCoords] <;> norm_num

private theorem witTriPoly_extreme0 :
    IsStrictExtremePoint (polygonVertices witTriPoly.toPolygon) (intPt 1 (0, 0)) := by
  rw [isStrictExtremePoint_iff]
  refine ⟨mem_polygonVertices_iff.mpr ⟨⟨0, by change 0 < 3; decide⟩, ?_⟩,
    -1, by norm_num, fun x hx hne ↦ ?_⟩
  · rw [witTriPoly_apply]; rfl
  · rw [mem_polygonVertices_iff] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [witTriPoly_apply]
    rcases i with ⟨idx, hidx⟩
    have hidx3 : idx < 3 := hidx
    interval_cases idx
    · rw [witTriPoly_apply] at hne; exact absurd rfl hne
    · change (intPt 1 (3, 1) * star (-1 : ℂ)).re < (intPt 1 (0, 0) * star (-1 : ℂ)).re
      rw [star_neg, star_one, mul_neg, mul_one, mul_neg, mul_one, Complex.neg_re, Complex.neg_re,
        intPt_re, intPt_re]
      norm_num
    · change (intPt 1 (1, 4) * star (-1 : ℂ)).re < (intPt 1 (0, 0) * star (-1 : ℂ)).re
      rw [star_neg, star_one, mul_neg, mul_one, mul_neg, mul_one, Complex.neg_re, Complex.neg_re,
        intPt_re, intPt_re]
      norm_num

/-- Joint non-vacuity witness for `jarvisNext_isClockwiseHullEdge` and `jarvisMachine_executes`:
there exist `n ≥ 2`, an injective `pts : Fin n → ℂ` in `GeneralPosition`, and a supported vertex
`cur` such that `jarvisNext` finds the clockwise hull edge and `jarvisMachine` emits all `3`
convex-hull edges. -/
theorem jarvis_hypotheses_nonvacuous :
    ∃ (n : ℕ) (hn : 2 ≤ n) (pts : Fin n → ℂ) (cur : Fin n),
      Function.Injective pts ∧
      GeneralPosition (Set.range pts) ∧
      IsSupportedVertex pts cur ∧
      IsClockwiseHullEdge pts cur (jarvisNext hn pts cur) ∧
      (∃ (out : List (Fin n × Fin n)) (steps : ℕ),
        (jarvisMachine n hn).Executes pts out steps ∧ out.length = 3) := by
  refine ⟨3, by decide, fun i ↦ intPt 1 (witTriCoords i), ⟨0, by decide⟩,
    witTriCoords_inj, witTriCoords_gp, witTriCoords_supported0,
    jarvisNext_isClockwiseHullEdge (by decide) witTriCoords_inj witTriCoords_gp
      witTriCoords_supported0, ?_⟩
  obtain ⟨out, steps, hexec, -, hlen, -, -, -, -, hnodup, hcomp⟩ :=
    jarvisMachine_executes (n := 3) (by decide) witTriCoords_inj witTriCoords_gp
  have h02 : IsClockwiseHullEdge (fun i : Fin 3 ↦ intPt 1 (witTriCoords i))
      ⟨0, by decide⟩ ⟨2, by decide⟩ := by
    rw [isClockwiseHullEdge_iff]
    refine ⟨by decide, fun k ↦ ?_⟩
    fin_cases k <;>
      · dsimp only [witTriCoords]
        rw [cross2D_eq]
        simp only [intPt_re, intPt_im]
        norm_num
  have h21 : IsClockwiseHullEdge (fun i : Fin 3 ↦ intPt 1 (witTriCoords i))
      ⟨2, by decide⟩ ⟨1, by decide⟩ := by
    rw [isClockwiseHullEdge_iff]
    refine ⟨by decide, fun k ↦ ?_⟩
    fin_cases k <;>
      · dsimp only [witTriCoords]
        rw [cross2D_eq]
        simp only [intPt_re, intPt_im]
        norm_num
  have h10 : IsClockwiseHullEdge (fun i : Fin 3 ↦ intPt 1 (witTriCoords i))
      ⟨1, by decide⟩ ⟨0, by decide⟩ := by
    rw [isClockwiseHullEdge_iff]
    refine ⟨by decide, fun k ↦ ?_⟩
    fin_cases k <;>
      · dsimp only [witTriCoords]
        rw [cross2D_eq]
        simp only [intPt_re, intPt_im]
        norm_num
  have hm0 : (⟨0, by decide⟩ : Fin 3) ∈ out.map Prod.fst :=
    List.mem_map.mpr ⟨_, hcomp _ _ h02, rfl⟩
  have hm1 : (⟨1, by decide⟩ : Fin 3) ∈ out.map Prod.fst :=
    List.mem_map.mpr ⟨_, hcomp _ _ h10, rfl⟩
  have hm2 : (⟨2, by decide⟩ : Fin 3) ∈ out.map Prod.fst :=
    List.mem_map.mpr ⟨_, hcomp _ _ h21, rfl⟩
  have hcard : 3 ≤ out.length := by
    let _ := hnodup
    have hsub : (Finset.univ : Finset (Fin 3)) ⊆ (out.map Prod.fst).toFinset := by
      intro x _
      rw [List.mem_toFinset]
      fin_cases x
      · exact hm0
      · exact hm1
      · exact hm2
    have h1 : (Finset.univ : Finset (Fin 3)).card ≤ (out.map Prod.fst).toFinset.card :=
      Finset.card_le_card hsub
    have h2 : (out.map Prod.fst).toFinset.card ≤ (out.map Prod.fst).length :=
      List.toFinset_card_le _
    rw [Finset.card_univ, Fintype.card_fin] at h1
    rw [List.length_map] at h2
    omega
  exact ⟨out, steps, hexec, Nat.le_antisymm hlen hcard⟩

/-- Joint non-vacuity witness for `IsStrictExtremePoint` and `extreme_vertex_mem_boundary`:
exhibits a simple polygon `P`, a strict extreme vertex `v` of `P`, and a weakly simple polygon `R`
satisfying `P ⊆ R ⊆ CH(P)` with `v ∈ R.boundary ℝ`. -/
theorem extreme_vertex_hypotheses_nonvacuous :
    ∃ (P : PlanarSimplePolygon) (v : ℂ) (n : ℕ) (_ : NeZero n) (R : Polygon ℂ n),
      IsStrictExtremePoint (polygonVertices P.toPolygon) v ∧
      IsWeaklySimple R ∧
      polygonRegion P ⊆ weakRegion R ∧
      weakRegion R ⊆ convexHull ℝ (polygonRegion P) ∧
      v ∈ R.boundary ℝ := by
  have hws : IsWeaklySimple witTriPoly.toPolygon :=
    isWeaklySimple_of_isSimple witTriPoly.isSimple
  have hweq : weakRegion witTriPoly.toPolygon = polygonRegion witTriPoly := by
    rw [weakRegion_eq_filledHull_of_isSimple witTriPoly.isSimple, polygonRegion_eq]
  have hPR : polygonRegion witTriPoly ⊆ weakRegion witTriPoly.toPolygon := by
    rw [hweq]
  have hRCH : weakRegion witTriPoly.toPolygon ⊆ convexHull ℝ (polygonRegion witTriPoly) := by
    rw [hweq]; exact subset_convexHull ℝ _
  exact ⟨witTriPoly, intPt 1 (0, 0), witTriPoly.numVertices, witTriPoly.neZero,
    witTriPoly.toPolygon, witTriPoly_extreme0, hws, hPR, hRCH,
    extreme_vertex_mem_boundary witTriPoly_extreme0 hws hPR hRCH⟩

/-! ### Non-vacuity witness for Toussaint's 0-or-2-bridge dichotomy -/

private def witLeftCoords : Fin 3 → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 2)

private def witRightCoords : Fin 3 → ℤ × ℤ
  | 0 => (3, 0)
  | 1 => (4, 0)
  | 2 => (4, 2)

private def witHullCoords : Fin 4 → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (4, 0)
  | 2 => (4, 2)
  | 3 => (0, 2)

private noncomputable def witLeftPoly : PlanarSimplePolygon where
  numVertices := 3
  neZero := inferInstance
  toPolygon := intPolygon 1 witLeftCoords
  isSimple := isSimple_of_intPolygonSimpleB nat_one_pos (by decide)

private noncomputable def witRightPoly : PlanarSimplePolygon where
  numVertices := 3
  neZero := inferInstance
  toPolygon := intPolygon 1 witRightCoords
  isSimple := isSimple_of_intPolygonSimpleB nat_one_pos (by decide)

private noncomputable def witHullPoly : PlanarSimplePolygon where
  numVertices := 4
  neZero := inferInstance
  toPolygon := intPolygon 1 witHullCoords
  isSimple := isSimple_of_intPolygonSimpleB nat_one_pos (by decide)

private theorem witLeftPoly_apply (i : Fin witLeftPoly.numVertices) :
    witLeftPoly.toPolygon i = intPt 1 (witLeftCoords ⟨i.1, i.isLt⟩) := by
  change (intPolygon 1 witLeftCoords) ⟨i.1, i.isLt⟩ = _
  rw [intPolygon_apply]

private theorem witRightPoly_apply (i : Fin witRightPoly.numVertices) :
    witRightPoly.toPolygon i = intPt 1 (witRightCoords ⟨i.1, i.isLt⟩) := by
  change (intPolygon 1 witRightCoords) ⟨i.1, i.isLt⟩ = _
  rw [intPolygon_apply]

private theorem witHullPoly_apply (i : Fin witHullPoly.numVertices) :
    witHullPoly.toPolygon i = intPt 1 (witHullCoords ⟨i.1, i.isLt⟩) := by
  change (intPolygon 1 witHullCoords) ⟨i.1, i.isLt⟩ = _
  rw [intPolygon_apply]

private def witBridgeLabel : Fin 4 → Bool
  | 0 => true
  | 1 => false
  | 2 => false
  | 3 => true

private theorem witLeftPoly_region_eq :
    polygonRegion witLeftPoly =
      {z : ℂ | ∀ i : Fin witLeftPoly.numVertices,
        0 ≤ cross2D (witLeftPoly.toPolygon i)
          (witLeftPoly.toPolygon (finRotate witLeftPoly.numVertices i)) z} := by
  have hccw := ccw_intPolygon_of_check nat_one_pos (v := witLeftCoords) (by decide)
  exact (convexPolygon_relInterior_and_region witLeftPoly (by change 3 ≤ 3; decide) hccw).2.1

private theorem witRightPoly_region_eq :
    polygonRegion witRightPoly =
      {z : ℂ | ∀ i : Fin witRightPoly.numVertices,
        0 ≤ cross2D (witRightPoly.toPolygon i)
          (witRightPoly.toPolygon (finRotate witRightPoly.numVertices i)) z} := by
  have hccw := ccw_intPolygon_of_check nat_one_pos (v := witRightCoords) (by decide)
  exact (convexPolygon_relInterior_and_region witRightPoly (by change 3 ≤ 3; decide) hccw).2.1

private theorem witHullPoly_region_eq :
    polygonRegion witHullPoly =
      {z : ℂ | ∀ i : Fin witHullPoly.numVertices,
        0 ≤ cross2D (witHullPoly.toPolygon i)
          (witHullPoly.toPolygon (finRotate witHullPoly.numVertices i)) z} := by
  have hccw := ccw_intPolygon_of_check nat_one_pos (v := witHullCoords) (by decide)
  exact (convexPolygon_relInterior_and_region witHullPoly (by change 3 ≤ 4; decide) hccw).2.1

private theorem witLeftPoly_bounds {z : ℂ} (hz : z ∈ polygonRegion witLeftPoly) :
    0 ≤ z.re ∧ z.re ≤ 1 ∧ 0 ≤ z.im ∧ z.im ≤ 2 := by
  rw [witLeftPoly_region_eq] at hz
  have h0 := hz ⟨0, by change 0 < 3; decide⟩
  have h1 := hz ⟨1, by change 1 < 3; decide⟩
  have h2 := hz ⟨2, by change 2 < 3; decide⟩
  rw [witLeftPoly_apply, witLeftPoly_apply] at h0 h1 h2
  have hr0 : (finRotate witLeftPoly.numVertices ⟨0, by change 0 < 3; decide⟩).1 = 1 := by
    rw [finRotate_val_of_eq (rfl : witLeftPoly.numVertices = 3)]; decide
  have hr1 : (finRotate witLeftPoly.numVertices ⟨1, by change 1 < 3; decide⟩).1 = 2 := by
    rw [finRotate_val_of_eq (rfl : witLeftPoly.numVertices = 3)]; decide
  have hr2 : (finRotate witLeftPoly.numVertices ⟨2, by change 2 < 3; decide⟩).1 = 0 := by
    rw [finRotate_val_of_eq (rfl : witLeftPoly.numVertices = 3)]; decide
  rw [show (⟨(finRotate witLeftPoly.numVertices ⟨0, by change 0 < 3; decide⟩).1, _⟩ : Fin 3) =
      ⟨1, by decide⟩ from Fin.ext hr0] at h0
  rw [show (⟨(finRotate witLeftPoly.numVertices ⟨1, by change 1 < 3; decide⟩).1, _⟩ : Fin 3) =
      ⟨2, by decide⟩ from Fin.ext hr1] at h1
  rw [show (⟨(finRotate witLeftPoly.numVertices ⟨2, by change 2 < 3; decide⟩).1, _⟩ : Fin 3) =
      ⟨0, by decide⟩ from Fin.ext hr2] at h2
  dsimp only [witLeftCoords] at h0 h1 h2
  rw [cross2D_eq] at h0 h1 h2
  simp only [intPt_re, intPt_im] at h0 h1 h2
  norm_num at h0 h1 h2
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem witRightPoly_bounds {z : ℂ} (hz : z ∈ polygonRegion witRightPoly) :
    3 ≤ z.re ∧ z.re ≤ 4 ∧ 0 ≤ z.im ∧ z.im ≤ 2 := by
  rw [witRightPoly_region_eq] at hz
  have h0 := hz ⟨0, by change 0 < 3; decide⟩
  have h1 := hz ⟨1, by change 1 < 3; decide⟩
  have h2 := hz ⟨2, by change 2 < 3; decide⟩
  rw [witRightPoly_apply, witRightPoly_apply] at h0 h1 h2
  have hr0 : (finRotate witRightPoly.numVertices ⟨0, by change 0 < 3; decide⟩).1 = 1 := by
    rw [finRotate_val_of_eq (rfl : witRightPoly.numVertices = 3)]; decide
  have hr1 : (finRotate witRightPoly.numVertices ⟨1, by change 1 < 3; decide⟩).1 = 2 := by
    rw [finRotate_val_of_eq (rfl : witRightPoly.numVertices = 3)]; decide
  have hr2 : (finRotate witRightPoly.numVertices ⟨2, by change 2 < 3; decide⟩).1 = 0 := by
    rw [finRotate_val_of_eq (rfl : witRightPoly.numVertices = 3)]; decide
  rw [show (⟨(finRotate witRightPoly.numVertices ⟨0, by change 0 < 3; decide⟩).1, _⟩ : Fin 3) =
      ⟨1, by decide⟩ from Fin.ext hr0] at h0
  rw [show (⟨(finRotate witRightPoly.numVertices ⟨1, by change 1 < 3; decide⟩).1, _⟩ : Fin 3) =
      ⟨2, by decide⟩ from Fin.ext hr1] at h1
  rw [show (⟨(finRotate witRightPoly.numVertices ⟨2, by change 2 < 3; decide⟩).1, _⟩ : Fin 3) =
      ⟨0, by decide⟩ from Fin.ext hr2] at h2
  dsimp only [witRightCoords] at h0 h1 h2
  rw [cross2D_eq] at h0 h1 h2
  simp only [intPt_re, intPt_im] at h0 h1 h2
  norm_num at h0 h1 h2
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem mem_witHullPoly_of_box {z : ℂ}
    (hx0 : 0 ≤ z.re) (hx4 : z.re ≤ 4) (hy0 : 0 ≤ z.im) (hy2 : z.im ≤ 2) :
    z ∈ polygonRegion witHullPoly := by
  rw [witHullPoly_region_eq]
  intro i
  rw [witHullPoly_apply, witHullPoly_apply]
  rcases i with ⟨idx, hidx⟩
  have hidx4 : idx < 4 := hidx
  interval_cases idx
  · have hnv : witHullPoly.numVertices = 4 := rfl
    have hr : (finRotate witHullPoly.numVertices ⟨0, hidx⟩).1 = 1 := by
      rw [finRotate_val_of_eq hnv]; dsimp only
    rw [show (⟨(finRotate witHullPoly.numVertices ⟨0, hidx⟩).1, _⟩ : Fin 4) =
        ⟨1, by decide⟩ from Fin.ext hr]
    dsimp only [witHullCoords]; rw [cross2D_eq]; simp only [intPt_re, intPt_im]; norm_num; linarith
  · have hnv : witHullPoly.numVertices = 4 := rfl
    have hr : (finRotate witHullPoly.numVertices ⟨1, hidx⟩).1 = 2 := by
      rw [finRotate_val_of_eq hnv]; dsimp only
    rw [show (⟨(finRotate witHullPoly.numVertices ⟨1, hidx⟩).1, _⟩ : Fin 4) =
        ⟨2, by decide⟩ from Fin.ext hr]
    dsimp only [witHullCoords]; rw [cross2D_eq]; simp only [intPt_re, intPt_im]; norm_num; linarith
  · have hnv : witHullPoly.numVertices = 4 := rfl
    have hr : (finRotate witHullPoly.numVertices ⟨2, hidx⟩).1 = 3 := by
      rw [finRotate_val_of_eq hnv]; dsimp only
    rw [show (⟨(finRotate witHullPoly.numVertices ⟨2, hidx⟩).1, _⟩ : Fin 4) =
        ⟨3, by decide⟩ from Fin.ext hr]
    dsimp only [witHullCoords]; rw [cross2D_eq]; simp only [intPt_re, intPt_im]; norm_num; linarith
  · have hnv : witHullPoly.numVertices = 4 := rfl
    have hr : (finRotate witHullPoly.numVertices ⟨3, hidx⟩).1 = 0 := by
      rw [finRotate_val_of_eq hnv]; dsimp only
    rw [show (⟨(finRotate witHullPoly.numVertices ⟨3, hidx⟩).1, _⟩ : Fin 4) =
        ⟨0, by decide⟩ from Fin.ext hr]
    dsimp only [witHullCoords]; rw [cross2D_eq]; simp only [intPt_re, intPt_im]; norm_num; linarith

/-- Joint non-vacuity witness for `not_alternating_four_on_hull_of_disjoint` and
`bridgeCount_eq_zero_or_two`: exhibits two disjoint simple triangles `P, Q` enclosed in a `4`-gon
`H` whose vertices come from `V(P) ∪ V(Q)`, realizing the `2`-bridge case. -/
theorem bridgeCount_hypotheses_nonvacuous :
    ∃ (P Q H : PlanarSimplePolygon) (label : Fin H.numVertices → Bool),
      Disjoint (polygonRegion P) (polygonRegion Q) ∧
      polygonRegion P ⊆ polygonRegion H ∧
      polygonRegion Q ⊆ polygonRegion H ∧
      (∀ i : Fin H.numVertices,
        (label i = true → ∃ u : Fin P.numVertices, H.toPolygon i = P.toPolygon u) ∧
        (label i = false → ∃ v : Fin Q.numVertices, H.toPolygon i = Q.toPolygon v)) ∧
      (Finset.univ.filter fun i : Fin H.numVertices ↦
        label i ≠ label (finRotate H.numVertices i)).card = 2 := by
  have hdisj : Disjoint (polygonRegion witLeftPoly) (polygonRegion witRightPoly) := by
    rw [Set.disjoint_left]
    intro z hzL hzR
    have hL := witLeftPoly_bounds hzL
    have hR := witRightPoly_bounds hzR
    linarith
  have hPH : polygonRegion witLeftPoly ⊆ polygonRegion witHullPoly := fun z hz ↦ by
    have hb := witLeftPoly_bounds hz
    exact mem_witHullPoly_of_box hb.1 (by linarith) hb.2.2.1 hb.2.2.2
  have hQH : polygonRegion witRightPoly ⊆ polygonRegion witHullPoly := fun z hz ↦ by
    have hb := witRightPoly_bounds hz
    exact mem_witHullPoly_of_box (by linarith) hb.2.1 hb.2.2.1 hb.2.2.2
  let lbl : Fin witHullPoly.numVertices → Bool := fun i ↦ witBridgeLabel ⟨i.1, i.isLt⟩
  have hlabel : ∀ i : Fin witHullPoly.numVertices,
      (lbl i = true →
        ∃ u : Fin witLeftPoly.numVertices, witHullPoly.toPolygon i = witLeftPoly.toPolygon u) ∧
      (lbl i = false →
        ∃ v : Fin witRightPoly.numVertices,
          witHullPoly.toPolygon i = witRightPoly.toPolygon v) := by
    intro i
    rcases i with ⟨idx, hidx⟩
    have hidx4 : idx < 4 := hidx
    interval_cases idx
    · refine ⟨fun _ ↦ ⟨⟨0, by change 0 < 3; decide⟩, ?_⟩, fun h ↦ (by cases h)⟩
      rw [witHullPoly_apply, witLeftPoly_apply]; rfl
    · refine ⟨fun h ↦ (by cases h), fun _ ↦ ⟨⟨1, by change 1 < 3; decide⟩, ?_⟩⟩
      rw [witHullPoly_apply, witRightPoly_apply]; rfl
    · refine ⟨fun h ↦ (by cases h), fun _ ↦ ⟨⟨2, by change 2 < 3; decide⟩, ?_⟩⟩
      rw [witHullPoly_apply, witRightPoly_apply]; rfl
    · refine ⟨fun _ ↦ ⟨⟨2, by change 2 < 3; decide⟩, ?_⟩, fun h ↦ (by cases h)⟩
      rw [witHullPoly_apply, witLeftPoly_apply]; rfl
  have hcard : (Finset.univ.filter fun i : Fin witHullPoly.numVertices ↦
      lbl i ≠ lbl (finRotate witHullPoly.numVertices i)).card = 2 :=
    (by decide : (Finset.univ.filter fun i : Fin 4 ↦
      witBridgeLabel i ≠ witBridgeLabel (finRotate 4 i)).card = 2)
  exact ⟨witLeftPoly, witRightPoly, witHullPoly, lbl, hdisj, hPH, hQH, hlabel, hcard⟩

/-! ### Non-vacuity witness for `EmbeddedTree` and `eulerTourMachine_executes` -/

private def path3Adj (u v : Fin 3) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

private def path3Graph : SimpleGraph (Fin 3) where
  Adj := path3Adj
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [path3Adj]⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all⟩

private instance : DecidableRel path3Graph.Adj := fun u v ↦ by
  change Decidable (path3Adj u v)
  unfold path3Adj
  infer_instance

private theorem path3Graph_isTree : path3Graph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have hreach1 : ∀ w : Fin 3, path3Graph.Reachable 1 w := fun w ↦ by
      fin_cases w
      · exact SimpleGraph.Adj.reachable (by simp [path3Graph, path3Adj])
      · exact SimpleGraph.Reachable.refl 1
      · exact SimpleGraph.Adj.reachable (by simp [path3Graph, path3Adj])
    exact (hreach1 u).symm.trans (hreach1 v)
  · have hedges : path3Graph.edgeSet = {s((0 : Fin 3), 1), s(1, 2)} := by
      ext e
      induction e using Sym2.ind with | _ u v =>
        simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff,
          Sym2.eq_iff]
        change path3Adj u v ↔ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∨
          ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))
        unfold path3Adj
        tauto
    have hcard_edges : Nat.card ↑path3Graph.edgeSet = 2 := by
      rw [Nat.card_coe_set_eq, hedges, Set.ncard_pair (by decide)]
    have hcard_V : Nat.card (Fin 3) = 3 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

private def path3RotFun (v : Fin 3) (x : {u : Fin 3 // path3Graph.Adj v u}) :
    {u : Fin 3 // path3Graph.Adj v u} :=
  if hv1 : v = 1 then
    if x.1 = 0 then ⟨2, by simp [path3Graph, path3Adj, hv1]⟩
    else ⟨0, by simp [path3Graph, path3Adj, hv1]⟩
  else x

private theorem path3RotFun_invol (v : Fin 3) (x : {u : Fin 3 // path3Graph.Adj v u}) :
    path3RotFun v (path3RotFun v x) = x := by
  rcases x with ⟨u, hu⟩
  fin_cases v <;> fin_cases u
  all_goals (try exact absurd hu (by decide))
  all_goals simp [path3RotFun]

private def path3Rot (v : Fin 3) : Equiv.Perm {u : Fin 3 // path3Graph.Adj v u} where
  toFun := path3RotFun v
  invFun := path3RotFun v
  left_inv := path3RotFun_invol v
  right_inv := path3RotFun_invol v

private def path3EmbeddedTree : EmbeddedTree (Fin 3) where
  graph := path3Graph
  isTree := path3Graph_isTree
  rot := path3Rot
  rot_transitive := by
    intro v ⟨x, hx⟩ ⟨y, hy⟩
    fin_cases v <;> fin_cases x <;> fin_cases y <;>
      first
      | exact absurd hx (by decide)
      | exact absurd hy (by decide)
      | exact ⟨0, rfl⟩
      | exact ⟨1, by ext; simp [path3Rot, path3RotFun]⟩

/-- Joint non-vacuity witness for `EmbeddedTree`, `embeddedTree_tourPerm_transitive`, and
`eulerTourMachine_executes`: exhibits a `3`-vertex planar embedded tree (`2 ≤ |V|`) and two
distinct directed darts visited during the `2 * (|V| - 1)`-step Eulerian tour. -/
theorem embeddedTree_hypotheses_nonvacuous :
    ∃ (T : EmbeddedTree (Fin 3)) (d₁ d₂ : GraphDart T.graph),
      2 ≤ Fintype.card (Fin 3) ∧
      d₁ ≠ d₂ ∧
      (∃ out : List (GraphDart T.graph),
        (eulerTourMachine T d₁).Executes () out (2 * (Fintype.card (Fin 3) - 1)) ∧
        d₂ ∈ out) := by
  let d₁ : GraphDart path3EmbeddedTree.graph :=
    ⟨0, 1, by simp [path3EmbeddedTree, path3Graph, path3Adj]⟩
  let d₂ : GraphDart path3EmbeddedTree.graph :=
    ⟨1, 2, by simp [path3EmbeddedTree, path3Graph, path3Adj]⟩
  have hne : d₁ ≠ d₂ := by
    intro h
    have hsrc := congrArg GraphDart.src h
    exact absurd hsrc (by decide)
  obtain ⟨out, hexec, -, hmem, -⟩ := eulerTourMachine_executes path3EmbeddedTree (by decide) d₁
  exact ⟨path3EmbeddedTree, d₁, d₂, by decide, hne, out, hexec, hmem d₂⟩

end Papers.arxiv_2411_10043
