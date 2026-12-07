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

public import CslibFrontier.Computability.GenericRAM.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import PaperLib.Topology.JordanCurve.Enclosure
public import TauCeti.Analysis.Fourier.Winding
public import TauCeti.Geometry.Polygon.Simple

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Reparam
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.UnboundedComponent
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Core Definitions for Constant-Workspace Relative Hulls in the Plane (`arXiv:2411.10043`)

This module defines the planar geometric objects, variational relative hull predicates, and
constant-workspace streaming Real-RAM model used throughout our formalization of Chhabra and
Inkulu, *Constant Workspace Algorithms for Computing Relative Hulls in the Plane*
(`arXiv:2411.10043`, `main.tex`).

## Main definitions

- `PlanarSimplePolygon`: canonical planar simple polygon `TauCeti.SimplePolygon ℝ ℂ`
  (`main.tex:73`), with boundary `polygonBoundary`, enclosed closed region `polygonRegion`,
  relative interior `polygonRelInterior`, exterior `polygonExterior`, and Euclidean perimeter
  `polygonPerimeter`.
- `IsWeaklySimple`, `weakRelInterior`, `weakRegion`: weakly simple polygons via arbitrary
  `ε`-perturbations to simple polygons (`main.tex:74`) and their enclosed regions.
- `cross2D`, `GeneralPosition`, `NoFourCocircular`, `pointLineDist`: 2D orientation determinant,
  paper general position (`main.tex:221, 324, 457`), cocircularity guard, and point-to-line
  Euclidean distance (`main.tex:404`).
- `IsPocket`, `IsAlongside`, `IsBridge`, `IsVisible`, `IsCDTTriangle`: pockets and lids
  (`main.tex:146-147`), alongside polygons (`main.tex:182, 322`), bridges (`main.tex:327`),
  visibility (`main.tex:148-149`), and constrained Delaunay triangles (`main.tex:472-474`).
- `IsRelativeHullInside`, `IsRelativeHullAlongside`, `IsRelativeHullPoints`: the three variational
  minimum-perimeter relative hull specifications (`main.tex:90-91, 217, 323, 456`).
- `ConstantWorkspaceMachine`, `IsReadOnlyGenericRAM`: read-only-input, write-only-stream,
  constant-register (`O(1)` workspace) machine alongside `Cslib.GenericRAM`
  (`main.tex:61, 95, 102`).

## Main results

- `eq_jordanInside_of_frontier_subset`: topological identification of the Jordan interior and
  filled hull of any planar Jordan curve from an explicit open bounded witness set.
- `segment_inter_nonempty_of_mem_jordanInside_of_mem_jordanOutside`: Jordan-segment separation.
- `mem_jordanInside_iff_polyWindingNumber_ne_zero` and `mem_weakRelInterior_of_perturbation`:
  winding-number characterization of `weakRelInterior` and perturbation transfer via Rouché
  stability (`ContinuousMap.windingNumber_eq_of_norm_sub_lt`).
- `readOnlyGenericRAM_runs_mem_preserved`: store-free `Cslib.GenericRAM` programs preserve input
  memory across arbitrary multi-step runs.
-/

public section

namespace Papers.arxiv_2411_10043

open Set

/-! ### Planar orientation, general position, and distance -/

/-- The 2D signed cross product `(b - a) × (c - a)` in the complex plane `ℂ ≃ ℝ²`. It is positive
when `(a, b, c)` is oriented counterclockwise, negative when clockwise, and zero iff collinear. -/
def cross2D (a b c : ℂ) : ℝ :=
  (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)

/-- Coordinate formula for `cross2D`. -/
theorem cross2D_eq (a b c : ℂ) :
    cross2D a b c = (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re) := by
  rfl

/-- Swapping the second and third arguments negates `cross2D`. -/
theorem cross2D_swap (a b c : ℂ) : cross2D a c b = -cross2D a b c := by
  unfold cross2D
  ring

/-- Cyclically permuting the three arguments preserves `cross2D`. -/
theorem cross2D_cycle (a b c : ℂ) : cross2D b c a = cross2D a b c := by
  unfold cross2D
  ring

/-- `cross2D` vanishes whenever two arguments coincide. -/
@[simp]
theorem cross2D_self_left (a b : ℂ) : cross2D a a b = 0 := by
  unfold cross2D
  ring

/-- `cross2D` vanishes when the first and third arguments coincide. -/
@[simp]
theorem cross2D_self_right (a b : ℂ) : cross2D a b a = 0 := by
  unfold cross2D
  ring

/-- `cross2D` vanishes when the second and third arguments coincide. -/
@[simp]
theorem cross2D_self_mid (a b : ℂ) : cross2D a b b = 0 := by
  unfold cross2D
  ring

/-- `cross2D` is affine in its third argument along a line segment. -/
theorem cross2D_lineMap (a b p q : ℂ) (t : ℝ) :
    cross2D a b (AffineMap.lineMap p q t) = (1 - t) * cross2D a b p + t * cross2D a b q := by
  unfold cross2D
  simp only [AffineMap.lineMap_apply_module, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Three points in `ℂ` are collinear over `ℝ` iff their 2D cross product vanishes. -/
theorem cross2D_eq_zero_iff_collinear (a b c : ℂ) :
    cross2D a b c = 0 ↔ Collinear ℝ ({a, b, c} : Set ℂ) := by
  rw [collinear_iff_of_mem (Set.mem_insert a _)]
  constructor
  · intro h
    by_cases hab : b = a
    · refine ⟨c - a, fun p hp ↦ ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hab]⟩
      · exact ⟨1, by simp⟩
    · refine ⟨b - a, fun p hp ↦ ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with hpa | hpb | hpc
      · exact ⟨0, by simp [hpa]⟩
      · exact ⟨1, by simp [hpb]⟩
      · rw [hpc]
        by_cases hre : b.re - a.re ≠ 0
        · refine ⟨(c.re - a.re) / (b.re - a.re), ?_⟩
          apply Complex.ext
          · simp only [vadd_eq_add, Complex.add_re, Complex.real_smul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re]
            field_simp [hre]
            ring
          · simp only [vadd_eq_add, Complex.add_im, Complex.real_smul, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im]
            have hcross : (b.re - a.re) * (c.im - a.im) = (b.im - a.im) * (c.re - a.re) := by
              unfold cross2D at h; linarith
            field_simp [hre]
            linarith
        · push Not at hre
          have him : b.im - a.im ≠ 0 := by
            intro him'
            apply hab
            apply Complex.ext <;> linarith
          refine ⟨(c.im - a.im) / (b.im - a.im), ?_⟩
          apply Complex.ext
          · simp only [vadd_eq_add, Complex.add_re, Complex.real_smul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re]
            have hcross : (b.re - a.re) * (c.im - a.im) = (b.im - a.im) * (c.re - a.re) := by
              unfold cross2D at h; linarith
            rw [hre, zero_mul] at hcross
            have hcre : c.re - a.re = 0 := (mul_eq_zero.mp hcross.symm).resolve_left him
            rw [hre]
            linarith
          · simp only [vadd_eq_add, Complex.add_im, Complex.real_smul, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im]
            field_simp [him]
            ring
  · rintro ⟨v, hv⟩
    obtain ⟨r₁, hr₁⟩ := hv b (by simp)
    obtain ⟨r₂, hr₂⟩ := hv c (by simp)
    have hb_re : b.re - a.re = r₁ * v.re := by
      have := congrArg Complex.re hr₁
      simp only [vadd_eq_add, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im] at this
      linarith
    have hb_im : b.im - a.im = r₁ * v.im := by
      have := congrArg Complex.im hr₁
      simp only [vadd_eq_add, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im] at this
      linarith
    have hc_re : c.re - a.re = r₂ * v.re := by
      have := congrArg Complex.re hr₂
      simp only [vadd_eq_add, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im] at this
      linarith
    have hc_im : c.im - a.im = r₂ * v.im := by
      have := congrArg Complex.im hr₂
      simp only [vadd_eq_add, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im] at this
      linarith
    unfold cross2D
    rw [hb_re, hb_im, hc_re, hc_im]
    ring

/-- The paper's standing **general position** assumption (`main.tex:221, 324, 457`): no two
distinct points in `S` share the same `x`-coordinate or `y`-coordinate, and no three distinct
points in `S` are collinear. -/
def GeneralPosition (S : Set ℂ) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a.re ≠ b.re ∧ a.im ≠ b.im) ∧
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ ({a, b, c} : Set ℂ))

/-- Characterization of `GeneralPosition` in terms of distinct coordinates and non-collinearity. -/
theorem generalPosition_iff {S : Set ℂ} :
    GeneralPosition S ↔
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a.re ≠ b.re ∧ a.im ≠ b.im) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ ({a, b, c} : Set ℂ)) :=
  Iff.rfl

/-- Distinct points in a general-position set have distinct real parts. -/
theorem GeneralPosition.re_ne {S : Set ℂ} (h : GeneralPosition S) {a b : ℂ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : a.re ≠ b.re :=
  (h.1 a ha b hb hab).1

/-- Distinct points in a general-position set have distinct imaginary parts. -/
theorem GeneralPosition.im_ne {S : Set ℂ} (h : GeneralPosition S) {a b : ℂ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : a.im ≠ b.im :=
  (h.1 a ha b hb hab).2

/-- Three pairwise-distinct points in a general-position set are non-collinear. -/
theorem GeneralPosition.not_collinear {S : Set ℂ} (h : GeneralPosition S) {a b c : ℂ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ¬ Collinear ℝ ({a, b, c} : Set ℂ) :=
  h.2 a ha b hb c hc hab hbc hac

/-- Subset monotonicity of `GeneralPosition`. -/
theorem GeneralPosition.mono {S T : Set ℂ} (hT : GeneralPosition T) (hST : S ⊆ T) :
    GeneralPosition S :=
  ⟨fun a ha b hb hab ↦ hT.1 a (hST ha) b (hST hb) hab,
    fun a ha b hb c hc hab hbc hac ↦ hT.2 a (hST ha) b (hST hb) c (hST hc) hab hbc hac⟩

/-- No four pairwise-distinct points of `S` lie on a common Euclidean circle. Note that the paper's
general position (`main.tex:457`) omits this condition, which causes `CDT(P)` non-uniqueness. -/
def NoFourCocircular (S : Set ℂ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ (center : ℂ) (r : ℝ),
      ¬ (dist a center = r ∧ dist b center = r ∧ dist c center = r ∧ dist d center = r)

/-- Euclidean distance from a point `p` to the line passing through `a` and `b` (`main.tex:404`),
valid whenever `a ≠ b`. -/
noncomputable def pointLineDist (p a b : ℂ) : ℝ :=
  |cross2D a b p| / dist a b

/-- `pointLineDist` is always nonnegative. -/
theorem pointLineDist_nonneg (p a b : ℂ) : 0 ≤ pointLineDist p a b := by
  unfold pointLineDist
  positivity

/-- Comparing distances from two points to the same nondegenerate line `ab` reduces to comparing
`|cross2D a b ·|`. -/
theorem pointLineDist_lt_pointLineDist_iff {p q a b : ℂ} (hab : a ≠ b) :
    pointLineDist p a b < pointLineDist q a b ↔ |cross2D a b p| < |cross2D a b q| := by
  unfold pointLineDist
  exact div_lt_div_iff_of_pos_right (dist_pos.mpr hab)

/-! ### Planar simple polygons, Jordan regions, and weakly simple polygons -/

/-- A **planar simple polygon** (`main.tex:73`), represented canonically as
`TauCeti.SimplePolygon ℝ ℂ`. -/
abbrev PlanarSimplePolygon := TauCeti.SimplePolygon ℝ ℂ

/-- The boundary cycle `bd(poly)` of a planar polygon (`main.tex:143`). -/
noncomputable def polygonBoundary {n : ℕ} (poly : Polygon ℂ n) : Set ℂ :=
  poly.boundary ℝ

/-- The closed region bounded by a simple polygon `P` (`main.tex:73`), defined via
`TauCeti.filledHull` of its Jordan boundary curve. -/
noncomputable def polygonRegion (P : PlanarSimplePolygon) : Set ℂ :=
  TauCeti.filledHull (P.toPolygon.boundary ℝ)

/-- The open relative interior `rint(P) = P \ bd(P)` of a simple polygon `P` (`main.tex:144`). -/
noncomputable def polygonRelInterior (P : PlanarSimplePolygon) : Set ℂ :=
  TauCeti.jordanInside (P.toPolygon.boundary ℝ)

/-- The unbounded exterior `ℂ \ P` of a simple polygon `P`. -/
noncomputable def polygonExterior (P : PlanarSimplePolygon) : Set ℂ :=
  TauCeti.jordanOutside (P.toPolygon.boundary ℝ)

/-- The set of vertices of a polygon `poly`. -/
def polygonVertices {n : ℕ} (poly : Polygon ℂ n) : Set ℂ :=
  Set.range poly

/-- The Euclidean perimeter of a polygon `poly : Polygon ℂ n`, i.e. the sum of its edge lengths. -/
noncomputable def polygonPerimeter {n : ℕ} (poly : Polygon ℂ n) : ℝ :=
  ∑ i : Fin n, dist (poly i) (poly (finRotate n i))

/-- Explicit sum formula for `polygonPerimeter`. -/
theorem polygonPerimeter_eq {n : ℕ} (poly : Polygon ℂ n) :
    polygonPerimeter poly = ∑ i : Fin n, dist (poly i) (poly (finRotate n i)) := by
  rfl

/-- Characterization of membership in `polygonVertices`. -/
theorem mem_polygonVertices_iff {n : ℕ} {poly : Polygon ℂ n} {x : ℂ} :
    x ∈ polygonVertices poly ↔ ∃ i : Fin n, poly i = x := by
  rfl

/-- `polygonRegion` equals `TauCeti.filledHull` of the boundary. -/
theorem polygonRegion_eq (P : PlanarSimplePolygon) :
    polygonRegion P = TauCeti.filledHull (P.toPolygon.boundary ℝ) := by
  rfl

/-- `polygonRelInterior` equals `TauCeti.jordanInside` of the boundary. -/
theorem polygonRelInterior_eq (P : PlanarSimplePolygon) :
    polygonRelInterior P = TauCeti.jordanInside (P.toPolygon.boundary ℝ) := by
  rfl

/-- `polygonExterior` equals `TauCeti.jordanOutside` of the boundary. -/
theorem polygonExterior_eq (P : PlanarSimplePolygon) :
    polygonExterior P = TauCeti.jordanOutside (P.toPolygon.boundary ℝ) := by
  rfl

/-- `polygonBoundary` equals `poly.boundary ℝ`. -/
theorem polygonBoundary_eq {n : ℕ} (poly : Polygon ℂ n) :
    polygonBoundary poly = poly.boundary ℝ := by
  rfl

/-- The boundary of any planar simple polygon is a Jordan curve. -/
theorem isJordanCurve_boundary (P : PlanarSimplePolygon) :
    TauCeti.IsJordanCurve (P.toPolygon.boundary ℝ) :=
  P.isSimple.isJordanCurve_boundary

/-- The boundary of a simple polygon is a subset of its closed region. -/
theorem boundary_subset_region (P : PlanarSimplePolygon) :
    P.toPolygon.boundary ℝ ⊆ polygonRegion P :=
  TauCeti.subset_filledHull

/-- The relative interior of a simple polygon is a subset of its closed region. -/
theorem relInterior_subset_region (P : PlanarSimplePolygon) :
    polygonRelInterior P ⊆ polygonRegion P :=
  TauCeti.jordanInside_subset_filledHull _

/-- The closed region of a simple polygon is the union of its relative interior and boundary. -/
theorem relInterior_union_boundary (P : PlanarSimplePolygon) :
    polygonRelInterior P ∪ P.toPolygon.boundary ℝ = polygonRegion P :=
  TauCeti.jordanInside_union_self _

/-- The relative interior and boundary of a simple polygon are disjoint. -/
theorem disjoint_relInterior_boundary (P : PlanarSimplePolygon) :
    Disjoint (polygonRelInterior P) (P.toPolygon.boundary ℝ) :=
  TauCeti.disjoint_jordanInside_self _

/-- The relative interior of a simple polygon is open. -/
theorem isOpen_relInterior (P : PlanarSimplePolygon) : IsOpen (polygonRelInterior P) :=
  (isJordanCurve_boundary P).isOpen_jordanInside

/-- The relative interior of a simple polygon is connected. -/
theorem isConnected_relInterior (P : PlanarSimplePolygon) : IsConnected (polygonRelInterior P) :=
  (isJordanCurve_boundary P).isConnected_jordanInside

/-- The closed region of a simple polygon is compact. -/
theorem isCompact_region (P : PlanarSimplePolygon) : IsCompact (polygonRegion P) :=
  (isJordanCurve_boundary P).isCompact_filledHull

/-- The closed region of a simple polygon is closed. -/
theorem isClosed_region (P : PlanarSimplePolygon) : IsClosed (polygonRegion P) :=
  (isCompact_region P).isClosed

/-- Every vertex of a simple polygon belongs to its closed region. -/
theorem vertex_mem_region (P : PlanarSimplePolygon) (i : Fin P.numVertices) :
    P.toPolygon i ∈ polygonRegion P :=
  boundary_subset_region P (P.toPolygon.apply_mem_boundary ℝ i)

/-- The closed region of a simple polygon is contained in the convex hull of its vertices. -/
theorem region_subset_convexHull_vertices (P : PlanarSimplePolygon) :
    polygonRegion P ⊆ convexHull ℝ (polygonVertices P.toPolygon) := by
  have hbd : P.toPolygon.boundary ℝ ⊆ convexHull ℝ (polygonVertices P.toPolygon) := by
    intro x hx
    obtain ⟨i, t, ht, rfl⟩ := P.toPolygon.mem_boundary_iff.mp hx
    have hseg : P.toPolygon.edgePath ℝ i t ∈
        segment ℝ (P.toPolygon i) (P.toPolygon (finRotate P.numVertices i)) := by
      rw [← affineSegment_eq_segment]
      exact ⟨t, ht, rfl⟩
    exact (convex_convexHull ℝ (polygonVertices P.toPolygon)).segment_subset
      (subset_convexHull ℝ _ ⟨i, rfl⟩)
      (subset_convexHull ℝ _ ⟨finRotate P.numVertices i, rfl⟩) hseg
  have hne : (P.toPolygon.boundary ℝ).Nonempty :=
    ⟨P.toPolygon ⟨0, Nat.pos_of_neZero P.numVertices⟩, P.toPolygon.apply_mem_boundary ℝ _⟩
  have hcomp : IsCompact (convexHull ℝ (polygonVertices P.toPolygon)) :=
    (Set.finite_range P.toPolygon).isCompact.convexHull (𝕜 := ℝ)
  have hcl : closedConvexHull ℝ (P.toPolygon.boundary ℝ) ⊆
      convexHull ℝ (polygonVertices P.toPolygon) := by
    rw [closedConvexHull_eq_closure_convexHull]
    exact hcomp.isClosed.closure_subset_iff.mpr
      (convexHull_min hbd (convex_convexHull ℝ _))
  exact (TauCeti.filledHull_subset_closedConvexHull hne).trans hcl

/-- The convex hull of a simple polygon equals the convex hull of its vertices (`main.tex:141`). -/
theorem convexHull_region_eq_vertices (P : PlanarSimplePolygon) :
    convexHull ℝ (polygonRegion P) = convexHull ℝ (polygonVertices P.toPolygon) := by
  apply Subset.antisymm
  · exact convexHull_min (region_subset_convexHull_vertices P) (convex_convexHull ℝ _)
  · refine convexHull_mono ?_
    rintro x ⟨i, rfl⟩
    exact vertex_mem_region P i

/-- **Jordan-interior identification theorem:** if `C` is a planar Jordan curve and `U` is a
nonempty open bounded set disjoint from `C` with `frontier U ⊆ C`, then `U` equals the Jordan
interior `TauCeti.jordanInside C` and `closure U` equals `TauCeti.filledHull C`. -/
theorem eq_jordanInside_of_frontier_subset {C U : Set ℂ}
    (hC : TauCeti.IsJordanCurve C) (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUne : U.Nonempty) (hdisj : Disjoint U C) (hfr : frontier U ⊆ C) :
    U = TauCeti.jordanInside C ∧ closure U = TauCeti.filledHull C := by
  have hUsub : U ⊆ TauCeti.jordanInside C := by
    intro z hz
    rw [TauCeti.mem_jordanInside_iff]
    exact ⟨TauCeti.subset_filledHull_of_frontier_subset hUb hfr hz,
      Set.disjoint_left.mp hdisj hz⟩
  have hsub_union : TauCeti.jordanInside C ⊆ U ∪ (closure U)ᶜ := by
    intro z hz
    by_cases hcl : z ∈ closure U
    · left
      by_contra hnotU
      have hzfr : z ∈ frontier U := ⟨hcl, by rwa [hUo.interior_eq]⟩
      exact (TauCeti.mem_jordanInside_iff.mp hz).2 (hfr hzfr)
    · exact Or.inr hcl
  have hdisj_open : Disjoint U (closure U)ᶜ :=
    Set.disjoint_compl_right_iff_subset.mpr subset_closure
  have hconn := hC.isConnected_jordanInside.isPreconnected
  have hneU : (TauCeti.jordanInside C ∩ U).Nonempty := by
    obtain ⟨z, hz⟩ := hUne
    exact ⟨z, hUsub hz, hz⟩
  have hJsub : TauCeti.jordanInside C ⊆ U := by
    rcases hconn.subset_or_subset hUo isClosed_closure.isOpen_compl hdisj_open hsub_union with
      h | h
    · exact h
    · exfalso
      obtain ⟨z, hzJ, hzU⟩ := hneU
      exact Set.disjoint_left.mp hdisj_open hzU (h hzJ)
  have hUeq : U = TauCeti.jordanInside C := Subset.antisymm hUsub hJsub
  refine ⟨hUeq, ?_⟩
  rw [hUeq, TauCeti.jordanInside_def, hC.closure_filledHull_sdiff]

/-- **Jordan-segment separation:** any line segment connecting a point in `jordanInside C` to a
point in `jordanOutside C` must intersect the Jordan curve `C`. -/
theorem segment_inter_nonempty_of_mem_jordanInside_of_mem_jordanOutside
    {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) {a b : ℂ}
    (ha : a ∈ TauCeti.jordanInside C) (hb : b ∈ TauCeti.jordanOutside C) :
    (affineSegment ℝ a b ∩ C).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hdisj : Disjoint (affineSegment ℝ a b) C := Set.disjoint_iff_inter_eq_empty.mpr h
  have hpre : IsPreconnected (affineSegment ℝ a b) := by
    rw [affineSegment_eq_segment]
    exact (convex_segment a b).isPreconnected
  rcases hC.subset_jordanInside_or_jordanOutside hpre hdisj with hin | hout
  · exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside C)
      (hin (right_mem_affineSegment ℝ a b)) hb
  · exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside C)
      ha (hout (left_mem_affineSegment ℝ a b))

/-- A point outside a bounded set `K` that can escape via an affine ray disjoint from `K` lies in
`TauCeti.jordanOutside K`. -/
theorem mem_jordanOutside_of_ray_disjoint {K : Set ℂ} {z v : ℂ} (hv : v ≠ 0)
    (hray : ∀ t : ℝ, 0 ≤ t → z + (t : ℂ) * v ∉ K) : z ∈ TauCeti.jordanOutside K := by
  rw [TauCeti.mem_jordanOutside_iff, TauCeti.mem_filledHull_iff]
  have hray_sub : (fun t : ℝ ↦ z + (t : ℂ) * v) '' Ici 0 ⊆ connectedComponentIn Kᶜ z := by
    have hconn : IsPreconnected ((fun t : ℝ ↦ z + (t : ℂ) * v) '' Ici 0) :=
      isPreconnected_Ici.image _ (by fun_prop)
    have hmem : z ∈ (fun t : ℝ ↦ z + (t : ℂ) * v) '' Ici 0 := ⟨0, le_rfl, by simp⟩
    have hcompl : (fun t : ℝ ↦ z + (t : ℂ) * v) '' Ici 0 ⊆ Kᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      exact hray t ht
    exact hconn.subset_connectedComponentIn hmem hcompl
  intro hbd
  have hray_bd : Bornology.IsBounded ((fun t : ℝ ↦ z + (t : ℂ) * v) '' Ici 0) :=
    hbd.subset hray_sub
  rw [Metric.isBounded_iff_subset_closedBall z] at hray_bd
  obtain ⟨R, hR⟩ := hray_bd
  set t : ℝ := (max R 0 + 1) / ‖v‖
  have ht0 : 0 ≤ t := by positivity
  have hmem : z + (t : ℂ) * v ∈ Metric.closedBall z R := hR ⟨t, ht0, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg ht0] at hmem
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hcalc : t * ‖v‖ = max R 0 + 1 := div_mul_cancel₀ _ (ne_of_gt hvpos)
  linarith [le_max_left R 0]

/-! ### Winding-number characterization and weakly simple polygons -/

/-- The shifted circle map `AddCircle n → ℂ` for a polygon `poly` around a base point `z`. -/
noncomputable def polyShiftedCircle {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (z : ℂ) :
    C(AddCircle (n : ℝ), ℂ) :=
  ⟨fun x ↦ poly.boundaryParamCircle x - z, poly.continuous_boundaryParamCircle.sub continuous_const⟩

/-- Evaluation formula for `polyShiftedCircle`. -/
@[simp]
theorem polyShiftedCircle_apply {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (z : ℂ)
    (x : AddCircle (n : ℝ)) :
    polyShiftedCircle poly z x = poly.boundaryParamCircle x - z := by
  unfold polyShiftedCircle; rfl

/-- The shifted circle map vanishes nowhere when `z ∉ poly.boundary ℝ`. -/
theorem polyShiftedCircle_ne_zero {n : ℕ} [NeZero n] (poly : Polygon ℂ n) {z : ℂ}
    (hz : z ∉ poly.boundary ℝ) (x : AddCircle (n : ℝ)) : polyShiftedCircle poly z x ≠ 0 := by
  intro h
  apply hz
  have hx : poly.boundaryParamCircle x = z := sub_eq_zero.mp h
  rw [← hx, ← poly.range_boundaryParamCircle]
  exact ⟨x, rfl⟩

/-- The topological winding number (`ℤ`) of a planar polygon around a point `z ∉ poly.boundary ℝ`,
defined directly via `TauCeti.Analysis.Fourier.Winding` (`ContinuousMap.windingNumber`). -/
noncomputable def polyWindingNumber {n : ℕ} [NeZero n] (poly : Polygon ℂ n) {z : ℂ}
    (hz : z ∉ poly.boundary ℝ) : ℤ :=
  have : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr (Nat.pos_of_neZero n)⟩
  (polyShiftedCircle poly z).windingNumber (polyShiftedCircle_ne_zero poly hz)

/-- Unfolding formula for `polyWindingNumber`. -/
theorem polyWindingNumber_eq {n : ℕ} [NeZero n] (poly : Polygon ℂ n) {z : ℂ}
    (hz : z ∉ poly.boundary ℝ) :
    have : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr (Nat.pos_of_neZero n)⟩
    polyWindingNumber poly hz =
      (polyShiftedCircle poly z).windingNumber (polyShiftedCircle_ne_zero poly hz) := by
  unfold polyWindingNumber; rfl

/-- Pointwise bound on `boundaryParamCircle` distance from vertex perturbation bounds. -/
theorem dist_boundaryParamCircle_le {n : ℕ} [NeZero n] {p q : Polygon ℂ n} {ε : ℝ}
    (h : ∀ i : Fin n, dist (q i) (p i) ≤ ε) (x : AddCircle (n : ℝ)) :
    dist (q.boundaryParamCircle x) (p.boundaryParamCircle x) ≤ ε := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [Polygon.boundaryParamCircle_coe, Polygon.boundaryParamCircle_coe,
    Polygon.boundaryParam_eq_edgePath_edgeIndexAt, Polygon.boundaryParam_eq_edgePath_edgeIndexAt]
  set i := Polygon.edgeIndexAt n t
  set s := Int.fract t
  have hs0 : 0 ≤ s := Int.fract_nonneg t
  have hs1 : s ≤ 1 := le_of_lt (Int.fract_lt_one t)
  simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, dist_eq_norm]
  have hsub : ((1 - s) • q i + s • q (finRotate n i)) -
      ((1 - s) • p i + s • p (finRotate n i)) =
      (1 - s) • (q i - p i) + s • (q (finRotate n i) - p (finRotate n i)) := by
    module
  rw [hsub]
  calc
    ‖(1 - s) • (q i - p i) + s • (q (finRotate n i) - p (finRotate n i))‖
      ≤ ‖(1 - s) • (q i - p i)‖ + ‖s • (q (finRotate n i) - p (finRotate n i))‖ :=
        norm_add_le _ _
    _ = (1 - s) * dist (q i) (p i) + s * dist (q (finRotate n i)) (p (finRotate n i)) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0,
          dist_eq_norm, dist_eq_norm]
    _ ≤ (1 - s) * ε + s * ε := by
        have h1 := mul_le_mul_of_nonneg_left (h i) (by linarith : 0 ≤ 1 - s)
        have h2 := mul_le_mul_of_nonneg_left (h (finRotate n i)) hs0
        linarith
    _ = ε := by ring

/-- Winding numbers agree under any vertex perturbation strictly smaller than the distance from `z`
to the polygon boundary. -/
theorem polyWindingNumber_eq_of_perturbation {n : ℕ} [NeZero n] {p q : Polygon ℂ n} {z : ℂ}
    (hp : z ∉ p.boundary ℝ) {ε : ℝ}
    (hε : ∀ x ∈ p.boundary ℝ, ε < dist x z)
    (hpq : ∀ i : Fin n, dist (q i) (p i) ≤ ε) :
    ∃ hq : z ∉ q.boundary ℝ, polyWindingNumber p hp = polyWindingNumber q hq := by
  have hlt : ∀ x : AddCircle (n : ℝ),
      ‖polyShiftedCircle q z x - polyShiftedCircle p z x‖ < ‖polyShiftedCircle p z x‖ := by
    intro x
    have hsub : polyShiftedCircle q z x - polyShiftedCircle p z x =
        q.boundaryParamCircle x - p.boundaryParamCircle x := by
      simp [polyShiftedCircle]
    rw [hsub, ← dist_eq_norm]
    have h1 := dist_boundaryParamCircle_le hpq x
    have hmem : p.boundaryParamCircle x ∈ p.boundary ℝ := by
      rw [← p.range_boundaryParamCircle]; exact ⟨x, rfl⟩
    have h2 : ε < dist (p.boundaryParamCircle x) z := hε _ hmem
    have h3 : ‖polyShiftedCircle p z x‖ = dist (p.boundaryParamCircle x) z := by
      simp [polyShiftedCircle, dist_eq_norm]
    linarith
  have hq : z ∉ q.boundary ℝ := by
    intro hmem
    rw [← q.range_boundaryParamCircle] at hmem
    obtain ⟨x, hx⟩ := hmem
    have hlt' := hlt x
    have hzero : polyShiftedCircle q z x = 0 := by simp [polyShiftedCircle, hx]
    rw [hzero, zero_sub, norm_neg] at hlt'
    exact lt_irrefl _ hlt'
  refine ⟨hq, ?_⟩
  unfold polyWindingNumber
  have : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr (Nat.pos_of_neZero n)⟩
  exact (ContinuousMap.windingNumber_eq_of_norm_sub_lt (polyShiftedCircle_ne_zero p hp) hlt
    (polyShiftedCircle_ne_zero q hq)).symm

/-- Every planar polygon's boundary parametrization is piecewise `C¹` on `[0, n]`. -/
private theorem isPiecewiseC1On_boundaryParam {n : ℕ} [NeZero n] (poly : Polygon ℂ n) :
    TauCeti.IsPiecewiseC1On poly.boundaryParam 0 (n : ℝ) := by
  have hstep : ∀ k < n, TauCeti.IsPiecewiseC1On poly.boundaryParam (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have haff : ContDiffOn ℝ 1
        (fun t : ℝ ↦ poly.edgePath ℝ ⟨k, hk⟩ (t - (k : ℝ)))
        (uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      have hcd : ContDiff ℝ 1 (fun t : ℝ ↦
          (1 - (t - (k : ℝ))) • poly ⟨k, hk⟩ +
          (t - (k : ℝ)) • poly (finRotate n ⟨k, hk⟩)) := by
        fun_prop
      exact hcd.contDiffOn.congr fun t _ ↦ by
        simp [Polygon.edgePath, AffineMap.lineMap_apply_module]
    refine (TauCeti.IsPiecewiseC1On.of_contDiffOn haff).congr fun t ht ↦ ?_
    rw [uIcc_of_le hle] at ht
    have hts : t - (k : ℝ) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · linarith [ht.1]
      · have h2 := ht.2
        push_cast at h2
        linarith
    have hadd : ((⟨k, hk⟩ : Fin n) : ℕ) + (t - (k : ℝ)) = t := by simp
    have hbp := poly.boundaryParam_natCast_add ⟨k, hk⟩ hts
    rwa [hadd] at hbp
  have hiter := TauCeti.IsPiecewiseC1On.trans_iterate (t := fun k : ℕ ↦ (k : ℝ)) hstep
  simpa using hiter

/-- Shifting a piecewise `C¹` curve by a constant `-z` equals evaluating the original winding
number at `z`. -/
private theorem windingNumber_sub_zero {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (havoid : ∀ t ∈ uIcc a b, γ t ≠ z) :
    TauCeti.Contour.windingNumber (fun t ↦ γ t - z) a b 0 =
      TauCeti.Contour.windingNumber γ a b z := by
  have hsub : TauCeti.IsPiecewiseC1On (fun t ↦ γ t - z) a b :=
    hγ.sub (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const)
  have havoid' : ∀ t ∈ uIcc a b, γ t - z ≠ 0 := fun t ht ↦ sub_ne_zero.mpr (havoid t ht)
  have hint₁ := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ.continuousOn havoid
    hγ.intervalIntegrable_deriv
  have hint₂ := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hsub.continuousOn havoid'
    hsub.intervalIntegrable_deriv
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hsub.continuousOn havoid' hint₂,
    TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγ.continuousOn havoid hint₁]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [sub_zero, deriv_sub_const]

/-- For any simple polygon `q` and any point `z ∉ q.boundary ℝ`, `z` lies in the Jordan interior
of `q` if and only if the topological winding number of `q` around `z` is nonzero. -/
theorem mem_jordanInside_iff_polyWindingNumber_ne_zero {n : ℕ} [NeZero n]
    {q : Polygon ℂ n} (hq : q.IsSimple ℝ) {z : ℂ} (hz : z ∉ q.boundary ℝ) :
    z ∈ TauCeti.jordanInside (q.boundary ℝ) ↔ polyWindingNumber q hz ≠ 0 := by
  have : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr (Nat.pos_of_neZero n)⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  have hpw : TauCeti.IsPiecewiseC1On q.boundaryParam 0 (n : ℝ) := isPiecewiseC1On_boundaryParam q
  have hAC : AbsolutelyContinuousOnInterval q.boundaryParam 0 (n : ℝ) :=
    hpw.absolutelyContinuousOnInterval
  have hclosed : q.boundaryParam 0 = q.boundaryParam (n : ℝ) := by
    have hp := q.periodic_boundaryParam 0
    simpa using hp.symm
  have hinj : InjOn q.boundaryParam (Ico 0 (n : ℝ)) := hq.injOn_boundaryParam
  have himg : q.boundaryParam '' uIcc 0 (n : ℝ) = q.boundary ℝ := by
    rw [uIcc_of_le (le_of_lt hn_pos), ← q.range_boundaryParam]
    refine Subset.antisymm (image_subset_range _ _) ?_
    rintro x ⟨t, rfl⟩
    obtain ⟨s, hs, hst⟩ := q.periodic_boundaryParam.exists_mem_Ico₀ hn_pos t
    exact ⟨s, Ico_subset_Icc_self hs, hst.symm⟩
  have hcomp_pw : TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ q.boundaryParam (t * (n : ℝ))) 0 1 := by
    have hstep : ∀ k < n, TauCeti.IsPiecewiseC1On
        (fun t : ℝ ↦ q.boundaryParam (t * (n : ℝ)))
        ((k : ℝ) / (n : ℝ)) (((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      intro k hk
      have hle : (k : ℝ) / (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
        push_cast; linarith
      have haff : ContDiffOn ℝ 1
          (fun t : ℝ ↦ q.edgePath ℝ ⟨k, hk⟩ (t * (n : ℝ) - (k : ℝ)))
          (uIcc ((k : ℝ) / (n : ℝ)) (((k + 1 : ℕ) : ℝ) / (n : ℝ))) := by
        have hcd : ContDiff ℝ 1 (fun t : ℝ ↦
            (1 - (t * (n : ℝ) - (k : ℝ))) • q ⟨k, hk⟩ +
            (t * (n : ℝ) - (k : ℝ)) • q (finRotate n ⟨k, hk⟩)) := by fun_prop
        exact hcd.contDiffOn.congr fun t _ ↦ by
          simp [Polygon.edgePath, AffineMap.lineMap_apply_module]
      refine (TauCeti.IsPiecewiseC1On.of_contDiffOn haff).congr fun t ht ↦ ?_
      rw [uIcc_of_le hle] at ht
      have hts : t * (n : ℝ) - (k : ℝ) ∈ Icc (0 : ℝ) 1 := by
        constructor
        · have h1 := (div_le_iff₀ hn_pos).mp ht.1; linarith
        · have h2 := (le_div_iff₀ hn_pos).mp ht.2; push_cast at h2; linarith
      have hadd : ((⟨k, hk⟩ : Fin n) : ℕ) + (t * (n : ℝ) - (k : ℝ)) = t * (n : ℝ) := by simp
      have hbp := q.boundaryParam_natCast_add ⟨k, hk⟩ hts
      rwa [hadd] at hbp
    have hiter := TauCeti.IsPiecewiseC1On.trans_iterate
      (t := fun k : ℕ ↦ (k : ℝ) / (n : ℝ)) hstep
    simpa [div_self (ne_of_gt hn_pos)] using hiter
  have hrescaled_pw : TauCeti.IsPiecewiseC1On
      (fun t : ℝ ↦ polyShiftedCircle q z (((t * (n : ℝ) : ℝ) : AddCircle (n : ℝ)))) 0 1 := by
    have hsub : TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ q.boundaryParam (t * (n : ℝ)) - z) 0 1 :=
      hcomp_pw.sub (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const)
    exact hsub.congr fun t _ ↦ by simp [polyShiftedCircle, Polygon.boundaryParamCircle_coe]
  have havoid_comp : ∀ t ∈ uIcc (0 : ℝ) 1, q.boundaryParam (t * (n : ℝ)) ≠ z := by
    intro t _ htz
    apply hz
    rw [← htz]
    exact q.boundaryParam_mem_boundary _
  have hwind_eq : (polyWindingNumber q hz : ℂ) =
      TauCeti.Contour.windingNumber q.boundaryParam 0 (n : ℝ) z := by
    have h1 := ContinuousMap.coe_windingNumber_eq_contour_windingNumber
      (polyShiftedCircle q z) (polyShiftedCircle_ne_zero q hz) hrescaled_pw
    have h2 : TauCeti.Contour.windingNumber
        (fun t : ℝ ↦ polyShiftedCircle q z (((t * (n : ℝ) : ℝ) : AddCircle (n : ℝ)))) 0 1 0 =
        TauCeti.Contour.windingNumber
          (fun t : ℝ ↦ q.boundaryParam (t * (n : ℝ)) - z) 0 1 0 := by
      congr 1
      ext t
      simp [polyShiftedCircle, Polygon.boundaryParamCircle_coe]
    have h3 : TauCeti.Contour.windingNumber
        (fun t : ℝ ↦ q.boundaryParam (t * (n : ℝ)) - z) 0 1 0 =
        TauCeti.Contour.windingNumber (fun t : ℝ ↦ q.boundaryParam (t * (n : ℝ))) 0 1 z :=
      windingNumber_sub_zero hcomp_pw havoid_comp
    have h4 : TauCeti.Contour.windingNumber (fun t : ℝ ↦ q.boundaryParam (t * (n : ℝ))) 0 1 z =
        TauCeti.Contour.windingNumber q.boundaryParam 0 (n : ℝ) z := by
      have hlm : (fun t : ℝ ↦ q.boundaryParam (t * (n : ℝ))) =
          q.boundaryParam ∘ AffineMap.lineMap 0 (n : ℝ) := by
        ext t
        simp [AffineMap.lineMap_apply_module]
      rw [hlm]
      exact hAC.windingNumber_comp_lineMap (by rwa [himg])
    unfold polyWindingNumber
    rw [h1, h2, h3, h4]
  constructor
  · intro hin
    have hjs := hAC.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hn_pos hclosed hinj
      (by rwa [himg, ← TauCeti.jordanInside_def])
    have hne := hAC.jordanSign_ne_zero hn_pos hclosed hinj
    intro h0
    rw [h0, Int.cast_zero] at hwind_eq
    rw [← hwind_eq] at hjs
    exact hne (Int.cast_eq_zero.mp hjs.symm)
  · intro hne
    by_contra hout
    have hnotfh : z ∉ TauCeti.filledHull (q.boundary ℝ) := by
      intro hfh
      exact hout (TauCeti.mem_jordanInside_iff.mpr ⟨hfh, hz⟩)
    have hzero := hAC.windingNumber_eq_zero_of_notMem_filledHull hclosed (by rwa [himg])
    rw [hzero] at hwind_eq
    exact hne (Int.cast_eq_zero.mp hwind_eq)

/-- A polygon `poly : Polygon ℂ n` is **weakly simple** (`main.tex:74`) iff it has at least three
sides (`3 ≤ n`) and for every `ε > 0` there is a simple polygon `q : Polygon ℂ n` whose vertices
are each within distance `ε` of the corresponding vertices of `poly`. -/
def IsWeaklySimple {n : ℕ} (poly : Polygon ℂ n) : Prop :=
  3 ≤ n ∧ ∀ ε : ℝ, 0 < ε →
    ∃ q : Polygon ℂ n, q.IsSimple ℝ ∧ ∀ i : Fin n, dist (q i) (poly i) ≤ ε

/-- Every simple polygon with at least one vertex is weakly simple. -/
theorem isWeaklySimple_of_isSimple {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (h : poly.IsSimple ℝ) : IsWeaklySimple poly :=
  ⟨h.three_le, fun _ hε ↦ ⟨poly, h, fun i ↦ by simp [le_of_lt hε]⟩⟩

/-- The **weak relative interior** `rint(poly)` of a polygon (`main.tex:144-145`): the points off
`bd(poly)` that lie in the Jordan interior of every sufficiently close simple perturbation of
`poly`. -/
noncomputable def weakRelInterior {n : ℕ} (poly : Polygon ℂ n) : Set ℂ :=
  {z | z ∉ poly.boundary ℝ ∧
    ∃ δ > 0, ∀ q : Polygon ℂ n, q.IsSimple ℝ →
      (∀ i : Fin n, dist (q i) (poly i) ≤ δ) → z ∈ TauCeti.jordanInside (q.boundary ℝ)}

/-- The **closed region** enclosed by a weakly simple polygon: the union of its boundary and its
weak relative interior. -/
noncomputable def weakRegion {n : ℕ} (poly : Polygon ℂ n) : Set ℂ :=
  poly.boundary ℝ ∪ weakRelInterior poly

/-- Characterization of `IsWeaklySimple`. -/
theorem isWeaklySimple_iff {n : ℕ} {poly : Polygon ℂ n} :
    IsWeaklySimple poly ↔
      3 ≤ n ∧ ∀ ε : ℝ, 0 < ε →
        ∃ q : Polygon ℂ n, q.IsSimple ℝ ∧ ∀ i : Fin n, dist (q i) (poly i) ≤ ε :=
  Iff.rfl

/-- Characterization of membership in `weakRelInterior`. -/
theorem mem_weakRelInterior_iff {n : ℕ} {poly : Polygon ℂ n} {z : ℂ} :
    z ∈ weakRelInterior poly ↔
      z ∉ poly.boundary ℝ ∧
        ∃ δ > 0, ∀ q : Polygon ℂ n, q.IsSimple ℝ →
          (∀ i : Fin n, dist (q i) (poly i) ≤ δ) → z ∈ TauCeti.jordanInside (q.boundary ℝ) :=
  Iff.rfl

/-- Characterization of membership in `weakRegion`. -/
theorem mem_weakRegion_iff {n : ℕ} {poly : Polygon ℂ n} {z : ℂ} :
    z ∈ weakRegion poly ↔ z ∈ poly.boundary ℝ ∨ z ∈ weakRelInterior poly :=
  Iff.rfl

/-- Perturbation-transfer lemma: for any polygon `poly` and `z ∉ poly.boundary ℝ`, if some simple
perturbation `q` strictly within the boundary distance from `z` encloses `z` in its Jordan
interior, then `z ∈ weakRelInterior poly`. -/
theorem mem_weakRelInterior_of_perturbation {n : ℕ} [NeZero n] {poly q : Polygon ℂ n}
    (hq : q.IsSimple ℝ) {z : ℂ} (hz : z ∉ poly.boundary ℝ) {ε : ℝ} (hεpos : 0 < ε)
    (hε : ∀ x ∈ poly.boundary ℝ, ε < dist x z)
    (hpq : ∀ i : Fin n, dist (q i) (poly i) ≤ ε)
    (hzin : z ∈ TauCeti.jordanInside (q.boundary ℝ)) :
    z ∈ weakRelInterior poly := by
  refine ⟨hz, ε, hεpos, fun q' hq' hpq' ↦ ?_⟩
  obtain ⟨hq_not, hwpq⟩ := polyWindingNumber_eq_of_perturbation hz hε hpq
  obtain ⟨hq'_not, hwpq'⟩ := polyWindingNumber_eq_of_perturbation hz hε hpq'
  have hne : polyWindingNumber q hq_not ≠ 0 :=
    (mem_jordanInside_iff_polyWindingNumber_ne_zero hq hq_not).mp hzin
  have hne' : polyWindingNumber q' hq'_not ≠ 0 := by rwa [← hwpq', hwpq]
  exact (mem_jordanInside_iff_polyWindingNumber_ne_zero hq' hq'_not).mpr hne'

/-- Conversely, for any weakly simple polygon `poly`, if some simple perturbation strictly within
the boundary distance from `z` does not enclose `z` in its Jordan interior, then
`z ∉ weakRegion poly`. -/
theorem notMem_weakRegion_of_perturbation {n : ℕ} [NeZero n] {poly q : Polygon ℂ n}
    (hws : IsWeaklySimple poly) (hq : q.IsSimple ℝ) {z : ℂ} (hz : z ∉ poly.boundary ℝ) {ε : ℝ}
    (hεpos : 0 < ε) (hε : ∀ x ∈ poly.boundary ℝ, ε < dist x z)
    (hpq : ∀ i : Fin n, dist (q i) (poly i) ≤ ε)
    (hzout : z ∉ TauCeti.jordanInside (q.boundary ℝ)) :
    z ∉ weakRegion poly := by
  rintro (hbd | ⟨_, δ, hδpos, hall⟩)
  · exact hz hbd
  · obtain ⟨hq_not, hwpq⟩ := polyWindingNumber_eq_of_perturbation hz hε hpq
    have hzero : polyWindingNumber q hq_not = 0 := by
      by_contra hne
      exact hzout ((mem_jordanInside_iff_polyWindingNumber_ne_zero hq hq_not).mpr hne)
    obtain ⟨q', hq', hpq'⟩ := hws.2 (min δ ε) (lt_min hδpos hεpos)
    have hq'_le_δ : ∀ i : Fin n, dist (q' i) (poly i) ≤ δ := fun i ↦
      (hpq' i).trans (min_le_left δ ε)
    have hq'_le_ε : ∀ i : Fin n, dist (q' i) (poly i) ≤ ε := fun i ↦
      (hpq' i).trans (min_le_right δ ε)
    obtain ⟨hq'_not, hwpq'⟩ := polyWindingNumber_eq_of_perturbation hz hε hq'_le_ε
    have hzin' : z ∈ TauCeti.jordanInside (q'.boundary ℝ) := hall q' hq' hq'_le_δ
    have hne' : polyWindingNumber q' hq'_not ≠ 0 :=
      (mem_jordanInside_iff_polyWindingNumber_ne_zero hq' hq'_not).mp hzin'
    apply hne'
    rw [← hwpq', hwpq, hzero]

/-- For a simple polygon `poly`, its weak relative interior equals its Jordan interior. -/
theorem weakRelInterior_eq_jordanInside_of_isSimple {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (h : poly.IsSimple ℝ) :
    weakRelInterior poly = TauCeti.jordanInside (poly.boundary ℝ) := by
  apply Subset.antisymm
  · rintro z ⟨_, δ, hδpos, hall⟩
    exact hall poly h (fun i ↦ by simp [le_of_lt hδpos])
  · intro z hz
    have : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr (Nat.pos_of_neZero n)⟩
    have hz_not : z ∉ poly.boundary ℝ := (TauCeti.mem_jordanInside_iff.mp hz).2
    have hcomp : IsCompact (poly.boundary ℝ) := by
      rw [← poly.range_boundaryParamCircle]
      exact isCompact_range poly.continuous_boundaryParamCircle
    have hne : (poly.boundary ℝ).Nonempty :=
      ⟨poly ⟨0, Nat.pos_of_neZero n⟩, poly.apply_mem_boundary ℝ _⟩
    obtain ⟨x₀, hx₀, hmin⟩ :=
      hcomp.exists_isMinOn hne (continuous_id.dist continuous_const).continuousOn
    have hpos : 0 < dist x₀ z := dist_pos.mpr fun hxz ↦ hz_not (hxz ▸ hx₀)
    have hε : ∀ x ∈ poly.boundary ℝ, dist x₀ z / 2 < dist x z := fun x hx ↦
      lt_of_lt_of_le (half_lt_self hpos) (hmin hx)
    exact mem_weakRelInterior_of_perturbation h hz_not (half_pos hpos) hε
      (fun i ↦ by simp [le_of_lt (half_pos hpos)]) hz

/-- For a simple polygon `poly`, its weak closed region equals `TauCeti.filledHull`. -/
theorem weakRegion_eq_filledHull_of_isSimple {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (h : poly.IsSimple ℝ) :
    weakRegion poly = TauCeti.filledHull (poly.boundary ℝ) := by
  unfold weakRegion
  rw [weakRelInterior_eq_jordanInside_of_isSimple h, Set.union_comm,
    TauCeti.jordanInside_union_self]

/-! ### Pockets, visibility, alongside polygons, bridges, CDT, and relative hulls -/

/-- Two points `p, q` inside a simple polygon `P` are **visible** to each other (`main.tex:148-149`)
when the open line segment `openSegment ℝ p q` lies inside `P` and does not intersect `bd(P)` (with
endpoints of an edge of `P` also considered visible). -/
def IsVisibleIn (P : PlanarSimplePolygon) (p q : ℂ) : Prop :=
  p ∈ polygonRegion P ∧ q ∈ polygonRegion P ∧
    (openSegment ℝ p q ⊆ polygonRelInterior P ∨
      ∃ i : Fin P.numVertices,
        (p = P.toPolygon i ∧ q = P.toPolygon (finRotate P.numVertices i)) ∨
        (q = P.toPolygon i ∧ p = P.toPolygon (finRotate P.numVertices i)))

/-- A **pocket** of a simple polygon `P` with **lid** `p₁p₂` (`main.tex:146-147`) is a simple
polygon `P'` whose boundary consists of the edge `affineSegment ℝ p₁ p₂` of `CH(P)` (not contained
in `P`) together with the corresponding boundary chain of `P`, with `rint(P') ⊆ CH(P) \ P`. -/
def IsPocketWithLid (P P' : PlanarSimplePolygon) (p₁ p₂ : ℂ) : Prop :=
  p₁ ≠ p₂ ∧
  p₁ ∈ polygonVertices P.toPolygon ∧
  p₂ ∈ polygonVertices P.toPolygon ∧
  affineSegment ℝ p₁ p₂ ⊆ frontier (convexHull ℝ (polygonRegion P)) ∧
  ¬ (affineSegment ℝ p₁ p₂ ⊆ polygonRegion P) ∧
  affineSegment ℝ p₁ p₂ ⊆ P'.toPolygon.boundary ℝ ∧
  P'.toPolygon.boundary ℝ ⊆ affineSegment ℝ p₁ p₂ ∪ P.toPolygon.boundary ℝ ∧
  polygonRelInterior P' ⊆ convexHull ℝ (polygonRegion P) \ polygonRegion P

/-- Simple polygon `Q` is located **alongside** simple polygon `P` (`main.tex:182, 322`) iff
`rint(P) ∩ Q = ∅` and `rint(CH(P)) ∩ Q ≠ ∅`. -/
def IsAlongside (P Q : PlanarSimplePolygon) : Prop :=
  Disjoint (polygonRelInterior P) (polygonRegion Q) ∧
  (interior (convexHull ℝ (polygonRegion P)) ∩ polygonRegion Q).Nonempty

/-- An unordered pair `{u, v}` is a **bridge** of `CH(P ∪ Q)` (`main.tex:327`) when one endpoint is
a vertex of `P`, the other is a vertex of `Q`, and the segment `uv` lies on `frontier (CH(P ∪ Q))`
as a maximal edge (no other point of `V(P) ∪ V(Q)` lies on the open segment). -/
def IsBridge (P Q : PlanarSimplePolygon) (p q : ℂ) : Prop :=
  p ∈ polygonVertices P.toPolygon ∧
  q ∈ polygonVertices Q.toPolygon ∧
  affineSegment ℝ p q ⊆ frontier (convexHull ℝ (polygonRegion P ∪ polygonRegion Q))

/-- The **Constrained Delaunay Triangulation** predicate (`main.tex:472-474`) for a triangle `pqr`
of vertices of `P`: `r` is visible from `p` and `q`, `p, q, r` are non-collinear (so they determine
a unique circumcircle `(center, radius)`), and the open circumdisk contains no vertex of `P`
visible from `r`. -/
def IsCDTTriangle (P : PlanarSimplePolygon) (p q r : ℂ) : Prop :=
  p ∈ polygonVertices P.toPolygon ∧
  q ∈ polygonVertices P.toPolygon ∧
  r ∈ polygonVertices P.toPolygon ∧
  ¬ Collinear ℝ ({p, q, r} : Set ℂ) ∧
  IsVisibleIn P p q ∧ IsVisibleIn P p r ∧ IsVisibleIn P q r ∧
  ∃ (center : ℂ) (radius : ℝ),
    dist p center = radius ∧ dist q center = radius ∧ dist r center = radius ∧
    ∀ s ∈ polygonVertices P.toPolygon, dist s center < radius → ¬ IsVisibleIn P r s

/-- **Problem 1 (`main.tex:90, 217`):** `R` is a **relative hull** `RH(P | Q)` of simple polygon
`P` inside simple polygon `Q` (`P ⊆ Q`) iff `R` is a simple polygon with `P ⊆ R ⊆ Q` minimizing
Euclidean perimeter over all such simple polygons. -/
def IsRelativeHullInside (P Q R : PlanarSimplePolygon) : Prop :=
  polygonRegion P ⊆ polygonRegion R ∧
  polygonRegion R ⊆ polygonRegion Q ∧
  ∀ R' : PlanarSimplePolygon,
    polygonRegion P ⊆ polygonRegion R' →
    polygonRegion R' ⊆ polygonRegion Q →
    polygonPerimeter R.toPolygon ≤ polygonPerimeter R'.toPolygon

/-- **Problem 2 (`main.tex:65, 323, 367, 416`):** `R` is a **relative hull** `RH(P | Q)` when `Q`
is located alongside `P` iff `R` is a weakly simple polygon containing `P` (both `P ⊆ weakRegion R`
and `rint(P) ⊆ weakRelInterior R`, so `bd(R)` does not slice through `rint(P)`), contained in
`CH(P)`, and disjoint from `rint(Q)`, minimizing Euclidean perimeter over all such weakly simple
polygons. -/
def IsRelativeHullAlongside (P Q : PlanarSimplePolygon) {n : ℕ} (R : Polygon ℂ n) : Prop :=
  IsWeaklySimple R ∧
  polygonRegion P ⊆ weakRegion R ∧
  polygonRelInterior P ⊆ weakRelInterior R ∧
  weakRegion R ⊆ convexHull ℝ (polygonRegion P) ∧
  Disjoint (weakRegion R) (polygonRelInterior Q) ∧
  ∀ (m : ℕ) (R' : Polygon ℂ m),
    IsWeaklySimple R' →
    polygonRegion P ⊆ weakRegion R' →
    polygonRelInterior P ⊆ weakRelInterior R' →
    weakRegion R' ⊆ convexHull ℝ (polygonRegion P) →
    Disjoint (weakRegion R') (polygonRelInterior Q) →
    polygonPerimeter R ≤ polygonPerimeter R'

/-- **Problem 3 (`main.tex:66, 91, 456`):** `R` is a **relative hull** `RH(S | P)` of a point set
`S ⊆ P` inside simple polygon `P` iff `R` is a weakly simple polygon with `S ⊆ R ⊆ P` minimizing
Euclidean perimeter over all such weakly simple polygons. -/
def IsRelativeHullPoints (S : Set ℂ) (P : PlanarSimplePolygon) {n : ℕ} (R : Polygon ℂ n) : Prop :=
  IsWeaklySimple R ∧
  S ⊆ weakRegion R ∧
  weakRegion R ⊆ polygonRegion P ∧
  ∀ (m : ℕ) (R' : Polygon ℂ m),
    IsWeaklySimple R' →
    S ⊆ weakRegion R' →
    weakRegion R' ⊆ polygonRegion P →
    polygonPerimeter R ≤ polygonPerimeter R'

/-! ### Constant-workspace streaming Real-RAM model (grounded in `Cslib.GenericRAM`) -/

/-- A **constant-workspace streaming algorithm** (`main.tex:61, 95, 102`) operating on a read-only
input `I`, maintaining a fixed finite register/workspace state of type `W` (representing `O(1)`
words independent of input size), and emitting output items of type `O` to a write-only stream. -/
structure ConstantWorkspaceMachine (I W O : Type*) where
  /-- Initial workspace state (constant-size words, read-only input `I`). -/
  init : I → W
  /-- One deterministic constant-time transition returning `(nextState?, optionalOutput)`. -/
  step : I → W → Option W × Option O

/-- Bounded-step execution of a `ConstantWorkspaceMachine`, returning `(finalState, emittedStream,
stepsUsed)` if it halts within `fuel` steps. -/
def ConstantWorkspaceMachine.run {I W O : Type*} (M : ConstantWorkspaceMachine I W O)
    (input : I) : ℕ → W → Option (List O × ℕ)
  | 0, _ => none
  | fuel + 1, w =>
    match M.step input w with
    | (none, none) => some ([], 1)
    | (none, some o) => some ([o], 1)
    | (some w', none) =>
        (M.run input fuel w').map fun ps ↦ (ps.1, ps.2 + 1)
    | (some w', some o) =>
        (M.run input fuel w').map fun ps ↦ (o :: ps.1, ps.2 + 1)

/-- `M` executes on read-only `input`, emitting stream `out` in exactly `steps` steps. -/
def ConstantWorkspaceMachine.Executes {I W O : Type*} (M : ConstantWorkspaceMachine I W O)
    (input : I) (out : List O) (steps : ℕ) : Prop :=
  ∃ fuel : ℕ, M.run input fuel (M.init input) = some (out, steps)

/-- Zero-fuel execution returns `none`. -/
@[simp]
theorem ConstantWorkspaceMachine.run_zero {I W O : Type*} (M : ConstantWorkspaceMachine I W O)
    (input : I) (w : W) : M.run input 0 w = none := by rfl

/-- One-step unfolding of `ConstantWorkspaceMachine.run`. -/
theorem ConstantWorkspaceMachine.run_succ {I W O : Type*} (M : ConstantWorkspaceMachine I W O)
    (input : I) (fuel : ℕ) (w : W) :
    M.run input (fuel + 1) w =
      match M.step input w with
      | (none, none) => some ([], 1)
      | (none, some o) => some ([o], 1)
      | (some w', none) => (M.run input fuel w').map fun ps ↦ (ps.1, ps.2 + 1)
      | (some w', some o) => (M.run input fuel w').map fun ps ↦ (o :: ps.1, ps.2 + 1) := by rfl

/-- Characterization of `ConstantWorkspaceMachine.Executes`. -/
theorem ConstantWorkspaceMachine.executes_iff {I W O : Type*} (M : ConstantWorkspaceMachine I W O)
    (input : I) (out : List O) (steps : ℕ) :
    M.Executes input out steps ↔ ∃ fuel : ℕ, M.run input fuel (M.init input) = some (out, steps) :=
  by rfl

/-- Characterization of `NoFourCocircular`. -/
theorem noFourCocircular_iff {S : Set ℂ} :
    NoFourCocircular S ↔
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ∀ (center : ℂ) (r : ℝ),
          ¬ (dist a center = r ∧ dist b center = r ∧ dist c center = r ∧ dist d center = r) :=
  Iff.rfl

/-- Characterization of `IsVisibleIn`. -/
theorem isVisibleIn_iff {P : PlanarSimplePolygon} {p q : ℂ} :
    IsVisibleIn P p q ↔
      p ∈ polygonRegion P ∧ q ∈ polygonRegion P ∧
        (openSegment ℝ p q ⊆ polygonRelInterior P ∨
          ∃ i : Fin P.numVertices,
            (p = P.toPolygon i ∧ q = P.toPolygon (finRotate P.numVertices i)) ∨
            (q = P.toPolygon i ∧ p = P.toPolygon (finRotate P.numVertices i))) :=
  Iff.rfl

/-- Characterization of `IsPocketWithLid`. -/
theorem isPocketWithLid_iff {P P' : PlanarSimplePolygon} {p₁ p₂ : ℂ} :
    IsPocketWithLid P P' p₁ p₂ ↔
      p₁ ≠ p₂ ∧ p₁ ∈ polygonVertices P.toPolygon ∧ p₂ ∈ polygonVertices P.toPolygon ∧
      affineSegment ℝ p₁ p₂ ⊆ frontier (convexHull ℝ (polygonRegion P)) ∧
      ¬ (affineSegment ℝ p₁ p₂ ⊆ polygonRegion P) ∧
      affineSegment ℝ p₁ p₂ ⊆ P'.toPolygon.boundary ℝ ∧
      P'.toPolygon.boundary ℝ ⊆ affineSegment ℝ p₁ p₂ ∪ P.toPolygon.boundary ℝ ∧
      polygonRelInterior P' ⊆ convexHull ℝ (polygonRegion P) \ polygonRegion P :=
  Iff.rfl

/-- Characterization of `IsAlongside`. -/
theorem isAlongside_iff {P Q : PlanarSimplePolygon} :
    IsAlongside P Q ↔
      Disjoint (polygonRelInterior P) (polygonRegion Q) ∧
      (interior (convexHull ℝ (polygonRegion P)) ∩ polygonRegion Q).Nonempty :=
  Iff.rfl

/-- Characterization of `IsBridge`. -/
theorem isBridge_iff {P Q : PlanarSimplePolygon} {p q : ℂ} :
    IsBridge P Q p q ↔
      p ∈ polygonVertices P.toPolygon ∧
      q ∈ polygonVertices Q.toPolygon ∧
      affineSegment ℝ p q ⊆ frontier (convexHull ℝ (polygonRegion P ∪ polygonRegion Q)) :=
  Iff.rfl

/-- Characterization of `IsRelativeHullInside`. -/
theorem isRelativeHullInside_iff {P Q R : PlanarSimplePolygon} :
    IsRelativeHullInside P Q R ↔
      polygonRegion P ⊆ polygonRegion R ∧
      polygonRegion R ⊆ polygonRegion Q ∧
      ∀ R' : PlanarSimplePolygon,
        polygonRegion P ⊆ polygonRegion R' →
        polygonRegion R' ⊆ polygonRegion Q →
        polygonPerimeter R.toPolygon ≤ polygonPerimeter R'.toPolygon :=
  Iff.rfl

/-- Explicit Euclidean formula for `pointLineDist`. -/
theorem pointLineDist_eq (p a b : ℂ) :
    pointLineDist p a b = |cross2D a b p| / dist a b := by
  rfl

/-- Characterization of `IsCDTTriangle`. -/
theorem isCDTTriangle_iff {P : PlanarSimplePolygon} {p q r : ℂ} :
    IsCDTTriangle P p q r ↔
      p ∈ polygonVertices P.toPolygon ∧ q ∈ polygonVertices P.toPolygon ∧
      r ∈ polygonVertices P.toPolygon ∧ ¬ Collinear ℝ ({p, q, r} : Set ℂ) ∧
      IsVisibleIn P p q ∧ IsVisibleIn P p r ∧ IsVisibleIn P q r ∧
      ∃ (center : ℂ) (radius : ℝ),
        dist p center = radius ∧ dist q center = radius ∧ dist r center = radius ∧
        ∀ s ∈ polygonVertices P.toPolygon, dist s center < radius → ¬ IsVisibleIn P r s :=
  Iff.rfl

/-- Characterization of `IsRelativeHullAlongside`. -/
theorem isRelativeHullAlongside_iff {P Q : PlanarSimplePolygon} {n : ℕ} {R : Polygon ℂ n} :
    IsRelativeHullAlongside P Q R ↔
      IsWeaklySimple R ∧
      polygonRegion P ⊆ weakRegion R ∧
      polygonRelInterior P ⊆ weakRelInterior R ∧
      weakRegion R ⊆ convexHull ℝ (polygonRegion P) ∧
      Disjoint (weakRegion R) (polygonRelInterior Q) ∧
      ∀ (m : ℕ) (R' : Polygon ℂ m),
        IsWeaklySimple R' →
        polygonRegion P ⊆ weakRegion R' →
        polygonRelInterior P ⊆ weakRelInterior R' →
        weakRegion R' ⊆ convexHull ℝ (polygonRegion P) →
        Disjoint (weakRegion R') (polygonRelInterior Q) →
        polygonPerimeter R ≤ polygonPerimeter R' :=
  Iff.rfl

/-- Characterization of `IsRelativeHullPoints`. -/
theorem isRelativeHullPoints_iff {S : Set ℂ} {P : PlanarSimplePolygon} {n : ℕ} {R : Polygon ℂ n} :
    IsRelativeHullPoints S P R ↔
      IsWeaklySimple R ∧
      S ⊆ weakRegion R ∧
      weakRegion R ⊆ polygonRegion P ∧
      ∀ (m : ℕ) (R' : Polygon ℂ m),
        IsWeaklySimple R' →
        S ⊆ weakRegion R' →
        weakRegion R' ⊆ polygonRegion P →
        polygonPerimeter R ≤ polygonPerimeter R' :=
  Iff.rfl

/-- A `Cslib.GenericRAM.Program` is **read-only** when it executes zero `Op.store` instructions,
so its entire mutable workspace consists strictly of its fixed `r` registers (`O(1)` words). -/
def IsReadOnlyGenericRAM {M : Cslib.GenericRAM.Model} {r : ℕ}
    (prog : Cslib.GenericRAM.Program M r) : Prop :=
  ∀ instr ∈ prog, ∀ a s : Fin r, instr ≠ .op (.store a s)

/-- Any read-only `Cslib.GenericRAM.Program` preserves the entire input memory at every step. -/
theorem readOnlyGenericRAM_mem_preserved {M : Cslib.GenericRAM.Model} {r : ℕ}
    {k : M.Config} {prog : Cslib.GenericRAM.Program M r} (hro : IsReadOnlyGenericRAM prog)
    {s t : Cslib.GenericRAM.State M r} (hstep : Cslib.GenericRAM.Next k prog s t) :
    t.data.mem = s.data.mem := by
  unfold Cslib.GenericRAM.Next Cslib.GenericRAM.step at hstep
  split_ifs at hstep with hpc
  · cases hget : prog[s.pc]? with
    | none => simp [hget] at hstep
    | some instr =>
      have hmem : instr ∈ prog := List.mem_of_getElem? hget
      rw [hget] at hstep
      cases instr with
      | op o =>
        dsimp only at hstep
        cases hev : o.eval k s.data with
        | none => simp [hev] at hstep
        | some x =>
          rw [hev] at hstep
          dsimp only at hstep
          unfold Cslib.GenericRAM.Outcome.continue at hstep
          split_ifs at hstep
          have htx : t.data = x := by cases hstep; rfl
          rw [htx]
          cases o with
          | const d c =>
            simp only [Cslib.GenericRAM.Op.eval] at hev
            cases hc : M.constant k c with
            | none => simp [hc] at hev
            | some v =>
              simp only [hc, Option.bind_some, Cslib.GenericRAM.Data.put] at hev
              split_ifs at hev
              cases hev; rfl
          | copy d src =>
            simp only [Cslib.GenericRAM.Op.eval, Cslib.GenericRAM.Data.move] at hev
            split_ifs at hev
            cases hev; rfl
          | alu f d args =>
            simp only [Cslib.GenericRAM.Op.eval] at hev
            cases ha : M.evalOp k f (s.data.regs ∘ args) with
            | none => simp [ha] at hev
            | some v =>
              simp only [ha, Option.bind_some, Cslib.GenericRAM.Data.put] at hev
              split_ifs at hev
              cases hev; rfl
          | load d a =>
            simp only [Cslib.GenericRAM.Op.eval] at hev
            cases ha : M.address k (s.data.regs a) with
            | none => simp [ha] at hev
            | some addr =>
              simp only [ha, Option.bind_some, Cslib.GenericRAM.Data.move] at hev
              split_ifs at hev
              cases hev; rfl
          | store a src =>
            exact absurd rfl (hro (.op (.store a src)) hmem a src)
      | jump target =>
        dsimp only at hstep
        unfold Cslib.GenericRAM.Outcome.continue at hstep
        split_ifs at hstep
        cases hstep; rfl
      | branch c target =>
        dsimp only at hstep
        cases hc : c.eval k s.data with
        | none => simp [hc] at hstep
        | some b =>
          rw [hc] at hstep
          dsimp only at hstep
          unfold Cslib.GenericRAM.Outcome.continue at hstep
          split_ifs at hstep <;> (cases hstep; rfl)
      | halt i =>
        dsimp only at hstep
        split_ifs at hstep

/-- Every multi-step run of a read-only `Cslib.GenericRAM.Program` preserves the entire input
memory. -/
theorem readOnlyGenericRAM_runs_mem_preserved {M : Cslib.GenericRAM.Model} {r : ℕ}
    {k : M.Config} {prog : Cslib.GenericRAM.Program M r} (hro : IsReadOnlyGenericRAM prog)
    {s t : Cslib.GenericRAM.State M r} {m : ℕ} (hrun : Cslib.GenericRAM.Runs k prog s t m) :
    t.data.mem = s.data.mem := by
  induction hrun with
  | refl => rfl
  | tail s₁ s₂ s₃ _ hstep ih =>
    exact (readOnlyGenericRAM_mem_preserved hro hstep).trans ih

end Papers.arxiv_2411_10043

