module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Geometry.Polygon.Basic
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
public import TauCeti.Geometry.Polygon.Simple
public import TauCeti.Topology.FilledHull

import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Core definitions for Contiguous Boundary Guarding

This module establishes the planar simple-polygon carriers, visibility and covering regions,
contiguous boundary guards and guardings, reflex/convex vertices, covering wedges, extensions,
and the canonical candidate point sets `Q` and `S` for the formalization of
"Contiguous Boundary Guarding" (Biniaz, Maheshwari, Mitchell, Odak, Polishchuk, Shermer,
`arXiv:2412.15053`).

We represent an `n`-vertex simple polygon in the Euclidean plane `ℂ` via Mathlib's
`Polygon ℂ n` and TauCeti's `Polygon.IsSimple ℝ`. By TauCeti's Jordan curve theorem for simple
polygons (`Polygon.IsSimple.isJordanCurve_boundary`), the closed polygonal region is the filled
hull `TauCeti.filledHull (poly.boundary ℝ)` with open interior `interior (polyRegion poly)`.
Counter-clockwise orientation is given canonically by `TauCeti.Contour.jordanSign` equal to `1`.

## Main definitions

* `Papers.arxiv_2412_15053.cross`, `Papers.arxiv_2412_15053.orient`: 2D signed cross product
  and orientation determinant in `ℂ`.
* `Papers.arxiv_2412_15053.polyRegion`, `Papers.arxiv_2412_15053.polyInterior`: closed polygon
  region (filled hull) and its interior.
* `Papers.arxiv_2412_15053.Sees`, `Papers.arxiv_2412_15053.visibilityRegion`,
  `Papers.arxiv_2412_15053.coveringRegion`, `Papers.arxiv_2412_15053.IsStarShaped`,
  `Papers.arxiv_2412_15053.kernel`: visibility and star-shapedness definitions (Section 3).
* `Papers.arxiv_2412_15053.IsCCW`, `Papers.arxiv_2412_15053.IsReflexVertex`,
  `Papers.arxiv_2412_15053.IsConvexVertex`: polygon orientation and vertex classification
  (Section 1.3).
* `Papers.arxiv_2412_15053.ContiguousGuard`, `Papers.arxiv_2412_15053.ContiguousGuarding`,
  `Papers.arxiv_2412_15053.optGuardNumber`: contiguous boundary guards, guardings, minimality,
  maximality, and optimal guard number `OPT` (Sections 2–5).
* `Papers.arxiv_2412_15053.ccwAngle0`, `Papers.arxiv_2412_15053.wedgeOfRays`,
  `Papers.arxiv_2412_15053.ContiguousGuard.coveringAngle`,
  `Papers.arxiv_2412_15053.ContiguousGuard.wedge`,
  `Papers.arxiv_2412_15053.ContiguousGuard.oppositeWedge`: covering wedges `w(g)` and opposite
  wedges `α(g)` (Sections 3, 5, 6).
* `Papers.arxiv_2412_15053.edgeExtensionSeg`, `Papers.arxiv_2412_15053.vertexExtensionSeg`,
  `Papers.arxiv_2412_15053.candidateSetQ`, `Papers.arxiv_2412_15053.startingSetS`:
  edge-extensions, vertex-extensions, and the polynomial-size sets `Q` and `S` (Section 5).
-/

public section

namespace Papers.arxiv_2412_15053

open Set

/-! ### Planar cross product and orientation -/

/-- The 2D signed cross product `u_x v_y - u_y v_x` of two vectors in `ℂ`. -/
@[expose] def cross (u v : ℂ) : ℝ :=
  u.re * v.im - u.im * v.re

theorem cross_eq_re_im (u v : ℂ) : cross u v = u.re * v.im - u.im * v.re := (rfl)

/-- The signed orientation determinant of an ordered triple `(a, b, c)` in `ℂ`, positive when
`(a, b, c)` makes a strict counter-clockwise (left) turn. -/
@[expose] def orient (a b c : ℂ) : ℝ :=
  cross (b - a) (c - a)

theorem orient_eq_cross (a b c : ℂ) : orient a b c = cross (b - a) (c - a) := (rfl)

@[simp]
theorem cross_self (u : ℂ) : cross u u = 0 := by
  unfold cross
  ring

theorem cross_antisymm (u v : ℂ) : cross u v = -cross v u := by
  unfold cross
  ring

@[simp]
theorem cross_zero_left (v : ℂ) : cross 0 v = 0 := by
  unfold cross
  simp

@[simp]
theorem cross_zero_right (u : ℂ) : cross u 0 = 0 := by
  unfold cross
  simp

theorem cross_add_left (u₁ u₂ v : ℂ) : cross (u₁ + u₂) v = cross u₁ v + cross u₂ v := by
  unfold cross
  simp only [Complex.add_re, Complex.add_im]
  ring

theorem cross_add_right (u v₁ v₂ : ℂ) : cross u (v₁ + v₂) = cross u v₁ + cross u v₂ := by
  unfold cross
  simp only [Complex.add_re, Complex.add_im]
  ring

theorem cross_sub_left (u₁ u₂ v : ℂ) : cross (u₁ - u₂) v = cross u₁ v - cross u₂ v := by
  unfold cross
  simp only [Complex.sub_re, Complex.sub_im]
  ring

theorem cross_sub_right (u v₁ v₂ : ℂ) : cross u (v₁ - v₂) = cross u v₁ - cross u v₂ := by
  unfold cross
  simp only [Complex.sub_re, Complex.sub_im]
  ring

theorem cross_smul_left (t : ℝ) (u v : ℂ) : cross (t • u) v = t * cross u v := by
  unfold cross
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im]
  ring

theorem cross_smul_right (t : ℝ) (u v : ℂ) : cross u (t • v) = t * cross u v := by
  unfold cross
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im]
  ring

theorem cross_neg_left (u v : ℂ) : cross (-u) v = -cross u v := by
  unfold cross
  simp only [Complex.neg_re, Complex.neg_im]
  ring

theorem cross_neg_right (u v : ℂ) : cross u (-v) = -cross u v := by
  unfold cross
  simp only [Complex.neg_re, Complex.neg_im]
  ring

theorem cross_eq_im_conj_mul (u v : ℂ) : cross u v = (starRingEnd ℂ u * v).im := by
  unfold cross
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem cross_I_mul_right (u : ℂ) : cross u (Complex.I * u) = Complex.normSq u := by
  unfold cross
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.normSq_apply]
  ring

theorem orient_cyclic (a b c : ℂ) : orient a b c = orient b c a := by
  unfold orient cross
  simp only [Complex.sub_re, Complex.sub_im]
  ring

theorem orient_swap_second_third (a b c : ℂ) : orient a c b = -orient a b c := by
  unfold orient
  exact cross_antisymm _ _

/-! ### Simple polygon regions, visibility, and covering regions -/

/-- The closed polygonal region bounded by `poly` in `ℂ`, defined as the filled hull of its
boundary `poly.boundary ℝ`. -/
noncomputable def polyRegion {n : ℕ} (poly : Polygon ℂ n) : Set ℂ :=
  TauCeti.filledHull (poly.boundary ℝ)

/-- Characterization of `polyRegion` as `TauCeti.filledHull (poly.boundary ℝ)`. -/
theorem polyRegion_eq {n : ℕ} (poly : Polygon ℂ n) :
    polyRegion poly = TauCeti.filledHull (poly.boundary ℝ) := (rfl)

/-- The open interior of the polygonal region `polyRegion poly`. -/
noncomputable def polyInterior {n : ℕ} (poly : Polygon ℂ n) : Set ℂ :=
  interior (polyRegion poly)

/-- Characterization of `polyInterior` as `interior (polyRegion poly)`. -/
theorem polyInterior_eq {n : ℕ} (poly : Polygon ℂ n) :
    polyInterior poly = interior (polyRegion poly) := (rfl)

/-- The boundary of `poly` is contained in `polyRegion poly`. -/
theorem boundary_subset_polyRegion {n : ℕ} (poly : Polygon ℂ n) :
    poly.boundary ℝ ⊆ polyRegion poly :=
  TauCeti.subset_filledHull

/-- The open interior of a simple polygon equals `polyRegion poly \ poly.boundary ℝ`. -/
theorem polyInterior_eq_sdiff {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (h : poly.IsSimple ℝ) :
    polyInterior poly = polyRegion poly \ poly.boundary ℝ :=
  h.isJordanCurve_boundary.interior_filledHull

/-- The frontier of `polyRegion poly` for a simple polygon is `poly.boundary ℝ`. -/
theorem frontier_polyRegion {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (h : poly.IsSimple ℝ) :
    frontier (polyRegion poly) = poly.boundary ℝ :=
  h.isJordanCurve_boundary.frontier_filledHull

/-- The closed polygonal region of a simple polygon is closed. -/
theorem isClosed_polyRegion {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (h : poly.IsSimple ℝ) :
    IsClosed (polyRegion poly) :=
  h.isJordanCurve_boundary.isClosed.isClosed_filledHull

/-- The closed polygonal region of a simple polygon is compact. -/
theorem isCompact_polyRegion {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (h : poly.IsSimple ℝ) :
    IsCompact (polyRegion poly) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_polyRegion h)
    (TauCeti.isBounded_filledHull.mpr h.isJordanCurve_boundary.isCompact.isBounded)

/-- Every vertex of `poly` lies in `polyRegion poly`. -/
theorem vertex_mem_polyRegion {n : ℕ} (poly : Polygon ℂ n) (i : Fin n) :
    poly i ∈ polyRegion poly :=
  boundary_subset_polyRegion poly (Set.mem_iUnion.mpr ⟨i, poly.apply_mem_edgeSet_self ℝ i⟩)

/-- Every edge of `poly` is contained in `polyRegion poly`. -/
theorem edgeSet_subset_polyRegion {n : ℕ} (poly : Polygon ℂ n) (i : Fin n) :
    poly.edgeSet ℝ i ⊆ polyRegion poly :=
  (Set.subset_iUnion (poly.edgeSet ℝ) i).trans (boundary_subset_polyRegion poly)

/-- Two points `p, q ∈ ℂ` see each other (are mutually visible) in `poly` if the closed straight
line segment between them lies wholly inside `polyRegion poly`. -/
def Sees {n : ℕ} (poly : Polygon ℂ n) (p q : ℂ) : Prop :=
  segment ℝ p q ⊆ polyRegion poly

/-- Characterization of mutual visibility in terms of segment containment. -/
theorem sees_iff {n : ℕ} {poly : Polygon ℂ n} {p q : ℂ} :
    Sees poly p q ↔ segment ℝ p q ⊆ polyRegion poly := Iff.rfl

theorem Sees.segment_subset {n : ℕ} {poly : Polygon ℂ n} {p q : ℂ} (h : Sees poly p q) :
    segment ℝ p q ⊆ polyRegion poly := h

theorem Sees.symm {n : ℕ} {poly : Polygon ℂ n} {p q : ℂ} (h : Sees poly p q) :
    Sees poly q p := by
  rwa [Sees, segment_symm]

theorem Sees.left_mem {n : ℕ} {poly : Polygon ℂ n} {p q : ℂ} (h : Sees poly p q) :
    p ∈ polyRegion poly :=
  h (left_mem_segment ℝ p q)

theorem Sees.right_mem {n : ℕ} {poly : Polygon ℂ n} {p q : ℂ} (h : Sees poly p q) :
    q ∈ polyRegion poly :=
  h (right_mem_segment ℝ p q)

theorem sees_self_iff {n : ℕ} {poly : Polygon ℂ n} {p : ℂ} :
    Sees poly p p ↔ p ∈ polyRegion poly := by
  simp [Sees, segment_same]

/-- The visibility polygon (visibility region) `V(P, q)` of all points visible from `q`. -/
def visibilityRegion {n : ℕ} (poly : Polygon ℂ n) (q : ℂ) : Set ℂ :=
  {p | Sees poly q p}

theorem mem_visibilityRegion_iff {n : ℕ} {poly : Polygon ℂ n} {q p : ℂ} :
    p ∈ visibilityRegion poly q ↔ Sees poly q p := Iff.rfl

/-- The covering region `C(P, S)` of a subset `S` of `ℂ`: all points in `polyRegion poly` that
see every point of `S`. -/
def coveringRegion {n : ℕ} (poly : Polygon ℂ n) (S : Set ℂ) : Set ℂ :=
  {g ∈ polyRegion poly | ∀ x ∈ S, Sees poly g x}

theorem mem_coveringRegion_iff {n : ℕ} {poly : Polygon ℂ n} {S : Set ℂ} {g : ℂ} :
    g ∈ coveringRegion poly S ↔ g ∈ polyRegion poly ∧ ∀ x ∈ S, Sees poly g x := Iff.rfl

/-- The kernel of `poly`: all points `q` in `polyRegion poly` from which every point of
`polyRegion poly` is visible. -/
def kernel {n : ℕ} (poly : Polygon ℂ n) : Set ℂ :=
  {q ∈ polyRegion poly | ∀ p ∈ polyRegion poly, Sees poly q p}

theorem mem_kernel_iff {n : ℕ} {poly : Polygon ℂ n} {q : ℂ} :
    q ∈ kernel poly ↔ q ∈ polyRegion poly ∧ ∀ p ∈ polyRegion poly, Sees poly q p := Iff.rfl

/-- A polygon `poly` is star-shaped if its kernel is nonempty. -/
def IsStarShaped {n : ℕ} (poly : Polygon ℂ n) : Prop :=
  (kernel poly).Nonempty

theorem isStarShaped_iff {n : ℕ} {poly : Polygon ℂ n} :
    IsStarShaped poly ↔ (kernel poly).Nonempty := Iff.rfl

/-! ### Orientation and vertex classification -/

/-- Previous vertex index modulo `n` along the polygon boundary. -/
@[expose] def prevVertex {n : ℕ} (i : Fin n) : Fin n :=
  (finRotate n).symm i

theorem prevVertex_eq_finRotate_symm {n : ℕ} (i : Fin n) :
    prevVertex i = (finRotate n).symm i := (rfl)

/-- Next vertex index modulo `n` along the polygon boundary. -/
@[expose] def nextVertex {n : ℕ} (i : Fin n) : Fin n :=
  finRotate n i

theorem nextVertex_eq_finRotate {n : ℕ} (i : Fin n) :
    nextVertex i = finRotate n i := (rfl)

@[simp]
theorem nextVertex_prevVertex {n : ℕ} (i : Fin n) : nextVertex (prevVertex i) = i :=
  (finRotate n).apply_symm_apply i

@[simp]
theorem prevVertex_nextVertex {n : ℕ} (i : Fin n) : prevVertex (nextVertex i) = i :=
  (finRotate n).symm_apply_apply i

/-- The shoelace signed area of `poly`, positive for counter-clockwise simple polygons. -/
noncomputable def signedArea {n : ℕ} (poly : Polygon ℂ n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, cross (poly i) (poly (nextVertex i))

theorem signedArea_eq {n : ℕ} (poly : Polygon ℂ n) :
    signedArea poly = (1 / 2 : ℝ) * ∑ i : Fin n, cross (poly i) (poly (nextVertex i)) := (rfl)

/-- A polygon `poly` is counter-clockwise oriented if its boundary parametrization has Jordan
winding sign `+1` on its interior. -/
def IsCCW {n : ℕ} [NeZero n] (poly : Polygon ℂ n) : Prop :=
  TauCeti.Contour.jordanSign poly.boundaryParam 0 n = 1

theorem isCCW_iff {n : ℕ} [NeZero n] {poly : Polygon ℂ n} :
    IsCCW poly ↔ TauCeti.Contour.jordanSign poly.boundaryParam 0 n = 1 := Iff.rfl

/-- A vertex `i` of a CCW simple polygon is a reflex vertex (interior angle `> π`) when the
directed boundary makes a strict right turn at `poly i`. -/
def IsReflexVertex {n : ℕ} (poly : Polygon ℂ n) (i : Fin n) : Prop :=
  cross (poly i - poly (prevVertex i)) (poly (nextVertex i) - poly i) < 0

theorem isReflexVertex_iff {n : ℕ} {poly : Polygon ℂ n} {i : Fin n} :
    IsReflexVertex poly i ↔
      cross (poly i - poly (prevVertex i)) (poly (nextVertex i) - poly i) < 0 := Iff.rfl

/-- A vertex `i` of a CCW simple polygon is a convex vertex (interior angle `≤ π`) when the
directed boundary makes a left turn or continues straight at `poly i`. -/
def IsConvexVertex {n : ℕ} (poly : Polygon ℂ n) (i : Fin n) : Prop :=
  0 ≤ cross (poly i - poly (prevVertex i)) (poly (nextVertex i) - poly i)

theorem isConvexVertex_iff {n : ℕ} {poly : Polygon ℂ n} {i : Fin n} :
    IsConvexVertex poly i ↔
      0 ≤ cross (poly i - poly (prevVertex i)) (poly (nextVertex i) - poly i) := Iff.rfl

theorem isReflexVertex_iff_not_isConvexVertex {n : ℕ} (poly : Polygon ℂ n) (i : Fin n) :
    IsReflexVertex poly i ↔ ¬ IsConvexVertex poly i := by
  unfold IsReflexVertex IsConvexVertex
  exact not_le.symm

/-! ### Contiguous boundary arcs, guards, guardings, and `OPT` -/

/-- The counter-clockwise boundary arc `∂(a, b)` traced by `poly.boundaryParam` over `[a, b]`. -/
noncomputable def boundaryArc {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (a b : ℝ) : Set ℂ :=
  poly.boundaryParam '' Set.Icc a b

theorem mem_boundaryArc_iff {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {a b : ℝ} {x : ℂ} :
    x ∈ boundaryArc poly a b ↔ ∃ t ∈ Set.Icc a b, poly.boundaryParam t = x := Iff.rfl

/-- A contiguous boundary guard for `poly`: a point `pos ∈ polyRegion poly` assigned a
contiguous closed boundary arc `[startParam, endParam]` of span at most `n` such that `pos` sees
every point on that arc. -/
@[ext]
structure ContiguousGuard {n : ℕ} [NeZero n] (poly : Polygon ℂ n) where
  /-- Location of the guard inside `polyRegion poly`. -/
  pos : ℂ
  /-- Starting boundary parameter of the assigned contiguous arc. -/
  startParam : ℝ
  /-- Ending boundary parameter of the assigned contiguous arc. -/
  endParam : ℝ
  /-- The assigned arc is nonempty (`startParam ≤ endParam`). -/
  param_le : startParam ≤ endParam
  /-- The assigned arc wraps at most once around the boundary (`endParam - startParam ≤ n`). -/
  span_le : endParam - startParam ≤ n
  /-- The guard lies inside the closed polygon `polyRegion poly`. -/
  pos_mem : pos ∈ polyRegion poly
  /-- The guard sees every point on its assigned boundary arc. -/
  covers : ∀ t ∈ Set.Icc startParam endParam, Sees poly pos (poly.boundaryParam t)

/-- The boundary arc `∂(g)` covered by a contiguous guard `g`. -/
noncomputable def ContiguousGuard.arc {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) : Set ℂ :=
  boundaryArc poly g.startParam g.endParam

theorem ContiguousGuard.arc_eq {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) : g.arc = boundaryArc poly g.startParam g.endParam := (rfl)

/-- The first (CW) endpoint of `∂(g)`. -/
noncomputable def ContiguousGuard.firstEndpoint {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) : ℂ :=
  poly.boundaryParam g.startParam

theorem ContiguousGuard.firstEndpoint_eq {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) : g.firstEndpoint = poly.boundaryParam g.startParam := (rfl)

/-- The last (CCW) endpoint of `∂(g)`. -/
noncomputable def ContiguousGuard.lastEndpoint {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) : ℂ :=
  poly.boundaryParam g.endParam

theorem ContiguousGuard.lastEndpoint_eq {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) : g.lastEndpoint = poly.boundaryParam g.endParam := (rfl)

theorem ContiguousGuard.firstEndpoint_mem_arc {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) : g.firstEndpoint ∈ g.arc :=
  ⟨g.startParam, ⟨le_rfl, g.param_le⟩, rfl⟩

theorem ContiguousGuard.lastEndpoint_mem_arc {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) : g.lastEndpoint ∈ g.arc :=
  ⟨g.endParam, ⟨g.param_le, le_rfl⟩, rfl⟩

theorem ContiguousGuard.sees_of_mem_arc {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) {x : ℂ} (hx : x ∈ g.arc) : Sees poly g.pos x := by
  obtain ⟨t, ht, rfl⟩ := hx
  exact g.covers t ht

/-- A contiguous guard `g` is maximal if its assigned boundary arc cannot be strictly extended
either clockwise or counter-clockwise while remaining visible from `g.pos`. -/
def ContiguousGuard.IsMaximal {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) : Prop :=
  (∀ a' < g.startParam, g.endParam - a' ≤ n →
      ¬ ∀ t ∈ Set.Icc a' g.endParam, Sees poly g.pos (poly.boundaryParam t)) ∧
    (∀ b' > g.endParam, b' - g.startParam ≤ n →
      ¬ ∀ t ∈ Set.Icc g.startParam b', Sees poly g.pos (poly.boundaryParam t))

theorem ContiguousGuard.isMaximal_iff {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    {g : ContiguousGuard poly} :
    g.IsMaximal ↔
      (∀ a' < g.startParam, g.endParam - a' ≤ n →
          ¬ ∀ t ∈ Set.Icc a' g.endParam, Sees poly g.pos (poly.boundaryParam t)) ∧
        (∀ b' > g.endParam, b' - g.startParam ≤ n →
          ¬ ∀ t ∈ Set.Icc g.startParam b', Sees poly g.pos (poly.boundaryParam t)) := Iff.rfl

/-- A contiguous boundary guarding of `poly` using `m` guards. -/
@[ext]
structure ContiguousGuarding {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (m : ℕ) where
  /-- The indexed family of `m` contiguous boundary guards. -/
  guards : Fin m → ContiguousGuard poly
  /-- Every point on `poly.boundary ℝ` is covered by at least one guard's assigned arc. -/
  covers_boundary : ∀ x ∈ poly.boundary ℝ, ∃ i : Fin m, x ∈ (guards i).arc

/-- A contiguous guarding is minimal if every guard covers at least one boundary point not
covered by any other guard in the guarding. -/
def ContiguousGuarding.IsMinimal {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {m : ℕ}
    (Γ : ContiguousGuarding poly m) : Prop :=
  ∀ i : Fin m, ∃ x ∈ poly.boundary ℝ, ∀ j : Fin m, j ≠ i → x ∉ (Γ.guards j).arc

theorem ContiguousGuarding.isMinimal_iff {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {m : ℕ}
    {Γ : ContiguousGuarding poly m} :
    Γ.IsMinimal ↔
      ∀ i : Fin m, ∃ x ∈ poly.boundary ℝ, ∀ j : Fin m, j ≠ i → x ∉ (Γ.guards j).arc := Iff.rfl

/-- The minimum number `OPT` of contiguous boundary guards needed to cover `poly.boundary ℝ`. -/
noncomputable def optGuardNumber {n : ℕ} [NeZero n] (poly : Polygon ℂ n) : ℕ :=
  sInf {m : ℕ | Nonempty (ContiguousGuarding poly m)}

theorem optGuardNumber_eq {n : ℕ} [NeZero n] (poly : Polygon ℂ n) :
    optGuardNumber poly = sInf {m : ℕ | Nonempty (ContiguousGuarding poly m)} := (rfl)

/-- A contiguous guarding of size `m` is optimal if `m = optGuardNumber poly`. -/
def ContiguousGuarding.IsOptimal {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {m : ℕ}
    (_ : ContiguousGuarding poly m) : Prop :=
  m = optGuardNumber poly

theorem ContiguousGuarding.isOptimal_iff {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {m : ℕ}
    {Γ : ContiguousGuarding poly m} :
    Γ.IsOptimal ↔ m = optGuardNumber poly := Iff.rfl

/-- Every vertex guard `poly i` covers its two incident edges `prevVertex i` and `i`. -/
def IsVertexGuard {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (g : ContiguousGuard poly) : Prop :=
  ∃ i : Fin n, g.pos = poly i

theorem isVertexGuard_iff {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {g : ContiguousGuard poly} :
    IsVertexGuard g ↔ ∃ i : Fin n, g.pos = poly i := Iff.rfl

/-! ### Rays, covering angles, and wedges -/

/-- The closed ray starting at `p` and passing through `q`. -/
def ray (p q : ℂ) : Set ℂ :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ x = p + t • (q - p)}

theorem mem_ray_iff {p q x : ℂ} :
    x ∈ ray p q ↔ ∃ t : ℝ, 0 ≤ t ∧ x = p + t • (q - p) := Iff.rfl

/-- The open ray starting at `p` (excluding `p`) and passing through `q`. -/
def openRay (p q : ℂ) : Set ℂ :=
  {x | ∃ t : ℝ, 0 < t ∧ x = p + t • (q - p)}

theorem mem_openRay_iff {p q x : ℂ} :
    x ∈ openRay p q ↔ ∃ t : ℝ, 0 < t ∧ x = p + t • (q - p) := Iff.rfl

/-- Counter-clockwise angle in `[0, 2π)` from nonzero vector `u` to nonzero vector `v`. -/
noncomputable def ccwAngle0 (u v : ℂ) : ℝ :=
  if 0 ≤ (v / u).arg then (v / u).arg else (v / u).arg + 2 * Real.pi

theorem ccwAngle0_eq (u v : ℂ) :
    ccwAngle0 u v = if 0 ≤ (v / u).arg then (v / u).arg else (v / u).arg + 2 * Real.pi := (rfl)

theorem ccwAngle0_nonneg (u v : ℂ) : 0 ≤ ccwAngle0 u v := by
  unfold ccwAngle0
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg (v / u)]

theorem ccwAngle0_lt_two_pi (u v : ℂ) : ccwAngle0 u v < 2 * Real.pi := by
  unfold ccwAngle0
  split_ifs with h
  · linarith [Complex.arg_le_pi (v / u), Real.pi_pos]
  · linarith [not_le.mp h]

@[simp]
theorem ccwAngle0_self {u : ℂ} (hu : u ≠ 0) : ccwAngle0 u u = 0 := by
  unfold ccwAngle0
  simp [div_self hu]

/-- The closed counter-clockwise wedge with apex `g` bounded by rays in directions `u` and `v`. -/
def wedgeOfRays (g u v : ℂ) : Set ℂ :=
  {x | x = g ∨ ccwAngle0 u (x - g) ≤ ccwAngle0 u v}

theorem mem_wedgeOfRays_iff {g u v x : ℂ} :
    x ∈ wedgeOfRays g u v ↔ x = g ∨ ccwAngle0 u (x - g) ≤ ccwAngle0 u v := Iff.rfl

/-- The covering angle `w(g)` of a guard `g`, measured counter-clockwise from the ray to the
first endpoint of `∂(g)` to the ray to the last endpoint of `∂(g)`. -/
noncomputable def ContiguousGuard.coveringAngle {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) : ℝ :=
  ccwAngle0 (g.firstEndpoint - g.pos) (g.lastEndpoint - g.pos)

theorem ContiguousGuard.coveringAngle_eq {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) :
    g.coveringAngle = ccwAngle0 (g.firstEndpoint - g.pos) (g.lastEndpoint - g.pos) := (rfl)

/-- The covering wedge `w(g)` with apex `g.pos` sweeping counter-clockwise from `firstEndpoint`
to `lastEndpoint`. -/
noncomputable def ContiguousGuard.wedge {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) : Set ℂ :=
  wedgeOfRays g.pos (g.firstEndpoint - g.pos) (g.lastEndpoint - g.pos)

theorem ContiguousGuard.wedge_eq {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) :
    g.wedge = wedgeOfRays g.pos (g.firstEndpoint - g.pos) (g.lastEndpoint - g.pos) := (rfl)

/-- The opposite wedge `α(g)` obtained by extending the two boundary rays of `w(g)` backward
through `g.pos` (sweeping counter-clockwise from `-(lastEndpoint - pos)` to
`-(firstEndpoint - pos)`). -/
noncomputable def ContiguousGuard.oppositeWedge {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) : Set ℂ :=
  wedgeOfRays g.pos (-(g.lastEndpoint - g.pos)) (-(g.firstEndpoint - g.pos))

theorem ContiguousGuard.oppositeWedge_eq {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) :
    g.oppositeWedge = wedgeOfRays g.pos (-(g.lastEndpoint - g.pos)) (-(g.firstEndpoint - g.pos)) :=
  (rfl)

/-! ### Edge-extensions, vertex-extensions, and the candidate sets `Q` and `S` -/

/-- The maximal distance parameter `t ≥ 0` along direction `d` starting from `p` that remains
visible from `p` inside `polyRegion poly`. -/
noncomputable def rayExtent {n : ℕ} (poly : Polygon ℂ n) (p d : ℂ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ Sees poly p (p + t • d)}

theorem rayExtent_eq {n : ℕ} (poly : Polygon ℂ n) (p d : ℂ) :
    rayExtent poly p d = sSup {t : ℝ | 0 ≤ t ∧ Sees poly p (p + t • d)} := (rfl)

/-- The maximal straight segment inside `polyRegion poly` starting at `p` in direction `d`. -/
noncomputable def rayExtensionSeg {n : ℕ} (poly : Polygon ℂ n) (p d : ℂ) : Set ℂ :=
  segment ℝ p (p + rayExtent poly p d • d)

theorem rayExtensionSeg_eq {n : ℕ} (poly : Polygon ℂ n) (p d : ℂ) :
    rayExtensionSeg poly p d = segment ℝ p (p + rayExtent poly p d • d) := (rfl)

/-- The edge-extension segment at reflex vertex `r` extending edge `(u, r)` past `r` into
`polyRegion poly` (`dir = true` extends `(prevVertex r, r)` past `r`; `dir = false` extends
`(nextVertex r, r)` past `r`). -/
noncomputable def edgeExtensionSeg {n : ℕ} (poly : Polygon ℂ n) (r : Fin n) (dir : Bool) :
    Set ℂ :=
  let u := if dir then poly (prevVertex r) else poly (nextVertex r)
  rayExtensionSeg poly (poly r) (poly r - u)

theorem edgeExtensionSeg_eq {n : ℕ} (poly : Polygon ℂ n) (r : Fin n) (dir : Bool) :
    edgeExtensionSeg poly r dir =
      rayExtensionSeg poly (poly r)
        (poly r - if dir then poly (prevVertex r) else poly (nextVertex r)) := (rfl)

/-- The vertex-extension segment determined by two mutually visible reflex vertices `r₁, r₂`,
extending the segment `r₁ r₂` in both directions inside `polyRegion poly`. -/
noncomputable def vertexExtensionSeg {n : ℕ} (poly : Polygon ℂ n) (r₁ r₂ : Fin n) : Set ℂ :=
  let d := poly r₂ - poly r₁
  let y := poly r₁ + rayExtent poly (poly r₁) (-d) • (-d)
  let z := poly r₂ + rayExtent poly (poly r₂) d • d
  segment ℝ y z

theorem vertexExtensionSeg_eq {n : ℕ} (poly : Polygon ℂ n) (r₁ r₂ : Fin n) :
    vertexExtensionSeg poly r₁ r₂ =
      segment ℝ
        (poly r₁ + rayExtent poly (poly r₁) (-(poly r₂ - poly r₁)) • (-(poly r₂ - poly r₁)))
        (poly r₂ + rayExtent poly (poly r₂) (poly r₂ - poly r₁) • (poly r₂ - poly r₁)) := (rfl)

/-- The unique intersection point of two non-collinear segments `s₁` and `s₂`, if one exists. -/
def IsProperSegInter (s₁ s₂ : Set ℂ) (x : ℂ) : Prop :=
  s₁ ∩ s₂ = {x}

theorem isProperSegInter_iff {s₁ s₂ : Set ℂ} {x : ℂ} :
    IsProperSegInter s₁ s₂ x ↔ s₁ ∩ s₂ = {x} := Iff.rfl

/-- The family of all edge-extension and vertex-extension segments of `poly`. -/
def allExtensions {n : ℕ} (poly : Polygon ℂ n) : Set (Set ℂ) :=
  {s | (∃ r : Fin n, ∃ dir : Bool, IsReflexVertex poly r ∧ s = edgeExtensionSeg poly r dir) ∨
       (∃ r₁ r₂ : Fin n, r₁ ≠ r₂ ∧ IsReflexVertex poly r₁ ∧ IsReflexVertex poly r₂ ∧
          Sees poly (poly r₁) (poly r₂) ∧ s = vertexExtensionSeg poly r₁ r₂)}

theorem mem_allExtensions_iff {n : ℕ} {poly : Polygon ℂ n} {s : Set ℂ} :
    s ∈ allExtensions poly ↔
      (∃ r : Fin n, ∃ dir : Bool, IsReflexVertex poly r ∧ s = edgeExtensionSeg poly r dir) ∨
        (∃ r₁ r₂ : Fin n, r₁ ≠ r₂ ∧ IsReflexVertex poly r₁ ∧ IsReflexVertex poly r₂ ∧
          Sees poly (poly r₁) (poly r₂) ∧ s = vertexExtensionSeg poly r₁ r₂) := Iff.rfl

/-- The finite candidate guard set `Q` of Section 5:
1. all vertices of `poly`,
2. all endpoints of extensions and all proper intersection points between extensions and
   edges of `poly`, and
3. all proper intersection points between pairs of extensions. -/
def candidateSetQ {n : ℕ} (poly : Polygon ℂ n) : Set ℂ :=
  {q | (∃ i : Fin n, q = poly i) ∨
       (∃ r : Fin n, ∃ dir : Bool, IsReflexVertex poly r ∧
          let u := if dir then poly (prevVertex r) else poly (nextVertex r)
          q = poly r + rayExtent poly (poly r) (poly r - u) • (poly r - u)) ∨
       (∃ r₁ r₂ : Fin n, r₁ ≠ r₂ ∧ IsReflexVertex poly r₁ ∧ IsReflexVertex poly r₂ ∧
          Sees poly (poly r₁) (poly r₂) ∧
          (q = poly r₁ + rayExtent poly (poly r₁) (-(poly r₂ - poly r₁)) • (-(poly r₂ - poly r₁)) ∨
           q = poly r₂ + rayExtent poly (poly r₂) (poly r₂ - poly r₁) • (poly r₂ - poly r₁))) ∨
       (∃ s ∈ allExtensions poly, ∃ i : Fin n, IsProperSegInter s (poly.edgeSet ℝ i) q) ∨
       (∃ s₁ ∈ allExtensions poly, ∃ s₂ ∈ allExtensions poly, IsProperSegInter s₁ s₂ q)}

theorem mem_candidateSetQ_iff {n : ℕ} {poly : Polygon ℂ n} {q : ℂ} :
    q ∈ candidateSetQ poly ↔
      (∃ i : Fin n, q = poly i) ∨
      (∃ r : Fin n, ∃ dir : Bool, IsReflexVertex poly r ∧
        let u := if dir then poly (prevVertex r) else poly (nextVertex r)
        q = poly r + rayExtent poly (poly r) (poly r - u) • (poly r - u)) ∨
      (∃ r₁ r₂ : Fin n, r₁ ≠ r₂ ∧ IsReflexVertex poly r₁ ∧ IsReflexVertex poly r₂ ∧
        Sees poly (poly r₁) (poly r₂) ∧
        (q = poly r₁ + rayExtent poly (poly r₁) (-(poly r₂ - poly r₁)) • (-(poly r₂ - poly r₁)) ∨
         q = poly r₂ + rayExtent poly (poly r₂) (poly r₂ - poly r₁) • (poly r₂ - poly r₁))) ∨
      (∃ s ∈ allExtensions poly, ∃ i : Fin n, IsProperSegInter s (poly.edgeSet ℝ i) q) ∨
      (∃ s₁ ∈ allExtensions poly, ∃ s₂ ∈ allExtensions poly, IsProperSegInter s₁ s₂ q) := Iff.rfl

/-- For a candidate guard location `q ∈ Q`, the set `F(q)` of potential first boundary endpoints:
for every reflex vertex `r` visible from `q` (`r ≠ q`), the far endpoint of the maximal visible
ray from `q` through `r` (plus `poly r` itself). -/
def potentialFirstEndpoints {n : ℕ} (poly : Polygon ℂ n) (q : ℂ) : Set ℂ :=
  {x ∈ poly.boundary ℝ | ∃ r : Fin n, IsReflexVertex poly r ∧ Sees poly q (poly r) ∧
    (x = poly r ∨
      (poly r ≠ q ∧ x = q + rayExtent poly q (poly r - q) • (poly r - q)))}

theorem mem_potentialFirstEndpoints_iff {n : ℕ} {poly : Polygon ℂ n} {q x : ℂ} :
    x ∈ potentialFirstEndpoints poly q ↔
      x ∈ poly.boundary ℝ ∧ ∃ r : Fin n, IsReflexVertex poly r ∧ Sees poly q (poly r) ∧
        (x = poly r ∨
          (poly r ≠ q ∧ x = q + rayExtent poly q (poly r - q) • (poly r - q))) := Iff.rfl

/-- The polynomial-size starting point set `S = ⋃_{q ∈ Q} F(q)` on `∂P` (Section 5). -/
def startingSetS {n : ℕ} (poly : Polygon ℂ n) : Set ℂ :=
  ⋃ q ∈ candidateSetQ poly, potentialFirstEndpoints poly q

theorem mem_startingSetS_iff {n : ℕ} {poly : Polygon ℂ n} {x : ℂ} :
    x ∈ startingSetS poly ↔
      ∃ q ∈ candidateSetQ poly, x ∈ potentialFirstEndpoints poly q := by
  simp [startingSetS]

end Papers.arxiv_2412_15053
