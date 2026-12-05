module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman Robin Goswami (Angshuman R.
   Goswami), István Szalkai, "Convex Sequence and Convex Polygon", arXiv:2404.12095 (v1),
   https://arxiv.org/abs/2404.12095v1. Original paper copyright (c) 2024 the authors, licensed under
   Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.Convex.FanDissection
public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
public import Papers.arxiv_2404_12095.MediantAndSlopes

/-!
# Half-Space Convex Polygons and Consecutive Slope Monotonicity

Half-space convex polygon characterizations and endpoint-relaxation analysis for
`arXiv:2404.12095v1` (*Convex Sequence and Convex Polygon* by Angshuman R. Goswami and István
Szalkai, Section 1, lines 195–274).

We introduce unoriented weak and strict convexity (`Papers.arxiv_2404_12095.IsWeaklyConvex`,
`Papers.arxiv_2404_12095.IsStrictlyConvex`) in oriented two-dimensional real inner product spaces,
define the lower and upper endpoint chord half-planes
(`Papers.arxiv_2404_12095.lowerChordHalfPlane`,
`Papers.arxiv_2404_12095.upperChordHalfPlane`) in `EuclideanSpace ℝ (Fin 2)` and identify them
with the closing-edge half-planes of an `x`-ordered polygon, prove the necessary and sufficient
slope monotonicity and antitonicity criteria for convex `n`-gons in the lower or upper chord
half-plane together with their convex-hull epigraph/hypograph intersection formulas and strict
`n`-gon counterparts, and establish both a self-crossing counterexample to the unguarded
endpoint-equality claim and the sharp repaired characterization with vertical endpoint orientation
conditions.

## Main declarations

- **Unoriented polygon convexity**: `Papers.arxiv_2404_12095.IsWeaklyConvex`,
  `Papers.arxiv_2404_12095.IsStrictlyConvex`,
  `Papers.arxiv_2404_12095.IsStrictlyConvex.isSimple`,
  `Papers.arxiv_2404_12095.IsStrictlyConvex.extremePoints_hull`.
- **Lower and upper chord half-planes**: `Papers.arxiv_2404_12095.lowerChordHalfPlane`,
  `Papers.arxiv_2404_12095.convex_lowerChordHalfPlane`,
  `Papers.arxiv_2404_12095.upperChordHalfPlane`,
  `Papers.arxiv_2404_12095.convex_upperChordHalfPlane`,
  `Papers.arxiv_2404_12095.closedEdgeHalfPlane_last_eq_lowerChordHalfPlane`,
  `Papers.arxiv_2404_12095.closedEdgeHalfPlane_neg_last_eq_upperChordHalfPlane`.
- **Lower chord half-space convexity and epigraph intersection**:
  `Papers.arxiv_2404_12095.isWeaklyPosConvex_iff_slope_mono`,
  `Papers.arxiv_2404_12095.isWeaklyConvex_and_boundary_subset_lowerChordHalfPlane_iff_slope_mono`,
  `Papers.arxiv_2404_12095.isWeaklyConvex_and_hull_subset_lowerChordHalfPlane_iff_slope_mono`,
  `Papers.arxiv_2404_12095.hull_eq_lowerChordHalfPlane_inter_planarEpigraph`,
  `Papers.arxiv_2404_12095.isStrictlyPosConvex_iff_slope_strictMono`,
  `isStrictlyConvex_and_boundary_subset_lowerChordHalfPlane_iff_slope_strictMono`.
- **Endpoint-relaxation counterexample and repaired characterization**:
  `Papers.arxiv_2404_12095.remark13Counterexample`,
  `Papers.arxiv_2404_12095.remark13Counterexample_spec`,
  `Papers.arxiv_2404_12095.isWeaklyPosConvex_iff_endpointRelaxed`,
  `isWeaklyConvex_and_boundary_subset_lowerChordHalfPlane_iff_endpointRelaxed`,
  `Papers.arxiv_2404_12095.rotate_three_unitSquarePolygon_endpointRelaxed`.
- **Upper chord half-space duality**:
  `Papers.arxiv_2404_12095.isWeaklyPosConvex_neg_iff_slope_anti`,
  `Papers.arxiv_2404_12095.isWeaklyConvex_and_boundary_subset_upperChordHalfPlane_iff_slope_anti`,
  `Papers.arxiv_2404_12095.isWeaklyConvex_and_hull_subset_upperChordHalfPlane_iff_slope_anti`,
  `Papers.arxiv_2404_12095.hull_eq_upperChordHalfPlane_inter_planarHypograph`,
  `Papers.arxiv_2404_12095.isStrictlyPosConvex_neg_iff_slope_strictAnti`,
  `isStrictlyConvex_and_boundary_subset_upperChordHalfPlane_iff_slope_strictAnti`.

## Source correspondence

- , , , and hull-epigraph intersection (`main.tex`,
  lines 196–256): `Papers.arxiv_2404_12095.lowerChordHalfPlane`,
  `Papers.arxiv_2404_12095.closedEdgeHalfPlane_last_eq_lowerChordHalfPlane`,
  `Papers.arxiv_2404_12095.isWeaklyPosConvex_iff_slope_mono`,
  `Papers.arxiv_2404_12095.isWeaklyConvex_and_boundary_subset_lowerChordHalfPlane_iff_slope_mono`,
  `Papers.arxiv_2404_12095.isWeaklyConvex_and_hull_subset_lowerChordHalfPlane_iff_slope_mono`,
  `Papers.arxiv_2404_12095.hull_eq_lowerChordHalfPlane_inter_planarEpigraph`,
  `Papers.arxiv_2404_12095.isStrictlyPosConvex_iff_slope_strictMono`,
  `isStrictlyConvex_and_boundary_subset_lowerChordHalfPlane_iff_slope_strictMono`.
- Remark 1.3 (`main.tex`, lines 257–264): `Papers.arxiv_2404_12095.remark13Counterexample`,
  `Papers.arxiv_2404_12095.remark13Counterexample_spec`,
  `Papers.arxiv_2404_12095.isWeaklyPosConvex_iff_endpointRelaxed`,
  `isWeaklyConvex_and_boundary_subset_lowerChordHalfPlane_iff_endpointRelaxed`,
  `Papers.arxiv_2404_12095.rotate_three_unitSquarePolygon_endpointRelaxed`.
-  (`main.tex`, lines 265–274): `Papers.arxiv_2404_12095.upperChordHalfPlane`,
  `Papers.arxiv_2404_12095.closedEdgeHalfPlane_neg_last_eq_upperChordHalfPlane`,
  `Papers.arxiv_2404_12095.isWeaklyPosConvex_neg_iff_slope_anti`,
  `Papers.arxiv_2404_12095.isWeaklyConvex_and_boundary_subset_upperChordHalfPlane_iff_slope_anti`,
  `Papers.arxiv_2404_12095.isWeaklyConvex_and_hull_subset_upperChordHalfPlane_iff_slope_anti`,
  `Papers.arxiv_2404_12095.hull_eq_upperChordHalfPlane_inter_planarHypograph`,
  `Papers.arxiv_2404_12095.isStrictlyPosConvex_neg_iff_slope_strictAnti`,
  `isStrictlyConvex_and_boundary_subset_upperChordHalfPlane_iff_slope_strictAnti`.

## Formalization Notes

In `arXiv:2404.12095v1`, Section 1, Remark 1.3 (`main.tex`, lines 257–264), relaxing strict
abscissa monotonicity to $x_1 \le x_2 < x_3 < \dots < x_{n-1} \le x_n$ requires two boundary
refinements beyond the text as written. First, when $x_1 = x_2$ or $x_{n-1} = x_n$, the endpoint
difference quotients $(y_2 - y_1)/(x_2 - x_1)$ or $(y_n - y_{n-1})/(x_n - x_{n-1})$ have vanishing
denominators, so consecutive slope comparisons apply only to adjacent segment pairs with strictly
increasing abscissae. Second, even when all vertices are distinct, all edges are nondegenerate, and
all interior segment slopes are well-defined and nondecreasing, a vertical initial edge $x_1 = x_2$
directed upward ($y_1 < y_2$) causes the closing edge $\overline{P_n P_1}$ to pass below $P_2$ and
cross $\overline{P_2 P_3}$, as witnessed by $P = ((0, 0), (0, 2), (1, 0), (2, 1))$ in
`Papers.arxiv_2404_12095.remark13Counterexample`; symmetrically, a vertical final edge
$x_{n-1} = x_n$ must be directed upward ($y_{n-1} < y_n$), and for $n = 3$ one also needs $x_1 <
x_3$
so the vertices do not all lie on a single vertical line. Imposing $x_1 = x_2 \implies y_2 < y_1$,
$x_{n-1} = x_n \implies y_{n-1} < y_n$, and $x_1 < x_n$ yields an exact necessary and sufficient
characterization (`Papers.arxiv_2404_12095.isWeaklyPosConvex_iff_endpointRelaxed` and
`isWeaklyConvex_and_boundary_subset_lowerChordHalfPlane_iff_endpointRelaxed`).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_12095

open Module Set EuclideanGeometry
open scoped EuclideanGeometry

/-! ### 1. Unoriented weak and strict convexity of planar polygons -/

section UnorientedConvexity

variable {E P : Type*} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

section Affine

variable [AddTorsor E P]

/-- Unoriented weak convexity of `poly : Polygon P n`: weak positive convexity under `o` or `-o`. -/
def IsWeaklyConvex (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) : Prop :=
  poly.IsWeaklyPosConvex o ∨ poly.IsWeaklyPosConvex (-o)

theorem isWeaklyConvex_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) :
    IsWeaklyConvex o poly = (poly.IsWeaklyPosConvex o ∨ poly.IsWeaklyPosConvex (-o)) := by rfl

@[grind =] theorem isWeaklyConvex_iff {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n} :
    IsWeaklyConvex o poly ↔ poly.IsWeaklyPosConvex o ∨ poly.IsWeaklyPosConvex (-o) := by rfl

/-- Every weakly positively convex polygon is weakly convex. -/
theorem isWeaklyConvex_of_isWeaklyPosConvex {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (h : poly.IsWeaklyPosConvex o) : IsWeaklyConvex o poly := Or.inl h

/-- Every weakly convex polygon has nondegenerate edges. -/
theorem IsWeaklyConvex.hasNondegenerateEdges {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (h : IsWeaklyConvex o poly) : poly.HasNondegenerateEdges :=
  h.elim (fun hp ↦ hp.hasNondegenerateEdges) (fun hn ↦ hn.hasNondegenerateEdges)

@[simp] theorem isWeaklyConvex_neg_orientation_iff (o : Orientation ℝ E (Fin 2))
    (poly : Polygon P n) : IsWeaklyConvex (-o) poly ↔ IsWeaklyConvex o poly := by
  rw [isWeaklyConvex_iff, isWeaklyConvex_iff, neg_neg, or_comm]

@[simp] theorem isWeaklyConvex_rotate_iff (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) :
    IsWeaklyConvex o poly.rotate ↔ IsWeaklyConvex o poly := by
  rw [isWeaklyConvex_iff, isWeaklyConvex_iff, Polygon.isWeaklyPosConvex_rotate_iff,
    Polygon.isWeaklyPosConvex_rotate_iff]

@[simp] theorem isWeaklyConvex_reverse_iff (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) :
    IsWeaklyConvex o poly.reverse ↔ IsWeaklyConvex o poly := by
  rw [isWeaklyConvex_iff, isWeaklyConvex_iff,
    show poly.reverse.IsWeaklyPosConvex o ↔ poly.IsWeaklyPosConvex (-o) by
      simpa only [neg_neg] using Polygon.isWeaklyPosConvex_reverse_neg_orientation_iff (-o) poly,
    Polygon.isWeaklyPosConvex_reverse_neg_orientation_iff, or_comm]

/-- Unoriented strict convexity of `poly : Polygon P n`: strict positive convexity under `o` or
`-o`. -/
def IsStrictlyConvex (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) : Prop :=
  poly.IsStrictlyPosConvex o ∨ poly.IsStrictlyPosConvex (-o)

theorem isStrictlyConvex_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) :
    IsStrictlyConvex o poly = (poly.IsStrictlyPosConvex o ∨ poly.IsStrictlyPosConvex (-o)) := by
  rfl

@[grind =] theorem isStrictlyConvex_iff {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n} :
    IsStrictlyConvex o poly ↔ poly.IsStrictlyPosConvex o ∨ poly.IsStrictlyPosConvex (-o) := by
  rfl

/-- Every strictly positively convex polygon is strictly convex. -/
theorem isStrictlyConvex_of_isStrictlyPosConvex {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (h : poly.IsStrictlyPosConvex o) : IsStrictlyConvex o poly := Or.inl h

/-- Every strictly convex polygon is weakly convex. -/
theorem IsStrictlyConvex.isWeaklyConvex {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (h : IsStrictlyConvex o poly) : IsWeaklyConvex o poly :=
  h.elim (fun hp ↦ Or.inl hp.isWeaklyPosConvex) (fun hn ↦ Or.inr hn.isWeaklyPosConvex)

/-- Every strictly convex `n`-gon has at least `3` vertices. -/
theorem IsStrictlyConvex.three_le {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (h : IsStrictlyConvex o poly) : 3 ≤ n := h.elim (fun hp ↦ hp.three_le) (fun hn ↦ hn.three_le)

/-- All `n` vertices of a strictly convex polygon are pairwise distinct. -/
theorem IsStrictlyConvex.injective {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (h : IsStrictlyConvex o poly) : Function.Injective poly :=
  h.elim (fun hp ↦ hp.injective) (fun hn ↦ hn.injective)

/-- Every strictly convex polygon is a simple polygon over `ℝ`. -/
theorem IsStrictlyConvex.isSimple {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n}
    (h : IsStrictlyConvex o poly) : poly.IsSimple ℝ :=
  h.elim (fun hp ↦ hp.isSimple) (fun hn ↦ hn.isSimple)

@[simp] theorem isStrictlyConvex_neg_orientation_iff (o : Orientation ℝ E (Fin 2))
    (poly : Polygon P n) : IsStrictlyConvex (-o) poly ↔ IsStrictlyConvex o poly := by
  rw [isStrictlyConvex_iff, isStrictlyConvex_iff, neg_neg, or_comm]

@[simp] theorem isStrictlyConvex_rotate_iff (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) :
    IsStrictlyConvex o poly.rotate ↔ IsStrictlyConvex o poly := by
  rw [isStrictlyConvex_iff, isStrictlyConvex_iff, Polygon.isStrictlyPosConvex_rotate_iff,
    Polygon.isStrictlyPosConvex_rotate_iff]

@[simp] theorem isStrictlyConvex_reverse_iff (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) :
    IsStrictlyConvex o poly.reverse ↔ IsStrictlyConvex o poly := by
  rw [isStrictlyConvex_iff, isStrictlyConvex_iff,
    show poly.reverse.IsStrictlyPosConvex o ↔ poly.IsStrictlyPosConvex (-o) by
      simpa only [neg_neg] using Polygon.isStrictlyPosConvex_reverse_neg_orientation_iff (-o) poly,
    Polygon.isStrictlyPosConvex_reverse_neg_orientation_iff, or_comm]

end Affine

/-- For every strictly convex polygon `poly : Polygon E n`, `(poly.hull ℝ).extremePoints ℝ` equals
`poly.vertexSet`. -/
theorem IsStrictlyConvex.extremePoints_hull {o : Orientation ℝ E (Fin 2)} {poly : Polygon E n}
    (h : IsStrictlyConvex o poly) : (poly.hull ℝ).extremePoints ℝ = poly.vertexSet :=
  h.elim (fun hp ↦ hp.extremePoints_hull) (fun hn ↦ hn.extremePoints_hull)

end UnorientedConvexity

/-! ### 2. Lower and upper endpoint chord half-planes -/

section ChordHalfPlanes

/-- Closed lower half-plane `{z | z 1 ≤ p 1 + ((z 0 - p 0) / (q 0 - p 0)) * (q 1 - p 1)}` bounded
above by the secant line through `p` and `q` in `EuclideanSpace ℝ (Fin 2)`. -/
def lowerChordHalfPlane (p q : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 1 ≤ p 1 + ((z 0 - p 0) / (q 0 - p 0)) * (q 1 - p 1)}

theorem lowerChordHalfPlane_def (p q : EuclideanSpace ℝ (Fin 2)) :
    lowerChordHalfPlane p q =
      {z | z 1 ≤ p 1 + ((z 0 - p 0) / (q 0 - p 0)) * (q 1 - p 1)} := by rfl

@[simp, grind =] theorem mem_lowerChordHalfPlane_iff {p q z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ lowerChordHalfPlane p q ↔ z 1 ≤ p 1 + ((z 0 - p 0) / (q 0 - p 0)) * (q 1 - p 1) := by rfl

/-- `EuclideanGeometry.lowerChordHalfPlane p q` is convex over `ℝ`. -/
theorem convex_lowerChordHalfPlane (p q : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ (lowerChordHalfPlane p q) := fun x hx y hy a b ha hb hab ↦ by
  rw [mem_lowerChordHalfPlane_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    show a * (p 1 + ((x 0 - p 0) / (q 0 - p 0)) * (q 1 - p 1)) +
        b * (p 1 + ((y 0 - p 0) / (q 0 - p 0)) * (q 1 - p 1)) =
      p 1 + ((a * x 0 + b * y 0 - p 0) / (q 0 - p 0)) * (q 1 - p 1) by
      simp only [eq_sub_of_add_eq hab, div_eq_mul_inv]; ring]

/-- Closed upper half-plane `{z | p 1 + ((q 1 - p 1) / (q 0 - p 0)) * (z 0 - p 0) ≤ z 1}` bounded
below by the secant line through `p` and `q` in `EuclideanSpace ℝ (Fin 2)`. -/
def upperChordHalfPlane (p q : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | p 1 + ((q 1 - p 1) / (q 0 - p 0)) * (z 0 - p 0) ≤ z 1}

theorem upperChordHalfPlane_def (p q : EuclideanSpace ℝ (Fin 2)) :
    upperChordHalfPlane p q =
      {z | p 1 + ((q 1 - p 1) / (q 0 - p 0)) * (z 0 - p 0) ≤ z 1} := by rfl

@[simp, grind =] theorem mem_upperChordHalfPlane_iff {p q z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ upperChordHalfPlane p q ↔ p 1 + ((q 1 - p 1) / (q 0 - p 0)) * (z 0 - p 0) ≤ z 1 := by rfl

/-- `EuclideanGeometry.upperChordHalfPlane p q` is convex over `ℝ`. -/
theorem convex_upperChordHalfPlane (p q : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ (upperChordHalfPlane p q) := fun x hx y hy a b ha hb hab ↦ by
  rw [mem_upperChordHalfPlane_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    show p 1 + ((q 1 - p 1) / (q 0 - p 0)) * (a * x 0 + b * y 0 - p 0) =
        a * (p 1 + ((q 1 - p 1) / (q 0 - p 0)) * (x 0 - p 0)) +
          b * (p 1 + ((q 1 - p 1) / (q 0 - p 0)) * (y 0 - p 0)) by
      simp only [eq_sub_of_add_eq hab, div_eq_mul_inv]; ring]

private lemma finRotate_pred_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    finRotate n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m by ext; simp, finRotate_last]; rfl

/-- When `2 ≤ n` and `P ⟨0, _⟩ 0 < P ⟨n - 1, _⟩ 0`, the positively oriented closed half-plane of
the closing edge `⟨n - 1, _⟩` equals `lowerChordHalfPlane (P ⟨0, _⟩) (P ⟨n - 1, _⟩)`. -/
theorem closedEdgeHalfPlane_last_eq_lowerChordHalfPlane {n : ℕ} (hn : 2 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hx : P ⟨0, by omega⟩ 0 < P ⟨n - 1, by omega⟩ 0) :
    P.closedEdgeHalfPlane stdPlaneOrientation ⟨n - 1, by omega⟩ =
      lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩) := by
  ext z; rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def,
    finRotate_pred_eq_zero (by omega), vsub_eq_sub, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply, mem_lowerChordHalfPlane_iff]
  simp only [PiLp.sub_apply]; set p := P ⟨0, by omega⟩; set q := P ⟨n - 1, by omega⟩
  rw [show (p 0 - q 0) * (z 1 - q 1) - (p 1 - q 1) * (z 0 - q 0) =
      (z 0 - p 0) * (q 1 - p 1) - (z 1 - p 1) * (q 0 - p 0) by ring,
    sub_nonneg, ← le_div_iff₀ (sub_pos.mpr hx), div_mul_eq_mul_div]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When `2 ≤ n` and `P ⟨0, _⟩ 0 < P ⟨n - 1, _⟩ 0`, the negatively oriented closed half-plane of
the closing edge `⟨n - 1, _⟩` equals `upperChordHalfPlane (P ⟨0, _⟩) (P ⟨n - 1, _⟩)`. -/
theorem closedEdgeHalfPlane_neg_last_eq_upperChordHalfPlane {n : ℕ} (hn : 2 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hx : P ⟨0, by omega⟩ 0 < P ⟨n - 1, by omega⟩ 0) :
    P.closedEdgeHalfPlane (-stdPlaneOrientation) ⟨n - 1, by omega⟩ =
      upperChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩) := by
  ext z; rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def,
    finRotate_pred_eq_zero (by omega), vsub_eq_sub, vsub_eq_sub,
    Orientation.areaForm_neg_orientation, LinearMap.neg_apply, LinearMap.neg_apply,
    stdPlaneOrientation_areaForm_apply, mem_upperChordHalfPlane_iff]
  simp only [PiLp.sub_apply]; set p := P ⟨0, by omega⟩; set q := P ⟨n - 1, by omega⟩
  rw [show -((p 0 - q 0) * (z 1 - q 1) - (p 1 - q 1) * (z 0 - q 0)) =
      (z 1 - p 1) * (q 0 - p 0) - (q 1 - p 1) * (z 0 - p 0) by ring,
    sub_nonneg, ← div_le_iff₀ (sub_pos.mpr hx), mul_div_right_comm]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end ChordHalfPlanes

/-! ### 3. Lower chord half-space convexity and epigraph formula -/

section LowerChordTheorem

private lemma finRotate_of_add_one_lt {n i : ℕ} (hi : i + 1 < n) :
    finRotate n ⟨i, by omega⟩ = ⟨i + 1, hi⟩ :=
  Fin.ext (Fin.coe_finRotate_of_add_one_lt hi)

private lemma monotone_fin_iff_le_succ {M : ℕ} {g : Fin M → ℝ} :
    Monotone g ↔ ∀ (i : ℕ) (hi : i + 1 < M), g ⟨i, by omega⟩ ≤ g ⟨i + 1, hi⟩ := by
  refine ⟨fun hm i hi ↦ hm (by rw [Fin.le_def]; dsimp; omega), fun h a b hab ↦ ?_⟩
  have haux : ∀ (d : ℕ) (hd : a.val + d < M), g a ≤ g ⟨a.val + d, hd⟩ := fun d ↦ by
    induction d with
    | zero => intro hd; simp
    | succ d ih => intro hd; exact (ih (by omega)).trans (h (a.val + d) hd)
  exact (show (⟨a.val + (b.val - a.val), by have := b.isLt; omega⟩ : Fin M) = b by
    ext; dsimp; rw [Fin.le_def] at hab; omega) ▸
    haux (b.val - a.val) (by have := b.isLt; rw [Fin.le_def] at hab; omega)

private lemma strictMono_fin_iff_lt_succ {M : ℕ} {g : Fin M → ℝ} :
    StrictMono g ↔ ∀ (i : ℕ) (hi : i + 1 < M), g ⟨i, by omega⟩ < g ⟨i + 1, hi⟩ := by
  refine ⟨fun hm i hi ↦ hm (by rw [Fin.lt_def]; dsimp; omega), fun h a b hab ↦ ?_⟩
  have hab' : a.val < b.val := hab
  have haux : ∀ (d : ℕ) (hd : a.val + d + 1 < M), g a < g ⟨a.val + d + 1, hd⟩ := fun d ↦ by
    induction d with
    | zero => intro hd; simpa using h a.val hd
    | succ d ih => intro hd; exact (ih (by omega)).trans (h (a.val + d + 1) hd)
  exact (show (⟨a.val + (b.val - a.val - 1) + 1, by have := b.isLt; omega⟩ : Fin M) = b by
    ext; dsimp; omega) ▸ haux (b.val - a.val - 1) (by have := b.isLt; omega)

private lemma areaForm_interior_nonneg_iff {p q z : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 < q 0) :
    0 ≤ stdPlaneOrientation.areaForm (q - p) (z - p) ↔
      p 1 + ((q 1 - p 1) / (q 0 - p 0)) * (z 0 - p 0) ≤ z 1 := by
  rw [stdPlaneOrientation_areaForm_apply]; simp only [PiLp.sub_apply]
  rw [sub_nonneg, mul_comm (q 0 - p 0), ← div_le_iff₀ (sub_pos.mpr hpq), mul_div_right_comm]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma areaForm_consec_nonneg_iff_slope_le {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
    0 ≤ stdPlaneOrientation.areaForm (q - p) (r - p) ↔
      (q 1 - p 1) / (q 0 - p 0) ≤ (r 1 - q 1) / (r 0 - q 0) := by
  rw [stdPlaneOrientation_areaForm_apply]; simp only [PiLp.sub_apply]
  rw [show (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) =
      (r 1 - q 1) * (q 0 - p 0) - (q 1 - p 1) * (r 0 - q 0) by ring,
    sub_nonneg, ← div_le_div_iff₀ (sub_pos.mpr hpq) (sub_pos.mpr hqr)]

private lemma areaForm_consec_pos_iff_slope_lt {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
    0 < stdPlaneOrientation.areaForm (q - p) (r - p) ↔
      (q 1 - p 1) / (q 0 - p 0) < (r 1 - q 1) / (r 0 - q 0) := by
  rw [stdPlaneOrientation_areaForm_apply]; simp only [PiLp.sub_apply]
  rw [show (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) =
      (r 1 - q 1) * (q 0 - p 0) - (q 1 - p 1) * (r 0 - q 0) by ring,
    sub_pos, ← div_lt_div_iff₀ (sub_pos.mpr hpq) (sub_pos.mpr hqr)]

private lemma hasNondegenerateEdges_of_strictMono_x {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hx : StrictMono (fun i : Fin n ↦ P i 0)) :
    P.HasNondegenerateEdges := fun i heq ↦ by
  have hx_eq := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
  by_cases hi : i.val + 1 < n
  · rw [finRotate_of_add_one_lt hi] at hx_eq
    exact (hx (show i < ⟨i.val + 1, hi⟩ by rw [Fin.lt_def]; dsimp; omega)).ne hx_eq
  · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by simp; omega),
      finRotate_pred_eq_zero (by omega)] at hx_eq
    exact (hx (show (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ by
      rw [Fin.lt_def]; dsimp; omega)).ne' hx_eq

/-- For `3 ≤ n` and strictly increasing abscissae `P i 0`, `P` is weakly positively convex under
`stdPlaneOrientation` if and only if its consecutive edge slopes are nondecreasing. -/
theorem isWeaklyPosConvex_iff_slope_mono {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hx : StrictMono (fun i : Fin n ↦ P i 0)) :
    P.IsWeaklyPosConvex stdPlaneOrientation ↔
      ∀ (i : ℕ) (hi : i + 2 < n),
        (P ⟨i + 1, by omega⟩ 1 - P ⟨i, by omega⟩ 1) /
            (P ⟨i + 1, by omega⟩ 0 - P ⟨i, by omega⟩ 0) ≤
          (P ⟨i + 2, hi⟩ 1 - P ⟨i + 1, by omega⟩ 1) /
            (P ⟨i + 2, hi⟩ 0 - P ⟨i + 1, by omega⟩ 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let x : Fin ((m + 1) + 2) → ℝ := fun i ↦ P i 0
  let y : Fin ((m + 1) + 2) → ℝ := fun i ↦ P i 1
  refine ⟨fun h i hi ↦ ?_, fun hslope ↦ ?_⟩
  · have hmem := h.vertex_mem_closedEdgeHalfPlane ⟨i, by omega⟩ ⟨i + 2, hi⟩
    rwa [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def,
      finRotate_of_add_one_lt (by omega), vsub_eq_sub, vsub_eq_sub,
      areaForm_consec_nonneg_iff_slope_le
        (hx (by rw [Fin.lt_def]; dsimp; omega)) (hx (by rw [Fin.lt_def]; dsimp; omega))] at hmem
  · have hmono : Monotone (nodalSlope x y) := monotone_fin_iff_le_succ.mpr fun i hi ↦ by
      simp only [nodalSlope_def, x, y]; exact hslope i (by omega)
    refine ⟨hasNondegenerateEdges_of_strictMono_x hn hx, fun i k ↦ ?_⟩
    have hk_mem : x k ∈ Icc (x 0) (x (Fin.last (m + 2))) :=
      ⟨hx.monotone (Fin.zero_le k), hx.monotone (Fin.le_last k)⟩
    have hk_val := TauCeti.polygonalInterp_node hx y k
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [show Fin.last (m + 2) = (⟨m + 3 - 1, by omega⟩ : Fin (m + 3)) by ext; simp,
        closedEdgeHalfPlane_last_eq_lowerChordHalfPlane (by omega)
          (hx (by rw [Fin.lt_def]; dsimp; omega)), mem_lowerChordHalfPlane_iff]
      have hch := polygonalInterp_le_chord hx hmono hk_mem; rwa [hk_val] at hch
    · rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, Fin.finRotate_castSucc,
        vsub_eq_sub, vsub_eq_sub, areaForm_interior_nonneg_iff (hx j.castSucc_lt_succ)]
      have hsup := nodal_line_le_polygonalInterp hx hmono j hk_mem
      rwa [hk_val, nodalSlope_def] at hsup

private lemma vertex_eq_chord_of_neg_posConvex_of_boundary_subset {n : ℕ} (hn : 2 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hx_span : P ⟨0, by omega⟩ 0 < P ⟨n - 1, by omega⟩ 0)
    (hneg : P.IsWeaklyPosConvex (-stdPlaneOrientation))
    (hb : P.boundary ℝ ⊆ lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩))
    (k : Fin n) :
    P k 1 = P ⟨0, by omega⟩ 1 +
      ((P k 0 - P ⟨0, by omega⟩ 0) / (P ⟨n - 1, by omega⟩ 0 - P ⟨0, by omega⟩ 0)) *
        (P ⟨n - 1, by omega⟩ 1 - P ⟨0, by omega⟩ 1) := by
  have hlow := mem_lowerChordHalfPlane_iff.mp (hb (P.apply_mem_boundary ℝ k))
  have hup := hneg.vertex_mem_closedEdgeHalfPlane ⟨n - 1, by omega⟩ k
  rw [closedEdgeHalfPlane_neg_last_eq_upperChordHalfPlane hn hx_span,
    mem_upperChordHalfPlane_iff] at hup
  linarith [show ((P ⟨n - 1, by omega⟩ 1 - P ⟨0, by omega⟩ 1) /
      (P ⟨n - 1, by omega⟩ 0 - P ⟨0, by omega⟩ 0)) * (P k 0 - P ⟨0, by omega⟩ 0) =
    ((P k 0 - P ⟨0, by omega⟩ 0) / (P ⟨n - 1, by omega⟩ 0 - P ⟨0, by omega⟩ 0)) *
      (P ⟨n - 1, by omega⟩ 1 - P ⟨0, by omega⟩ 1) by simp only [div_eq_mul_inv]; ring]

private lemma secant_eq_chord_slope_of_neg_posConvex {n : ℕ} (hn : 2 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hx_span : P ⟨0, by omega⟩ 0 < P ⟨n - 1, by omega⟩ 0)
    (hneg : P.IsWeaklyPosConvex (-stdPlaneOrientation))
    (hb : P.boundary ℝ ⊆ lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩))
    (u v : Fin n) (huv : P u 0 < P v 0) :
    (P v 1 - P u 1) / (P v 0 - P u 0) =
      (P ⟨n - 1, by omega⟩ 1 - P ⟨0, by omega⟩ 1) /
        (P ⟨n - 1, by omega⟩ 0 - P ⟨0, by omega⟩ 0) := by
  have hline := vertex_eq_chord_of_neg_posConvex_of_boundary_subset hn hx_span hneg hb
  have hy_diff : P v 1 - P u 1 = ((P ⟨n - 1, by omega⟩ 1 - P ⟨0, by omega⟩ 1) /
      (P ⟨n - 1, by omega⟩ 0 - P ⟨0, by omega⟩ 0)) * (P v 0 - P u 0) := by
    have hu := hline u; have hv := hline v; simp only [div_eq_mul_inv] at hu hv ⊢
    linarith [show ((P v 0 - P ⟨0, by omega⟩ 0) * (P ⟨n - 1, by omega⟩ 0 - P ⟨0, by omega⟩ 0)⁻¹) *
        (P ⟨n - 1, by omega⟩ 1 - P ⟨0, by omega⟩ 1) -
      ((P u 0 - P ⟨0, by omega⟩ 0) * (P ⟨n - 1, by omega⟩ 0 - P ⟨0, by omega⟩ 0)⁻¹) *
        (P ⟨n - 1, by omega⟩ 1 - P ⟨0, by omega⟩ 1) =
      ((P ⟨n - 1, by omega⟩ 1 - P ⟨0, by omega⟩ 1) *
        (P ⟨n - 1, by omega⟩ 0 - P ⟨0, by omega⟩ 0)⁻¹) * (P v 0 - P u 0) by ring]
  rw [hy_diff, mul_div_cancel_right₀ _ (sub_ne_zero.mpr huv.ne')]

/-- For `3 ≤ n` and points `P : Polygon (EuclideanSpace ℝ (Fin 2)) n` with strictly increasing
abscissae `P 0 0 < ⋯ < P (n - 1) 0`, `P` is a weakly convex `n`-gon whose boundary lies in
`lowerChordHalfPlane (P ⟨0, _⟩) (P ⟨n - 1, _⟩)` if and only if its consecutive edge slopes are
nondecreasing. -/
theorem isWeaklyConvex_and_boundary_subset_lowerChordHalfPlane_iff_slope_mono {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hx : StrictMono (fun i : Fin n ↦ P i 0)) :
    (IsWeaklyConvex stdPlaneOrientation P ∧
        P.boundary ℝ ⊆ lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩)) ↔
      ∀ (i : ℕ) (hi : i + 2 < n),
        (P ⟨i + 1, by omega⟩ 1 - P ⟨i, by omega⟩ 1) /
            (P ⟨i + 1, by omega⟩ 0 - P ⟨i, by omega⟩ 0) ≤
          (P ⟨i + 2, hi⟩ 1 - P ⟨i + 1, by omega⟩ 1) /
            (P ⟨i + 2, hi⟩ 0 - P ⟨i + 1, by omega⟩ 0) := by
  have hx_span : P ⟨0, by omega⟩ 0 < P ⟨n - 1, by omega⟩ 0 := hx (by rw [Fin.lt_def]; dsimp; omega)
  refine ⟨?_, fun hslope ↦ ?_⟩
  · rintro ⟨hpos | hneg, hb⟩
    · exact (isWeaklyPosConvex_iff_slope_mono hn hx).mp hpos
    · intro i hi
      rw [secant_eq_chord_slope_of_neg_posConvex (by omega) hx_span hneg hb
          ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (hx (by rw [Fin.lt_def]; dsimp; omega)),
        secant_eq_chord_slope_of_neg_posConvex (by omega) hx_span hneg hb
          ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ (hx (by rw [Fin.lt_def]; dsimp; omega))]
  · have hpos := (isWeaklyPosConvex_iff_slope_mono hn hx).mpr hslope
    refine ⟨isWeaklyConvex_of_isWeaklyPosConvex hpos, (P.boundary_subset_hull ℝ).trans ?_⟩
    rw [← closedEdgeHalfPlane_last_eq_lowerChordHalfPlane (by omega) hx_span]
    exact (Polygon.hull_subset_iInter_closedEdgeHalfPlane hpos).trans
      (iInter_subset (fun j : Fin n ↦ P.closedEdgeHalfPlane stdPlaneOrientation j)
        ⟨n - 1, by omega⟩)

/-- Convex-hull formulation of the lower chord half-space slope criterion. -/
theorem isWeaklyConvex_and_hull_subset_lowerChordHalfPlane_iff_slope_mono {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hx : StrictMono (fun i : Fin n ↦ P i 0)) :
    (IsWeaklyConvex stdPlaneOrientation P ∧
        P.hull ℝ ⊆ lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩)) ↔
      ∀ (i : ℕ) (hi : i + 2 < n),
        (P ⟨i + 1, by omega⟩ 1 - P ⟨i, by omega⟩ 1) /
            (P ⟨i + 1, by omega⟩ 0 - P ⟨i, by omega⟩ 0) ≤
          (P ⟨i + 2, hi⟩ 1 - P ⟨i + 1, by omega⟩ 1) /
            (P ⟨i + 2, hi⟩ 0 - P ⟨i + 1, by omega⟩ 0) := by
  rw [show P.hull ℝ ⊆ lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩) ↔
      P.boundary ℝ ⊆ lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩) from
    ⟨fun h ↦ (P.boundary_subset_hull ℝ).trans h, fun h ↦ by
      rw [← P.convexHull_boundary_eq_hull]
      exact convexHull_min h (convex_lowerChordHalfPlane _ _)⟩,
    isWeaklyConvex_and_boundary_subset_lowerChordHalfPlane_iff_slope_mono hn hx]

/-- Convex-hull epigraph intersection formula: for an `(m + 3)`-gon `P` with strictly increasing
abscissae and nondecreasing consecutive slopes, `P.hull ℝ` equals the intersection of
`lowerChordHalfPlane (P 0) (P (Fin.last (m + 2)))` with the planar epigraph of
`TauCeti.polygonalInterp (P · 0) (P · 1)` over `[P 0 0, P (Fin.last (m + 2)) 0]`. -/
theorem hull_eq_lowerChordHalfPlane_inter_planarEpigraph {m : ℕ}
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) (m + 3)}
    (hx : StrictMono (fun i : Fin (m + 3) ↦ P i 0))
    (hslope : ∀ (i : ℕ) (hi : i + 2 < m + 3),
      (P ⟨i + 1, by omega⟩ 1 - P ⟨i, by omega⟩ 1) /
          (P ⟨i + 1, by omega⟩ 0 - P ⟨i, by omega⟩ 0) ≤
        (P ⟨i + 2, hi⟩ 1 - P ⟨i + 1, by omega⟩ 1) /
          (P ⟨i + 2, hi⟩ 0 - P ⟨i + 1, by omega⟩ 0)) :
    P.hull ℝ = lowerChordHalfPlane (P 0) (P (Fin.last (m + 2))) ∩
        planarEpigraph (Icc (P 0 0) (P (Fin.last (m + 2)) 0))
          (TauCeti.polygonalInterp (fun i ↦ P i 0) (fun i ↦ P i 1)) := by
  let x : Fin ((m + 1) + 2) → ℝ := fun i ↦ P i 0
  let y : Fin ((m + 1) + 2) → ℝ := fun i ↦ P i 1
  have hmono : Monotone (nodalSlope x y) := monotone_fin_iff_le_succ.mpr fun i hi ↦ by
    simp only [nodalSlope_def, x, y]; exact hslope i (by omega)
  have hepi_conv := (convexOn_iff_convex_planarEpigraph (convex_Icc _ _)).mp
    ((convexOn_polygonalInterp_Icc_iff hx y).mpr hmono)
  refine Subset.antisymm ?_ ?_
  · rw [Polygon.hull_def]
    refine convexHull_min ?_ ((convex_lowerChordHalfPlane _ _).inter hepi_conv)
    rintro _ ⟨k, rfl⟩
    have hk_mem : x k ∈ Icc (x 0) (x (Fin.last (m + 2))) :=
      ⟨hx.monotone (Fin.zero_le k), hx.monotone (Fin.le_last k)⟩
    have hk_node := TauCeti.polygonalInterp_node hx y k
    refine ⟨mem_lowerChordHalfPlane_iff.mpr ?_, mem_planarEpigraph_iff.mpr ⟨hk_mem, hk_node.le⟩⟩
    have hch := polygonalInterp_le_chord hx hmono hk_mem; rwa [hk_node] at hch
  · rintro z ⟨hz_low, hz_epi⟩
    rw [mem_lowerChordHalfPlane_iff] at hz_low
    obtain ⟨hz_Icc, hz_ge⟩ := mem_planarEpigraph_iff.mp hz_epi
    have hsub : Order.IsStrictIntervalSubdivision x (x 0) (x (Fin.last (m + 2))) :=
      Order.isStrictIntervalSubdivision_iff.mpr ⟨hx, rfl, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp
      ((hsub.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos (m + 1))).symm ▸ hz_Icc)
    have hxk_pos : 0 < x k.succ - x k.castSucc := sub_pos.mpr (hx k.castSucc_lt_succ)
    let tk : ℝ := (x k.succ - z 0) / (x k.succ - x k.castSucc)
    have htk : tk ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hk.2) hxk_pos.le,
      (div_le_one hxk_pos).mpr (by linarith [hk.1])⟩
    have hzx_eq : tk * x k.castSucc + (1 - tk) * x k.succ = z 0 := by
      linarith [div_mul_cancel₀ (x k.succ - z 0) hxk_pos.ne']
    let qLow : EuclideanSpace ℝ (Fin 2) := tk • P k.castSucc + (1 - tk) • P k.succ
    have hqLow_hull : qLow ∈ P.hull ℝ :=
      (P.convex_hull ℝ) (P.apply_mem_hull ℝ k.castSucc) (P.apply_mem_hull ℝ k.succ)
        htk.1 (sub_nonneg.mpr htk.2) (by ring)
    have hqLow_0 : qLow 0 = z 0 := by simpa [qLow, PiLp.add_apply, PiLp.smul_apply, x] using hzx_eq
    have hqLow_1 : qLow 1 = TauCeti.polygonalInterp x y (z 0) := by
      rw [← hzx_eq, polygonalInterp_barycentric hx y k htk]
      simp [qLow, PiLp.add_apply, PiLp.smul_apply, y]
    have hspan_pos : 0 < x (Fin.last (m + 2)) - x 0 :=
      sub_pos.mpr (hx (by rw [Fin.lt_def]; dsimp; omega))
    let u : ℝ := (z 0 - x 0) / (x (Fin.last (m + 2)) - x 0)
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hz_Icc.1) hspan_pos.le,
      (div_le_one hspan_pos).mpr (by linarith [hz_Icc.2])⟩
    let qHigh : EuclideanSpace ℝ (Fin 2) := (1 - u) • P 0 + u • P (Fin.last (m + 2))
    have hqHigh_hull : qHigh ∈ P.hull ℝ :=
      (P.convex_hull ℝ) (P.apply_mem_hull ℝ 0) (P.apply_mem_hull ℝ (Fin.last (m + 2)))
        (sub_nonneg.mpr hu.2) hu.1 (by ring)
    have hqHigh_0 : qHigh 0 = z 0 := by
      change (1 - u) * x 0 + u * x (Fin.last (m + 2)) = z 0
      linarith [div_mul_cancel₀ (z 0 - x 0) hspan_pos.ne']
    have hqHigh_1 : qHigh 1 = y 0 +
        ((z 0 - x 0) / (x (Fin.last (m + 2)) - x 0)) * (y (Fin.last (m + 2)) - y 0) := by
      simp only [qHigh, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, y]; ring
    rcases eq_or_lt_of_le (hz_ge.trans hz_low) with heq_y | hlt_y
    · convert hqLow_hull using 1; ext c; fin_cases c
      · exact hqLow_0.symm
      · simp only [Fin.mk_one, Fin.isValue]; linarith [hqLow_1]
    · have hdy_pos : 0 < qHigh 1 - qLow 1 := by rw [hqHigh_1, hqLow_1]; exact sub_pos.mpr hlt_y
      let s : ℝ := (z 1 - qLow 1) / (qHigh 1 - qLow 1)
      have hs0 : 0 ≤ s := div_nonneg (by rw [hqLow_1]; linarith) hdy_pos.le
      have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr ((div_le_one hdy_pos).mpr (by rw [hqHigh_1]; linarith))
      have hz_comb : (1 - s) • qLow + s • qHigh = z := by
        ext c; fin_cases c
        · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            hqLow_0, hqHigh_0]; ring
        · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linarith [div_mul_cancel₀ (z 1 - qLow 1) hdy_pos.ne']
      exact hz_comb ▸ (P.convex_hull ℝ) hqLow_hull hqHigh_hull hs1 hs0 (by ring)

private lemma areaForm_triple_pos_of_strictMono_nodalSlope {m : ℕ}
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) (m + 3)}
    (hx : StrictMono (fun i : Fin (m + 3) ↦ P i 0))
    (hs : StrictMono (nodalSlope (fun i : Fin ((m + 1) + 2) ↦ P i 0)
      (fun i : Fin ((m + 1) + 2) ↦ P i 1)))
    {a b c : Fin (m + 3)} (hab : a < b) (hbc : b < c) :
    0 < stdPlaneOrientation.areaForm (P b - P a) (P c - P a) := by
  let x : Fin ((m + 1) + 2) → ℝ := fun i ↦ P i 0
  let y : Fin ((m + 1) + 2) → ℝ := fun i ↦ P i 1
  have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc
  let aR : Fin (m + 2) := ⟨a.val, by have := c.isLt; omega⟩
  let bL : Fin (m + 2) := ⟨b.val - 1, by have := c.isLt; omega⟩
  let bR : Fin (m + 2) := ⟨b.val, by have := c.isLt; omega⟩
  let cL : Fin (m + 2) := ⟨c.val - 1, by have := c.isLt; omega⟩
  have ha_mem : x a ∈ Icc (x aR.castSucc) (x aR.succ) := by
    rw [← (by ext; rfl : aR.castSucc = a)]; exact ⟨le_rfl, (hx aR.castSucc_lt_succ).le⟩
  have hbL_mem : x b ∈ Icc (x bL.castSucc) (x bL.succ) := by
    rw [← (by ext; dsimp [bL]; omega : bL.succ = b)]; exact ⟨(hx bL.castSucc_lt_succ).le, le_rfl⟩
  have hbR_mem : x b ∈ Icc (x bR.castSucc) (x bR.succ) := by
    rw [← (by ext; rfl : bR.castSucc = b)]; exact ⟨le_rfl, (hx bR.castSucc_lt_succ).le⟩
  have hc_mem : x c ∈ Icc (x cL.castSucc) (x cL.succ) := by
    rw [← (by ext; dsimp [cL]; omega : cL.succ = c)]; exact ⟨(hx cL.castSucc_lt_succ).le, le_rfl⟩
  have hsec1 := (nodalSlope_le_secant_and_secant_le_nodalSlope hx hs.monotone
    (show aR ≤ bL by rw [Fin.le_def]; dsimp [aR, bL]; omega) ha_mem hbL_mem (hx hab)).2
  have hsec2 := (nodalSlope_le_secant_and_secant_le_nodalSlope hx hs.monotone
    (show bR ≤ cL by rw [Fin.le_def]; dsimp [bR, cL]; omega) hbR_mem hc_mem (hx hbc)).1
  rw [TauCeti.polygonalInterp_node hx y a, TauCeti.polygonalInterp_node hx y b] at hsec1
  rw [TauCeti.polygonalInterp_node hx y b, TauCeti.polygonalInterp_node hx y c] at hsec2
  have hlt : nodalSlope x y bL < nodalSlope x y bR := hs (by rw [Fin.lt_def]; dsimp [bL, bR]; omega)
  exact (areaForm_consec_pos_iff_slope_lt (hx hab) (hx hbc)).mpr
    (hsec1.trans_lt (hlt.trans_le hsec2))

/-- Strict two-dimensional `n`-gon slope characterization: for `3 ≤ n` and strictly increasing
abscissae `P i 0`, `P` is strictly positively convex under `stdPlaneOrientation` if and only if its
consecutive edge slopes are strictly increasing. -/
theorem isStrictlyPosConvex_iff_slope_strictMono {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hx : StrictMono (fun i : Fin n ↦ P i 0)) :
    P.IsStrictlyPosConvex stdPlaneOrientation ↔
      ∀ (i : ℕ) (hi : i + 2 < n),
        (P ⟨i + 1, by omega⟩ 1 - P ⟨i, by omega⟩ 1) /
            (P ⟨i + 1, by omega⟩ 0 - P ⟨i, by omega⟩ 0) <
          (P ⟨i + 2, hi⟩ 1 - P ⟨i + 1, by omega⟩ 1) /
            (P ⟨i + 2, hi⟩ 0 - P ⟨i + 1, by omega⟩ 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  refine ⟨fun h i hi ↦ ?_, fun hstrict ↦ ?_⟩
  · have hmem := h.vertex_mem_openEdgeHalfPlane ⟨i, by omega⟩ ⟨i + 2, hi⟩
      (by simp [Fin.ext_iff]) (by rw [finRotate_of_add_one_lt (by omega)]; simp [Fin.ext_iff])
    rwa [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def,
      finRotate_of_add_one_lt (by omega), vsub_eq_sub, vsub_eq_sub,
      areaForm_consec_pos_iff_slope_lt
        (hx (by rw [Fin.lt_def]; dsimp; omega)) (hx (by rw [Fin.lt_def]; dsimp; omega))] at hmem
  · have hs : StrictMono (nodalSlope (fun i : Fin ((m + 1) + 2) ↦ P i 0)
        (fun i : Fin ((m + 1) + 2) ↦ P i 1)) :=
      strictMono_fin_iff_lt_succ.mpr fun i hi ↦ by
        simp only [nodalSlope_def]; exact hstrict i (by omega)
    refine ⟨hn, fun i k hki hkr ↦ ?_⟩; revert hki hkr
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> intro hki hkr
    · rw [finRotate_last] at hkr
      rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, finRotate_last,
        vsub_eq_sub, vsub_eq_sub]
      have hpos := areaForm_triple_pos_of_strictMono_nodalSlope hx hs
        (Fin.pos_iff_ne_zero.mpr hkr) ((Fin.le_last k).lt_of_ne hki)
      rwa [show stdPlaneOrientation.areaForm (P 0 - P (Fin.last (m + 2)))
          (P k - P (Fin.last (m + 2))) =
          stdPlaneOrientation.areaForm (P k - P 0) (P (Fin.last (m + 2)) - P 0) by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring]
    · rw [Fin.finRotate_castSucc] at hkr
      rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, Fin.finRotate_castSucc,
        vsub_eq_sub, vsub_eq_sub]
      rcases lt_or_gt_of_ne hki with hk_lt | hk_gt
      · have hpos := areaForm_triple_pos_of_strictMono_nodalSlope hx hs hk_lt j.castSucc_lt_succ
        rwa [show stdPlaneOrientation.areaForm (P j.succ - P j.castSucc) (P k - P j.castSucc) =
            stdPlaneOrientation.areaForm (P j.castSucc - P k) (P j.succ - P k) by
          simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring]
      · exact areaForm_triple_pos_of_strictMono_nodalSlope hx hs j.castSucc_lt_succ
          (lt_of_le_of_ne (by
            rw [Fin.le_def, Fin.val_succ]; rw [Fin.lt_def, Fin.val_castSucc] at hk_gt; omega)
            hkr.symm)

/-- Strict two-dimensional `n`-gon lower half-space theorem: under `3 ≤ n` and
`StrictMono (P · 0)`, `P` is strictly convex with `P.boundary ℝ` contained in
`lowerChordHalfPlane (P ⟨0, _⟩) (P ⟨n - 1, _⟩)` if and only if its consecutive edge slopes are
strictly increasing. -/
theorem isStrictlyConvex_and_boundary_subset_lowerChordHalfPlane_iff_slope_strictMono {n : ℕ}
    (hn : 3 ≤ n) {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hx : StrictMono (fun i : Fin n ↦ P i 0)) :
    (IsStrictlyConvex stdPlaneOrientation P ∧
        P.boundary ℝ ⊆ lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩)) ↔
      ∀ (i : ℕ) (hi : i + 2 < n),
        (P ⟨i + 1, by omega⟩ 1 - P ⟨i, by omega⟩ 1) /
            (P ⟨i + 1, by omega⟩ 0 - P ⟨i, by omega⟩ 0) <
          (P ⟨i + 2, hi⟩ 1 - P ⟨i + 1, by omega⟩ 1) /
            (P ⟨i + 2, hi⟩ 0 - P ⟨i + 1, by omega⟩ 0) := by
  have hx_span : P ⟨0, by omega⟩ 0 < P ⟨n - 1, by omega⟩ 0 := hx (by rw [Fin.lt_def]; dsimp; omega)
  refine ⟨?_, fun hstrict ↦ ⟨isStrictlyConvex_of_isStrictlyPosConvex
    ((isStrictlyPosConvex_iff_slope_strictMono hn hx).mpr hstrict),
    ((isWeaklyConvex_and_boundary_subset_lowerChordHalfPlane_iff_slope_mono hn hx).mpr
      fun i hi ↦ (hstrict i hi).le).2⟩⟩
  rintro ⟨hpos | hneg, hb⟩
  · exact (isStrictlyPosConvex_iff_slope_strictMono hn hx).mp hpos
  · exfalso
    have hopen := hneg.vertex_mem_openEdgeHalfPlane ⟨n - 1, by omega⟩ ⟨1, by omega⟩
      (by simp [Fin.ext_iff]; omega)
      (by rw [finRotate_pred_eq_zero (by omega)]; simp [Fin.ext_iff])
    have hclosed : P ⟨1, by omega⟩ ∈
        P.closedEdgeHalfPlane stdPlaneOrientation ⟨n - 1, by omega⟩ := by
      rw [closedEdgeHalfPlane_last_eq_lowerChordHalfPlane (by omega) hx_span]
      exact hb (P.apply_mem_boundary ℝ ⟨1, by omega⟩)
    rw [Polygon.mem_openEdgeHalfPlane_iff, Orientation.areaForm_neg_orientation,
      LinearMap.neg_apply, LinearMap.neg_apply] at hopen
    rw [Polygon.mem_closedEdgeHalfPlane_iff] at hclosed; linarith

end LowerChordTheorem

open Polygon

/-! ### 4. Counterexample and sharp endpoint-relaxed characterization -/

section Counterexample

/-- Four-vertex counterexample `((0, 0), (0, 2), (1, 0), (2, 1))` in `EuclideanSpace ℝ (Fin 2)`
whose abscissae satisfy `0 ≤ 0 < 1 < 2` and whose well-defined interior slopes satisfy `-2 ≤ 1`,
yet whose upward left vertical edge forces a self-crossing between edges `1` and `3`. -/
noncomputable def remark13Counterexample : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[0, 2], !₂[1, 0], !₂[2, 1]]⟩

theorem remark13Counterexample_def :
    remark13Counterexample = ⟨![!₂[0, 0], !₂[0, 2], !₂[1, 0], !₂[2, 1]]⟩ := by rfl

@[simp, grind =] theorem remark13Counterexample_zero :
    remark13Counterexample 0 = !₂[0, 0] := by rfl
@[simp, grind =] theorem remark13Counterexample_one :
    remark13Counterexample 1 = !₂[0, 2] := by rfl
@[simp, grind =] theorem remark13Counterexample_two :
    remark13Counterexample 2 = !₂[1, 0] := by rfl
@[simp, grind =] theorem remark13Counterexample_three :
    remark13Counterexample 3 = !₂[2, 1] := by rfl

/-- All four vertices of `Polygon.remark13Counterexample` are pairwise distinct. -/
theorem injective_remark13Counterexample : Function.Injective remark13Counterexample := by
  intro i j hij
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hij
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hij
  fin_cases i <;> fin_cases j <;> simp at h0 h1 ⊢

/-- Every edge of `Polygon.remark13Counterexample` has distinct endpoints. -/
theorem hasNondegenerateEdges_remark13Counterexample :
    remark13Counterexample.HasNondegenerateEdges := fun i heq ↦ by
  have hij := injective_remark13Counterexample heq; fin_cases i <;> simp [finRotate_apply] at hij

/-- The abscissae of `Polygon.remark13Counterexample` satisfy `x 0 ≤ x 1 < x 2 < x 3`. -/
theorem abscissa_order_remark13Counterexample :
    remark13Counterexample 0 0 ≤ remark13Counterexample 1 0 ∧
      remark13Counterexample 1 0 < remark13Counterexample 2 0 ∧
      remark13Counterexample 2 0 < remark13Counterexample 3 0 := by simp

/-- The consecutive non-vertical segments `P 1 P 2` and `P 2 P 3` of
`Polygon.remark13Counterexample` have nondecreasing slopes (`-2 ≤ 1`). -/
theorem interior_slope_le_remark13Counterexample :
    (remark13Counterexample 2 1 - remark13Counterexample 1 1) /
        (remark13Counterexample 2 0 - remark13Counterexample 1 0) ≤
      (remark13Counterexample 3 1 - remark13Counterexample 2 1) /
        (remark13Counterexample 3 0 - remark13Counterexample 2 0) := by simp; norm_num

/-- Vertex `1` (`(0, 2)`) of `Polygon.remark13Counterexample` lies outside
`lowerChordHalfPlane (remark13Counterexample 0) (remark13Counterexample 3)`. -/
theorem apply_one_notMem_lowerChordHalfPlane_remark13Counterexample :
    remark13Counterexample 1 ∉
      lowerChordHalfPlane (remark13Counterexample 0) (remark13Counterexample 3) := by
  simp [mem_lowerChordHalfPlane_iff]

/-- Opposite edges `1` and `3` of `Polygon.remark13Counterexample` intersect at `(4 / 5, 2 / 5)`. -/
theorem mem_edgeSet_inter_remark13Counterexample :
    (!₂[(4 / 5 : ℝ), (2 / 5 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈
      remark13Counterexample.edgeSet ℝ 1 ∩ remark13Counterexample.edgeSet ℝ 3 := by
  refine ⟨⟨4 / 5, ⟨by norm_num, by norm_num⟩, ?_⟩, ⟨3 / 5, ⟨by norm_num, by norm_num⟩, ?_⟩⟩ <;>
    { ext c; fin_cases c <;> simp [finRotate_apply, AffineMap.lineMap_apply_module] <;> norm_num }

/-- `Polygon.remark13Counterexample` is self-crossing and therefore not simple over `ℝ`. -/
theorem not_isSimple_remark13Counterexample : ¬ remark13Counterexample.IsSimple ℝ := fun hs ↦ by
  obtain ⟨h1, h3⟩ := mem_edgeSet_inter_remark13Counterexample
  rcases hs.eq_vertex_of_mem_edgeSet (by decide : (1 : Fin 4) ≠ 3) h1 h3 with ⟨he, -⟩ | ⟨he, -⟩ <;>
    simp [finRotate_apply] at he

/-- `Polygon.remark13Counterexample` is not weakly convex under either orientation. -/
theorem not_isWeaklyConvex_remark13Counterexample :
    ¬ IsWeaklyConvex stdPlaneOrientation remark13Counterexample := by
  rw [isWeaklyConvex_iff]; rintro (hpos | hneg)
  · have h02 := hpos.vertex_mem_closedEdgeHalfPlane 0 2
    simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
      remark13Counterexample_zero, remark13Counterexample_one, remark13Counterexample_two,
      vsub_eq_sub, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h02; norm_num at h02
  · have h13 := hneg.vertex_mem_closedEdgeHalfPlane 1 3
    simp only [mem_closedEdgeHalfPlane_iff, edgeVec_def, finRotate_apply, Fin.reduceAdd,
      remark13Counterexample_one, remark13Counterexample_two, remark13Counterexample_three,
      vsub_eq_sub, PiLp.sub_apply, Orientation.areaForm_neg_orientation, LinearMap.neg_apply,
      stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h13
    norm_num at h13

/-- `Polygon.remark13Counterexample` is not strictly convex under either orientation. -/
theorem not_isStrictlyConvex_remark13Counterexample :
    ¬ IsStrictlyConvex stdPlaneOrientation remark13Counterexample :=
  fun h ↦ not_isWeaklyConvex_remark13Counterexample (IsStrictlyConvex.isWeaklyConvex h)

/-- Complete summary of the endpoint-equality counterexample `Polygon.remark13Counterexample`. -/
theorem remark13Counterexample_spec :
    Function.Injective remark13Counterexample ∧
      remark13Counterexample.HasNondegenerateEdges ∧
      remark13Counterexample 0 0 ≤ remark13Counterexample 1 0 ∧
      remark13Counterexample 1 0 < remark13Counterexample 2 0 ∧
      remark13Counterexample 2 0 ≤ remark13Counterexample 3 0 ∧
      (remark13Counterexample 2 1 - remark13Counterexample 1 1) /
          (remark13Counterexample 2 0 - remark13Counterexample 1 0) ≤
        (remark13Counterexample 3 1 - remark13Counterexample 2 1) /
          (remark13Counterexample 3 0 - remark13Counterexample 2 0) ∧
      remark13Counterexample 1 ∉
        lowerChordHalfPlane (remark13Counterexample 0) (remark13Counterexample 3) ∧
      (!₂[(4 / 5 : ℝ), (2 / 5 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈
        remark13Counterexample.edgeSet ℝ 1 ∩ remark13Counterexample.edgeSet ℝ 3 ∧
      ¬ remark13Counterexample.IsSimple ℝ ∧
      ¬ IsWeaklyConvex stdPlaneOrientation remark13Counterexample :=
  ⟨injective_remark13Counterexample, hasNondegenerateEdges_remark13Counterexample,
    abscissa_order_remark13Counterexample.1, abscissa_order_remark13Counterexample.2.1,
    abscissa_order_remark13Counterexample.2.2.le, interior_slope_le_remark13Counterexample,
    apply_one_notMem_lowerChordHalfPlane_remark13Counterexample,
    mem_edgeSet_inter_remark13Counterexample, not_isSimple_remark13Counterexample,
    not_isWeaklyConvex_remark13Counterexample⟩

end Counterexample

section EndpointRelaxed

private lemma monotone_x_of_endpointRelaxed {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hx01 : P ⟨0, by omega⟩ 0 ≤ P ⟨1, by omega⟩ 0)
    (hx_int : ∀ (i : ℕ) (hi : i + 2 < n), 0 < i → P ⟨i, by omega⟩ 0 < P ⟨i + 1, by omega⟩ 0)
    (hx_last : P ⟨n - 2, by omega⟩ 0 ≤ P ⟨n - 1, by omega⟩ 0) :
    Monotone (fun i : Fin n ↦ P i 0) :=
  monotone_fin_iff_le_succ.mpr fun i hi ↦ by
    by_cases hi0 : i = 0
    · subst hi0; exact hx01
    · by_cases hilast : i + 2 < n
      · exact (hx_int i hilast (Nat.pos_of_ne_zero hi0)).le
      · rw [show (⟨i, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ from Fin.ext (by simp; omega),
          show (⟨i + 1, hi⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext (by simp; omega)]
        exact hx_last

/-- Sharp endpoint-relaxed positive-convexity characterization: for `3 ≤ n`,
`P 0 0 ≤ P 1 0 < P 2 0 < ⋯ < P (n - 2) 0 ≤ P (n - 1) 0`, and `P 0 0 < P (n - 1) 0`, `P` is weakly
positively convex under `stdPlaneOrientation` if and only if any vertical initial edge goes
strictly downward, any vertical final edge goes strictly upward, and all consecutive non-vertical
edge pairs have nondecreasing slopes. -/
theorem isWeaklyPosConvex_iff_endpointRelaxed {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hx01 : P ⟨0, by omega⟩ 0 ≤ P ⟨1, by omega⟩ 0)
    (hx_int : ∀ (i : ℕ) (hi : i + 2 < n), 0 < i → P ⟨i, by omega⟩ 0 < P ⟨i + 1, by omega⟩ 0)
    (hx_last : P ⟨n - 2, by omega⟩ 0 ≤ P ⟨n - 1, by omega⟩ 0)
    (hx_span : P ⟨0, by omega⟩ 0 < P ⟨n - 1, by omega⟩ 0) :
    P.IsWeaklyPosConvex stdPlaneOrientation ↔
      (P ⟨0, by omega⟩ 0 = P ⟨1, by omega⟩ 0 → P ⟨1, by omega⟩ 1 < P ⟨0, by omega⟩ 1) ∧
        (P ⟨n - 2, by omega⟩ 0 = P ⟨n - 1, by omega⟩ 0 →
          P ⟨n - 2, by omega⟩ 1 < P ⟨n - 1, by omega⟩ 1) ∧
        ∀ (i : ℕ) (hi : i + 2 < n),
          P ⟨i, by omega⟩ 0 < P ⟨i + 1, by omega⟩ 0 →
          P ⟨i + 1, by omega⟩ 0 < P ⟨i + 2, hi⟩ 0 →
            (P ⟨i + 1, by omega⟩ 1 - P ⟨i, by omega⟩ 1) /
                (P ⟨i + 1, by omega⟩ 0 - P ⟨i, by omega⟩ 0) ≤
              (P ⟨i + 2, hi⟩ 1 - P ⟨i + 1, by omega⟩ 1) /
                (P ⟨i + 2, hi⟩ 0 - P ⟨i + 1, by omega⟩ 0) := by
  have hx_mono := monotone_x_of_endpointRelaxed hn hx01 hx_int hx_last
  constructor
  · intro h
    refine ⟨fun h01 ↦ ?_, fun hlast ↦ ?_, fun i hi hlt1 hlt2 ↦ ?_⟩
    · have hmem := h.vertex_mem_closedEdgeHalfPlane ⟨0, by omega⟩ ⟨n - 1, by omega⟩
      have hidx : finRotate n ⟨0, by omega⟩ = ⟨1, by omega⟩ := finRotate_of_add_one_lt (by omega)
      rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, hidx, vsub_eq_sub,
        vsub_eq_sub, stdPlaneOrientation_areaForm_apply] at hmem
      simp only [PiLp.sub_apply] at hmem; rw [← h01, sub_self, zero_mul, zero_sub] at hmem
      have hle : P ⟨1, by omega⟩ 1 ≤ P ⟨0, by omega⟩ 1 := by nlinarith [sub_pos.mpr hx_span]
      refine hle.lt_of_ne fun hy_eq ↦ h.hasNondegenerateEdges ⟨0, by omega⟩ ?_
      rw [hidx]; ext c; fin_cases c; exacts [h01, hy_eq.symm]
    · have hmem := h.vertex_mem_closedEdgeHalfPlane ⟨n - 2, by omega⟩ ⟨0, by omega⟩
      have hidx : finRotate n ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ :=
        (finRotate_of_add_one_lt (by omega)).trans (Fin.ext (by simp; omega))
      rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, hidx, vsub_eq_sub,
        vsub_eq_sub, stdPlaneOrientation_areaForm_apply] at hmem
      simp only [PiLp.sub_apply] at hmem; rw [hlast, sub_self, zero_mul, zero_sub] at hmem
      have hle : P ⟨n - 2, by omega⟩ 1 ≤ P ⟨n - 1, by omega⟩ 1 := by nlinarith [sub_pos.mpr hx_span]
      refine hle.lt_of_ne fun hy_eq ↦ h.hasNondegenerateEdges ⟨n - 2, by omega⟩ ?_
      rw [hidx]; ext c; fin_cases c; exacts [hlast, hy_eq]
    · have hmem := h.vertex_mem_closedEdgeHalfPlane ⟨i, by omega⟩ ⟨i + 2, hi⟩
      rwa [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def,
        finRotate_of_add_one_lt (by omega), vsub_eq_sub, vsub_eq_sub,
        areaForm_consec_nonneg_iff_slope_le hlt1 hlt2] at hmem
  · rintro ⟨hleft, hright, hslope⟩
    obtain ⟨a, ha_spec⟩ : ∃ a : ℕ, (a = 0 ∧ P ⟨0, by omega⟩ 0 < P ⟨1, by omega⟩ 0) ∨
        (a = 1 ∧ P ⟨0, by omega⟩ 0 = P ⟨1, by omega⟩ 0) :=
      (eq_or_lt_of_le hx01).elim (fun h ↦ ⟨1, Or.inr ⟨rfl, h⟩⟩) (fun h ↦ ⟨0, Or.inl ⟨rfl, h⟩⟩)
    obtain ⟨b, hb_spec⟩ : ∃ b : ℕ, (b = n - 1 ∧ P ⟨n - 2, by omega⟩ 0 < P ⟨n - 1, by omega⟩ 0) ∨
        (b = n - 2 ∧ P ⟨n - 2, by omega⟩ 0 = P ⟨n - 1, by omega⟩ 0) :=
      (eq_or_lt_of_le hx_last).elim
        (fun h ↦ ⟨n - 2, Or.inr ⟨rfl, h⟩⟩) (fun h ↦ ⟨n - 1, Or.inl ⟨rfl, h⟩⟩)
    have ha_le : a ≤ 1 := by rcases ha_spec with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    have hb_ge : n - 2 ≤ b := by rcases hb_spec with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    have hb_lt : b < n := by rcases hb_spec with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    have hxa : P ⟨a, by omega⟩ 0 = P ⟨0, by omega⟩ 0 := by
      rcases ha_spec with ⟨rfl, -⟩ | ⟨rfl, h01⟩; exacts [rfl, h01.symm]
    have hxb : P ⟨b, hb_lt⟩ 0 = P ⟨n - 1, by omega⟩ 0 := by
      rcases hb_spec with ⟨rfl, -⟩ | ⟨rfl, hlast⟩; exacts [rfl, hlast]
    have hya : P ⟨a, by omega⟩ 1 ≤ P ⟨0, by omega⟩ 1 := by
      rcases ha_spec with ⟨rfl, -⟩ | ⟨rfl, h01⟩; exacts [le_rfl, (hleft h01).le]
    have hyb : P ⟨b, hb_lt⟩ 1 ≤ P ⟨n - 1, by omega⟩ 1 := by
      rcases hb_spec with ⟨rfl, -⟩ | ⟨rfl, hlast⟩; exacts [le_rfl, (hright hlast).le]
    have hab : a < b := by
      by_contra hnot
      have hle : P ⟨b, hb_lt⟩ 0 ≤ P ⟨a, by omega⟩ 0 := hx_mono (by rw [Fin.le_def]; dsimp; omega)
      rw [hxa, hxb] at hle; exact lt_irrefl _ (hx_span.trans_le hle)
    let N : ℕ := b - a - 1
    have haN : a + (N + 1) = b := by dsimp [N]; omega
    let qx : Fin (N + 2) → ℝ := fun j ↦ P ⟨a + j.val, by have := j.isLt; omega⟩ 0
    let qy : Fin (N + 2) → ℝ := fun j ↦ P ⟨a + j.val, by have := j.isLt; omega⟩ 1
    have hstep_lt : ∀ (r : ℕ) (hr : r + 1 < n), a ≤ r → r < b →
        P ⟨r, by omega⟩ 0 < P ⟨r + 1, hr⟩ 0 := fun r hr har hrb ↦ by
      by_cases hr0 : r = 0
      · subst hr0; rcases ha_spec with ⟨-, h01⟩ | ⟨rfl, -⟩; exacts [h01, by omega]
      · by_cases hrlast : r + 2 < n
        · exact hx_int r hrlast (Nat.pos_of_ne_zero hr0)
        · rw [show (⟨r, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ from Fin.ext (by simp; omega),
            show (⟨r + 1, hr⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext (by simp; omega)]
          rcases hb_spec with ⟨-, hlast⟩ | ⟨rfl, -⟩; exacts [hlast, by omega]
    have hqx : StrictMono qx :=
      strictMono_fin_iff_lt_succ.mpr fun j hj ↦ hstep_lt (a + j) (by omega) (by omega) (by omega)
    have hqmono : Monotone (nodalSlope qx qy) := monotone_fin_iff_le_succ.mpr fun j hj ↦ by
      simp only [nodalSlope_def, Fin.val_succ, Fin.val_castSucc, qx, qy]
      simpa only [Nat.add_assoc] using hslope (a + j) (by omega)
        (hstep_lt (a + j) (by omega) (by omega) (by omega))
        (hstep_lt (a + j + 1) (by omega) (by omega) (by omega))
    have hqx0 : qx 0 = P ⟨0, by omega⟩ 0 := by dsimp [qx]; simpa using hxa
    have hqxl : qx (Fin.last (N + 1)) = P ⟨n - 1, by omega⟩ 0 := by
      dsimp [qx]; simp only [haN]; exact hxb
    have hf_le_vertex : ∀ k : Fin n, TauCeti.polygonalInterp qx qy (P k 0) ≤ P k 1 := fun k ↦ by
      by_cases hka : k.val < a
      · rw [show k = ⟨0, by omega⟩ from Fin.ext (by simp; omega), ← hqx0,
          TauCeti.polygonalInterp_node hqx qy 0]; simpa [qy] using hya
      · by_cases hkb : b < k.val
        · rw [show k = ⟨n - 1, by omega⟩ from Fin.ext (by simp; have := k.isLt; omega), ← hqxl,
            TauCeti.polygonalInterp_node hqx qy (Fin.last (N + 1))]
          dsimp [qy]; simp only [haN]; exact hyb
        · let j : Fin (N + 2) := ⟨k.val - a, by omega⟩
          have hj_eq : (⟨a + j.val, by have := j.isLt; omega⟩ : Fin n) = k :=
            Fin.ext (by simp [j]; omega)
          rw [← congrArg (fun idx ↦ P idx 0) hj_eq, TauCeti.polygonalInterp_node hqx qy j]
          exact (congrArg (fun idx ↦ P idx 1) hj_eq).le
    have hnd : P.HasNondegenerateEdges := fun i heq ↦ by
      by_cases hi_last : i.val = n - 1
      · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by simp; omega),
          finRotate_pred_eq_zero (by omega)] at heq
        exact hx_span.ne' (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq)
      · by_cases hia : i.val < a
        · rcases ha_spec with ⟨rfl, -⟩ | ⟨rfl, h01⟩; · omega
          rw [show i = ⟨0, by omega⟩ from Fin.ext (by simp; omega),
            finRotate_of_add_one_lt (by omega)] at heq
          exact (hleft h01).ne' (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq)
        · by_cases hib : b ≤ i.val
          · rcases hb_spec with ⟨rfl, -⟩ | ⟨rfl, hlast⟩; · have := i.isLt; omega
            have hrot : finRotate n ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ :=
              (finRotate_of_add_one_lt (by omega)).trans (Fin.ext (by simp; omega))
            rw [show i = ⟨n - 2, by omega⟩ from Fin.ext (by simp; have := i.isLt; omega),
              hrot] at heq
            exact (hright hlast).ne (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq)
          · have hi_lt : i.val + 1 < n := by have := i.isLt; omega
            rw [finRotate_of_add_one_lt hi_lt] at heq
            exact (hstep_lt i.val hi_lt (by omega) (by omega)).ne
              (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq)
    refine ⟨hnd, fun i k ↦ ?_⟩
    have hk_Icc : P k 0 ∈ Icc (qx 0) (qx (Fin.last (N + 1))) := by
      rw [hqx0, hqxl]
      exact ⟨hx_mono (by rw [Fin.le_def]; dsimp; omega),
        hx_mono (by rw [Fin.le_def]; dsimp; have := k.isLt; omega)⟩
    by_cases hi_last : i.val = n - 1
    · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by simp; omega),
        closedEdgeHalfPlane_last_eq_lowerChordHalfPlane (by omega) hx_span,
        mem_lowerChordHalfPlane_iff]
      by_cases hk0 : k = ⟨0, by omega⟩; · rw [hk0]; simp
      by_cases hkl : k = ⟨n - 1, by omega⟩
      · rw [hkl, div_self (sub_pos.mpr hx_span).ne']; linarith
      · have hka : a ≤ k.val := by
          have : k.val ≠ 0 := fun h0 ↦ hk0 (Fin.ext (by simp; omega)); omega
        have hkb : k.val ≤ b := by
          have := k.isLt; have : k.val ≠ n - 1 := fun hl ↦ hkl (Fin.ext (by simp; omega)); omega
        let j : Fin (N + 2) := ⟨k.val - a, by omega⟩
        have hj_eq : (⟨a + j.val, by have := j.isLt; omega⟩ : Fin n) = k :=
          Fin.ext (by simp [j]; omega)
        have hfk : TauCeti.polygonalInterp qx qy (P k 0) = P k 1 := by
          rw [← congrArg (fun idx ↦ P idx 0) hj_eq, TauCeti.polygonalInterp_node hqx qy j]
          exact congrArg (fun idx ↦ P idx 1) hj_eq
        have hch := polygonalInterp_le_chord hqx hqmono hk_Icc
        rw [hfk, hqx0, hqxl, show qy 0 = P ⟨a, by omega⟩ 1 by simp [qy],
          show qy (Fin.last (N + 1)) = P ⟨b, hb_lt⟩ 1 by dsimp [qy]; simp only [haN]] at hch
        have hden_pos : 0 < P ⟨n - 1, by omega⟩ 0 - P ⟨0, by omega⟩ 0 := sub_pos.mpr hx_span
        set t : ℝ := (P k 0 - P ⟨0, by omega⟩ 0) / (P ⟨n - 1, by omega⟩ 0 - P ⟨0, by omega⟩ 0)
        have ht0 : 0 ≤ t :=
          div_nonneg (sub_nonneg.mpr (by rw [← hqx0]; exact hk_Icc.1)) hden_pos.le
        have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hden_pos).mpr
          (by rw [← hqxl]; linarith [hk_Icc.2]))
        nlinarith [show P ⟨a, by omega⟩ 1 + t * (P ⟨b, hb_lt⟩ 1 - P ⟨a, by omega⟩ 1) =
            (1 - t) * P ⟨a, by omega⟩ 1 + t * P ⟨b, hb_lt⟩ 1 by ring,
          show P ⟨0, by omega⟩ 1 + t * (P ⟨n - 1, by omega⟩ 1 - P ⟨0, by omega⟩ 1) =
            (1 - t) * P ⟨0, by omega⟩ 1 + t * P ⟨n - 1, by omega⟩ 1 by ring]
    · by_cases hia : i.val < a
      · rcases ha_spec with ⟨rfl, -⟩ | ⟨rfl, h01⟩; · omega
        rw [show i = ⟨0, by omega⟩ from Fin.ext (by simp; omega),
          Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def,
          finRotate_of_add_one_lt (by omega), vsub_eq_sub, vsub_eq_sub,
          stdPlaneOrientation_areaForm_apply]
        simp only [PiLp.sub_apply]; rw [← h01, sub_self, zero_mul, zero_sub]
        nlinarith [hleft h01, show P ⟨0, by omega⟩ 0 ≤ P k 0 from
          hx_mono (by rw [Fin.le_def]; dsimp; omega)]
      · by_cases hib : b ≤ i.val
        · rcases hb_spec with ⟨rfl, -⟩ | ⟨rfl, hlast⟩; · have := i.isLt; omega
          have hrot : finRotate n ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ :=
            (finRotate_of_add_one_lt (by omega)).trans (Fin.ext (by simp; omega))
          rw [show i = ⟨n - 2, by omega⟩ from Fin.ext (by simp; have := i.isLt; omega),
            Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, hrot,
            vsub_eq_sub, vsub_eq_sub, stdPlaneOrientation_areaForm_apply]
          simp only [PiLp.sub_apply]; rw [hlast, sub_self, zero_mul, zero_sub]
          nlinarith [hright hlast, show P k 0 ≤ P ⟨n - 1, by omega⟩ 0 from
            hx_mono (by rw [Fin.le_def]; dsimp; have := k.isLt; omega)]
        · have hi_lt : i.val + 1 < n := by have := i.isLt; omega
          let j : Fin (N + 1) := ⟨i.val - a, by omega⟩
          rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def,
            finRotate_of_add_one_lt hi_lt, vsub_eq_sub, vsub_eq_sub,
            areaForm_interior_nonneg_iff (hstep_lt i.val hi_lt (by omega) (by omega))]
          have hsup := nodal_line_le_polygonalInterp hqx hqmono j hk_Icc
          rw [nodalSlope_def] at hsup; dsimp only [qx, qy] at hsup
          rw [show (⟨a + j.castSucc.val, by omega⟩ : Fin n) = i from Fin.ext (by simp [j]; omega),
            show (⟨a + j.succ.val, by omega⟩ : Fin n) = ⟨i.val + 1, hi_lt⟩ from
              Fin.ext (by simp [j]; omega)] at hsup
          exact hsup.trans (hf_le_vertex k)

/-- Sharp endpoint-relaxed unoriented lower chord half-space theorem: under `3 ≤ n`,
`P 0 0 ≤ P 1 0 < P 2 0 < ⋯ < P (n - 2) 0 ≤ P (n - 1) 0`, and `P 0 0 < P (n - 1) 0`, `P` is a
weakly convex `n`-gon whose boundary lies in `lowerChordHalfPlane (P ⟨0, _⟩) (P ⟨n - 1, _⟩)` if and
only if any vertical left edge goes strictly downward, any vertical right edge goes strictly upward,
and consecutive non-vertical edge slopes are nondecreasing. -/
theorem isWeaklyConvex_and_boundary_subset_lowerChordHalfPlane_iff_endpointRelaxed {n : ℕ}
    (hn : 3 ≤ n) {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hx01 : P ⟨0, by omega⟩ 0 ≤ P ⟨1, by omega⟩ 0)
    (hx_int : ∀ (i : ℕ) (hi : i + 2 < n), 0 < i → P ⟨i, by omega⟩ 0 < P ⟨i + 1, by omega⟩ 0)
    (hx_last : P ⟨n - 2, by omega⟩ 0 ≤ P ⟨n - 1, by omega⟩ 0)
    (hx_span : P ⟨0, by omega⟩ 0 < P ⟨n - 1, by omega⟩ 0) :
    (IsWeaklyConvex stdPlaneOrientation P ∧
        P.boundary ℝ ⊆ lowerChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩)) ↔
      (P ⟨0, by omega⟩ 0 = P ⟨1, by omega⟩ 0 → P ⟨1, by omega⟩ 1 < P ⟨0, by omega⟩ 1) ∧
        (P ⟨n - 2, by omega⟩ 0 = P ⟨n - 1, by omega⟩ 0 →
          P ⟨n - 2, by omega⟩ 1 < P ⟨n - 1, by omega⟩ 1) ∧
        ∀ (i : ℕ) (hi : i + 2 < n),
          P ⟨i, by omega⟩ 0 < P ⟨i + 1, by omega⟩ 0 →
          P ⟨i + 1, by omega⟩ 0 < P ⟨i + 2, hi⟩ 0 →
            (P ⟨i + 1, by omega⟩ 1 - P ⟨i, by omega⟩ 1) /
                (P ⟨i + 1, by omega⟩ 0 - P ⟨i, by omega⟩ 0) ≤
              (P ⟨i + 2, hi⟩ 1 - P ⟨i + 1, by omega⟩ 1) /
                (P ⟨i + 2, hi⟩ 0 - P ⟨i + 1, by omega⟩ 0) := by
  refine ⟨?_, fun hrhs ↦ ?_⟩
  · rintro ⟨hpos | hneg, hb⟩
    · exact (isWeaklyPosConvex_iff_endpointRelaxed hn hx01 hx_int hx_last hx_span).mp hpos
    · have hline := vertex_eq_chord_of_neg_posConvex_of_boundary_subset (by omega) hx_span hneg hb
      refine ⟨fun h01 ↦ ?_, fun hlast ↦ ?_, fun i hi hlt1 hlt2 ↦ ?_⟩
      · exfalso; refine hneg.hasNondegenerateEdges ⟨0, by omega⟩ ?_
        rw [finRotate_of_add_one_lt (by omega)]
        have hy1 := hline ⟨1, by omega⟩; rw [← h01, sub_self, zero_div, zero_mul, add_zero] at hy1
        ext c; fin_cases c; exacts [h01, hy1.symm]
      · exfalso; refine hneg.hasNondegenerateEdges ⟨n - 2, by omega⟩ ?_
        have hrot : finRotate n ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ :=
          (finRotate_of_add_one_lt (by omega)).trans (Fin.ext (by simp; omega))
        rw [hrot]
        have hy_n2 := hline ⟨n - 2, by omega⟩; rw [hlast] at hy_n2
        ext c; fin_cases c; exacts [hlast, hy_n2.trans (hline ⟨n - 1, by omega⟩).symm]
      · rw [secant_eq_chord_slope_of_neg_posConvex (by omega) hx_span hneg hb
            ⟨i, by omega⟩ ⟨i + 1, by omega⟩ hlt1,
          secant_eq_chord_slope_of_neg_posConvex (by omega) hx_span hneg hb
            ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ hlt2]
  · have hpos := (isWeaklyPosConvex_iff_endpointRelaxed hn hx01 hx_int hx_last hx_span).mpr hrhs
    refine ⟨isWeaklyConvex_of_isWeaklyPosConvex hpos, (P.boundary_subset_hull ℝ).trans ?_⟩
    rw [← closedEdgeHalfPlane_last_eq_lowerChordHalfPlane (by omega) hx_span]
    exact (Polygon.hull_subset_iInter_closedEdgeHalfPlane hpos).trans
      (iInter_subset (fun j : Fin n ↦ P.closedEdgeHalfPlane stdPlaneOrientation j)
        ⟨n - 1, by omega⟩)

/-- Intended-domain witness with both left and right vertical edges active simultaneously: the
cyclically shifted unit square `((0, 1), (0, 0), (1, 0), (1, 1))` (`Polygon.rotate^[3]` of
`Polygon.unitSquarePolygon`) satisfies `x 0 = x 1 = 0 < 1 = x 2 = x 3`, downward left vertical
edge, upward right vertical edge, weak convexity, and containment in `lowerChordHalfPlane`. -/
theorem rotate_three_unitSquarePolygon_endpointRelaxed :
    let P := (Polygon.rotate^[3] Polygon.unitSquarePolygon)
    P 0 = !₂[0, 1] ∧ P 1 = !₂[0, 0] ∧ P 2 = !₂[1, 0] ∧ P 3 = !₂[1, 1] ∧
      P 0 0 = P 1 0 ∧ P 1 0 < P 2 0 ∧ P 2 0 = P 3 0 ∧
      IsWeaklyConvex stdPlaneOrientation P ∧
      P.boundary ℝ ⊆ lowerChordHalfPlane (P 0) (P 3) := by
  dsimp only; set P := (Polygon.rotate^[3] Polygon.unitSquarePolygon)
  have h0 : P 0 = !₂[0, 1] := by simp [P, Function.iterate_succ_apply', finRotate_apply]
  have h1 : P 1 = !₂[0, 0] := by simp [P, Function.iterate_succ_apply', finRotate_apply]
  have h2 : P 2 = !₂[1, 0] := by simp [P, Function.iterate_succ_apply', finRotate_apply]
  have h3 : P 3 = !₂[1, 1] := by simp [P, Function.iterate_succ_apply', finRotate_apply]
  have hx_int : ∀ (i : ℕ) (hi : i + 2 < 4), 0 < i → P ⟨i, by omega⟩ 0 < P ⟨i + 1, by omega⟩ 0 := by
    intro i hi hpos; obtain rfl : i = 1 := by omega
    change P 1 0 < P 2 0; simp [h1, h2]
  have hchar := (isWeaklyConvex_and_boundary_subset_lowerChordHalfPlane_iff_endpointRelaxed
    (n := 4) (by decide) (by simp [h0, h1]) hx_int (by simp [h2, h3]) (by simp [h0, h3])).mpr
    ⟨fun _ ↦ by simp [h0, h1], fun _ ↦ by simp [h2, h3], fun i hi hlt1 hlt2 ↦ by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exfalso; change P 0 0 < P 1 0 at hlt1; simp [h0, h1] at hlt1
      · exfalso; change P 2 0 < P 3 0 at hlt2; simp [h2, h3] at hlt2⟩
  exact ⟨h0, h1, h2, h3, by simp [h0, h1], by simp [h1, h2], by simp [h2, h3], hchar.1, hchar.2⟩

end EndpointRelaxed

/-! ### 5. Upper chord half-space duality via vertical reflection -/

section UpperChordDuality

private noncomputable def verticalReflectLinearMap :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[z 0, -z 1]
  map_add' u v := by ext c; fin_cases c <;> simp [add_comm]
  map_smul' r u := by ext c; fin_cases c <;> simp

private noncomputable def verticalReflectAffineMap :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  verticalReflectLinearMap.toAffineMap

@[simp] private lemma verticalReflectAffineMap_linear :
    verticalReflectAffineMap.linear = verticalReflectLinearMap := rfl
@[simp] private lemma verticalReflectAffineMap_apply_zero (z : EuclideanSpace ℝ (Fin 2)) :
    verticalReflectAffineMap z 0 = z 0 := rfl
@[simp] private lemma verticalReflectAffineMap_apply_one (z : EuclideanSpace ℝ (Fin 2)) :
    verticalReflectAffineMap z 1 = -z 1 := rfl

private lemma verticalReflectAffineMap_involutive :
    Function.Involutive verticalReflectAffineMap := fun z ↦ by
  ext c; fin_cases c <;> simp [verticalReflectAffineMap, verticalReflectLinearMap]

private lemma det_verticalReflectLinearMap : LinearMap.det verticalReflectLinearMap = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [b, LinearMap.toMatrix_apply, verticalReflectLinearMap]

private lemma areaForm_verticalReflect (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (verticalReflectLinearMap u) (verticalReflectLinearMap v) =
      (-stdPlaneOrientation).areaForm u v := by
  rw [Orientation.areaForm_comp_linearMap, det_verticalReflectLinearMap,
    Orientation.areaForm_neg_orientation, LinearMap.neg_apply, LinearMap.neg_apply]; ring

private lemma map_verticalReflect_isWeaklyPosConvex_iff {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (P.map verticalReflectAffineMap).IsWeaklyPosConvex stdPlaneOrientation ↔
      P.IsWeaklyPosConvex (-stdPlaneOrientation) := by
  have hinj := verticalReflectAffineMap_involutive.injective
  rw [Polygon.isWeaklyPosConvex_iff, Polygon.isWeaklyPosConvex_iff]
  refine ⟨fun ⟨hnd, hv⟩ ↦ ⟨fun i hi ↦ hnd i (by simp [hi]), fun i k ↦ ?_⟩,
    fun ⟨hnd, hv⟩ ↦ ⟨fun i hi ↦ hnd i (hinj (by simpa using hi)), fun i k ↦ ?_⟩⟩ <;>
    simpa only [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_map_affineMap,
      Polygon.map_apply, ← AffineMap.linear_apply_vsub, verticalReflectAffineMap_linear,
      areaForm_verticalReflect] using hv i k

private lemma map_verticalReflect_isStrictlyPosConvex_iff {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (P.map verticalReflectAffineMap).IsStrictlyPosConvex stdPlaneOrientation ↔
      P.IsStrictlyPosConvex (-stdPlaneOrientation) := by
  rw [Polygon.isStrictlyPosConvex_iff, Polygon.isStrictlyPosConvex_iff]
  refine ⟨fun ⟨hn, hv⟩ ↦ ⟨hn, fun i k hki hkr ↦ ?_⟩,
    fun ⟨hn, hv⟩ ↦ ⟨hn, fun i k hki hkr ↦ ?_⟩⟩ <;>
    simpa only [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_map_affineMap,
      Polygon.map_apply, ← AffineMap.linear_apply_vsub, verticalReflectAffineMap_linear,
      areaForm_verticalReflect] using hv i k hki hkr

private lemma map_map_verticalReflect {n : ℕ} (P : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (P.map verticalReflectAffineMap).map verticalReflectAffineMap = P :=
  Polygon.ext fun i ↦ by
    simp only [Polygon.map_apply]; exact verticalReflectAffineMap_involutive (P i)

private lemma map_verticalReflect_isWeaklyConvex_iff {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    IsWeaklyConvex stdPlaneOrientation (P.map verticalReflectAffineMap) ↔
      IsWeaklyConvex stdPlaneOrientation P := by
  have h1 := map_verticalReflect_isWeaklyPosConvex_iff (P.map verticalReflectAffineMap)
  rw [map_map_verticalReflect] at h1
  rw [isWeaklyConvex_iff, isWeaklyConvex_iff,
    map_verticalReflect_isWeaklyPosConvex_iff, h1.symm, or_comm]

private lemma map_verticalReflect_isStrictlyConvex_iff {n : ℕ}
    (P : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    IsStrictlyConvex stdPlaneOrientation (P.map verticalReflectAffineMap) ↔
      IsStrictlyConvex stdPlaneOrientation P := by
  have h1 := map_verticalReflect_isStrictlyPosConvex_iff (P.map verticalReflectAffineMap)
  rw [map_map_verticalReflect] at h1
  rw [isStrictlyConvex_iff, isStrictlyConvex_iff,
    map_verticalReflect_isStrictlyPosConvex_iff, h1.symm, or_comm]

private lemma mem_lowerChordHalfPlane_verticalReflect_iff {p q z : EuclideanSpace ℝ (Fin 2)} :
    verticalReflectAffineMap z ∈
        lowerChordHalfPlane (verticalReflectAffineMap p) (verticalReflectAffineMap q) ↔
      z ∈ upperChordHalfPlane p q := by
  rw [mem_lowerChordHalfPlane_iff, mem_upperChordHalfPlane_iff]
  simp only [verticalReflectAffineMap_apply_zero, verticalReflectAffineMap_apply_one,
    div_eq_mul_inv]
  rw [show -p 1 + ((z 0 - p 0) * (q 0 - p 0)⁻¹) * (-q 1 - -p 1) =
      -(p 1 + ((q 1 - p 1) * (q 0 - p 0)⁻¹) * (z 0 - p 0)) by ring]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma boundary_map_verticalReflect_subset_lowerChordHalfPlane_iff {n : ℕ} (hn : 1 ≤ n)
    (P : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (P.map verticalReflectAffineMap).boundary ℝ ⊆
        lowerChordHalfPlane ((P.map verticalReflectAffineMap) ⟨0, by omega⟩)
          ((P.map verticalReflectAffineMap) ⟨n - 1, by omega⟩) ↔
      P.boundary ℝ ⊆ upperChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩) := by
  rw [Polygon.boundary_map]; simp only [Polygon.map_apply]
  exact ⟨fun h z hz ↦ mem_lowerChordHalfPlane_verticalReflect_iff.mp (h (mem_image_of_mem _ hz)),
    fun h _ ⟨z, hz, hzx⟩ ↦ hzx ▸ mem_lowerChordHalfPlane_verticalReflect_iff.mpr (h hz)⟩

private lemma polygonalInterp_neg_y {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (y : Fin (N + 2) → ℝ) (z : ℝ) :
    TauCeti.polygonalInterp x (fun i ↦ -y i) z = -TauCeti.polygonalInterp x y z := by
  rcases le_or_gt z (x 0) with hz0 | hz0
  · rw [TauCeti.polygonalInterp_of_le_first (fun i ↦ -y i) hz0,
      TauCeti.polygonalInterp_of_le_first y hz0]
  · rcases le_or_gt z (x (Fin.last (N + 1))) with hzl | hzl
    · have hsub : Order.IsStrictIntervalSubdivision x (x 0) (x (Fin.last (N + 1))) :=
        Order.isStrictIntervalSubdivision_iff.mpr ⟨hx, rfl, rfl⟩
      have hzIcc : z ∈ Icc (x 0) (x (Fin.last (N + 1))) := ⟨hz0.le, hzl⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp
        ((hsub.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N)).symm ▸ hzIcc)
      rw [TauCeti.polygonalInterp_eq_secantAffineMap hx (fun i ↦ -y i) k hk,
        TauCeti.polygonalInterp_eq_secantAffineMap hx y k hk,
        TauCeti.secantAffineMap_apply, TauCeti.secantAffineMap_apply]
      simp only [smul_eq_mul]; ring
    · rw [TauCeti.polygonalInterp_of_last_le hx (fun i ↦ -y i) hzl.le,
        TauCeti.polygonalInterp_of_last_le hx y hzl.le]

private lemma reflect_slope_le_iff {p q r : EuclideanSpace ℝ (Fin 2)} :
    ((verticalReflectAffineMap q) 1 - (verticalReflectAffineMap p) 1) /
        ((verticalReflectAffineMap q) 0 - (verticalReflectAffineMap p) 0) ≤
      ((verticalReflectAffineMap r) 1 - (verticalReflectAffineMap q) 1) /
        ((verticalReflectAffineMap r) 0 - (verticalReflectAffineMap q) 0) ↔
      (r 1 - q 1) / (r 0 - q 0) ≤ (q 1 - p 1) / (q 0 - p 0) := by
  simp only [verticalReflectAffineMap_apply_zero, verticalReflectAffineMap_apply_one,
    div_eq_mul_inv]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma reflect_slope_lt_iff {p q r : EuclideanSpace ℝ (Fin 2)} :
    ((verticalReflectAffineMap q) 1 - (verticalReflectAffineMap p) 1) /
        ((verticalReflectAffineMap q) 0 - (verticalReflectAffineMap p) 0) <
      ((verticalReflectAffineMap r) 1 - (verticalReflectAffineMap q) 1) /
        ((verticalReflectAffineMap r) 0 - (verticalReflectAffineMap q) 0) ↔
      (r 1 - q 1) / (r 0 - q 0) < (q 1 - p 1) / (q 0 - p 0) := by
  simp only [verticalReflectAffineMap_apply_zero, verticalReflectAffineMap_apply_one,
    div_eq_mul_inv]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For `3 ≤ n` and strictly increasing abscissae `P i 0`, `P` is weakly positively convex under
`-stdPlaneOrientation` if and only if its consecutive edge slopes are nonincreasing. -/
theorem isWeaklyPosConvex_neg_iff_slope_anti {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hx : StrictMono (fun i : Fin n ↦ P i 0)) :
    P.IsWeaklyPosConvex (-stdPlaneOrientation) ↔
      ∀ (i : ℕ) (hi : i + 2 < n),
        (P ⟨i + 2, hi⟩ 1 - P ⟨i + 1, by omega⟩ 1) /
            (P ⟨i + 2, hi⟩ 0 - P ⟨i + 1, by omega⟩ 0) ≤
          (P ⟨i + 1, by omega⟩ 1 - P ⟨i, by omega⟩ 1) /
            (P ⟨i + 1, by omega⟩ 0 - P ⟨i, by omega⟩ 0) := by
  rw [← map_verticalReflect_isWeaklyPosConvex_iff,
    isWeaklyPosConvex_iff_slope_mono hn (by simpa using hx)]
  exact forall₂_congr fun i hi ↦ by simpa only [Polygon.map_apply] using reflect_slope_le_iff

/-- Dual upper chord half-space slope criterion: for `3 ≤ n` and points `P` with strictly
increasing abscissae `P 0 0 < ⋯ < P (n - 1) 0`, `P` is a weakly convex `n`-gon whose boundary lies
in `upperChordHalfPlane (P ⟨0, _⟩) (P ⟨n - 1, _⟩)` if and only if its consecutive edge slopes are
nonincreasing. -/
theorem isWeaklyConvex_and_boundary_subset_upperChordHalfPlane_iff_slope_anti {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hx : StrictMono (fun i : Fin n ↦ P i 0)) :
    (IsWeaklyConvex stdPlaneOrientation P ∧
        P.boundary ℝ ⊆ upperChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩)) ↔
      ∀ (i : ℕ) (hi : i + 2 < n),
        (P ⟨i + 2, hi⟩ 1 - P ⟨i + 1, by omega⟩ 1) /
            (P ⟨i + 2, hi⟩ 0 - P ⟨i + 1, by omega⟩ 0) ≤
          (P ⟨i + 1, by omega⟩ 1 - P ⟨i, by omega⟩ 1) /
            (P ⟨i + 1, by omega⟩ 0 - P ⟨i, by omega⟩ 0) := by
  rw [← map_verticalReflect_isWeaklyConvex_iff P,
    ← boundary_map_verticalReflect_subset_lowerChordHalfPlane_iff (by omega) P,
    isWeaklyConvex_and_boundary_subset_lowerChordHalfPlane_iff_slope_mono hn (by simpa using hx)]
  exact forall₂_congr fun i hi ↦ by simpa only [Polygon.map_apply] using reflect_slope_le_iff

/-- Convex-hull formulation of the upper chord half-space slope criterion. -/
theorem isWeaklyConvex_and_hull_subset_upperChordHalfPlane_iff_slope_anti {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hx : StrictMono (fun i : Fin n ↦ P i 0)) :
    (IsWeaklyConvex stdPlaneOrientation P ∧
        P.hull ℝ ⊆ upperChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩)) ↔
      ∀ (i : ℕ) (hi : i + 2 < n),
        (P ⟨i + 2, hi⟩ 1 - P ⟨i + 1, by omega⟩ 1) /
            (P ⟨i + 2, hi⟩ 0 - P ⟨i + 1, by omega⟩ 0) ≤
          (P ⟨i + 1, by omega⟩ 1 - P ⟨i, by omega⟩ 1) /
            (P ⟨i + 1, by omega⟩ 0 - P ⟨i, by omega⟩ 0) := by
  rw [show P.hull ℝ ⊆ upperChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩) ↔
      P.boundary ℝ ⊆ upperChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩) from
    ⟨fun h ↦ (P.boundary_subset_hull ℝ).trans h, fun h ↦ by
      rw [← P.convexHull_boundary_eq_hull]
      exact convexHull_min h (convex_upperChordHalfPlane _ _)⟩,
    isWeaklyConvex_and_boundary_subset_upperChordHalfPlane_iff_slope_anti hn hx]

/-- Convex-hull hypograph intersection formula: for an `(m + 3)`-gon `P` with strictly increasing
abscissae and nonincreasing consecutive slopes, `P.hull ℝ` equals the intersection of
`upperChordHalfPlane (P 0) (P (Fin.last (m + 2)))` with the planar hypograph of
`TauCeti.polygonalInterp (P · 0) (P · 1)` over `[P 0 0, P (Fin.last (m + 2)) 0]`. -/
theorem hull_eq_upperChordHalfPlane_inter_planarHypograph {m : ℕ}
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) (m + 3)}
    (hx : StrictMono (fun i : Fin (m + 3) ↦ P i 0))
    (hslope : ∀ (i : ℕ) (hi : i + 2 < m + 3),
      (P ⟨i + 2, hi⟩ 1 - P ⟨i + 1, by omega⟩ 1) /
          (P ⟨i + 2, hi⟩ 0 - P ⟨i + 1, by omega⟩ 0) ≤
        (P ⟨i + 1, by omega⟩ 1 - P ⟨i, by omega⟩ 1) /
          (P ⟨i + 1, by omega⟩ 0 - P ⟨i, by omega⟩ 0)) :
    P.hull ℝ = upperChordHalfPlane (P 0) (P (Fin.last (m + 2))) ∩
        planarHypograph (Icc (P 0 0) (P (Fin.last (m + 2)) 0))
          (TauCeti.polygonalInterp (fun i ↦ P i 0) (fun i ↦ P i 1)) := by
  have hrefl_hull := hull_eq_lowerChordHalfPlane_inter_planarEpigraph
    (P := P.map verticalReflectAffineMap) (by simpa using hx)
    (fun i hi ↦ by simpa only [Polygon.map_apply] using reflect_slope_le_iff.mpr (hslope i hi))
  rw [Polygon.hull_map] at hrefl_hull; ext z
  have hmem_iff :
      z ∈ P.hull ℝ ↔ verticalReflectAffineMap z ∈ verticalReflectAffineMap '' P.hull ℝ :=
    ⟨mem_image_of_mem _, fun ⟨_, hw, hwz⟩ ↦ verticalReflectAffineMap_involutive.injective hwz ▸ hw⟩
  rw [hmem_iff, hrefl_hull, mem_inter_iff, mem_inter_iff, Polygon.map_apply, Polygon.map_apply,
    mem_lowerChordHalfPlane_verticalReflect_iff, mem_planarEpigraph_iff, mem_planarHypograph_iff]
  simp only [Polygon.map_apply, verticalReflectAffineMap_apply_zero,
    verticalReflectAffineMap_apply_one]
  rw [polygonalInterp_neg_y hx (fun i ↦ P i 1) (z 0)]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Strict two-dimensional `n`-gon upper slope characterization: under `3 ≤ n` and
`StrictMono (P · 0)`, `P` is strictly positively convex under `-stdPlaneOrientation` if and only if
its consecutive edge slopes are strictly decreasing. -/
theorem isStrictlyPosConvex_neg_iff_slope_strictAnti {n : ℕ} (hn : 3 ≤ n)
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hx : StrictMono (fun i : Fin n ↦ P i 0)) :
    P.IsStrictlyPosConvex (-stdPlaneOrientation) ↔
      ∀ (i : ℕ) (hi : i + 2 < n),
        (P ⟨i + 2, hi⟩ 1 - P ⟨i + 1, by omega⟩ 1) /
            (P ⟨i + 2, hi⟩ 0 - P ⟨i + 1, by omega⟩ 0) <
          (P ⟨i + 1, by omega⟩ 1 - P ⟨i, by omega⟩ 1) /
            (P ⟨i + 1, by omega⟩ 0 - P ⟨i, by omega⟩ 0) := by
  rw [← map_verticalReflect_isStrictlyPosConvex_iff,
    isStrictlyPosConvex_iff_slope_strictMono hn (by simpa using hx)]
  exact forall₂_congr fun i hi ↦ by simpa only [Polygon.map_apply] using reflect_slope_lt_iff

/-- Strict two-dimensional `n`-gon upper chord half-space theorem: under `3 ≤ n` and
`StrictMono (P · 0)`, `P` is strictly convex with `P.boundary ℝ` contained in
`upperChordHalfPlane (P ⟨0, _⟩) (P ⟨n - 1, _⟩)` if and only if its consecutive edge slopes are
strictly decreasing. -/
theorem isStrictlyConvex_and_boundary_subset_upperChordHalfPlane_iff_slope_strictAnti {n : ℕ}
    (hn : 3 ≤ n) {P : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hx : StrictMono (fun i : Fin n ↦ P i 0)) :
    (IsStrictlyConvex stdPlaneOrientation P ∧
        P.boundary ℝ ⊆ upperChordHalfPlane (P ⟨0, by omega⟩) (P ⟨n - 1, by omega⟩)) ↔
      ∀ (i : ℕ) (hi : i + 2 < n),
        (P ⟨i + 2, hi⟩ 1 - P ⟨i + 1, by omega⟩ 1) /
            (P ⟨i + 2, hi⟩ 0 - P ⟨i + 1, by omega⟩ 0) <
          (P ⟨i + 1, by omega⟩ 1 - P ⟨i, by omega⟩ 1) /
            (P ⟨i + 1, by omega⟩ 0 - P ⟨i, by omega⟩ 0) := by
  rw [← map_verticalReflect_isStrictlyConvex_iff P,
    ← boundary_map_verticalReflect_subset_lowerChordHalfPlane_iff (by omega) P,
    isStrictlyConvex_and_boundary_subset_lowerChordHalfPlane_iff_slope_strictMono hn
      (by simpa using hx)]
  exact forall₂_congr fun i hi ↦ by simpa only [Polygon.map_apply] using reflect_slope_lt_iff

end UpperChordDuality

end Papers.arxiv_2404_12095
