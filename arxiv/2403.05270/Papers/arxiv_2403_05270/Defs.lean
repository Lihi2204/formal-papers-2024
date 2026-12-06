module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rom Pinchasi, "A Note on Lenses in
   Arrangements of Pairwise Intersecting Circles in the Plane", arXiv:2403.05270,
   https://arxiv.org/abs/2403.05270, DOI: https://doi.org/10.37236/12054. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeometricGraph.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Basic

/-!
# Circle Arrangements, Digons, Lenses, Lunes, and Red-Blue Geometric Graphs

Foundational definitions and metric/topological lemmas for finite arrangements of pairwise
intersecting circles in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`, formalizing Section 1 of
Rom Pinchasi, *"A note on lenses in arrangements of pairwise intersecting circles in the plane"*
(`arXiv:2403.05270`):

* **Pairwise intersecting circles and intersection trichotomy**: `IsPairwiseIntersecting`,
  `AreExternallyTouching`, `AreInternallyTouching`, `AreCrossingCircles`, and `NoNestedDiscs` on
  canonical `EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))` carriers, with explicit
  touching points, open-lens witnesses, and center injectivity.
* **Arrangements, faces, vertices, lenses, and lunes**: `arrangementUnion`,
  `arrangementVertices`, `IsLensIn`, `lensPairs`, `lensCount`, `IsLuneIn`, `lunePairs`, and
  `luneCount`, together with the connected-component face characterization
  `IsLensIn.openLens_face_and_edges` and subfamily monotonicity `IsLensIn.mono`.
* **Red-blue center graph $G(\mathcal{F})$**: `redGraph`, `blueGraph`, `circleGraph`, and
  `centerPlacement`, relating `lensCount` to `(redGraph F).edgeSet.ncard`.

## Main declarations

* `Papers.arxiv_2403_05270.Plane`, `Papers.arxiv_2403_05270.Circle`,
  `Papers.arxiv_2403_05270.IsPairwiseIntersecting`,
  `Papers.arxiv_2403_05270.AreExternallyTouching`,
  `Papers.arxiv_2403_05270.AreInternallyTouching`,
  `Papers.arxiv_2403_05270.AreCrossingCircles`,
  `Papers.arxiv_2403_05270.NoNestedDiscs`.
* `Papers.arxiv_2403_05270.IsLensIn`, `Papers.arxiv_2403_05270.lensPairs`,
  `Papers.arxiv_2403_05270.lensCount`, `Papers.arxiv_2403_05270.IsLuneIn`,
  `Papers.arxiv_2403_05270.lunePairs`, `Papers.arxiv_2403_05270.luneCount`.
* `Papers.arxiv_2403_05270.redGraph`, `Papers.arxiv_2403_05270.blueGraph`,
  `Papers.arxiv_2403_05270.circleGraph`, `Papers.arxiv_2403_05270.centerPlacement`.

## Source correspondence

* `lenses_int_circles.tex` (Section 1, lines 124–261):
  - Planar arrangement $\mathcal{A}(\mathcal{F})$, vertices, faces, digons, lenses, and lunes:
    `arrangementUnion`, `arrangementVertices`, `IsLensIn`, `lensPairs`, `lensCount`, `IsLuneIn`,
    `lunePairs`, `luneCount`.
  - Red-blue geometric graph $G(\mathcal{F})$ on centers: `redGraph`, `blueGraph`, `circleGraph`,
    `centerPlacement`.

## Formalization notes

None in this module (see `Lunes.lean` and `README.md#formalization-notes` for Theorem
`\ref{theorem:lunes}`).
-/

public section

namespace Papers.arxiv_2403_05270

open EuclideanGeometry Set
open scoped EuclideanGeometry

/-! ### 1. Planar Circles, Pairwise Intersection, and Intersection Trichotomy -/

/-- The Euclidean plane $\mathbb{R}^2$. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A circle in the Euclidean plane, represented by `EuclideanGeometry.Sphere Plane`. -/
abbrev Circle := EuclideanGeometry.Sphere Plane

/-- A finite family `F` of circles in the plane is **pairwise intersecting** if every circle in `F`
has positive radius and any two circles in `F` have nonempty intersection. -/
def IsPairwiseIntersecting (F : Finset Circle) : Prop :=
  (∀ C ∈ F, 0 < C.radius) ∧ ∀ C₁ ∈ F, ∀ C₂ ∈ F, ((C₁ : Set Plane) ∩ C₂).Nonempty

theorem isPairwiseIntersecting_iff {F : Finset Circle} :
    IsPairwiseIntersecting F ↔
      (∀ C ∈ F, 0 < C.radius) ∧ ∀ C₁ ∈ F, ∀ C₂ ∈ F, ((C₁ : Set Plane) ∩ C₂).Nonempty := by
  unfold IsPairwiseIntersecting; rfl

/-- Two positive-radius circles `C₁` and `C₂` **touch externally** if the distance between their
centers equals the sum of their radii. -/
def AreExternallyTouching (C₁ C₂ : Circle) : Prop :=
  0 < C₁.radius ∧ 0 < C₂.radius ∧ dist C₁.center C₂.center = C₁.radius + C₂.radius

theorem areExternallyTouching_iff {C₁ C₂ : Circle} :
    AreExternallyTouching C₁ C₂ ↔
      0 < C₁.radius ∧ 0 < C₂.radius ∧ dist C₁.center C₂.center = C₁.radius + C₂.radius := by
  unfold AreExternallyTouching; rfl

/-- Two distinct positive-radius circles `C₁` and `C₂` **touch internally** if the distance between
their centers equals the absolute difference of their radii. -/
def AreInternallyTouching (C₁ C₂ : Circle) : Prop :=
  0 < C₁.radius ∧ 0 < C₂.radius ∧ C₁ ≠ C₂ ∧ dist C₁.center C₂.center = |C₁.radius - C₂.radius|

theorem areInternallyTouching_iff {C₁ C₂ : Circle} :
    AreInternallyTouching C₁ C₂ ↔
      0 < C₁.radius ∧ 0 < C₂.radius ∧ C₁ ≠ C₂ ∧
        dist C₁.center C₂.center = |C₁.radius - C₂.radius| := by
  unfold AreInternallyTouching; rfl

/-- Two positive-radius circles `C₁` and `C₂` **cross** (intersect at two distinct points) if the
distance between their centers lies strictly between `|C₁.radius - C₂.radius|` and
`C₁.radius + C₂.radius`. -/
def AreCrossingCircles (C₁ C₂ : Circle) : Prop :=
  0 < C₁.radius ∧ 0 < C₂.radius ∧
    |C₁.radius - C₂.radius| < dist C₁.center C₂.center ∧
    dist C₁.center C₂.center < C₁.radius + C₂.radius

theorem areCrossingCircles_iff {C₁ C₂ : Circle} :
    AreCrossingCircles C₁ C₂ ↔
      0 < C₁.radius ∧ 0 < C₂.radius ∧
        |C₁.radius - C₂.radius| < dist C₁.center C₂.center ∧
        dist C₁.center C₂.center < C₁.radius + C₂.radius := by
  unfold AreCrossingCircles; rfl

/-- No closed disc bounded by a circle in `F` contains another distinct closed disc from `F`. -/
def NoNestedDiscs (F : Finset Circle) : Prop :=
  ∀ C₁ ∈ F, ∀ C₂ ∈ F, C₁ ≠ C₂ →
    ¬ (Metric.closedBall C₂.center C₂.radius ⊆ Metric.closedBall C₁.center C₁.radius)

theorem noNestedDiscs_iff {F : Finset Circle} :
    NoNestedDiscs F ↔
      ∀ C₁ ∈ F, ∀ C₂ ∈ F, C₁ ≠ C₂ →
        ¬ (Metric.closedBall C₂.center C₂.radius ⊆ Metric.closedBall C₁.center C₁.radius) := by
  unfold NoNestedDiscs; rfl

/-- External tangency of circles is symmetric. -/
theorem AreExternallyTouching.symm {C₁ C₂ : Circle} (h : AreExternallyTouching C₁ C₂) :
    AreExternallyTouching C₂ C₁ :=
  ⟨h.2.1, h.1, by rw [dist_comm, add_comm]; exact h.2.2⟩

/-- Two externally touching circles are distinct. -/
theorem AreExternallyTouching.ne {C₁ C₂ : Circle} (h : AreExternallyTouching C₁ C₂) :
    C₁ ≠ C₂ := by
  rintro rfl
  have hd := h.2.2
  rw [dist_self] at hd
  linarith [h.1]

/-- The unique point of tangency of two externally touching circles `C₁` and `C₂`. -/
noncomputable def AreExternallyTouching.touchingPoint {C₁ C₂ : Circle}
    (_h : AreExternallyTouching C₁ C₂) : Plane :=
  AffineMap.lineMap C₁.center C₂.center (C₁.radius / (C₁.radius + C₂.radius))

theorem AreExternallyTouching.touchingPoint_def {C₁ C₂ : Circle}
    (h : AreExternallyTouching C₁ C₂) :
    h.touchingPoint =
      AffineMap.lineMap C₁.center C₂.center (C₁.radius / (C₁.radius + C₂.radius)) := by
  unfold AreExternallyTouching.touchingPoint; rfl

private lemma dist_lineMap_left (a b : Plane) {t : ℝ} (ht : 0 ≤ t) :
    dist a (AffineMap.lineMap a b t) = t * dist a b := by
  rw [AffineMap.lineMap_apply, dist_comm, dist_eq_norm_vsub, vadd_vsub, norm_smul,
    Real.norm_of_nonneg ht, dist_comm, dist_eq_norm_vsub]

private lemma dist_lineMap_right (a b : Plane) {t : ℝ} (ht : t ≤ 1) :
    dist (AffineMap.lineMap a b t) b = (1 - t) * dist a b := by
  have hv : AffineMap.lineMap a b t -ᵥ b = (-(1 - t)) • (b -ᵥ a) := by
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc]
    ext i
    simp only [vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [dist_eq_norm_vsub, hv, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (sub_nonneg.mpr ht), dist_comm, dist_eq_norm_vsub]

/-- The tangency point of two externally touching circles lies on the first circle. -/
theorem AreExternallyTouching.touchingPoint_mem_left {C₁ C₂ : Circle}
    (h : AreExternallyTouching C₁ C₂) : h.touchingPoint ∈ (C₁ : Set Plane) := by
  have hden : 0 < C₁.radius + C₂.radius := by linarith [h.1, h.2.1]
  change h.touchingPoint ∈ Metric.sphere C₁.center C₁.radius
  rw [Metric.mem_sphere, dist_comm, AreExternallyTouching.touchingPoint,
    dist_lineMap_left _ _ (div_nonneg (le_of_lt h.1) (le_of_lt hden)), h.2.2]
  exact div_mul_cancel₀ _ (ne_of_gt hden)

/-- The tangency point of two externally touching circles lies on the second circle. -/
theorem AreExternallyTouching.touchingPoint_mem_right {C₁ C₂ : Circle}
    (h : AreExternallyTouching C₁ C₂) : h.touchingPoint ∈ (C₂ : Set Plane) := by
  have hden : 0 < C₁.radius + C₂.radius := by linarith [h.1, h.2.1]
  have ht1 : C₁.radius / (C₁.radius + C₂.radius) ≤ 1 :=
    (div_le_one hden).mpr (by linarith [h.2.1])
  change h.touchingPoint ∈ Metric.sphere C₂.center C₂.radius
  rw [Metric.mem_sphere, AreExternallyTouching.touchingPoint,
    dist_lineMap_right _ _ ht1, h.2.2]
  have hsub : 1 - C₁.radius / (C₁.radius + C₂.radius) = C₂.radius / (C₁.radius + C₂.radius) := by
    field_simp; ring
  rw [hsub]; exact div_mul_cancel₀ _ (ne_of_gt hden)

/-- Two externally touching circles have nonempty intersection. -/
theorem AreExternallyTouching.inter_nonempty {C₁ C₂ : Circle} (h : AreExternallyTouching C₁ C₂) :
    ((C₁ : Set Plane) ∩ C₂).Nonempty :=
  ⟨h.touchingPoint, h.touchingPoint_mem_left, h.touchingPoint_mem_right⟩

/-- The closed discs of two externally touching circles intersect solely at `h.touchingPoint`. -/
theorem AreExternallyTouching.closedBall_inter_eq_singleton {C₁ C₂ : Circle}
    (h : AreExternallyTouching C₁ C₂) :
    Metric.closedBall C₁.center C₁.radius ∩ Metric.closedBall C₂.center C₂.radius =
      {h.touchingPoint} := by
  ext x
  refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, ?_⟩
  · simp only [Metric.mem_closedBall] at hx1 hx2
    have htri := dist_triangle C₁.center x C₂.center
    have hd1 : dist x C₁.center = C₁.radius := by linarith [h.2.2, dist_comm x C₁.center]
    have hd2 : dist x C₂.center = C₂.radius := by linarith [h.2.2, dist_comm x C₁.center]
    have hden : 0 < C₁.radius + C₂.radius := by linarith [h.1, h.2.1]
    set t : ℝ := C₁.radius / (C₁.radius + C₂.radius)
    set u : Plane := x -ᵥ C₁.center
    set v : Plane := C₂.center -ᵥ C₁.center
    have hu : ‖u‖ = C₁.radius := by rwa [← dist_eq_norm_vsub]
    have hv : ‖v‖ = C₁.radius + C₂.radius := by rw [← dist_eq_norm_vsub, dist_comm]; exact h.2.2
    have hvu : ‖v - u‖ = C₂.radius := by
      have hsub : v - u = C₂.center -ᵥ x := vsub_sub_vsub_cancel_right C₂.center x C₁.center
      rw [hsub, ← dist_eq_norm_vsub, dist_comm]; exact hd2
    have hvu_sq : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * @inner ℝ Plane _ v u + ‖u‖ ^ 2 :=
      norm_sub_sq_real v u
    have hinner : @inner ℝ Plane _ v u = C₁.radius * (C₁.radius + C₂.radius) := by
      rw [hvu, hv, hu] at hvu_sq; linarith
    have hdiff_sq : ‖u - t • v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, hu, hv, hinner]
      have ht_mul : t * (C₁.radius + C₂.radius) = C₁.radius :=
        div_mul_cancel₀ _ (ne_of_gt hden)
      calc C₁.radius ^ 2 - 2 * (t * (C₁.radius * (C₁.radius + C₂.radius))) +
              t ^ 2 * (C₁.radius + C₂.radius) ^ 2
          = C₁.radius ^ 2 - 2 * (C₁.radius * (t * (C₁.radius + C₂.radius))) +
              (t * (C₁.radius + C₂.radius)) ^ 2 := by ring
        _ = 0 := by rw [ht_mul]; ring
    have hu_eq : u = t • v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    simp only [mem_singleton_iff, AreExternallyTouching.touchingPoint, AffineMap.lineMap_apply]
    rw [← hu_eq, vsub_vadd]
  · rintro rfl
    exact ⟨Metric.sphere_subset_closedBall h.touchingPoint_mem_left,
      Metric.sphere_subset_closedBall h.touchingPoint_mem_right⟩

/-- Two externally touching circles intersect solely at `h.touchingPoint`. -/
theorem AreExternallyTouching.inter_eq_singleton {C₁ C₂ : Circle}
    (h : AreExternallyTouching C₁ C₂) :
    (C₁ : Set Plane) ∩ C₂ = {h.touchingPoint} := by
  apply Subset.antisymm
  · exact (inter_subset_inter Metric.sphere_subset_closedBall Metric.sphere_subset_closedBall).trans
      h.closedBall_inter_eq_singleton.subset
  · rintro _ rfl; exact ⟨h.touchingPoint_mem_left, h.touchingPoint_mem_right⟩

/-- The open discs bounded by two externally touching circles are disjoint. -/
theorem AreExternallyTouching.disjoint_ball {C₁ C₂ : Circle} (h : AreExternallyTouching C₁ C₂) :
    Disjoint (Metric.ball C₁.center C₁.radius) (Metric.ball C₂.center C₂.radius) := by
  refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  rw [Metric.mem_ball, dist_comm] at hx1; rw [Metric.mem_ball] at hx2
  linarith [dist_triangle C₁.center x C₂.center, h.2.2]

/-- Neither closed disc of an externally touching pair is contained in the other. -/
theorem AreExternallyTouching.not_closedBall_subset {C₁ C₂ : Circle}
    (h : AreExternallyTouching C₁ C₂) :
    ¬ (Metric.closedBall C₂.center C₂.radius ⊆ Metric.closedBall C₁.center C₁.radius) := by
  intro hsub
  have hc : C₂.center ∈ Metric.closedBall C₁.center C₁.radius :=
    hsub (Metric.mem_closedBall_self (le_of_lt h.2.1))
  rw [Metric.mem_closedBall, dist_comm, h.2.2] at hc
  linarith [h.2.1]

/-- Internal tangency of circles is symmetric. -/
theorem AreInternallyTouching.symm {C₁ C₂ : Circle} (h : AreInternallyTouching C₁ C₂) :
    AreInternallyTouching C₂ C₁ :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [dist_comm, abs_sub_comm]; exact h.2.2.2⟩

/-- Crossing of circles is symmetric. -/
theorem AreCrossingCircles.symm {C₁ C₂ : Circle} (h : AreCrossingCircles C₁ C₂) :
    AreCrossingCircles C₂ C₁ :=
  ⟨h.2.1, h.1, by rw [dist_comm, abs_sub_comm]; exact h.2.2.1,
    by rw [dist_comm, add_comm]; exact h.2.2.2⟩

/-- Two crossing circles are distinct. -/
theorem AreCrossingCircles.ne {C₁ C₂ : Circle} (h : AreCrossingCircles C₁ C₂) : C₁ ≠ C₂ := by
  rintro rfl
  have hd := h.2.2.1
  rw [dist_self, sub_self, abs_zero] at hd
  exact lt_irrefl 0 hd

/-- Two crossing circles have distinct centers. -/
theorem AreCrossingCircles.center_ne {C₁ C₂ : Circle} (h : AreCrossingCircles C₁ C₂) :
    C₁.center ≠ C₂.center := by
  intro heq
  have hd := h.2.2.1
  rw [heq, dist_self] at hd
  exact not_lt_of_ge (abs_nonneg _) hd

/-- The open discs bounded by two crossing circles have nonempty intersection. -/
theorem AreCrossingCircles.ball_inter_nonempty {C₁ C₂ : Circle} (h : AreCrossingCircles C₁ C₂) :
    (Metric.ball C₁.center C₁.radius ∩ Metric.ball C₂.center C₂.radius).Nonempty := by
  set d := dist C₁.center C₂.center
  have hd_pos : 0 < d := lt_of_le_of_lt (abs_nonneg _) h.2.2.1
  have hlt1 : C₁.radius - C₂.radius < d := (abs_lt.mp h.2.2.1).2
  have hlt2 : C₂.radius - C₁.radius < d := by linarith [(abs_lt.mp h.2.2.1).1]
  have hsum : d < C₁.radius + C₂.radius := h.2.2.2
  set a := max 0 (d - C₂.radius)
  set b := min d C₁.radius
  have hab : a < b := by
    dsimp [a, b]; rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hd_pos, h.1⟩, ⟨by linarith, by linarith⟩⟩
  set s := (a + b) / 2
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb_d : b ≤ d := min_le_left _ _
  have hb_r1 : b ≤ C₁.radius := min_le_right _ _
  have ha_r2 : d - C₂.radius ≤ a := le_max_right _ _
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs_lt_d : s < d := by dsimp [s]; linarith
  have hs_lt_r1 : s < C₁.radius := by dsimp [s]; linarith
  have hd_sub_s : d - s < C₂.radius := by dsimp [s]; linarith
  set t := s / d
  have ht0 : 0 ≤ t := div_nonneg (le_of_lt hs_pos) (le_of_lt hd_pos)
  have ht1 : t ≤ 1 := (div_le_one hd_pos).mpr (le_of_lt hs_lt_d)
  refine ⟨AffineMap.lineMap C₁.center C₂.center t, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_comm, dist_lineMap_left _ _ ht0]
    have htd : t * d = s := div_mul_cancel₀ s (ne_of_gt hd_pos)
    linarith
  · rw [Metric.mem_ball, dist_lineMap_right _ _ ht1]
    have h1td : (1 - t) * d = d - s := by
      rw [sub_mul, one_mul, div_mul_cancel₀ s (ne_of_gt hd_pos)]
    linarith

/-- Neither closed disc of a crossing pair of circles is contained in the other. -/
theorem AreCrossingCircles.not_closedBall_subset {C₁ C₂ : Circle}
    (h : AreCrossingCircles C₁ C₂) :
    ¬ (Metric.closedBall C₂.center C₂.radius ⊆ Metric.closedBall C₁.center C₁.radius) := by
  intro hsub
  have hc_ne : C₁.center ≠ C₂.center := h.center_ne
  set d := dist C₁.center C₂.center
  have hd_pos : 0 < d := dist_pos.mpr hc_ne
  set p := (C₂.radius / d) • (C₂.center -ᵥ C₁.center) +ᵥ C₂.center
  have hp2 : p ∈ Metric.closedBall C₂.center C₂.radius := by
    rw [Metric.mem_closedBall, dist_vadd_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg (le_of_lt h.2.1) (le_of_lt hd_pos)),
      ← dist_eq_norm_vsub, dist_comm, div_mul_cancel₀ _ (ne_of_gt hd_pos)]
  have hp1 := hsub hp2
  rw [Metric.mem_closedBall] at hp1
  have hv : p -ᵥ C₁.center = (1 + C₂.radius / d) • (C₂.center -ᵥ C₁.center) := by
    simp only [p, vadd_vsub_assoc, add_smul, one_smul, add_comm]
  have h1_nonneg : 0 ≤ 1 + C₂.radius / d := by
    have : 0 ≤ C₂.radius / d := div_nonneg (le_of_lt h.2.1) (le_of_lt hd_pos)
    linarith
  rw [dist_eq_norm_vsub, hv, norm_smul,
    Real.norm_of_nonneg h1_nonneg, ← dist_eq_norm_vsub, dist_comm, add_mul, one_mul,
    div_mul_cancel₀ _ (ne_of_gt hd_pos)] at hp1
  have hlt1 : C₁.radius - C₂.radius < d := (abs_lt.mp h.2.2.1).2
  have hp1' : d + C₂.radius ≤ C₁.radius := hp1
  linarith

/-- Any two distinct intersecting positive-radius circles either touch externally, touch
internally, or cross at two points. -/
theorem trichotomy_of_inter_nonempty {C₁ C₂ : Circle} (hr₁ : 0 < C₁.radius) (hr₂ : 0 < C₂.radius)
    (hne : C₁ ≠ C₂) (hint : ((C₁ : Set Plane) ∩ C₂).Nonempty) :
    AreExternallyTouching C₁ C₂ ∨ AreInternallyTouching C₁ C₂ ∨ AreCrossingCircles C₁ C₂ := by
  obtain ⟨x, hx1, hx2⟩ := hint
  have hx1' : dist x C₁.center = C₁.radius := Metric.mem_sphere.mp hx1
  have hx2' : dist x C₂.center = C₂.radius := Metric.mem_sphere.mp hx2
  set d := dist C₁.center C₂.center
  have hle_sum : d ≤ C₁.radius + C₂.radius := by
    calc d ≤ dist C₁.center x + dist x C₂.center := dist_triangle _ _ _
      _ = C₁.radius + C₂.radius := by rw [dist_comm C₁.center x, hx1', hx2']
  have hge_abs : |C₁.radius - C₂.radius| ≤ d := by
    rw [abs_sub_le_iff]
    constructor
    · have := dist_triangle x C₂.center C₁.center
      rw [hx1', hx2', dist_comm C₂.center C₁.center] at this; linarith
    · have := dist_triangle x C₁.center C₂.center
      rw [hx1', hx2'] at this; linarith
  rcases eq_or_lt_of_le hle_sum with heq_sum | hlt_sum
  · exact Or.inl ⟨hr₁, hr₂, heq_sum⟩
  · rcases eq_or_lt_of_le hge_abs with heq_abs | hlt_abs
    · exact Or.inr (Or.inl ⟨hr₁, hr₂, hne, heq_abs.symm⟩)
    · exact Or.inr (Or.inr ⟨hr₁, hr₂, hlt_abs, hlt_sum⟩)

/-- Distinct circles in a pairwise intersecting family have distinct centers. -/
theorem center_injective_of_isPairwiseIntersecting {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) :
    Set.InjOn (fun C : Circle ↦ C.center) (F : Set Circle) := by
  intro C₁ h1 C₂ h2 hceq
  dsimp only at hceq
  obtain ⟨x, hx1, hx2⟩ := hF.2 C₁ h1 C₂ h2
  have hx1' : dist x C₁.center = C₁.radius := Metric.mem_sphere.mp hx1
  have hx2' : dist x C₂.center = C₂.radius := Metric.mem_sphere.mp hx2
  exact Sphere.ext hceq (by rw [← hx1', ← hx2', hceq])

/-- For distinct intersecting positive-radius circles `C₁` and `C₂`, `closedBall C₂ ⊆ closedBall C₁`
holds iff `C₂.radius < C₁.radius` and `dist C₁.center C₂.center = C₁.radius - C₂.radius`. -/
theorem closedBall_subset_iff_of_inter_nonempty {C₁ C₂ : Circle} (hr₁ : 0 < C₁.radius)
    (hr₂ : 0 < C₂.radius) (hne : C₁ ≠ C₂) (hint : ((C₁ : Set Plane) ∩ C₂).Nonempty) :
    Metric.closedBall C₂.center C₂.radius ⊆ Metric.closedBall C₁.center C₁.radius ↔
      C₂.radius < C₁.radius ∧ dist C₁.center C₂.center = C₁.radius - C₂.radius := by
  refine ⟨fun hsub ↦ ?_, fun ⟨hlt, hdist⟩ x hx ↦ ?_⟩
  · rcases trichotomy_of_inter_nonempty hr₁ hr₂ hne hint with hext | hint_t | hcross
    · exact (hext.not_closedBall_subset hsub).elim
    · rcases lt_trichotomy C₂.radius C₁.radius with hlt | heq | hgt
      · refine ⟨hlt, ?_⟩
        rw [hint_t.2.2.2, abs_of_pos (sub_pos.mpr hlt)]
      · exfalso
        have hd0 : dist C₁.center C₂.center = 0 := by rw [hint_t.2.2.2, heq, sub_self, abs_zero]
        exact hne (Sphere.ext (dist_eq_zero.mp hd0) heq.symm)
      · exfalso
        set d := dist C₁.center C₂.center
        have hd_eq : d = C₂.radius - C₁.radius := by
          dsimp [d]; rw [hint_t.2.2.2, abs_of_neg (sub_neg.mpr hgt)]; ring
        have hd_pos : 0 < d := by linarith
        set p := (C₂.radius / d) • (C₂.center -ᵥ C₁.center) +ᵥ C₂.center
        have hp2 : p ∈ Metric.closedBall C₂.center C₂.radius := by
          rw [Metric.mem_closedBall, dist_vadd_left, norm_smul,
            Real.norm_of_nonneg (div_nonneg (le_of_lt hr₂) (le_of_lt hd_pos)),
            ← dist_eq_norm_vsub, dist_comm, div_mul_cancel₀ _ (ne_of_gt hd_pos)]
        have hp1 := hsub hp2
        rw [Metric.mem_closedBall] at hp1
        have hv : p -ᵥ C₁.center = (1 + C₂.radius / d) • (C₂.center -ᵥ C₁.center) := by
          simp only [p, vadd_vsub_assoc, add_smul, one_smul, add_comm]
        have h1_nonneg : 0 ≤ 1 + C₂.radius / d := by
          have : 0 ≤ C₂.radius / d := div_nonneg (le_of_lt hr₂) (le_of_lt hd_pos)
          linarith
        rw [dist_eq_norm_vsub, hv, norm_smul, Real.norm_of_nonneg h1_nonneg,
          ← dist_eq_norm_vsub, dist_comm, add_mul, one_mul,
          div_mul_cancel₀ _ (ne_of_gt hd_pos)] at hp1
        have hp1' : d + C₂.radius ≤ C₁.radius := hp1
        linarith
    · exact (hcross.not_closedBall_subset hsub).elim
  · rw [Metric.mem_closedBall] at hx ⊢
    calc dist x C₁.center ≤ dist x C₂.center + dist C₂.center C₁.center := dist_triangle _ _ _
      _ ≤ C₂.radius + (C₁.radius - C₂.radius) := by
        rw [dist_comm C₂.center C₁.center, hdist]; linarith
      _ = C₁.radius := by ring

/-- Under `IsPairwiseIntersecting F` and `NoNestedDiscs F`, no two circles in `F` touch
internally. -/
theorem NoNestedDiscs.not_areInternallyTouching {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) (hnest : NoNestedDiscs F)
    {C₁ C₂ : Circle} (h1 : C₁ ∈ F) (h2 : C₂ ∈ F) :
    ¬ AreInternallyTouching C₁ C₂ := by
  intro hint_t
  rcases lt_trichotomy C₂.radius C₁.radius with hlt | heq | hgt
  · apply hnest C₁ h1 C₂ h2 hint_t.2.2.1
    rw [closedBall_subset_iff_of_inter_nonempty (hF.1 C₁ h1) (hF.1 C₂ h2) hint_t.2.2.1
      (hF.2 C₁ h1 C₂ h2)]
    exact ⟨hlt, by rw [hint_t.2.2.2, abs_of_pos (sub_pos.mpr hlt)]⟩
  · have hd0 : dist C₁.center C₂.center = 0 := by rw [hint_t.2.2.2, heq, sub_self, abs_zero]
    exact hint_t.2.2.1 (Sphere.ext (dist_eq_zero.mp hd0) heq.symm)
  · apply hnest C₂ h2 C₁ h1 hint_t.2.2.1.symm
    rw [closedBall_subset_iff_of_inter_nonempty (hF.1 C₂ h2) (hF.1 C₁ h1) hint_t.2.2.1.symm
      (hF.2 C₂ h2 C₁ h1)]
    exact ⟨hgt, by rw [dist_comm, hint_t.2.2.2, abs_of_neg (sub_neg.mpr hgt)]; ring⟩

/-- Under `IsPairwiseIntersecting F` and `NoNestedDiscs F`, any two distinct circles in `F` either
touch externally or cross at two points. -/
theorem NoNestedDiscs.externallyTouching_or_crossing {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) (hnest : NoNestedDiscs F)
    {C₁ C₂ : Circle} (h1 : C₁ ∈ F) (h2 : C₂ ∈ F) (hne : C₁ ≠ C₂) :
    AreExternallyTouching C₁ C₂ ∨ AreCrossingCircles C₁ C₂ := by
  rcases trichotomy_of_inter_nonempty (hF.1 C₁ h1) (hF.1 C₂ h2) hne (hF.2 C₁ h1 C₂ h2) with
    hext | hint_t | hcross
  · exact Or.inl hext
  · exact (hnest.not_areInternallyTouching hF h1 h2 hint_t).elim
  · exact Or.inr hcross

/-! ### 2. Arrangement $\mathcal{A}(\mathcal{F})$, Lenses, Lunes, and Red-Blue Graph -/

/-- The union of all circles in `F`. -/
noncomputable def arrangementUnion (F : Finset Circle) : Set Plane :=
  ⋃ C ∈ F, (C : Set Plane)

/-- The set of vertices of the arrangement $\mathcal{A}(\mathcal{F})$, i.e., intersection points
of pairs of distinct circles in `F`. -/
def arrangementVertices (F : Finset Circle) : Set Plane :=
  {p : Plane | ∃ C₁ ∈ F, ∃ C₂ ∈ F, C₁ ≠ C₂ ∧ p ∈ (C₁ : Set Plane) ∧ p ∈ (C₂ : Set Plane)}

/-- Two circles `C₁, C₂ ∈ F` **create (support) a lens** in the arrangement
$\mathcal{A}(\mathcal{F})$ if `C₁` and `C₂` cross at two distinct points and no third circle
`C₃ ∈ F \ {C₁, C₂}` meets the closed lens `closedBall C₁ ∩ closedBall C₂` outside `C₁ ∩ C₂`. -/
def IsLensIn (F : Finset Circle) (C₁ C₂ : Circle) : Prop :=
  C₁ ∈ F ∧ C₂ ∈ F ∧ AreCrossingCircles C₁ C₂ ∧
    ∀ C₃ ∈ F, C₃ ≠ C₁ → C₃ ≠ C₂ →
      ∀ x ∈ Metric.closedBall C₁.center C₁.radius ∩ Metric.closedBall C₂.center C₂.radius,
        x ∈ (C₃ : Set Plane) → x ∈ (C₁ : Set Plane) ∧ x ∈ (C₂ : Set Plane)

theorem isLensIn_iff {F : Finset Circle} {C₁ C₂ : Circle} :
    IsLensIn F C₁ C₂ ↔
      C₁ ∈ F ∧ C₂ ∈ F ∧ AreCrossingCircles C₁ C₂ ∧
        ∀ C₃ ∈ F, C₃ ≠ C₁ → C₃ ≠ C₂ →
          ∀ x ∈ Metric.closedBall C₁.center C₁.radius ∩ Metric.closedBall C₂.center C₂.radius,
            x ∈ (C₃ : Set Plane) → x ∈ (C₁ : Set Plane) ∧ x ∈ (C₂ : Set Plane) := by
  unfold IsLensIn; rfl

/-- The lens relation `IsLensIn F` is symmetric. -/
theorem IsLensIn.symm {F : Finset Circle} {C₁ C₂ : Circle} (h : IsLensIn F C₁ C₂) :
    IsLensIn F C₂ C₁ :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun C₃ h3 hne2 hne1 x hx hx3 ↦
    let ⟨h1, h2⟩ := h.2.2.2 C₃ h3 hne1 hne2 x ⟨hx.2, hx.1⟩ hx3
    ⟨h2, h1⟩⟩

/-- Symmetry of `IsLensIn F` as an equivalence. -/
theorem isLensIn_comm {F : Finset Circle} {C₁ C₂ : Circle} :
    IsLensIn F C₂ C₁ ↔ IsLensIn F C₁ C₂ :=
  ⟨IsLensIn.symm, IsLensIn.symm⟩

/-- Two circles supporting a lens in `F` are distinct. -/
theorem IsLensIn.ne {F : Finset Circle} {C₁ C₂ : Circle} (h : IsLensIn F C₁ C₂) : C₁ ≠ C₂ :=
  h.2.2.1.ne

/-- No circle supports a lens with itself. -/
theorem IsLensIn.not_self (F : Finset Circle) (C : Circle) : ¬ IsLensIn F C C :=
  fun h ↦ h.ne rfl

/-- Passing to a subfamily containing `C₁` and `C₂` preserves `IsLensIn`. -/
theorem IsLensIn.mono {F' F : Finset Circle} (hsub : F' ⊆ F) {C₁ C₂ : Circle}
    (h1 : C₁ ∈ F') (h2 : C₂ ∈ F') (hlens : IsLensIn F C₁ C₂) :
    IsLensIn F' C₁ C₂ :=
  ⟨h1, h2, hlens.2.2.1, fun C₃ h3 hne1 hne2 x hx hx3 ↦
    hlens.2.2.2 C₃ (hsub h3) hne1 hne2 x hx hx3⟩

/-- Every third circle `C₃ ∈ F \ {C₁, C₂}` is disjoint from the open lens of `(C₁, C₂)`. -/
theorem IsLensIn.disjoint_openLens {F : Finset Circle} {C₁ C₂ : Circle}
    (hlens : IsLensIn F C₁ C₂) {C₃ : Circle} (h3 : C₃ ∈ F) (hne1 : C₃ ≠ C₁) (hne2 : C₃ ≠ C₂) :
    Disjoint (C₃ : Set Plane)
      (Metric.ball C₁.center C₁.radius ∩ Metric.ball C₂.center C₂.radius) := by
  refine Set.disjoint_left.mpr fun x hx3 ⟨hx1, hx2⟩ ↦ ?_
  have hmem := hlens.2.2.2 C₃ h3 hne1 hne2 x
    ⟨Metric.ball_subset_closedBall hx1, Metric.ball_subset_closedBall hx2⟩ hx3
  have h1' : dist x C₁.center = C₁.radius := Metric.mem_sphere.mp hmem.1
  have h1 := Metric.mem_ball.mp hx1
  linarith

/-- Every third circle `C₃ ∈ F \ {C₁, C₂}` is disjoint from the open boundary arc of `C₁` inside
`ball C₂`. -/
theorem IsLensIn.disjoint_left_arc {F : Finset Circle} {C₁ C₂ : Circle}
    (hlens : IsLensIn F C₁ C₂) {C₃ : Circle} (h3 : C₃ ∈ F) (hne1 : C₃ ≠ C₁) (hne2 : C₃ ≠ C₂) :
    Disjoint (C₃ : Set Plane) ((C₁ : Set Plane) ∩ Metric.ball C₂.center C₂.radius) := by
  refine Set.disjoint_left.mpr fun x hx3 ⟨_, hx2⟩ ↦ ?_
  have hmem := hlens.2.2.2 C₃ h3 hne1 hne2 x
    ⟨Metric.sphere_subset_closedBall ‹_›, Metric.ball_subset_closedBall hx2⟩ hx3
  have h2' : dist x C₂.center = C₂.radius := Metric.mem_sphere.mp hmem.2
  have h2 := Metric.mem_ball.mp hx2
  linarith

/-- **Topological face and two-edge characterization of lenses**: if `IsLensIn F C₁ C₂`, then the
open lens `ball C₁ ∩ ball C₂` is a nonempty connected open face of `(arrangementUnion F)ᶜ`
whose two bounding open arcs contain no arrangement vertices. -/
theorem IsLensIn.openLens_face_and_edges {F : Finset Circle} {C₁ C₂ : Circle}
    (hlens : IsLensIn F C₁ C₂) :
    (Metric.ball C₁.center C₁.radius ∩ Metric.ball C₂.center C₂.radius).Nonempty ∧
      IsOpen (Metric.ball C₁.center C₁.radius ∩ Metric.ball C₂.center C₂.radius) ∧
      IsPreconnected (Metric.ball C₁.center C₁.radius ∩ Metric.ball C₂.center C₂.radius) ∧
      (Metric.ball C₁.center C₁.radius ∩ Metric.ball C₂.center C₂.radius) ⊆
        (arrangementUnion F)ᶜ ∧
      frontier (Metric.ball C₁.center C₁.radius ∩ Metric.ball C₂.center C₂.radius) ⊆
        arrangementUnion F ∧
      Disjoint ((C₁ : Set Plane) ∩ Metric.ball C₂.center C₂.radius) (arrangementVertices F) ∧
      Disjoint ((C₂ : Set Plane) ∩ Metric.ball C₁.center C₁.radius) (arrangementVertices F) := by
  refine ⟨hlens.2.2.1.ball_inter_nonempty, Metric.isOpen_ball.inter Metric.isOpen_ball,
    (convex_ball _ _).inter (convex_ball _ _) |>.isPreconnected, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [arrangementUnion, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
    intro C₃ h3 hx3
    by_cases hC1 : C₃ = C₁
    · subst hC1
      have h1 := Metric.mem_ball.mp hx.1; have h3' := Metric.mem_sphere.mp hx3; linarith
    · by_cases hC2 : C₃ = C₂
      · subst hC2
        have h2 := Metric.mem_ball.mp hx.2; have h3' := Metric.mem_sphere.mp hx3; linarith
      · exact Set.disjoint_left.mp (hlens.disjoint_openLens h3 hC1 hC2) hx3 hx
  · intro x hx
    have hcl : x ∈ Metric.closedBall C₁.center C₁.radius ∩ Metric.closedBall C₂.center C₂.radius :=
      (closure_inter_subset_inter_closure _ _).trans
        (inter_subset_inter Metric.closure_ball_subset_closedBall
          Metric.closure_ball_subset_closedBall)
        hx.1
    have hnot : x ∉ Metric.ball C₁.center C₁.radius ∩ Metric.ball C₂.center C₂.radius := by
      have hx_f := hx
      rw [(Metric.isOpen_ball.inter Metric.isOpen_ball).frontier_eq] at hx_f
      exact hx_f.2
    simp only [arrangementUnion, mem_iUnion, exists_prop]
    by_cases h1 : dist x C₁.center = C₁.radius
    · exact ⟨C₁, hlens.1, h1⟩
    · have hb1 : x ∈ Metric.ball C₁.center C₁.radius :=
        lt_of_le_of_ne (Metric.mem_closedBall.mp hcl.1) h1
      have h2 : dist x C₂.center = C₂.radius :=
        le_antisymm (Metric.mem_closedBall.mp hcl.2) (not_lt.mp fun hlt ↦ hnot ⟨hb1, hlt⟩)
      exact ⟨C₂, hlens.2.1, h2⟩
  · refine Set.disjoint_left.mpr fun x ⟨hx1, hx2⟩ ⟨D₁, hD1, D₂, hD2, hne, hxD1, hxD2⟩ ↦ ?_
    by_cases h1 : D₁ = C₁
    · subst h1
      have hD2_ne1 : D₂ ≠ D₁ := hne.symm
      have hD2_ne2 : D₂ ≠ C₂ := by
        rintro rfl
        have h2 := Metric.mem_ball.mp hx2; have hD := Metric.mem_sphere.mp hxD2; linarith
      exact Set.disjoint_left.mp (hlens.disjoint_left_arc hD2 hD2_ne1 hD2_ne2) hxD2 ⟨hx1, hx2⟩
    · have hD1_ne2 : D₁ ≠ C₂ := by
        rintro rfl
        have h2 := Metric.mem_ball.mp hx2; have hD := Metric.mem_sphere.mp hxD1; linarith
      exact Set.disjoint_left.mp (hlens.disjoint_left_arc hD1 h1 hD1_ne2) hxD1 ⟨hx1, hx2⟩
  · refine Set.disjoint_left.mpr fun x ⟨hx2, hx1⟩ ⟨D₁, hD1, D₂, hD2, hne, hxD1, hxD2⟩ ↦ ?_
    by_cases h1 : D₁ = C₂
    · subst h1
      have hD2_ne1 : D₂ ≠ D₁ := hne.symm
      have hD2_ne2 : D₂ ≠ C₁ := by
        rintro rfl
        have h1 := Metric.mem_ball.mp hx1; have hD := Metric.mem_sphere.mp hxD2; linarith
      exact Set.disjoint_left.mp (hlens.symm.disjoint_left_arc hD2 hD2_ne1 hD2_ne2) hxD2 ⟨hx2, hx1⟩
    · have hD1_ne2 : D₁ ≠ C₁ := by
        rintro rfl
        have h1 := Metric.mem_ball.mp hx1; have hD := Metric.mem_sphere.mp hxD1; linarith
      exact Set.disjoint_left.mp (hlens.symm.disjoint_left_arc hD1 h1 hD1_ne2) hxD1 ⟨hx2, hx1⟩

/-- The finite set of unordered pairs of circles in `F` supporting a lens in
$\mathcal{A}(\mathcal{F})$. -/
noncomputable def lensPairs (F : Finset Circle) : Finset (Sym2 Circle) :=
  let _ := Classical.decEq Circle
  let _ : DecidablePred (fun p : Circle × Circle ↦ IsLensIn F p.1 p.2) := Classical.decPred _
  (F.offDiag.filter fun p ↦ IsLensIn F p.1 p.2).image fun p ↦ s(p.1, p.2)

@[simp]
theorem mem_lensPairs_iff {F : Finset Circle} {C₁ C₂ : Circle} :
    s(C₁, C₂) ∈ lensPairs F ↔ IsLensIn F C₁ C₂ := by
  classical
  simp only [lensPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_offDiag]
  refine ⟨?_, fun h ↦ ⟨(C₁, C₂), ⟨⟨h.1, h.2.1, h.ne⟩, h⟩, rfl⟩⟩
  rintro ⟨⟨a, b⟩, ⟨_, hab⟩, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact hab.symm

/-- The number of lenses in the arrangement $\mathcal{A}(\mathcal{F})$. -/
noncomputable def lensCount (F : Finset Circle) : ℕ :=
  (lensPairs F).card

theorem lensCount_def (F : Finset Circle) : lensCount F = (lensPairs F).card := by
  unfold lensCount; rfl

/-- An ordered pair of circles `(C₁, C₂)` in `F` **creates a lune** $D_1 \setminus D_2$ in the
arrangement $\mathcal{A}(\mathcal{F})$ if `C₁` and `C₂` cross at two distinct points and no third
circle `C₃ ∈ F \ {C₁, C₂}` meets the closed lune `closedBall C₁ \ ball C₂` outside `C₁ ∩ C₂`. -/
def IsLuneIn (F : Finset Circle) (C₁ C₂ : Circle) : Prop :=
  C₁ ∈ F ∧ C₂ ∈ F ∧ AreCrossingCircles C₁ C₂ ∧
    ∀ C₃ ∈ F, C₃ ≠ C₁ → C₃ ≠ C₂ →
      ∀ x ∈ Metric.closedBall C₁.center C₁.radius \ Metric.ball C₂.center C₂.radius,
        x ∈ (C₃ : Set Plane) → x ∈ (C₁ : Set Plane) ∧ x ∈ (C₂ : Set Plane)

theorem isLuneIn_iff {F : Finset Circle} {C₁ C₂ : Circle} :
    IsLuneIn F C₁ C₂ ↔
      C₁ ∈ F ∧ C₂ ∈ F ∧ AreCrossingCircles C₁ C₂ ∧
        ∀ C₃ ∈ F, C₃ ≠ C₁ → C₃ ≠ C₂ →
          ∀ x ∈ Metric.closedBall C₁.center C₁.radius \ Metric.ball C₂.center C₂.radius,
            x ∈ (C₃ : Set Plane) → x ∈ (C₁ : Set Plane) ∧ x ∈ (C₂ : Set Plane) := by
  unfold IsLuneIn; rfl

/-- The finite set of ordered pairs `(C₁, C₂)` in `F` whose disc difference $D_1 \setminus D_2$ is a
lune in $\mathcal{A}(\mathcal{F})$. -/
noncomputable def lunePairs (F : Finset Circle) : Finset (Circle × Circle) :=
  let _ := Classical.decEq Circle
  let _ : DecidablePred (fun p : Circle × Circle ↦ IsLuneIn F p.1 p.2) := Classical.decPred _
  F.offDiag.filter fun p ↦ IsLuneIn F p.1 p.2

@[simp]
theorem mem_lunePairs_iff {F : Finset Circle} {p : Circle × Circle} :
    p ∈ lunePairs F ↔ IsLuneIn F p.1 p.2 := by
  classical
  simp only [lunePairs, Finset.mem_filter, Finset.mem_offDiag]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.1, h.2.2.1.ne⟩, h⟩⟩

/-- The number of lunes in the arrangement $\mathcal{A}(\mathcal{F})$. -/
noncomputable def luneCount (F : Finset Circle) : ℕ :=
  (lunePairs F).card

theorem luneCount_def (F : Finset Circle) : luneCount F = (lunePairs F).card := by
  unfold luneCount; rfl

/-- The red-edge graph on `F`: two circles are connected by a red edge iff they create a lens. -/
def redGraph (F : Finset Circle) : SimpleGraph F where
  Adj u v := IsLensIn F u.1 v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

@[simp]
theorem redGraph_adj {F : Finset Circle} {u v : F} :
    (redGraph F).Adj u v ↔ IsLensIn F u.1 v.1 := by
  unfold redGraph; rfl

/-- The blue-edge graph on `F`: two circles are connected by a blue edge iff they touch
externally. -/
def blueGraph (F : Finset Circle) : SimpleGraph F where
  Adj u v := AreExternallyTouching u.1 v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

@[simp]
theorem blueGraph_adj {F : Finset Circle} {u v : F} :
    (blueGraph F).Adj u v ↔ AreExternallyTouching u.1 v.1 := by
  unfold blueGraph; rfl

/-- Pinchasi's red-blue geometric graph $G(\mathcal{F})$ on `F`, whose edges are pairs of circles
creating a lens (red) or touching externally (blue). -/
def circleGraph (F : Finset Circle) : SimpleGraph F :=
  redGraph F ⊔ blueGraph F

@[simp]
theorem circleGraph_adj {F : Finset Circle} {u v : F} :
    (circleGraph F).Adj u v ↔ IsLensIn F u.1 v.1 ∨ AreExternallyTouching u.1 v.1 := by
  unfold circleGraph redGraph blueGraph; rfl

/-- The planar placement sending each circle in `F` to its center in `EuclideanSpace ℝ (Fin 2)`. -/
def centerPlacement (F : Finset Circle) : F → Plane :=
  fun u ↦ u.1.center

@[simp]
theorem centerPlacement_apply (F : Finset Circle) (u : F) :
    centerPlacement F u = u.1.center := by
  unfold centerPlacement; rfl

/-- For any pairwise intersecting circle family `F`, `centerPlacement F` is injective. -/
theorem centerPlacement_injective {F : Finset Circle} (hF : IsPairwiseIntersecting F) :
    Function.Injective (centerPlacement F) :=
  fun u v h ↦ Subtype.ext (center_injective_of_isPairwiseIntersecting hF u.2 v.2 h)

/-- The red (lens) and blue (external-tangency) edge sets on `F` are disjoint. -/
theorem disjoint_redGraph_blueGraph (F : Finset Circle) :
    Disjoint (redGraph F) (blueGraph F) := by
  rw [disjoint_iff]
  ext u v
  simp only [SimpleGraph.inf_adj, redGraph, blueGraph, SimpleGraph.bot_adj, iff_false, not_and]
  intro hred hblue
  have hlt := hred.2.2.1.2.2.2
  rw [hblue.2.2] at hlt
  exact lt_irrefl _ hlt

/-- The number of edges of `redGraph F` equals `lensCount F`. -/
theorem ncard_edgeSet_redGraph_eq_lensCount (F : Finset Circle) :
    (redGraph F).edgeSet.ncard = lensCount F := by
  classical
  let φ : Sym2 F → Sym2 Circle := Sym2.map Subtype.val
  have hφ_inj : Function.Injective φ := Sym2.map.injective Subtype.val_injective
  have himg : ((redGraph F).edgeFinset.image φ) = lensPairs F := by
    ext e
    induction e using Sym2.ind with | _ C₁ C₂ =>
    simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, mem_lensPairs_iff]
    refine ⟨?_, fun h ↦ ⟨s(⟨C₁, h.1⟩, ⟨C₂, h.2.1⟩), (SimpleGraph.mem_edgeSet _).mpr h, rfl⟩⟩
    rintro ⟨e', he', heq⟩
    induction e' using Sym2.ind with | _ u v =>
    change s(u.1, v.1) = s(C₁, C₂) at heq
    have hadj : IsLensIn F u.1 v.1 := (SimpleGraph.mem_edgeSet _).mp he'
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  rw [← (redGraph F).coe_edgeFinset, Set.ncard_coe_finset,
    ← Finset.card_image_of_injective _ hφ_inj, himg, lensCount_def]

end Papers.arxiv_2403_05270

end
