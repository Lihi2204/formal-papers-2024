module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Report on the 49th Annual
   United States of America Mathematical Olympiad", arXiv:2404.11639 (v1),
   https://arxiv.org/abs/2404.11639v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Geometry.Euclidean.Sphere.SecondInter
public import Mathlib.Geometry.Euclidean.Volume.Triangle
public import Papers.arxiv_2404_11639.Problem1Support

import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.LinearAlgebra.AffineSpace.Basis

/-!
# Minimizing the Circumcenter Triangle Area on a Minor Arc

This module formalizes the first problem and solution from Bela Bajnok's report on the 49th Annual
United States of America Mathematical Olympiad (`arXiv:2404.11639v1`) under standard Lean axioms,
building on `Papers.arxiv-2404.11639.Problem1Support`.

Let $\triangle ABC$ be an acute triangle inscribed in a circle $\omega$ with center $O$ in a
two-dimensional Euclidean affine plane. For a variable point $X$ on the open minor arc $AB$ of
$\omega$, let $D$ be the intersection of segments $\overline{CX}$ and $\overline{AB}$, and let
$O_1$ and $O_2$ denote the circumcenters of triangles $\triangle ADX$ and $\triangle BDX$. Following
Bajnok's geometric argument via the midpoints $M, N, R, S$ of $\overline{CX}, \overline{DX},
\overline{AD}, \overline{DB}$, we establish:

* $O_1, N, O_2$ are collinear along the perpendicular bisector of $\overline{DX}$, while
  $\overline{OM}$ is perpendicular to $\overline{CX}$;
* $RS = \frac{1}{2} AB$, $MN = \frac{1}{2} CD$, and
  $O_1 O_2 = \frac{AB}{2 \sin \angle ADC}$;
* $\triangle OO_1O_2$ is non-degenerate with altitude $\frac{1}{2} CD$ from $O$ and area
  $\frac{AB \cdot CD}{8 \sin \angle ADC}$;
* the area of $\triangle OO_1O_2$ is minimized over the open minor arc $AB$ if and only if $X$ is
  the unique point on the open minor arc $AB$ satisfying $\overline{CX} \perp \overline{AB}$, where
  the minimum area equals one quarter of the area of $\triangle ABC$.

## Main declarations

* `Papers.arxiv_2404_11639.triangleADX`, `Papers.arxiv_2404_11639.triangleBDX`,
  `Papers.arxiv_2404_11639.circumcenterADX`, `Papers.arxiv_2404_11639.circumcenterBDX`,
  `Papers.arxiv_2404_11639.triangleOO1O2`: non-degenerate triangles $\triangle ADX$,
  $\triangle BDX$, their circumcenters $O_1, O_2$, and $\triangle OO_1O_2$.
* `Papers.arxiv_2404_11639.dist_circumcenters_eq`,
  `Papers.arxiv_2404_11639.height_triangleOO1O2_zero`,
  `Papers.arxiv_2404_11639.volume_triangleOO1O2`: exact formulas for $O_1 O_2$, the height from
  $O$, and the area $\frac{AB \cdot CD}{8 \sin \angle ADC}$ of $\triangle OO_1O_2$.
* `Papers.arxiv_2404_11639.optimalArcPoint`,
  `Papers.arxiv_2404_11639.existsUnique_perp_mem_openMinorArc`,
  `Papers.arxiv_2404_11639.volume_triangleOO1O2_le`,
  `Papers.arxiv_2404_11639.volume_triangleOO1O2_eq_iff_inner_eq_zero`,
  `Papers.arxiv_2404_11639.isLeast_volume_triangleOO1O2`,
  `Papers.arxiv_2404_11639.existsUnique_minimizer_volume_triangleOO1O2`: existence, uniqueness,
  and area-minimization characterization of the optimal point $X_0$ with $\overline{CX_0} \perp
  \overline{AB}$.
* `Papers.arxiv_2404_11639.witnessTriangle`, `Papers.arxiv_2404_11639.witnessCircle`,
  `Papers.arxiv_2404_11639.volume_triangleOO1O2_witnessOptimalPoint`: concrete acute triangle
  inscribed in the unit circle in $\mathbb{R}^2$ attaining minimum area $\frac{27}{100}$ at
  $(0, -1)$.

## Source correspondence

* `USAMO2020toMathMag.tex` (`arXiv:2404.11639v1`), lines 60--76:
  first problem statement (lines 60--61) and geometric solution via midpoints $M, N, R, S$ and
  perpendicular bisectors (lines 64--76).

## Formalization Notes

None.
-/

@[expose] public section

open Affine AffineSubspace EuclideanGeometry Set
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2404_11639

section PlanarGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 2)] [MetricSpace P] [NormedAddTorsor V P]

/-- The vertices $A, D, X$ are affinely independent for every
$X \in \mathrm{openMinorArc}(\omega, A, B)$. -/
theorem affineIndependent_ADX {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    AffineIndependent ℝ ![T.points 0, chordInter T X, X] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  obtain ⟨-, hsbtwAB⟩ := chordInter_sbtw hAcute hInscribed hX
  obtain ⟨-, -, -, h2_neg⟩ := (mem_openMinorArc_iff_coord_two_neg hAcute hInscribed).mp hX
  have hAD : T.points 0 ≠ chordInter T X := hsbtwAB.left_ne
  have hmem : X ∈ line[ℝ, T.points 0, chordInter T X] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAD
  rw [affineSpan_pair_eq_of_right_mem_of_ne (hsbtwAB.wbtw.mem_affineSpan) hAD.symm] at hmem
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem with ⟨r, rfl⟩
  let b := triangleAffineBasis T
  have hb0 : b.coord 2 (T.points 0) = 0 := b.coord_apply_ne (by decide)
  have hb1 : b.coord 2 (T.points 1) = 0 := b.coord_apply_ne (by decide)
  have h0 : b.coord 2 (AffineMap.lineMap (T.points 0) (T.points 1) r) = 0 := by
    rw [AffineMap.apply_lineMap, hb0, hb1]
    simp
  exact h2_neg.ne h0

/-- The vertices $B, D, X$ are affinely independent for every
$X \in \mathrm{openMinorArc}(\omega, A, B)$. -/
theorem affineIndependent_BDX {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    AffineIndependent ℝ ![T.points 1, chordInter T X, X] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  obtain ⟨-, hsbtwAB⟩ := chordInter_sbtw hAcute hInscribed hX
  obtain ⟨-, -, -, h2_neg⟩ := (mem_openMinorArc_iff_coord_two_neg hAcute hInscribed).mp hX
  have hBD : T.points 1 ≠ chordInter T X := hsbtwAB.ne_right.symm
  have hmem : X ∈ line[ℝ, T.points 1, chordInter T X] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hBD
  have hspan : line[ℝ, T.points 1, chordInter T X] = line[ℝ, T.points 0, T.points 1] := by
    rw [Set.pair_comm (T.points 0) (T.points 1)]
    exact affineSpan_pair_eq_of_right_mem_of_ne hsbtwAB.symm.wbtw.mem_affineSpan hBD.symm
  rw [hspan] at hmem
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem with ⟨r, rfl⟩
  let b := triangleAffineBasis T
  have hb0 : b.coord 2 (T.points 0) = 0 := b.coord_apply_ne (by decide)
  have hb1 : b.coord 2 (T.points 1) = 0 := b.coord_apply_ne (by decide)
  have h0 : b.coord 2 (AffineMap.lineMap (T.points 0) (T.points 1) r) = 0 := by
    rw [AffineMap.apply_lineMap, hb0, hb1]
    simp
  exact h2_neg.ne h0

/-- The non-degenerate triangle $\triangle ADX$ for $X \in \mathrm{openMinorArc}(\omega, A, B)$. -/
noncomputable def triangleADX {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) : Affine.Triangle ℝ P :=
  ⟨![T.points 0, chordInter T X, X], affineIndependent_ADX hAcute hInscribed hX⟩

/-- The non-degenerate triangle $\triangle BDX$ for $X \in \mathrm{openMinorArc}(\omega, A, B)$. -/
noncomputable def triangleBDX {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) : Affine.Triangle ℝ P :=
  ⟨![T.points 1, chordInter T X, X], affineIndependent_BDX hAcute hInscribed hX⟩

/-- The circumcenter $O_1$ of $\triangle ADX$. -/
noncomputable def circumcenterADX {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) : P :=
  (triangleADX hAcute hInscribed hX).circumcenter

/-- Definitional unfolding of `circumcenterADX`. -/
theorem circumcenterADX_def {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    circumcenterADX hAcute hInscribed hX = (triangleADX hAcute hInscribed hX).circumcenter :=
  rfl

/-- The circumcenter $O_2$ of $\triangle BDX$. -/
noncomputable def circumcenterBDX {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) : P :=
  (triangleBDX hAcute hInscribed hX).circumcenter

/-- Definitional unfolding of `circumcenterBDX`. -/
theorem circumcenterBDX_def {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    circumcenterBDX hAcute hInscribed hX = (triangleBDX hAcute hInscribed hX).circumcenter :=
  rfl

/-! ### Perpendicular Bisectors, Midpoints, and the Circumcenter Triangle `OO₁O₂` -/

omit [Fact (Module.finrank ℝ V = 2)] in
/-- The circle center $O$ lies on the perpendicular bisector of chord $\overline{CX}$. -/
theorem center_mem_perpBisector_CX {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    ω.center ∈ perpBisector (T.points 2) X := by
  rw [mem_perpBisector_iff_dist_eq]
  rw [mem_sphere'.mp (hInscribed 2), mem_sphere'.mp hX.1]

/-- The circumcenter $O_1$ lies on the perpendicular bisector of $\overline{AD}$. -/
theorem circumcenterADX_mem_perpBisector_AD {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    circumcenterADX hAcute hInscribed hX ∈ perpBisector (T.points 0) (chordInter T X) := by
  rw [mem_perpBisector_iff_dist_eq, circumcenterADX_def]
  let t := triangleADX hAcute hInscribed hX
  change dist t.circumcenter (t.points 0) = dist t.circumcenter (t.points 1)
  rw [t.dist_circumcenter_eq_circumradius' 0, t.dist_circumcenter_eq_circumradius' 1]

/-- The circumcenter $O_2$ lies on the perpendicular bisector of $\overline{DB}$. -/
theorem circumcenterBDX_mem_perpBisector_DB {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    circumcenterBDX hAcute hInscribed hX ∈ perpBisector (chordInter T X) (T.points 1) := by
  rw [mem_perpBisector_iff_dist_eq, circumcenterBDX_def]
  let t := triangleBDX hAcute hInscribed hX
  change dist t.circumcenter (t.points 1) = dist t.circumcenter (t.points 0)
  rw [t.dist_circumcenter_eq_circumradius' 1, t.dist_circumcenter_eq_circumradius' 0]

/-- The circumcenter $O_1$ lies on the perpendicular bisector of $\overline{DX}$. -/
theorem circumcenterADX_mem_perpBisector_DX {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    circumcenterADX hAcute hInscribed hX ∈ perpBisector (chordInter T X) X := by
  rw [mem_perpBisector_iff_dist_eq, circumcenterADX_def]
  let t := triangleADX hAcute hInscribed hX
  change dist t.circumcenter (t.points 1) = dist t.circumcenter (t.points 2)
  rw [t.dist_circumcenter_eq_circumradius' 1, t.dist_circumcenter_eq_circumradius' 2]

/-- The circumcenter $O_2$ lies on the perpendicular bisector of $\overline{DX}$. -/
theorem circumcenterBDX_mem_perpBisector_DX {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    circumcenterBDX hAcute hInscribed hX ∈ perpBisector (chordInter T X) X := by
  rw [mem_perpBisector_iff_dist_eq, circumcenterBDX_def]
  let t := triangleBDX hAcute hInscribed hX
  change dist t.circumcenter (t.points 1) = dist t.circumcenter (t.points 2)
  rw [t.dist_circumcenter_eq_circumradius' 1, t.dist_circumcenter_eq_circumradius' 2]

/-- The circumcenters $O_1$, $O_2$, and the midpoint $N$ of $\overline{DX}$ are collinear. -/
theorem collinear_circumcenterADX_midpoint_circumcenterBDX {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    Collinear ℝ ({circumcenterADX hAcute hInscribed hX,
      midpoint ℝ (chordInter T X) X, circumcenterBDX hAcute hInscribed hX} : Set P) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
  let L := perpBisector (chordInter T X) X
  have hDX : chordInter T X ≠ X := (chordInter_sbtw hAcute hInscribed hX).1.ne_right
  have hfin : Module.finrank ℝ L.direction = 1 := by
    rw [direction_perpBisector]
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (X -ᵥ chordInter T X))
    have hspan : Module.finrank ℝ (ℝ ∙ (X -ᵥ chordInter T X)) = 1 :=
      finrank_span_singleton (vsub_ne_zero.mpr hDX.symm)
    have hV : Module.finrank ℝ V = 2 := Fact.out
    omega
  let S : Set P := {circumcenterADX hAcute hInscribed hX,
    midpoint ℝ (chordInter T X) X, circumcenterBDX hAcute hInscribed hX}
  have hsub : S ⊆ (L : Set P) := by
    rintro p (rfl | rfl | rfl)
    · exact circumcenterADX_mem_perpBisector_DX hAcute hInscribed hX
    · exact midpoint_mem_perpBisector (chordInter T X) X
    · exact circumcenterBDX_mem_perpBisector_DX hAcute hInscribed hX
  rw [collinear_iff_finrank_le_one]
  calc
    Module.finrank ℝ (vectorSpan ℝ S)
      ≤ Module.finrank ℝ L.direction :=
        Submodule.finrank_mono (direction_affineSpan ℝ S ▸ direction_le (affineSpan_le.mpr hsub))
    _ = 1 := hfin

/-- The displacement vector $O_2 - O_1$ is orthogonal to the chord vector $X - C$. -/
theorem inner_circumcenter_vsub_chord_eq_zero {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    ⟪circumcenterBDX hAcute hInscribed hX -ᵥ circumcenterADX hAcute hInscribed hX,
      X -ᵥ T.points 2⟫ = 0 := by
  obtain ⟨hsbtwCX, -⟩ := chordInter_sbtw hAcute hInscribed hX
  have hO1 := mem_perpBisector_iff_inner_eq_zero.mp
    (circumcenterADX_mem_perpBisector_DX hAcute hInscribed hX)
  have hO2 := mem_perpBisector_iff_inner_eq_zero.mp
    (circumcenterBDX_mem_perpBisector_DX hAcute hInscribed hX)
  have hsub : ⟪circumcenterBDX hAcute hInscribed hX -ᵥ circumcenterADX hAcute hInscribed hX,
      X -ᵥ chordInter T X⟫ = 0 := by
    rw [← vsub_sub_vsub_cancel_right _ _ (midpoint ℝ (chordInter T X) X), inner_sub_left,
      hO2, hO1, sub_zero]
  obtain ⟨t, ⟨ht0, ht1⟩, hD⟩ := hsbtwCX.mem_image_Ioo
  have hDX_eq : X -ᵥ chordInter T X = (1 - t) • (X -ᵥ T.points 2) := by
    rw [← hD, AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub]
    module
  rw [hDX_eq, inner_smul_right] at hsub
  exact (mul_eq_zero.mp hsub).resolve_left (by linarith)

omit [Fact (Module.finrank ℝ V = 2)] in
/-- The vector $O - M$ from the midpoint $M$ of $\overline{CX}$ to the circle center $O$ is
orthogonal to $X - C$. -/
theorem inner_center_vsub_midpoint_chord_eq_zero {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    ⟪ω.center -ᵥ midpoint ℝ (T.points 2) X, X -ᵥ T.points 2⟫ = 0 :=
  mem_perpBisector_iff_inner_eq_zero.mp (center_mem_perpBisector_CX hInscribed hX)

/-- If $R$ and $S$ are the midpoints of $\overline{AD}$ and $\overline{DB}$, then
$RS = \frac{1}{2} AB$. -/
theorem dist_midpoints_AD_DB {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    dist (midpoint ℝ (T.points 0) (chordInter T X)) (midpoint ℝ (chordInter T X) (T.points 1)) =
      dist (T.points 0) (T.points 1) / 2 := by
  have _ := (chordInter_sbtw hAcute hInscribed hX).2
  have hvsub : midpoint ℝ (chordInter T X) (T.points 1) -ᵥ
      midpoint ℝ (T.points 0) (chordInter T X) = (2 : ℝ)⁻¹ • (T.points 1 -ᵥ T.points 0) := by
    rw [← vsub_add_vsub_cancel (midpoint ℝ (chordInter T X) (T.points 1)) (chordInter T X),
      midpoint_vsub_left, right_vsub_midpoint, invOf_eq_inv, ← smul_add, vsub_add_vsub_cancel]
  rw [dist_comm, dist_eq_norm_vsub V, hvsub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ← dist_eq_norm_vsub V (T.points 1),
    dist_comm (T.points 1), inv_mul_eq_div]

/-- If $M$ and $N$ are the midpoints of $\overline{CX}$ and $\overline{DX}$, then
$MN = \frac{1}{2} CD$. -/
theorem dist_midpoints_CX_DX {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    dist (midpoint ℝ (T.points 2) X) (midpoint ℝ (chordInter T X) X) =
      dist (T.points 2) (chordInter T X) / 2 := by
  have _ := (chordInter_sbtw hAcute hInscribed hX).1
  have hvsub : midpoint ℝ (chordInter T X) X -ᵥ midpoint ℝ (T.points 2) X =
      (2 : ℝ)⁻¹ • (chordInter T X -ᵥ T.points 2) := by
    rw [← vsub_add_vsub_cancel (midpoint ℝ (chordInter T X) X) X,
      midpoint_vsub_right, right_vsub_midpoint, invOf_eq_inv, ← smul_add,
      ← neg_vsub_eq_vsub_rev X (chordInter T X), neg_add_eq_sub, vsub_sub_vsub_cancel_left]
  rw [dist_comm, dist_eq_norm_vsub V, hvsub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ← dist_eq_norm_vsub V (chordInter T X),
    dist_comm (chordInter T X), inv_mul_eq_div]

/-- Expressing $\angle ADC$ as the angle between the opposite edge vectors $A - B$ and $C - X$,
and hence $\sin \angle ADC = \sin \angle(B - A, X - C)$. -/
private lemma angle_ADC_eq_angle_edges {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    ∠ (T.points 0) (chordInter T X) (T.points 2) =
      InnerProductGeometry.angle (T.points 1 -ᵥ T.points 0) (X -ᵥ T.points 2) := by
  obtain ⟨hsbtwCX, hsbtwAB⟩ := chordInter_sbtw hAcute hInscribed hX
  obtain ⟨s, ⟨hs0, _⟩, hDs⟩ := hsbtwCX.mem_image_Ioo
  obtain ⟨t, ⟨ht0, _⟩, hDt⟩ := hsbtwAB.mem_image_Ioo
  have hAD : T.points 0 -ᵥ chordInter T X = (-t) • (T.points 1 -ᵥ T.points 0) := by
    rw [← hDt, AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, vsub_self, zero_sub, neg_smul]
  have hCD : T.points 2 -ᵥ chordInter T X = (-s) • (X -ᵥ T.points 2) := by
    rw [← hDs, AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, vsub_self, zero_sub, neg_smul]
  change InnerProductGeometry.angle (T.points 0 -ᵥ chordInter T X)
    (T.points 2 -ᵥ chordInter T X) = _
  rw [hAD, hCD, InnerProductGeometry.angle_smul_left_of_neg _ _ (neg_lt_zero.mpr ht0),
    InnerProductGeometry.angle_smul_right_of_neg _ _ (neg_lt_zero.mpr hs0),
    InnerProductGeometry.angle_neg_neg]

/-- For $X \in \mathrm{openMinorArc}(\omega, A, B)$, $\sin \angle ADC$ is strictly positive. -/
theorem sin_angle_chordInter_pos {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    0 < Real.sin (∠ (T.points 0) (chordInter T X) (T.points 2)) := by
  apply EuclideanGeometry.sin_pos_of_not_collinear
  intro hcol
  obtain ⟨_, hsbtwAB⟩ := chordInter_sbtw hAcute hInscribed hX
  have hAD : T.points 0 ≠ chordInter T X := hsbtwAB.left_ne
  have hC_mem : T.points 2 ∈ line[ℝ, T.points 0, chordInter T X] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAD
  rw [affineSpan_pair_eq_of_right_mem_of_ne hsbtwAB.wbtw.mem_affineSpan hAD.symm] at hC_mem
  have hC_mem' : T.points 2 ∈ line[ℝ, T.points 1, T.points 0] := by
    rwa [Set.pair_comm]
  have hcolT : Collinear ℝ ({T.points 0, T.points 1, T.points 2} : Set P) := by
    rw [Set.insert_comm (T.points 0) (T.points 1), Set.pair_comm (T.points 0) (T.points 2),
      Set.insert_comm (T.points 1) (T.points 2)]
    exact collinear_insert_of_mem_affineSpan_pair hC_mem'
  have hind : AffineIndependent ℝ ![T.points 0, T.points 1, T.points 2] := by
    have heq : ![T.points 0, T.points 1, T.points 2] = T.points := by
      ext i; fin_cases i <;> rfl
    rw [heq]; exact T.independent
  exact (affineIndependent_iff_not_collinear_set.mp hind) hcolT

/-- Bajnok's circumcenter-distance formula:
$O_1 O_2 = \frac{AB}{2 \sin \angle ADC}$. -/
theorem dist_circumcenters_eq {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    dist (circumcenterADX hAcute hInscribed hX) (circumcenterBDX hAcute hInscribed hX) =
      dist (T.points 0) (T.points 1) /
        (2 * Real.sin (∠ (T.points 0) (chordInter T X) (T.points 2))) := by
  let A := T.points 0
  let B := T.points 1
  let C := T.points 2
  let D := chordInter T X
  let O1 := circumcenterADX hAcute hInscribed hX
  let O2 := circumcenterBDX hAcute hInscribed hX
  let R_mid := midpoint ℝ A D
  let S_mid := midpoint ℝ D B
  obtain ⟨hsbtwCX, hsbtwAB⟩ := chordInter_sbtw hAcute hInscribed hX
  obtain ⟨t, ⟨ht0, ht1⟩, hDt⟩ := hsbtwAB.mem_image_Ioo
  have hO1R : ⟪O1 -ᵥ R_mid, B -ᵥ A⟫ = 0 := by
    have h := mem_perpBisector_iff_inner_eq_zero.mp
      (circumcenterADX_mem_perpBisector_AD hAcute hInscribed hX)
    have hDA : D -ᵥ A = t • (B -ᵥ A) := by
      change chordInter T X -ᵥ T.points 0 = _
      rw [← hDt, AffineMap.lineMap_apply, vadd_vsub]
    rw [hDA, inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left ht0.ne'
  have hO2S : ⟪O2 -ᵥ S_mid, B -ᵥ A⟫ = 0 := by
    have h := mem_perpBisector_iff_inner_eq_zero.mp
      (circumcenterBDX_mem_perpBisector_DB hAcute hInscribed hX)
    have hBD : B -ᵥ D = (1 - t) • (B -ᵥ A) := by
      change T.points 1 -ᵥ chordInter T X = _
      rw [← hDt, AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub]
      module
    rw [hBD, inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left (by linarith)
  have hSR : S_mid -ᵥ R_mid = (2 : ℝ)⁻¹ • (B -ᵥ A) := by
    rw [← vsub_add_vsub_cancel S_mid D R_mid, midpoint_vsub_left, right_vsub_midpoint,
      invOf_eq_inv, ← smul_add, vsub_add_vsub_cancel]
  have hinner_AB : ⟪O2 -ᵥ O1, B -ᵥ A⟫ = dist A B ^ 2 / 2 := by
    have hdecomp : O2 -ᵥ O1 = (O2 -ᵥ S_mid) + (S_mid -ᵥ R_mid) - (O1 -ᵥ R_mid) := by
      simp [vsub_add_vsub_cancel, vsub_sub_vsub_cancel_right]
    rw [hdecomp, inner_sub_left, inner_add_left, hO2S, hO1R, zero_add, sub_zero, hSR,
      real_inner_smul_left, real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V B A, dist_comm B A]
    ring
  have horth_XC : ⟪O2 -ᵥ O1, X -ᵥ C⟫ = 0 :=
    inner_circumcenter_vsub_chord_eq_zero hAcute hInscribed hX
  have hXC_ne : X -ᵥ C ≠ 0 := vsub_ne_zero.mpr hsbtwCX.left_ne_right.symm
  have key := norm_mul_norm_mul_sin_angle_eq_abs_inner horth_XC hXC_ne (u := B -ᵥ A)
  rw [← angle_ADC_eq_angle_edges hAcute hInscribed hX, ← dist_eq_norm_vsub V B A, dist_comm B A,
    ← dist_eq_norm_vsub V O2 O1, dist_comm O2 O1, hinner_AB,
    abs_of_nonneg (by positivity)] at key
  have hAB_pos : 0 < dist A B := dist_pos.mpr (T.independent.injective.ne (by decide))
  have hsin_pos : 0 < Real.sin (∠ A D C) := sin_angle_chordInter_pos hAcute hInscribed hX
  apply eq_div_of_mul_eq (by positivity)
  nlinarith

/-- Inner product of $O - O_1$ with the chord vector $X - C$. -/
private lemma inner_center_vsub_circumcenterADX_chord {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    ⟪ω.center -ᵥ circumcenterADX hAcute hInscribed hX, X -ᵥ T.points 2⟫ =
      -(dist (T.points 2) (chordInter T X) * dist (T.points 2) X) / 2 := by
  let C := T.points 2
  let D := chordInter T X
  let M := midpoint ℝ C X
  let N := midpoint ℝ D X
  let O1 := circumcenterADX hAcute hInscribed hX
  obtain ⟨hsbtwCX, -⟩ := chordInter_sbtw hAcute hInscribed hX
  obtain ⟨s, ⟨hs0, hs1⟩, hDs⟩ := hsbtwCX.mem_image_Ioo
  have hOM : ⟪ω.center -ᵥ M, X -ᵥ C⟫ = 0 :=
    inner_center_vsub_midpoint_chord_eq_zero hInscribed hX
  have hO1N : ⟪O1 -ᵥ N, X -ᵥ C⟫ = 0 := by
    have h := mem_perpBisector_iff_inner_eq_zero.mp
      (circumcenterADX_mem_perpBisector_DX hAcute hInscribed hX)
    have hXD : X -ᵥ D = (1 - s) • (X -ᵥ C) := by
      change X -ᵥ chordInter T X = _
      rw [← hDs, AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub]
      module
    rw [hXD, inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left (by linarith)
  have hMN : M -ᵥ N = -((2 : ℝ)⁻¹ • (D -ᵥ C)) := by
    have hNM : N -ᵥ M = (2 : ℝ)⁻¹ • (D -ᵥ C) := by
      rw [← vsub_add_vsub_cancel N X M, midpoint_vsub_right, right_vsub_midpoint, invOf_eq_inv,
        ← smul_add, ← neg_vsub_eq_vsub_rev X D, neg_add_eq_sub, vsub_sub_vsub_cancel_left]
    rw [← neg_vsub_eq_vsub_rev, hNM]
  have hDC_eq : D -ᵥ C = s • (X -ᵥ C) := by
    change chordInter T X -ᵥ T.points 2 = _
    rw [← hDs, AffineMap.lineMap_apply, vadd_vsub]
  have hdist_CD : dist C D = s * dist C X := by
    rw [dist_comm C D, dist_eq_norm_vsub V D C, hDC_eq, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs0, ← dist_eq_norm_vsub V X C, dist_comm X C]
  have hdecomp : ω.center -ᵥ O1 = (ω.center -ᵥ M) + (M -ᵥ N) - (O1 -ᵥ N) := by
    simp [vsub_add_vsub_cancel, vsub_sub_vsub_cancel_right]
  rw [hdecomp, inner_sub_left, inner_add_left, hOM, hO1N, zero_add, sub_zero, hMN,
    hDC_eq, inner_neg_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V X C, dist_comm X C, hdist_CD]
  ring

/-- The points $O$, $O_1$, and $O_2$ are affinely independent for every
$X \in \mathrm{openMinorArc}(\omega, A, B)$. -/
theorem affineIndependent_OO1O2 {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    AffineIndependent ℝ ![ω.center, circumcenterADX hAcute hInscribed hX,
      circumcenterBDX hAcute hInscribed hX] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  let O1 := circumcenterADX hAcute hInscribed hX
  let O2 := circumcenterBDX hAcute hInscribed hX
  have hO12_pos : 0 < dist O1 O2 := by
    rw [dist_circumcenters_eq hAcute hInscribed hX]
    exact div_pos (dist_pos.mpr (T.independent.injective.ne (by decide)))
      (mul_pos two_pos (sin_angle_chordInter_pos hAcute hInscribed hX))
  have hO12 : O1 ≠ O2 := dist_pos.mp hO12_pos
  have hO_mem : ω.center ∈ line[ℝ, O1, O2] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp [O1]) (by simp [O2]) (by simp) hO12
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hO_mem with ⟨r, hr⟩
  have hvsub : ω.center -ᵥ O1 = r • (O2 -ᵥ O1) := by
    rw [← hr, AffineMap.lineMap_apply, vadd_vsub]
  have hzero : ⟪ω.center -ᵥ O1, X -ᵥ T.points 2⟫ = 0 := by
    rw [hvsub, real_inner_smul_left, inner_circumcenter_vsub_chord_eq_zero hAcute hInscribed hX,
      mul_zero]
  rw [inner_center_vsub_circumcenterADX_chord hAcute hInscribed hX] at hzero
  obtain ⟨hsbtwCX, -⟩ := chordInter_sbtw hAcute hInscribed hX
  have hCD : 0 < dist (T.points 2) (chordInter T X) := dist_pos.mpr hsbtwCX.left_ne
  have hCX : 0 < dist (T.points 2) X := dist_pos.mpr hsbtwCX.left_ne_right
  nlinarith

/-- The circumcenter triangle $\triangle OO_1O_2$ for
$X \in \mathrm{openMinorArc}(\omega, A, B)$. -/
noncomputable def triangleOO1O2 {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) : Affine.Triangle ℝ P :=
  ⟨![ω.center, circumcenterADX hAcute hInscribed hX, circumcenterBDX hAcute hInscribed hX],
    affineIndependent_OO1O2 hAcute hInscribed hX⟩

/-- Definitional unfolding of `triangleOO1O2`. -/
theorem triangleOO1O2_def {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    triangleOO1O2 hAcute hInscribed hX =
      ⟨![ω.center, circumcenterADX hAcute hInscribed hX, circumcenterBDX hAcute hInscribed hX],
        affineIndependent_OO1O2 hAcute hInscribed hX⟩ :=
  rfl

/-- The altitude of $\triangle OO_1O_2$ from $O$ equals $\frac{1}{2} CD$
(the segment length $MN$). -/
theorem height_triangleOO1O2_zero {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    (triangleOO1O2 hAcute hInscribed hX).height 0 =
      dist (T.points 2) (chordInter T X) / 2 := by
  let tri := triangleOO1O2 hAcute hInscribed hX
  let H := tri.altitudeFoot 0
  let O1 := circumcenterADX hAcute hInscribed hX
  let O2 := circumcenterBDX hAcute hInscribed hX
  have hH_mem : H ∈ line[ℝ, O1, O2] := by
    have hmem := tri.altitudeFoot_mem_affineSpan_image_compl 0
    have himg : tri.points '' ({0}ᶜ : Set (Fin 3)) = {O1, O2} := by
      ext p
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
        tri, triangleOO1O2]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i
        · exact absurd rfl hi
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
    rwa [himg] at hmem
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hH_mem with ⟨r, hr⟩
  have hHO1_orth : ⟪H -ᵥ O1, X -ᵥ T.points 2⟫ = 0 := by
    have hv : H -ᵥ O1 = r • (O2 -ᵥ O1) := by rw [← hr, AffineMap.lineMap_apply, vadd_vsub]
    rw [hv, real_inner_smul_left, inner_circumcenter_vsub_chord_eq_zero hAcute hInscribed hX,
      mul_zero]
  have hOH_inner : ⟪ω.center -ᵥ H, X -ᵥ T.points 2⟫ =
      -(dist (T.points 2) (chordInter T X) * dist (T.points 2) X) / 2 := by
    rw [← vsub_sub_vsub_cancel_right ω.center H O1, inner_sub_left, hHO1_orth, sub_zero,
      inner_center_vsub_circumcenterADX_chord hAcute hInscribed hX]
  have hOH_orth : ⟪ω.center -ᵥ H, O2 -ᵥ O1⟫ = 0 := by
    have h1 := tri.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (i := 0) (j := 1) (by decide)
    have h2 := tri.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (i := 0) (j := 2) (by decide)
    have h1' : ⟪ω.center -ᵥ H, O1 -ᵥ H⟫ = 0 := by
      rw [real_inner_comm]
      exact h1
    have h2' : ⟪ω.center -ᵥ H, O2 -ᵥ H⟫ = 0 := by
      rw [real_inner_comm]
      exact h2
    rw [← vsub_sub_vsub_cancel_right O2 O1 H, inner_sub_right, h2', h1', sub_zero]
  have hO12_ne : O2 -ᵥ O1 ≠ 0 :=
    vsub_ne_zero.mpr (tri.independent.injective.ne (by decide : (2 : Fin 3) ≠ 1))
  have hangle_right : InnerProductGeometry.angle (X -ᵥ T.points 2) (O2 -ᵥ O1) = π / 2 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp
      (by rw [real_inner_comm]; exact inner_circumcenter_vsub_chord_eq_zero hAcute hInscribed hX)
  have key := norm_mul_norm_mul_sin_angle_eq_abs_inner hOH_orth hO12_ne (u := X -ᵥ T.points 2)
  rw [hangle_right, Real.sin_pi_div_two, mul_one, ← dist_eq_norm_vsub V ω.center H,
    ← dist_eq_norm_vsub V X (T.points 2), dist_comm X (T.points 2), hOH_inner] at key
  have hCD : 0 < dist (T.points 2) (chordInter T X) :=
    dist_pos.mpr (chordInter_sbtw hAcute hInscribed hX).1.left_ne
  have hCX : 0 < dist (T.points 2) X :=
    dist_pos.mpr (chordInter_sbtw hAcute hInscribed hX).1.left_ne_right
  have habs : |-(dist (T.points 2) (chordInter T X) * dist (T.points 2) X) / 2| =
      dist (T.points 2) (chordInter T X) / 2 * dist (T.points 2) X := by
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    ring
  rw [habs] at key
  change dist ω.center H = _
  exact mul_right_cancel₀ hCX.ne' key

/-- Bajnok's area formula for $\triangle OO_1O_2$:
$\mathrm{Area}(\triangle OO_1O_2) = \frac{AB \cdot CD}{8 \sin \angle ADC}$. -/
theorem volume_triangleOO1O2 {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    (triangleOO1O2 hAcute hInscribed hX).volume =
      dist (T.points 0) (T.points 1) * dist (T.points 2) (chordInter T X) /
        (8 * Real.sin (∠ (T.points 0) (chordInter T X) (T.points 2))) := by
  rw [(triangleOO1O2 hAcute hInscribed hX).volume_eq_height_mul
      (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide),
    height_triangleOO1O2_zero hAcute hInscribed hX]
  change 2⁻¹ * (dist (T.points 2) (chordInter T X) / 2) *
    dist (circumcenterADX hAcute hInscribed hX) (circumcenterBDX hAcute hInscribed hX) = _
  rw [dist_circumcenters_eq hAcute hInscribed hX]
  have hsin : Real.sin (∠ (T.points 0) (chordInter T X) (T.points 2)) ≠ 0 :=
    (sin_angle_chordInter_pos hAcute hInscribed hX).ne'
  field_simp
  ring

/-! ### Minimizing the Area of `OO₁O₂` over the Open Minor Arc -/

/-- The unique area-minimizing point $X_0$ on the open minor arc $AB$, constructed as the second
intersection of $\omega$ with the altitude of $\triangle ABC$ from $C$. -/
noncomputable def optimalArcPoint {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (_hAcute : IsAcuteTriangle T) (_hInscribed : ∀ i, T.points i ∈ ω) : P :=
  ω.secondInter (T.points 2) (T.altitudeFoot 2 -ᵥ T.points 2)

omit [Fact (Module.finrank ℝ V = 2)] in
/-- Definitional unfolding of `optimalArcPoint`. -/
theorem optimalArcPoint_def {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) :
    optimalArcPoint hAcute hInscribed =
      ω.secondInter (T.points 2) (T.altitudeFoot 2 -ᵥ T.points 2) :=
  rfl

omit [Fact (Module.finrank ℝ V = 2)] in
/-- The altitude vector from $C$ to its foot on side $AB$ is orthogonal to $B - A$. -/
private lemma inner_altitudeFoot_sub_base_eq_zero (T : Affine.Triangle ℝ P) :
    ⟪T.points 2 -ᵥ T.altitudeFoot 2, T.points 1 -ᵥ T.points 0⟫ = 0 := by
  let H := T.altitudeFoot 2
  have h0 : ⟪T.points 2 -ᵥ H, T.points 0 -ᵥ H⟫ = 0 := by
    rw [real_inner_comm]
    exact T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (i := 2) (j := 0) (by decide)
  have h1 : ⟪T.points 2 -ᵥ H, T.points 1 -ᵥ H⟫ = 0 := by
    rw [real_inner_comm]
    exact T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (i := 2) (j := 1) (by decide)
  rw [← vsub_sub_vsub_cancel_right (T.points 1) (T.points 0) H, inner_sub_right, h1, h0, sub_zero]

omit [Fact (Module.finrank ℝ V = 2)] in
/-- For an acute triangle $T$, the foot of the altitude from $C$ (`T.altitudeFoot 2`) lies strictly
between $A$ and $B$. -/
private lemma sbtw_altitudeFoot_two {T : Affine.Triangle ℝ P} (hAcute : IsAcuteTriangle T) :
    Sbtw ℝ (T.points 0) (T.altitudeFoot 2) (T.points 1) := by
  let A := T.points 0
  let B := T.points 1
  let C := T.points 2
  let H := T.altitudeFoot 2
  have hH_mem : H ∈ line[ℝ, A, B] := by
    have hmem := T.altitudeFoot_mem_affineSpan_image_compl 2
    have himg : T.points '' ({2}ᶜ : Set (Fin 3)) = {A, B} := by
      ext p
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff, A, B]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hi
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
    rwa [himg] at hmem
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hH_mem with ⟨t, ht⟩
  have hCH_orth : ⟪C -ᵥ H, B -ᵥ A⟫ = 0 := inner_altitudeFoot_sub_base_eq_zero T
  have hHA : H -ᵥ A = t • (B -ᵥ A) := by rw [← ht, AffineMap.lineMap_apply, vadd_vsub]
  have hHB : H -ᵥ B = (t - 1) • (B -ᵥ A) := by
    calc
      H -ᵥ B = (H -ᵥ A) + (A -ᵥ B) := (vsub_add_vsub_cancel H A B).symm
      _ = t • (B -ᵥ A) - (B -ᵥ A) := by rw [hHA, ← neg_vsub_eq_vsub_rev B A, sub_eq_add_neg]
      _ = (t - 1) • (B -ᵥ A) := by module
  have hAB_pos : 0 < ‖B -ᵥ A‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr (T.independent.injective.ne (by decide))))
  have ht_pos : 0 < t := by
    have hpos : 0 < ⟪C -ᵥ A, B -ᵥ A⟫ :=
      hAcute.inner_vsub_pos (i₁ := 2) (i₂ := 0) (i₃ := 1) (by decide) (by decide) (by decide)
    rw [← vsub_add_vsub_cancel C H A, inner_add_left, hCH_orth, zero_add, hHA,
      real_inner_smul_left, real_inner_self_eq_norm_sq] at hpos
    exact pos_of_mul_pos_left hpos hAB_pos.le
  have ht_lt : t < 1 := by
    have hpos : 0 < ⟪C -ᵥ B, A -ᵥ B⟫ :=
      hAcute.inner_vsub_pos (i₁ := 2) (i₂ := 1) (i₃ := 0) (by decide) (by decide) (by decide)
    rw [← neg_vsub_eq_vsub_rev B A, inner_neg_right, ← vsub_add_vsub_cancel C H B,
      inner_add_left, hCH_orth, zero_add, hHB, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hpos
    have : (t - 1) * ‖B -ᵥ A‖ ^ 2 < 0 := by linarith
    have hsub_neg : t - 1 < 0 := by nlinarith
    linarith
  have hAB : A ≠ B := T.independent.injective.ne (by decide)
  exact sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨t, ⟨ht_pos, ht_lt⟩, ht⟩, hAB⟩

/-- The optimal point `optimalArcPoint hAcute hInscribed` lies on the open minor arc $AB$. -/
theorem optimalArcPoint_mem_openMinorArc {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) :
    optimalArcPoint hAcute hInscribed ∈ openMinorArc ω (T.points 0) (T.points 1) := by
  let A := T.points 0
  let B := T.points 1
  let C := T.points 2
  let H := T.altitudeFoot 2
  let X0 := optimalArcPoint hAcute hInscribed
  have hsbtwAB : Sbtw ℝ A H B := sbtw_altitudeFoot_two hAcute
  have hH_lt : dist H ω.center < ω.radius := by
    rw [dist_comm]
    exact ω.dist_center_lt_radius_of_sbtw (hInscribed 0) (hInscribed 1) hsbtwAB
  have hsbtwCX0 : Sbtw ℝ C H X0 := ω.sbtw_secondInter (hInscribed 2) hH_lt
  have hX0_mem : X0 ∈ ω := (Sphere.secondInter_mem _).mpr (hInscribed 2)
  have hindABC : AffineIndependent ℝ ![A, B, C] := by
    have heq : ![A, B, C] = T.points := by ext i; fin_cases i <;> rfl
    rw [heq]; exact T.independent
  have hX0_ne_A : X0 ≠ A := by
    intro hEq
    have hcol : Collinear ℝ ({A, B, C} : Set P) := by
      have hH_mem : H ∈ line[ℝ, C, A] := by
        simpa [hEq] using hsbtwCX0.wbtw.mem_affineSpan
      have hC_line : C ∈ line[ℝ, A, H] := by
        have hH_mem' : H ∈ line[ℝ, A, C] := by rwa [Set.pair_comm]
        have hspan : line[ℝ, A, H] = line[ℝ, A, C] :=
          affineSpan_pair_eq_of_right_mem_of_ne hH_mem' hsbtwAB.left_ne.symm
        rw [hspan, Set.pair_comm]
        exact left_mem_affineSpan_pair ℝ C A
      rw [affineSpan_pair_eq_of_right_mem_of_ne hsbtwAB.wbtw.mem_affineSpan
        hsbtwAB.left_ne.symm] at hC_line
      have hC_line' : C ∈ line[ℝ, B, A] := by rwa [Set.pair_comm]
      rw [Set.insert_comm A B, Set.pair_comm A C, Set.insert_comm B C]
      exact collinear_insert_of_mem_affineSpan_pair hC_line'
    exact (affineIndependent_iff_not_collinear_set.mp hindABC) hcol
  have hX0_ne_B : X0 ≠ B := by
    intro hEq
    have hcol : Collinear ℝ ({A, B, C} : Set P) := by
      have hH_mem : H ∈ line[ℝ, C, B] := by
        simpa [hEq] using hsbtwCX0.wbtw.mem_affineSpan
      have hC_line : C ∈ line[ℝ, B, H] := by
        have hH_mem' : H ∈ line[ℝ, B, C] := by rwa [Set.pair_comm]
        have hspan : line[ℝ, B, H] = line[ℝ, B, C] :=
          affineSpan_pair_eq_of_right_mem_of_ne hH_mem' hsbtwAB.ne_right
        rw [hspan, Set.pair_comm]
        exact left_mem_affineSpan_pair ℝ C B
      have hspan : line[ℝ, B, H] = line[ℝ, A, B] := by
        rw [Set.pair_comm A B]
        exact affineSpan_pair_eq_of_right_mem_of_ne hsbtwAB.symm.wbtw.mem_affineSpan
          hsbtwAB.ne_right
      rw [hspan] at hC_line
      have hC_line' : C ∈ line[ℝ, B, A] := by rwa [Set.pair_comm]
      rw [Set.insert_comm A B, Set.pair_comm A C, Set.insert_comm B C]
      exact collinear_insert_of_mem_affineSpan_pair hC_line'
    exact (affineIndependent_iff_not_collinear_set.mp hindABC) hcol
  rw [mem_openMinorArc_iff_segment_inter_nonempty hAcute hInscribed]
  exact ⟨hX0_mem, hX0_ne_A, hX0_ne_B, ⟨H, hsbtwCX0.wbtw, hsbtwAB.wbtw⟩⟩

/-- At `optimalArcPoint hAcute hInscribed`, the chord intersection `chordInter` equals the altitude
foot `T.altitudeFoot 2`. -/
theorem chordInter_optimalArcPoint {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) :
    chordInter T (optimalArcPoint hAcute hInscribed) = T.altitudeFoot 2 := by
  have hsbtwAB := sbtw_altitudeFoot_two hAcute
  have hH_lt : dist (T.altitudeFoot 2) ω.center < ω.radius := by
    rw [dist_comm]
    exact ω.dist_center_lt_radius_of_sbtw (hInscribed 0) (hInscribed 1) hsbtwAB
  have hsbtwCX0 := ω.sbtw_secondInter (hInscribed 2) hH_lt
  exact (chordInter_eq hAcute hInscribed (optimalArcPoint_mem_openMinorArc hAcute hInscribed)
    hsbtwCX0.wbtw hsbtwAB.wbtw).symm

omit [Fact (Module.finrank ℝ V = 2)] in
/-- The chord from $C$ to `optimalArcPoint hAcute hInscribed` is perpendicular to side $AB$. -/
theorem optimalArcPoint_inner_eq_zero {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) :
    ⟪optimalArcPoint hAcute hInscribed -ᵥ T.points 2, T.points 1 -ᵥ T.points 0⟫ = 0 := by
  have hCH : ⟪T.altitudeFoot 2 -ᵥ T.points 2, T.points 1 -ᵥ T.points 0⟫ = 0 := by
    rw [← neg_vsub_eq_vsub_rev (T.points 2), inner_neg_left, neg_eq_zero]
    exact inner_altitudeFoot_sub_base_eq_zero T
  rw [optimalArcPoint_def, Sphere.secondInter_eq_lineMap, AffineMap.lineMap_apply, vadd_vsub,
    real_inner_smul_left, hCH, mul_zero]

/-- A point $X$ on the open minor arc $AB$ satisfies $\overline{CX} \perp \overline{AB}$ if and only
if $X$ equals `optimalArcPoint hAcute hInscribed`. -/
theorem mem_openMinorArc_and_inner_eq_zero_iff_eq_optimalArcPoint
    {T : Affine.Triangle ℝ P} {ω : Sphere P} (hAcute : IsAcuteTriangle T)
    (hInscribed : ∀ i, T.points i ∈ ω) {X : P} :
    (X ∈ openMinorArc ω (T.points 0) (T.points 1) ∧
        ⟪X -ᵥ T.points 2, T.points 1 -ᵥ T.points 0⟫ = 0) ↔
      X = optimalArcPoint hAcute hInscribed := by
  refine ⟨fun ⟨hX, horth⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hsbtwCX, hsbtwAB⟩ := chordInter_sbtw hAcute hInscribed hX
    let D := chordInter T X
    let H := T.altitudeFoot 2
    obtain ⟨s, ⟨hs0, _⟩, hDs⟩ := hsbtwCX.mem_image_Ioo
    have hDC_orth : ⟪D -ᵥ T.points 2, T.points 1 -ᵥ T.points 0⟫ = 0 := by
      have hDC : D -ᵥ T.points 2 = s • (X -ᵥ T.points 2) := by
        change chordInter T X -ᵥ T.points 2 = _
        rw [← hDs, AffineMap.lineMap_apply, vadd_vsub]
      rw [hDC, real_inner_smul_left, horth, mul_zero]
    have hHC_orth : ⟪H -ᵥ T.points 2, T.points 1 -ᵥ T.points 0⟫ = 0 := by
      rw [← neg_vsub_eq_vsub_rev (T.points 2), inner_neg_left, neg_eq_zero]
      exact inner_altitudeFoot_sub_base_eq_zero T
    have hDH_orth : ⟪D -ᵥ H, T.points 1 -ᵥ T.points 0⟫ = 0 := by
      rw [← vsub_sub_vsub_cancel_right D H (T.points 2), inner_sub_left, hDC_orth, hHC_orth,
        sub_zero]
    have hDH_span : ∃ u : ℝ, D -ᵥ H = u • (T.points 1 -ᵥ T.points 0) := by
      obtain ⟨t1, _, ht1⟩ := hsbtwAB.mem_image_Ioo
      obtain ⟨t2, _, ht2⟩ := (sbtw_altitudeFoot_two hAcute).mem_image_Ioo
      refine ⟨t1 - t2, ?_⟩
      change chordInter T X -ᵥ T.altitudeFoot 2 = _
      rw [← ht1, ← ht2, AffineMap.lineMap_apply, AffineMap.lineMap_apply,
        vadd_vsub_vadd_cancel_right, sub_smul]
    rcases hDH_span with ⟨u, hu⟩
    have hDH_zero : D = H := by
      rw [hu, real_inner_smul_left, real_inner_self_eq_norm_sq] at hDH_orth
      have hAB_ne : ‖T.points 1 -ᵥ T.points 0‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr
          (vsub_ne_zero.mpr (T.independent.injective.ne (by decide))))
      have hu0 : u = 0 := (mul_eq_zero.mp hDH_orth).resolve_right hAB_ne
      exact vsub_eq_zero_iff_eq.mp (by simpa [hu0] using hu)
    have hX_line : X ∈ line[ℝ, T.points 2, H] := by
      rw [← hDH_zero]
      have hD_line : D ∈ line[ℝ, T.points 2, X] := hsbtwCX.wbtw.mem_affineSpan
      exact (affineSpan_pair_eq_of_right_mem_of_ne hD_line hsbtwCX.left_ne.symm ▸
        right_mem_affineSpan_pair ℝ (T.points 2) X : X ∈ line[ℝ, T.points 2, D])
    rcases (Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair
      (hInscribed 2) hX_line).mpr hX.1 with hXC | hX_eq
    · exact absurd hXC hsbtwCX.left_ne_right.symm
    · exact hX_eq
  · subst h
    exact ⟨optimalArcPoint_mem_openMinorArc hAcute hInscribed,
      optimalArcPoint_inner_eq_zero hAcute hInscribed⟩

/-- Existence and uniqueness of the point $X_0$ on the open minor arc $AB$ satisfying
$\overline{CX_0} \perp \overline{AB}$. -/
theorem existsUnique_perp_mem_openMinorArc {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) :
    ∃! X₀ : P, X₀ ∈ openMinorArc ω (T.points 0) (T.points 1) ∧
      ⟪X₀ -ᵥ T.points 2, T.points 1 -ᵥ T.points 0⟫ = 0 :=
  ⟨optimalArcPoint hAcute hInscribed,
    ⟨optimalArcPoint_mem_openMinorArc hAcute hInscribed,
      optimalArcPoint_inner_eq_zero hAcute hInscribed⟩,
    fun _ h ↦ (mem_openMinorArc_and_inner_eq_zero_iff_eq_optimalArcPoint hAcute hInscribed).mp h⟩

/-- At the optimal point $X_0$, the area of $\triangle OO_1O_2$ equals $\frac{1}{4}$ of the area of
$\triangle ABC$. -/
theorem volume_triangleOO1O2_optimalArcPoint {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) :
    (triangleOO1O2 hAcute hInscribed (optimalArcPoint_mem_openMinorArc hAcute hInscribed)).volume =
      T.volume / 4 := by
  rw [volume_triangleOO1O2 hAcute hInscribed (optimalArcPoint_mem_openMinorArc hAcute hInscribed),
    chordInter_optimalArcPoint hAcute hInscribed]
  have hright : ∠ (T.points 0) (T.altitudeFoot 2) (T.points 2) = π / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    exact T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (i := 2) (j := 0) (by decide)
  rw [hright, Real.sin_pi_div_two, mul_one,
    T.volume_eq_height_mul (i₁ := 2) (i₂ := 0) (i₃ := 1) (by decide) (by decide) (by decide)]
  change dist (T.points 0) (T.points 1) * dist (T.points 2) (T.altitudeFoot 2) / 8 =
    2⁻¹ * dist (T.points 2) (T.altitudeFoot 2) * dist (T.points 0) (T.points 1) / 4
  ring

/-- The vector $C - H$ to the altitude foot $H$ on side $AB$ is orthogonal to $H - D$ for every
$X \in \mathrm{openMinorArc}(\omega, A, B)$. -/
private lemma inner_sub_altitudeFoot_chordInter_eq_zero {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    ⟪T.points 2 -ᵥ T.altitudeFoot 2, T.altitudeFoot 2 -ᵥ chordInter T X⟫ = 0 := by
  obtain ⟨t1, _, ht1⟩ := (chordInter_sbtw hAcute hInscribed hX).2.mem_image_Ioo
  obtain ⟨t2, _, ht2⟩ := (sbtw_altitudeFoot_two hAcute).mem_image_Ioo
  have hHD : T.altitudeFoot 2 -ᵥ chordInter T X = (t2 - t1) • (T.points 1 -ᵥ T.points 0) := by
    rw [← ht2, ← ht1, AffineMap.lineMap_apply, AffineMap.lineMap_apply,
      vadd_vsub_vadd_cancel_right, sub_smul]
  rw [hHD, inner_smul_right, inner_altitudeFoot_sub_base_eq_zero, mul_zero]

/-- For every point $X$ on the open minor arc $AB$, the area of $\triangle OO_1O_2$ is at least the
area attained at `optimalArcPoint hAcute hInscribed`. -/
theorem volume_triangleOO1O2_le {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    (triangleOO1O2 hAcute hInscribed (optimalArcPoint_mem_openMinorArc hAcute hInscribed)).volume ≤
      (triangleOO1O2 hAcute hInscribed hX).volume := by
  let A := T.points 0
  let B := T.points 1
  let C := T.points 2
  let D := chordInter T X
  let H := T.altitudeFoot 2
  rw [volume_triangleOO1O2 hAcute hInscribed (optimalArcPoint_mem_openMinorArc hAcute hInscribed),
    chordInter_optimalArcPoint hAcute hInscribed, volume_triangleOO1O2 hAcute hInscribed hX]
  have hright : ∠ A H C = π / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    exact T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (i := 2) (j := 0) (by decide)
  rw [hright, Real.sin_pi_div_two, mul_one]
  have hCH_DH : ⟪C -ᵥ H, H -ᵥ D⟫ = 0 :=
    inner_sub_altitudeFoot_chordInter_eq_zero hAcute hInscribed hX
  have hCD_ge : dist C H ≤ dist C D := by
    have hsq : dist C D ^ 2 = dist C H ^ 2 + dist H D ^ 2 := by
      rw [dist_eq_norm_vsub V C D, dist_eq_norm_vsub V C H, dist_eq_norm_vsub V H D,
        ← vsub_add_vsub_cancel C H D, norm_add_pow_two_real, hCH_DH]
      ring
    have hle : dist C H ^ 2 ≤ dist C D ^ 2 := by nlinarith [sq_nonneg (dist H D)]
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hle
  have hAB_pos : 0 < dist A B := dist_pos.mpr (T.independent.injective.ne (by decide))
  have hsin_pos : 0 < Real.sin (∠ A D C) := sin_angle_chordInter_pos hAcute hInscribed hX
  have hsin_le : Real.sin (∠ A D C) ≤ 1 := Real.sin_le_one _
  calc
    dist A B * dist C H / 8
      ≤ dist A B * dist C D / 8 := by gcongr
    _ ≤ dist A B * dist C D / (8 * Real.sin (∠ A D C)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- Equality in the area bound holds if and only if $X$ equals `optimalArcPoint`. -/
theorem volume_triangleOO1O2_eq_iff {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    (triangleOO1O2 hAcute hInscribed hX).volume =
        (triangleOO1O2 hAcute hInscribed
          (optimalArcPoint_mem_openMinorArc hAcute hInscribed)).volume ↔
      X = optimalArcPoint hAcute hInscribed := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  let A := T.points 0
  let B := T.points 1
  let C := T.points 2
  let D := chordInter T X
  let H := T.altitudeFoot 2
  rw [volume_triangleOO1O2 hAcute hInscribed hX,
    volume_triangleOO1O2 hAcute hInscribed (optimalArcPoint_mem_openMinorArc hAcute hInscribed),
    chordInter_optimalArcPoint hAcute hInscribed] at heq
  have hright : ∠ A H C = π / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    exact T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (i := 2) (j := 0) (by decide)
  rw [hright, Real.sin_pi_div_two, mul_one] at heq
  have hCH_DH : ⟪C -ᵥ H, H -ᵥ D⟫ = 0 :=
    inner_sub_altitudeFoot_chordInter_eq_zero hAcute hInscribed hX
  have hsq : dist C D ^ 2 = dist C H ^ 2 + dist H D ^ 2 := by
    rw [dist_eq_norm_vsub V C D, dist_eq_norm_vsub V C H, dist_eq_norm_vsub V H D,
      ← vsub_add_vsub_cancel C H D, norm_add_pow_two_real, hCH_DH]
    ring
  have hCD_ge : dist C H ≤ dist C D :=
    (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by nlinarith [sq_nonneg (dist H D)])
  have hAB_pos : 0 < dist A B := dist_pos.mpr (T.independent.injective.ne (by decide))
  have hCH_pos : 0 < dist C H := T.height_pos 2
  have hsin_pos : 0 < Real.sin (∠ A D C) := sin_angle_chordInter_pos hAcute hInscribed hX
  have hsin_le : Real.sin (∠ A D C) ≤ 1 := Real.sin_le_one _
  have hrel : dist A B * dist C D = dist A B * dist C H * Real.sin (∠ A D C) := by
    have h8s : (8 : ℝ) * Real.sin (∠ A D C) ≠ 0 := by positivity
    change dist A B * dist C D / (8 * Real.sin (∠ A D C)) = dist A B * dist C H / 8 at heq
    rw [div_eq_div_iff h8s (by norm_num)] at heq
    linarith
  have hmul_le : dist A B * dist C H * Real.sin (∠ A D C) ≤ dist A B * dist C H :=
    mul_le_of_le_one_right (by positivity) hsin_le
  have hmul_ge : dist A B * dist C H ≤ dist A B * dist C D :=
    mul_le_mul_of_nonneg_left hCD_ge hAB_pos.le
  have hCD_mul : dist A B * dist C D = dist A B * dist C H := le_antisymm (by linarith) hmul_ge
  have hCD_eq : dist C D = dist C H := mul_left_cancel₀ hAB_pos.ne' hCD_mul
  have hHD_zero : dist H D = 0 := by nlinarith [dist_nonneg (x := H) (y := D)]
  have hDH_eq : D = H := (dist_eq_zero.mp hHD_zero).symm
  obtain ⟨hsbtwCX, -⟩ := chordInter_sbtw hAcute hInscribed hX
  have hX_line : X ∈ line[ℝ, C, H] := by
    rw [← hDH_eq]
    have hD_line : D ∈ line[ℝ, C, X] := hsbtwCX.wbtw.mem_affineSpan
    exact (affineSpan_pair_eq_of_right_mem_of_ne hD_line hsbtwCX.left_ne.symm ▸
      right_mem_affineSpan_pair ℝ C X : X ∈ line[ℝ, C, D])
  rcases (Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair
    (hInscribed 2) hX_line).mpr hX.1 with hXC | hX_eq
  · exact absurd hXC hsbtwCX.left_ne_right.symm
  · exact hX_eq

/-- Equality in the area bound holds if and only if $\overline{CX} \perp \overline{AB}$. -/
theorem volume_triangleOO1O2_eq_iff_inner_eq_zero {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    (triangleOO1O2 hAcute hInscribed hX).volume =
        (triangleOO1O2 hAcute hInscribed
          (optimalArcPoint_mem_openMinorArc hAcute hInscribed)).volume ↔
      ⟪X -ᵥ T.points 2, T.points 1 -ᵥ T.points 0⟫ = 0 := by
  rw [volume_triangleOO1O2_eq_iff hAcute hInscribed hX,
    ← mem_openMinorArc_and_inner_eq_zero_iff_eq_optimalArcPoint hAcute hInscribed]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hX, h⟩⟩

/-- `IsLeast` formulation: the minimum of `Area(OO₁O₂)` as $X$ ranges over the open minor arc $AB$
is attained at `optimalArcPoint hAcute hInscribed`. -/
theorem isLeast_volume_triangleOO1O2 {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) :
    IsLeast
      ((fun X : openMinorArc ω (T.points 0) (T.points 1) ↦
          (triangleOO1O2 hAcute hInscribed X.2).volume) '' Set.univ)
      (triangleOO1O2 hAcute hInscribed
        (optimalArcPoint_mem_openMinorArc hAcute hInscribed)).volume := by
  refine ⟨⟨⟨optimalArcPoint hAcute hInscribed,
    optimalArcPoint_mem_openMinorArc hAcute hInscribed⟩, Set.mem_univ _, rfl⟩, ?_⟩
  rintro _ ⟨⟨X, hX⟩, -, rfl⟩
  exact volume_triangleOO1O2_le hAcute hInscribed hX

/-- Complete characterization of the points $X$ on the open minor arc $AB$ minimizing the area of
$\triangle OO_1O_2$: for any acute triangle $ABC$ inscribed in $\omega$, there exists a unique point
$X_0$ on the open minor arc $AB$ with $\overline{CX_0} \perp \overline{AB}$, and $X_0$ uniquely
minimizes the area of $\triangle OO_1O_2$ over all points $X$ on the open minor arc $AB$. -/
theorem existsUnique_minimizer_volume_triangleOO1O2 {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) :
    ∃! X₀ : P, X₀ ∈ openMinorArc ω (T.points 0) (T.points 1) ∧
      ⟪X₀ -ᵥ T.points 2, T.points 1 -ᵥ T.points 0⟫ = 0 ∧
      ∀ (X : P) (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1))
        (hX₀ : X₀ ∈ openMinorArc ω (T.points 0) (T.points 1)),
        (triangleOO1O2 hAcute hInscribed hX₀).volume ≤
          (triangleOO1O2 hAcute hInscribed hX).volume ∧
        ((triangleOO1O2 hAcute hInscribed hX).volume =
            (triangleOO1O2 hAcute hInscribed hX₀).volume ↔ X = X₀) := by
  refine ⟨optimalArcPoint hAcute hInscribed, ?_, ?_⟩
  · refine ⟨optimalArcPoint_mem_openMinorArc hAcute hInscribed,
      optimalArcPoint_inner_eq_zero hAcute hInscribed, fun X hX _ ↦
        ⟨volume_triangleOO1O2_le hAcute hInscribed hX,
          volume_triangleOO1O2_eq_iff hAcute hInscribed hX⟩⟩
  · rintro X₀ ⟨hX₀, horth, -⟩
    exact (mem_openMinorArc_and_inner_eq_zero_iff_eq_optimalArcPoint hAcute hInscribed).mp
      ⟨hX₀, horth⟩

end PlanarGeometry

/-! ### Concrete Planar Non-Vacuity Witness -/

section Witness

local instance instFactFinrankEuclideanSpaceTwo :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Vertex $A = (-3/5, -4/5)$ on the unit circle in $\mathbb{R}^2$. -/
noncomputable def witnessA : EuclideanSpace ℝ (Fin 2) := !₂[-(3 / 5 : ℝ), -(4 / 5 : ℝ)]

/-- Vertex $B = (3/5, -4/5)$ on the unit circle in $\mathbb{R}^2$. -/
noncomputable def witnessB : EuclideanSpace ℝ (Fin 2) := !₂[(3 / 5 : ℝ), -(4 / 5 : ℝ)]

/-- Vertex $C = (0, 1)$ on the unit circle in $\mathbb{R}^2$. -/
noncomputable def witnessC : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), (1 : ℝ)]

/-- The unit circle centered at the origin in $\mathbb{R}^2$. -/
noncomputable def witnessCircle : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨0, 1⟩

/-- The optimal point $X_0 = (0, -1)$ on the open minor arc $AB$ of the unit circle. -/
noncomputable def witnessOptimalPoint : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), -(1 : ℝ)]

private lemma inner_euclideanSpace_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_euclideanSpace_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanSpace_two]
  ring

/-- Affine independence of the planar vertices $A, B, C$. -/
theorem affineIndependent_witness :
    AffineIndependent ℝ ![witnessA, witnessB, witnessC] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
  have hli : LinearIndependent ℝ
      ![witnessB -ᵥ witnessA, witnessC -ᵥ witnessA] := by
    rw [linearIndependent_fin2]
    refine ⟨?_, fun a ha ↦ ?_⟩
    · intro h0
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
      simp [witnessC, witnessA] at h1
      norm_num at h1
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ha
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ha
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul,
        vsub_eq_sub, PiLp.sub_apply, witnessA, witnessB, witnessC] at h0 h1
      norm_num at h1
      have ha0 : a = 0 := by linarith
      subst ha0
      norm_num at h0
  let e : Fin 2 ≃ {x : Fin 3 // x ≠ 0} :=
    { toFun := fun j ↦ if j = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
      invFun := fun i ↦ if i.1 = 1 then 0 else 1
      left_inv := fun j ↦ by fin_cases j <;> simp
      right_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact absurd rfl hi; simp; simp] }
  rw [← linearIndependent_equiv e]
  have heq : (fun i : {x : Fin 3 // x ≠ 0} ↦
      ![witnessA, witnessB, witnessC] i.1 -ᵥ ![witnessA, witnessB, witnessC] 0) ∘ e =
      ![witnessB -ᵥ witnessA, witnessC -ᵥ witnessA] := by
    ext j
    fin_cases j <;> rfl
  rwa [heq]

/-- The concrete acute triangle $\triangle ABC$ in $\mathbb{R}^2$ with vertices
$(-3/5, -4/5)$, $(3/5, -4/5)$, and $(0, 1)$. -/
noncomputable def witnessTriangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![witnessA, witnessB, witnessC], affineIndependent_witness⟩

/-- `witnessTriangle` is an acute triangle. -/
theorem isAcuteTriangle_witnessTriangle : IsAcuteTriangle witnessTriangle := by
  rw [isAcuteTriangle_iff]
  simp only [EuclideanGeometry.angle, ← inner_pos_iff_angle_lt_pi_div_two, vsub_eq_sub,
    inner_euclideanSpace_two, witnessTriangle, witnessA, witnessB, witnessC, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- All three vertices of `witnessTriangle` lie on `witnessCircle`. -/
theorem witnessTriangle_inscribed : ∀ i, witnessTriangle.points i ∈ witnessCircle := by
  intro i
  rw [mem_sphere, witnessCircle, Sphere.mk_center, Sphere.mk_radius, dist_zero_right,
    ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_euclideanSpace_two]
  fin_cases i <;> simp [witnessTriangle, witnessA, witnessB, witnessC] <;> norm_num

/-- The point $X_0 = (0, -1)$ lies on the open minor arc $AB$ of `witnessCircle` and equals
`optimalArcPoint`. -/
theorem witnessOptimalPoint_eq_optimalArcPoint :
    witnessOptimalPoint =
      optimalArcPoint isAcuteTriangle_witnessTriangle witnessTriangle_inscribed := by
  apply (mem_openMinorArc_and_inner_eq_zero_iff_eq_optimalArcPoint
    isAcuteTriangle_witnessTriangle witnessTriangle_inscribed).mp
  refine ⟨?_, ?_⟩
  · rw [mem_openMinorArc_iff_segment_inter_nonempty
      isAcuteTriangle_witnessTriangle witnessTriangle_inscribed]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_sphere, witnessCircle, Sphere.mk_center, Sphere.mk_radius, dist_zero_right,
        ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_euclideanSpace_two]
      simp [witnessOptimalPoint]
    · intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [witnessOptimalPoint, witnessTriangle, witnessA] at h0
    · intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [witnessOptimalPoint, witnessTriangle, witnessB] at h0
      norm_num at h0
    · refine ⟨!₂[(0 : ℝ), -(4 / 5 : ℝ)], ?_, ?_⟩
      · refine ⟨9 / 10, ⟨by norm_num, by norm_num⟩, ?_⟩
        ext j
        fin_cases j
        · simp [AffineMap.lineMap_apply, witnessTriangle, witnessC, witnessOptimalPoint]
        · simp [AffineMap.lineMap_apply, witnessTriangle, witnessC, witnessOptimalPoint]; norm_num
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        ext j
        fin_cases j
        · simp [AffineMap.lineMap_apply, witnessTriangle, witnessA, witnessB]; norm_num
        · simp [AffineMap.lineMap_apply, witnessTriangle, witnessA, witnessB]
  · simp [vsub_eq_sub, inner_euclideanSpace_two, witnessOptimalPoint, witnessTriangle,
      witnessA, witnessB, witnessC]

/-- Consequently, $X_0 = (0, -1)$ belongs to the open minor arc $AB$ of `witnessCircle`. -/
theorem witnessOptimalPoint_mem_openMinorArc :
    witnessOptimalPoint ∈
      openMinorArc witnessCircle (witnessTriangle.points 0) (witnessTriangle.points 1) := by
  rw [witnessOptimalPoint_eq_optimalArcPoint]
  exact optimalArcPoint_mem_openMinorArc isAcuteTriangle_witnessTriangle witnessTriangle_inscribed

/-- Exact evaluation of the minimum area of $\triangle OO_1O_2$ on `witnessTriangle`: at
$X_0 = (0, -1)$, the area equals $\frac{27}{100}$. -/
theorem volume_triangleOO1O2_witnessOptimalPoint :
    (triangleOO1O2 isAcuteTriangle_witnessTriangle witnessTriangle_inscribed
      witnessOptimalPoint_mem_openMinorArc).volume = 27 / 100 := by
  have heq : (triangleOO1O2 isAcuteTriangle_witnessTriangle witnessTriangle_inscribed
      witnessOptimalPoint_mem_openMinorArc).volume =
      (triangleOO1O2 isAcuteTriangle_witnessTriangle witnessTriangle_inscribed
        (optimalArcPoint_mem_openMinorArc
          isAcuteTriangle_witnessTriangle witnessTriangle_inscribed)).volume :=
    (volume_triangleOO1O2_eq_iff isAcuteTriangle_witnessTriangle witnessTriangle_inscribed
      witnessOptimalPoint_mem_openMinorArc).mpr witnessOptimalPoint_eq_optimalArcPoint
  rw [heq, volume_triangleOO1O2 isAcuteTriangle_witnessTriangle witnessTriangle_inscribed,
    chordInter_optimalArcPoint]
  have hfoot : witnessTriangle.altitudeFoot 2 = !₂[(0 : ℝ), -(4 / 5 : ℝ)] := by
    have hD := chordInter_optimalArcPoint
      isAcuteTriangle_witnessTriangle witnessTriangle_inscribed
    rw [← witnessOptimalPoint_eq_optimalArcPoint] at hD
    rw [← hD]
    symm
    refine chordInter_eq isAcuteTriangle_witnessTriangle witnessTriangle_inscribed
      witnessOptimalPoint_mem_openMinorArc ?_ ?_
    · refine ⟨9 / 10, ⟨by norm_num, by norm_num⟩, ?_⟩
      ext j
      fin_cases j
      · simp [AffineMap.lineMap_apply, witnessTriangle, witnessC, witnessOptimalPoint]
      · simp [AffineMap.lineMap_apply, witnessTriangle, witnessC, witnessOptimalPoint]; norm_num
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      ext j
      fin_cases j
      · simp [AffineMap.lineMap_apply, witnessTriangle, witnessA, witnessB]; norm_num
      · simp [AffineMap.lineMap_apply, witnessTriangle, witnessA, witnessB]
  have hright : ∠ (witnessTriangle.points 0) (witnessTriangle.altitudeFoot 2)
      (witnessTriangle.points 2) = π / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    exact witnessTriangle.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero
      (i := 2) (j := 0) (by decide)
  have hdAB : dist (witnessTriangle.points 0) (witnessTriangle.points 1) = 6 / 5 := by
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sq_euclideanSpace_two]
    simp [witnessTriangle, witnessA, witnessB]
    norm_num
  have hdCH : dist (witnessTriangle.points 2) (witnessTriangle.altitudeFoot 2) = 9 / 5 := by
    rw [hfoot, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
      norm_sq_euclideanSpace_two]
    simp [witnessTriangle, witnessC]
    norm_num
  rw [hright, Real.sin_pi_div_two, hdAB, hdCH]
  norm_num

end Witness

end Papers.arxiv_2404_11639
