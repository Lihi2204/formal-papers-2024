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
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.LinearAlgebra.AffineSpace.Basis

import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Planar Geometry Support for Problem 1

Supporting definitions and lemmas for `Papers.arxiv-2404.11639.Problem1` (`arXiv:2404.11639v1`),
covering acute triangles, open minor arcs on circles in a two-dimensional Euclidean affine plane,
barycentric coordinates of inscribed acute triangles, and the chord intersection point `chordInter`.

## Main declarations

* `Papers.arxiv_2404_11639.IsAcuteTriangle`,
  `Papers.arxiv_2404_11639.inner_pos_iff_angle_lt_pi_div_two`: predicate asserting that all
  three interior angles of a Euclidean triangle are strictly less than $\pi / 2$, and its
  inner-product criterion.
* `Papers.arxiv_2404_11639.openMinorArc`: open minor arc between two points on a circle, defined
  via central angle additivity.
* `Papers.arxiv_2404_11639.triangleAffineBasis`: canonical affine basis formed by a triangle in
  a two-dimensional Euclidean plane.
* `Papers.arxiv_2404_11639.mem_openMinorArc_iff_segment_inter_nonempty`: equivalence between
  membership in `openMinorArc ω A B` and nontrivial intersection of segments $\overline{CX}$ and
  $\overline{AB}$.
* `Papers.arxiv_2404_11639.chordInter`,
  `Papers.arxiv_2404_11639.existsUnique_mem_segment_inter`,
  `Papers.arxiv_2404_11639.chordInter_sbtw`: unique intersection point $D$ of $\overline{CX}$ and
  $\overline{AB}$, lying strictly between $C, X$ and strictly between $A, B$.

## Source correspondence

* `USAMO2020toMathMag.tex` (`arXiv:2404.11639v1`), lines 60--76.

## Formalization Notes

None.
-/

@[expose] public section

open Affine AffineSubspace EuclideanGeometry Set
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2404_11639

/-! ### Acute Triangles and Open Minor Arcs -/

section Definitions

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- A Euclidean triangle $T$ is acute if all three of its interior angles are strictly less than
$\pi / 2$. -/
def IsAcuteTriangle (T : Affine.Triangle ℝ P) : Prop :=
  ∠ (T.points 1) (T.points 0) (T.points 2) < π / 2 ∧
    ∠ (T.points 2) (T.points 1) (T.points 0) < π / 2 ∧
    ∠ (T.points 0) (T.points 2) (T.points 1) < π / 2

/-- Definitional unfolding of `IsAcuteTriangle`. -/
theorem isAcuteTriangle_def (T : Affine.Triangle ℝ P) :
    IsAcuteTriangle T ↔
      ∠ (T.points 1) (T.points 0) (T.points 2) < π / 2 ∧
        ∠ (T.points 2) (T.points 1) (T.points 0) < π / 2 ∧
        ∠ (T.points 0) (T.points 2) (T.points 1) < π / 2 :=
  Iff.rfl

/-- Characterization of `IsAcuteTriangle` by its three vertex angle bounds. -/
@[simp, grind =]
theorem isAcuteTriangle_iff {T : Affine.Triangle ℝ P} :
    IsAcuteTriangle T ↔
      ∠ (T.points 1) (T.points 0) (T.points 2) < π / 2 ∧
        ∠ (T.points 2) (T.points 1) (T.points 0) < π / 2 ∧
        ∠ (T.points 0) (T.points 2) (T.points 1) < π / 2 :=
  Iff.rfl

/-- Every interior angle at any vertex of an acute triangle is strictly less than $\pi / 2$. -/
theorem IsAcuteTriangle.angle_lt_pi_div_two {T : Affine.Triangle ℝ P} (hT : IsAcuteTriangle T)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    ∠ (T.points i₁) (T.points i₂) (T.points i₃) < π / 2 := by
  rcases hT with ⟨h0, h1, h2⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃
  all_goals
    first
    | exact absurd rfl h₁₂
    | exact absurd rfl h₁₃
    | exact absurd rfl h₂₃
    | assumption
    | rwa [EuclideanGeometry.angle_comm]

/-- Two vectors in a real inner product space have positive inner product if and only if the
unoriented angle between them is strictly less than $\pi / 2$. -/
theorem inner_pos_iff_angle_lt_pi_div_two {x y : V} :
    0 < ⟪x, y⟫ ↔ InnerProductGeometry.angle x y < π / 2 := by
  rw [← not_le, ← not_le, InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle]

/-- At each vertex of an acute triangle, the edge vectors emanating from that vertex have strictly
positive inner product. -/
theorem IsAcuteTriangle.inner_vsub_pos {T : Affine.Triangle ℝ P} (hT : IsAcuteTriangle T)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    0 < ⟪T.points i₁ -ᵥ T.points i₂, T.points i₃ -ᵥ T.points i₂⟫ := by
  rw [inner_pos_iff_angle_lt_pi_div_two]
  exact hT.angle_lt_pi_div_two h₁₂ h₁₃ h₂₃

/-- At each vertex of an acute triangle, the sum of the squares of the two incident side lengths
strictly exceeds the square of the opposite side length. -/
theorem IsAcuteTriangle.dist_sq_lt_add_dist_sq {T : Affine.Triangle ℝ P} (hT : IsAcuteTriangle T)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    dist (T.points i₁) (T.points i₃) ^ 2 <
      dist (T.points i₁) (T.points i₂) ^ 2 + dist (T.points i₃) (T.points i₂) ^ 2 := by
  have hcos : 0 < Real.cos (∠ (T.points i₁) (T.points i₂) (T.points i₃)) :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [EuclideanGeometry.angle_nonneg (T.points i₁) (T.points i₂) (T.points i₃),
            Real.pi_pos],
        hT.angle_lt_pi_div_two h₁₂ h₁₃ h₂₃⟩
  have hd₁ : 0 < dist (T.points i₁) (T.points i₂) :=
    dist_pos.mpr (T.independent.injective.ne h₁₂)
  have hd₂ : 0 < dist (T.points i₃) (T.points i₂) :=
    dist_pos.mpr (T.independent.injective.ne h₂₃.symm)
  have hlaw := EuclideanGeometry.law_cos (T.points i₁) (T.points i₂) (T.points i₃)
  have hprod : 0 < 2 * dist (T.points i₁) (T.points i₂) * dist (T.points i₃) (T.points i₂) *
      Real.cos (∠ (T.points i₁) (T.points i₂) (T.points i₃)) := by positivity
  nlinarith

/-- The open minor arc between points $A$ and $B$ on a circle $\omega$, consisting of all points
$X \in \omega \setminus \{A, B\}$ whose central angles satisfy
$\angle AOX + \angle XOB = \angle AOB$ where $O$ is the center of $\omega$. -/
def openMinorArc (ω : Sphere P) (A B : P) : Set P :=
  {X | X ∈ ω ∧ X ≠ A ∧ X ≠ B ∧ ∠ A ω.center X + ∠ X ω.center B = ∠ A ω.center B}

/-- Definitional unfolding of `openMinorArc`. -/
theorem openMinorArc_def (ω : Sphere P) (A B : P) :
    openMinorArc ω A B =
      {X | X ∈ ω ∧ X ≠ A ∧ X ≠ B ∧ ∠ A ω.center X + ∠ X ω.center B = ∠ A ω.center B} :=
  rfl

/-- Membership characterization for `openMinorArc`. -/
@[simp, grind =]
theorem mem_openMinorArc_iff {ω : Sphere P} {A B X : P} :
    X ∈ openMinorArc ω A B ↔
      X ∈ ω ∧ X ≠ A ∧ X ≠ B ∧ ∠ A ω.center X + ∠ X ω.center B = ∠ A ω.center B :=
  Iff.rfl

/-- Symmetry of the open minor arc in its endpoints. -/
theorem openMinorArc_symm (ω : Sphere P) (A B : P) :
    openMinorArc ω A B = openMinorArc ω B A := by
  ext X
  simp only [mem_openMinorArc_iff, EuclideanGeometry.angle_comm A ω.center X,
    EuclideanGeometry.angle_comm X ω.center B, EuclideanGeometry.angle_comm A ω.center B]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h3, h2, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h3, h2, by linarith⟩⟩

end Definitions

/-! ### Planar Vector, Barycentric, and Minor-Arc Infrastructure -/

section PlanarGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 2)] [MetricSpace P] [NormedAddTorsor V P]

/-- In a two-dimensional real inner product space, if $w$ is orthogonal to $v$, then
$\langle w, u \rangle^2 \|v\|^2 = \|w\|^2 (\|u\|^2 \|v\|^2 - \langle u, v \rangle^2)$. -/
private lemma sq_inner_mul_norm_sq_of_inner_eq_zero {w u v : V} (hwv : ⟪w, v⟫ = 0) :
    ⟪w, u⟫ ^ 2 * ‖v‖ ^ 2 = ‖w‖ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (stdOrthonormalBasis ℝ V).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finCongr (Fact.out : Module.finrank ℝ V = 2)))
  have hinner : ∀ x y : V, ⟪x, y⟫ = e x 0 * e y 0 + e x 1 * e y 1 := fun x y ↦ by
    rw [← e.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mul_comm]
  have hnorm : ∀ x : V, ‖x‖ ^ 2 = e x 0 ^ 2 + e x 1 ^ 2 := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq, hinner]
    ring
  have hwv' : e w 0 * e v 0 + e w 1 * e v 1 = 0 := by rwa [← hinner]
  rw [hinner w u, hinner u v, hnorm w, hnorm u, hnorm v]
  linear_combination
    ((e u 0 ^ 2 - e u 1 ^ 2) * (e w 0 * e v 0 - e w 1 * e v 1) +
      2 * e u 0 * e u 1 * (e w 0 * e v 1 + e w 1 * e v 0)) * hwv'

/-- In a two-dimensional real inner product space, if $w$ is orthogonal to $v \ne 0$, then
$\|w\| \|u\| \sin \angle(u, v) = |\langle w, u \rangle|$. -/
theorem norm_mul_norm_mul_sin_angle_eq_abs_inner {w u v : V} (hwv : ⟪w, v⟫ = 0) (hv : v ≠ 0) :
    ‖w‖ * (‖u‖ * Real.sin (InnerProductGeometry.angle u v)) = |⟪w, u⟫| := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsin_norm := InnerProductGeometry.sin_angle_mul_norm_mul_norm u v
  have hsub_nonneg : 0 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
    have hcs := abs_real_inner_le_norm u v
    have hsq : |⟪u, v⟫| ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs] at hsq
    linarith
  have hsq_id := sq_inner_mul_norm_sq_of_inner_eq_zero (u := u) hwv
  have hsq_rt : √(⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪u, v⟫) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
    rw [Real.sq_sqrt (by simpa only [real_inner_self_eq_norm_sq, sq] using hsub_nonneg),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hsq : (‖w‖ * (‖u‖ * Real.sin (InnerProductGeometry.angle u v)) * ‖v‖) ^ 2 =
      (|⟪w, u⟫| * ‖v‖) ^ 2 := by
    calc
      (‖w‖ * (‖u‖ * Real.sin (InnerProductGeometry.angle u v)) * ‖v‖) ^ 2
        = ‖w‖ ^ 2 * (Real.sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖)) ^ 2 := by ring
      _ = ‖w‖ ^ 2 * √(⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪u, v⟫) ^ 2 := by rw [hsin_norm]
      _ = ‖w‖ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) := by rw [hsq_rt]
      _ = ⟪w, u⟫ ^ 2 * ‖v‖ ^ 2 := hsq_id.symm
      _ = (|⟪w, u⟫| * ‖v‖) ^ 2 := by rw [mul_pow, sq_abs]
  have hnonneg_lhs : 0 ≤ ‖w‖ * (‖u‖ * Real.sin (InnerProductGeometry.angle u v)) * ‖v‖ :=
    mul_nonneg (mul_nonneg (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (InnerProductGeometry.sin_angle_nonneg u v))) hv_pos.le
  have hnonneg_rhs : 0 ≤ |⟪w, u⟫| * ‖v‖ := mul_nonneg (abs_nonneg _) hv_pos.le
  have heq := (sq_eq_sq₀ hnonneg_lhs hnonneg_rhs).mp hsq
  exact mul_right_cancel₀ hv_pos.ne' heq

/-- Every triangle in a two-dimensional Euclidean affine plane spans the entire plane and forms an
affine basis. -/
noncomputable def triangleAffineBasis (T : Affine.Triangle ℝ P) :
    AffineBasis (Fin 3) ℝ P where
  toFun := T.points
  ind' := T.independent
  tot' := by
    have : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
    have hdir : (affineSpan ℝ (range T.points)).direction = ⊤ := by
      rw [direction_affineSpan]
      apply Submodule.eq_top_of_finrank_eq
      rw [T.independent.finrank_vectorSpan (Fintype.card_fin 3)]
      exact (Fact.out : Module.finrank ℝ V = 2).symm
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty
      ((Set.range_nonempty T.points).affineSpan ℝ)).mp hdir

private lemma circumsphere_eq_of_inscribed {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hInscribed : ∀ i, T.points i ∈ ω) : T.circumsphere = ω := by
  symm
  refine (T.circumsphere_unique_dist_eq.2 ω ⟨?_, ?_⟩)
  · have htot : affineSpan ℝ (range (triangleAffineBasis T)) = ⊤ := (triangleAffineBasis T).tot
    change affineSpan ℝ (range T.points) = ⊤ at htot
    rw [htot]
    exact AffineSubspace.mem_top ℝ V ω.center
  · rintro p ⟨i, rfl⟩
    exact hInscribed i

private lemma radius_pos_of_inscribed {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hInscribed : ∀ i, T.points i ∈ ω) : 0 < ω.radius := by
  rw [← circumsphere_eq_of_inscribed hInscribed, T.circumsphere_radius]
  exact T.circumradius_pos

private lemma dist_center_sq_eq_barycentric {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hInscribed : ∀ i, T.points i ∈ ω) (X : P) :
    let b := triangleAffineBasis T
    dist X ω.center ^ 2 = ω.radius ^ 2 -
      (b.coord 0 X * b.coord 1 X * dist (T.points 0) (T.points 1) ^ 2 +
        b.coord 1 X * b.coord 2 X * dist (T.points 1) (T.points 2) ^ 2 +
        b.coord 2 X * b.coord 0 X * dist (T.points 2) (T.points 0) ^ 2) := by
  intro b
  let O := ω.center
  let R := ω.radius
  let w : Fin 3 → ℝ := fun i ↦ b.coord i X
  have hw_sum : ∑ i : Fin 3, w i = 1 := b.sum_coord_apply_eq_one X
  have hw_sum3 : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hw_sum
  have hX_comb : Finset.univ.affineCombination ℝ T.points w = X :=
    b.affineCombination_coord_eq_self X
  have hX_vsub : X -ᵥ O = ∑ i : Fin 3, w i • (T.points i -ᵥ O) := by
    rw [← hX_comb,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum O,
      vadd_vsub, Finset.weightedVSubOfPoint_apply]
  let u : Fin 3 → V := fun i ↦ T.points i -ᵥ O
  have hu_norm : ∀ i, ⟪u i, u i⟫ = R ^ 2 := fun i ↦ by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub, mem_sphere.mp (hInscribed i)]
  have hu_inner : ∀ i j, 2 * ⟪u i, u j⟫ = 2 * R ^ 2 - dist (T.points i) (T.points j) ^ 2 := by
    intro i j
    have hd : dist (T.points i) (T.points j) ^ 2 = ‖u i - u j‖ ^ 2 := by
      simp [u, vsub_sub_vsub_cancel_right, dist_eq_norm_vsub]
    rw [hd, norm_sub_pow_two_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hu_norm i, hu_norm j]
    ring
  have hvsub3 : X -ᵥ O = w 0 • u 0 + w 1 • u 1 + w 2 • u 2 := by
    simpa [Fin.sum_univ_three, u, add_assoc] using hX_vsub
  rw [dist_eq_norm_vsub V X O, ← real_inner_self_eq_norm_sq, hvsub3]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right]
  have h00 := hu_norm 0
  have h11 := hu_norm 1
  have h22 := hu_norm 2
  have h01 := hu_inner 0 1
  have h10 : ⟪u 1, u 0⟫ = ⟪u 0, u 1⟫ := real_inner_comm _ _
  have h12 := hu_inner 1 2
  have h21 : ⟪u 2, u 1⟫ = ⟪u 1, u 2⟫ := real_inner_comm _ _
  have h20 := hu_inner 2 0
  have h02 : ⟪u 0, u 2⟫ = ⟪u 2, u 0⟫ := real_inner_comm _ _
  change _ = R ^ 2 - _
  rw [h00, h11, h22, h10, h21, h02]
  have hw2 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 =
      1 - 2 * (w 0 * w 1 + w 1 * w 2 + w 2 * w 0) := by
    linear_combination (w 0 + w 1 + w 2 + 1) * hw_sum3
  linear_combination
    w 0 * w 1 * h01 + w 1 * w 2 * h12 + w 2 * w 0 * h20 + R ^ 2 * hw2

private lemma coord_zero_one_pos_of_coord_two_neg {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P} (hX : X ∈ ω)
    (h2 : (triangleAffineBasis T).coord 2 X < 0) :
    0 < (triangleAffineBasis T).coord 0 X ∧ 0 < (triangleAffineBasis T).coord 1 X := by
  let b := triangleAffineBasis T
  set w0 := b.coord 0 X
  set w1 := b.coord 1 X
  set w2 := b.coord 2 X
  have hsum : w0 + w1 + w2 = 1 := by
    have hs := b.sum_coord_apply_eq_one X
    rw [Fin.sum_univ_three] at hs
    simpa [b, w0, w1, w2, add_assoc] using hs
  have heq : w0 * w1 * dist (T.points 0) (T.points 1) ^ 2 +
      w1 * w2 * dist (T.points 1) (T.points 2) ^ 2 +
      w2 * w0 * dist (T.points 2) (T.points 0) ^ 2 = 0 := by
    have hd := dist_center_sq_eq_barycentric hInscribed X
    rw [mem_sphere.mp hX] at hd
    linarith
  have hc_pos : 0 < dist (T.points 0) (T.points 1) ^ 2 :=
    sq_pos_of_pos (dist_pos.mpr (T.independent.injective.ne (by decide)))
  have ha_pos : 0 < dist (T.points 1) (T.points 2) ^ 2 :=
    sq_pos_of_pos (dist_pos.mpr (T.independent.injective.ne (by decide)))
  have hb_pos : 0 < dist (T.points 2) (T.points 0) ^ 2 :=
    sq_pos_of_pos (dist_pos.mpr (T.independent.injective.ne (by decide)))
  have hacuteA : dist (T.points 1) (T.points 2) ^ 2 <
      dist (T.points 1) (T.points 0) ^ 2 + dist (T.points 2) (T.points 0) ^ 2 :=
    hAcute.dist_sq_lt_add_dist_sq (by decide) (by decide) (by decide)
  rw [dist_comm (T.points 1) (T.points 0)] at hacuteA
  have hacuteB : dist (T.points 2) (T.points 0) ^ 2 <
      dist (T.points 2) (T.points 1) ^ 2 + dist (T.points 0) (T.points 1) ^ 2 :=
    hAcute.dist_sq_lt_add_dist_sq (by decide) (by decide) (by decide)
  rw [dist_comm (T.points 2) (T.points 1)] at hacuteB
  constructor
  · by_contra! hw0
    set x := -w0
    set y := -w2
    have hx : 0 ≤ x := by linarith
    have hy : 0 < y := by linarith
    have hw1 : w1 = 1 + x + y := by linarith
    have hid : w0 * w1 * dist (T.points 0) (T.points 1) ^ 2 +
        w1 * w2 * dist (T.points 1) (T.points 2) ^ 2 +
        w2 * w0 * dist (T.points 2) (T.points 0) ^ 2 =
        -((1 + x) * x * dist (T.points 0) (T.points 1) ^ 2 +
          y * (1 + y) * dist (T.points 1) (T.points 2) ^ 2 +
          x * y * (dist (T.points 1) (T.points 2) ^ 2 + dist (T.points 0) (T.points 1) ^ 2 -
            dist (T.points 2) (T.points 0) ^ 2)) := by
      rw [show w0 = -x by ring, show w2 = -y by ring, hw1]
      ring
    have ht1 : 0 ≤ (1 + x) * x * dist (T.points 0) (T.points 1) ^ 2 := by positivity
    have ht2 : 0 < y * (1 + y) * dist (T.points 1) (T.points 2) ^ 2 := by positivity
    have ht3 : 0 ≤ x * y * (dist (T.points 1) (T.points 2) ^ 2 +
        dist (T.points 0) (T.points 1) ^ 2 - dist (T.points 2) (T.points 0) ^ 2) :=
      mul_nonneg (mul_nonneg hx hy.le) (by linarith)
    linarith
  · by_contra! hw1
    set x := -w1
    set y := -w2
    have hx : 0 ≤ x := by linarith
    have hy : 0 < y := by linarith
    have hw0 : w0 = 1 + x + y := by linarith
    have hid : w0 * w1 * dist (T.points 0) (T.points 1) ^ 2 +
        w1 * w2 * dist (T.points 1) (T.points 2) ^ 2 +
        w2 * w0 * dist (T.points 2) (T.points 0) ^ 2 =
        -((1 + x) * x * dist (T.points 0) (T.points 1) ^ 2 +
          y * (1 + y) * dist (T.points 2) (T.points 0) ^ 2 +
          x * y * (dist (T.points 2) (T.points 0) ^ 2 + dist (T.points 0) (T.points 1) ^ 2 -
            dist (T.points 1) (T.points 2) ^ 2)) := by
      rw [show w1 = -x by ring, show w2 = -y by ring, hw0]
      ring
    have ht1 : 0 ≤ (1 + x) * x * dist (T.points 0) (T.points 1) ^ 2 := by positivity
    have ht2 : 0 < y * (1 + y) * dist (T.points 2) (T.points 0) ^ 2 := by positivity
    have ht3 : 0 ≤ x * y * (dist (T.points 2) (T.points 0) ^ 2 +
        dist (T.points 0) (T.points 1) ^ 2 - dist (T.points 1) (T.points 2) ^ 2) :=
      mul_nonneg (mul_nonneg hx hy.le) (by linarith)
    linarith

omit [Fact (Module.finrank ℝ V = 2)] in
private lemma angle_add_eq_iff_pos_coeffs {u v : V} (hli : LinearIndependent ℝ ![u, v])
    (hθ_lt : InnerProductGeometry.angle u v < π) {α β : ℝ} (hα0 : α ≠ 0) (hβ0 : β ≠ 0) :
    InnerProductGeometry.angle u (α • u + β • v) +
        InnerProductGeometry.angle (α • u + β • v) v =
        InnerProductGeometry.angle u v ↔
      0 < α ∧ 0 < β := by
  have hu : u ≠ 0 := hli.ne_zero 0
  have hv : v ≠ 0 := hli.ne_zero 1
  have hw : α • u + β • v ≠ 0 := by
    intro h
    have hz := hli.eq_zero_of_pair h
    exact hα0 hz.1
  constructor
  · intro hsum
    rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
    · rcases lt_trichotomy β 0 with hβ_neg | rfl | hβ_pos
      · have hneg := InnerProductGeometry.angle_eq_angle_add_add_angle_add ((-α) • u)
          (y := (-β) • v) (smul_ne_zero (neg_pos.mpr hβ_neg).ne' hv)
        have hsum_neg : InnerProductGeometry.angle u (-(α • u + β • v)) +
            InnerProductGeometry.angle (-(α • u + β • v)) v =
            InnerProductGeometry.angle u v := by
          have hv_eq : (-α) • u + (-β) • v = -(α • u + β • v) := by module
          rw [hv_eq, InnerProductGeometry.angle_smul_left_of_pos _ _ (neg_pos.mpr hα_neg),
            InnerProductGeometry.angle_smul_right_of_pos _ _ (neg_pos.mpr hβ_neg),
            InnerProductGeometry.angle_smul_left_of_pos _ _ (neg_pos.mpr hα_neg),
            InnerProductGeometry.angle_smul_left_of_pos _ _ (neg_pos.mpr hβ_neg),
            InnerProductGeometry.angle_comm v] at hneg
          exact hneg.symm
        rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_neg_left] at hsum_neg
        linarith
      · exact absurd rfl hβ0
      · have hrel : (-α) • u + (α • u + β • v) = β • v := by module
        have hadd := InnerProductGeometry.angle_eq_angle_add_add_angle_add ((-α) • u) hw
        rw [hrel, InnerProductGeometry.angle_smul_left_of_pos _ _ (neg_pos.mpr hα_neg),
          InnerProductGeometry.angle_smul_left_of_pos _ _ (neg_pos.mpr hα_neg),
          InnerProductGeometry.angle_smul_right_of_pos _ _ hβ_pos,
          InnerProductGeometry.angle_smul_right_of_pos _ _ hβ_pos] at hadd
        have hzero : InnerProductGeometry.angle (α • u + β • v) v = 0 := by linarith
        rcases InnerProductGeometry.angle_eq_zero_iff.mp hzero with ⟨-, r, hr, hrv⟩
        have hcomb : (r * α) • u + (r * β - 1) • v = 0 := by
          calc
            (r * α) • u + (r * β - 1) • v = r • (α • u + β • v) - v := by module
            _ = 0 := sub_eq_zero.mpr hrv.symm
        have hz := (hli.eq_zero_of_pair hcomb).1
        rcases mul_eq_zero.mp hz with rfl | rfl
        · exact absurd rfl hr.ne'
        · exact absurd rfl hα0
    · exact absurd rfl hα0
    · rcases lt_trichotomy β 0 with hβ_neg | rfl | hβ_pos
      · have hrel : (α • u + β • v) + (-β) • v = α • u := by module
        have hadd := InnerProductGeometry.angle_eq_angle_add_add_angle_add (α • u + β • v)
          (y := (-β) • v) (smul_ne_zero (neg_pos.mpr hβ_neg).ne' hv)
        rw [hrel, InnerProductGeometry.angle_smul_right_of_pos _ _ (neg_pos.mpr hβ_neg),
          InnerProductGeometry.angle_smul_right_of_pos _ _ hα_pos,
          InnerProductGeometry.angle_smul_left_of_pos _ _ (neg_pos.mpr hβ_neg),
          InnerProductGeometry.angle_smul_right_of_pos _ _ hα_pos,
          InnerProductGeometry.angle_comm (α • u + β • v) u,
          InnerProductGeometry.angle_comm v u] at hadd
        have hzero : InnerProductGeometry.angle u (α • u + β • v) = 0 := by linarith
        rcases InnerProductGeometry.angle_eq_zero_iff.mp hzero with ⟨-, r, hr, hrv⟩
        have hcomb : (α - r) • u + β • v = 0 := by
          calc
            (α - r) • u + β • v = (α • u + β • v) - r • u := by module
            _ = 0 := sub_eq_zero.mpr hrv
        have hz := (hli.eq_zero_of_pair hcomb).2
        exact absurd hz hβ0
      · exact absurd rfl hβ0
      · exact ⟨hα_pos, hβ_pos⟩
  · rintro ⟨hα_pos, hβ_pos⟩
    have hadd := InnerProductGeometry.angle_eq_angle_add_add_angle_add (α • u)
      (y := β • v) (smul_ne_zero hβ_pos.ne' hv)
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hα_pos,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hβ_pos,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hα_pos,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hβ_pos,
      InnerProductGeometry.angle_comm v] at hadd
    exact hadd.symm

/-- For an acute triangle $T$ inscribed in $\omega$, a point $X \in \omega \setminus \{A, B\}$ lies
in `openMinorArc ω A B` if and only if its barycentric coordinate at $C$ is strictly negative. -/
theorem mem_openMinorArc_iff_coord_two_neg {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P} :
    X ∈ openMinorArc ω (T.points 0) (T.points 1) ↔
      X ∈ ω ∧ X ≠ T.points 0 ∧ X ≠ T.points 1 ∧ (triangleAffineBasis T).coord 2 X < 0 := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
  let O := ω.center
  let R := ω.radius
  have hR : 0 < R := radius_pos_of_inscribed hInscribed
  let A := T.points 0
  let B := T.points 1
  let C := T.points 2
  have hAB : A ≠ B := T.independent.injective.ne (by decide)
  have hBC : B ≠ C := T.independent.injective.ne (by decide)
  have hCA : C ≠ A := T.independent.injective.ne (by decide)
  have hA : A ∈ ω := hInscribed 0
  have hB : B ∈ ω := hInscribed 1
  have hC : C ∈ ω := hInscribed 2
  have hangleC : ∠ A C B < π / 2 := hAcute.angle_lt_pi_div_two (by decide) (by decide) (by decide)
  have hangleA : ∠ C A B < π / 2 := hAcute.angle_lt_pi_div_two (by decide) (by decide) (by decide)
  have hangleB : ∠ A B C < π / 2 := hAcute.angle_lt_pi_div_two (by decide) (by decide) (by decide)
  have hAOB : ∠ A O B = 2 * ∠ A C B :=
    Sphere.angle_center_eq_two_mul_angle_of_two_mul_angle_le_pi hA hC hB hCA hBC.symm (by linarith)
  have hCOB : ∠ C O B = 2 * ∠ C A B :=
    Sphere.angle_center_eq_two_mul_angle_of_two_mul_angle_le_pi hC hA hB hCA.symm hAB (by linarith)
  have hAOC : ∠ A O C = 2 * ∠ A B C :=
    Sphere.angle_center_eq_two_mul_angle_of_two_mul_angle_le_pi hA hB hC hAB.symm hBC (by linarith)
  have hsum_tri : ∠ A B C + ∠ B C A + ∠ C A B = π :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi C hAB.symm
  rw [EuclideanGeometry.angle_comm B C A] at hsum_tri
  have hAOB_lt : ∠ A O B < π := by linarith
  have hCOB_lt : ∠ C O B < π := by linarith
  have hAOC_lt : ∠ A O C < π := by linarith
  have hAOB_pos : 0 < ∠ A O B := by
    have hpos : 0 < ∠ A C B := by
      have hnc : ¬Collinear ℝ ({A, C, B} : Set P) := by
        have hind : AffineIndependent ℝ ![A, C, B] := by
          have heq : ![A, C, B] = T.points ∘ ![0, 2, 1] := by
            ext i; fin_cases i <;> rfl
          rw [heq]
          exact T.independent.comp_embedding
            ⟨![0, 2, 1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
        rwa [affineIndependent_iff_not_collinear_set] at hind
      exact EuclideanGeometry.angle_pos_of_not_collinear hnc
    linarith
  let uA : V := A -ᵥ O
  let uB : V := B -ᵥ O
  let uC : V := C -ᵥ O
  have huA_norm : ‖uA‖ = R := by rw [← dist_eq_norm_vsub V A O]; exact mem_sphere.mp hA
  have huB_norm : ‖uB‖ = R := by rw [← dist_eq_norm_vsub V B O]; exact mem_sphere.mp hB
  have huC_norm : ‖uC‖ = R := by rw [← dist_eq_norm_vsub V C O]; exact mem_sphere.mp hC
  have hli : LinearIndependent ℝ ![uA, uB] := by
    rw [linearIndependent_fin2]
    refine ⟨norm_ne_zero_iff.mp (huB_norm.symm ▸ hR.ne'), fun a ha ↦ ?_⟩
    have ha' : a • uB = uA := ha
    rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
    · have hpi : InnerProductGeometry.angle uA uB = π := by
        rw [← ha', InnerProductGeometry.angle_comm,
          InnerProductGeometry.angle_smul_right_of_neg _ _ ha_neg,
          InnerProductGeometry.angle_self_neg_of_ne_zero
            (norm_ne_zero_iff.mp (huB_norm.symm ▸ hR.ne'))]
      exact hAOB_lt.ne hpi
    · rw [zero_smul] at ha'
      exact absurd ha'.symm (norm_ne_zero_iff.mp (huA_norm.symm ▸ hR.ne'))
    · have hzero : InnerProductGeometry.angle uA uB = 0 := by
        rw [← ha', InnerProductGeometry.angle_comm,
          InnerProductGeometry.angle_smul_right_of_pos _ _ ha_pos,
          InnerProductGeometry.angle_self (norm_ne_zero_iff.mp (huB_norm.symm ▸ hR.ne'))]
      exact hAOB_pos.ne' hzero
  let Buv : Module.Basis (Fin 2) ℝ V :=
    Module.Basis.mk hli (by
      have hfin : Module.finrank ℝ (Submodule.span ℝ (range ![uA, uB])) = 2 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      exact (Submodule.eq_top_of_finrank_eq
        (hfin.trans (Fact.out : Module.finrank ℝ V = 2).symm)).ge)
  have hBuv0 : Buv 0 = uA := by simp [Buv]
  have hBuv1 : Buv 1 = uB := by simp [Buv]
  set δA := Buv.repr (-uC) 0
  set δB := Buv.repr (-uC) 1
  have hneg_uC : -uC = δA • uA + δB • uB := by
    have h := Buv.sum_repr (-uC)
    change ∑ i : Fin 2, Buv.repr (-uC) i • Buv i = -uC at h
    rw [Fin.sum_univ_two, hBuv0, hBuv1] at h
    exact h.symm
  have hδ_ne : δA ≠ 0 ∧ δB ≠ 0 := by
    constructor
    · intro h0
      have heq : -uC = δB • uB := by simpa [h0] using hneg_uC
      rcases lt_trichotomy δB 0 with hneg | hzero | hpos
      · have hpi : InnerProductGeometry.angle uC uB = 0 := by
          have : uC = (-δB) • uB := by
            calc uC = -(-uC) := (neg_neg uC).symm
            _ = -(δB • uB) := congrArg Neg.neg heq
            _ = (-δB) • uB := (neg_smul δB uB).symm
          rw [this, InnerProductGeometry.angle_smul_left_of_pos _ _ (neg_pos.mpr hneg),
            InnerProductGeometry.angle_self (norm_ne_zero_iff.mp (huB_norm.symm ▸ hR.ne'))]
        have := (Sphere.angle_center_eq_zero_iff_eq hC hB hR.ne').mp hpi
        exact hBC.symm this
      · rw [hzero, zero_smul, neg_eq_zero] at heq
        exact (norm_ne_zero_iff.mp (huC_norm.symm ▸ hR.ne')) heq
      · have hpi : ∠ C O B = π := by
          change InnerProductGeometry.angle uC uB = π
          have : uC = (-δB) • uB := by
            calc uC = -(-uC) := (neg_neg uC).symm
            _ = -(δB • uB) := congrArg Neg.neg heq
            _ = (-δB) • uB := (neg_smul δB uB).symm
          rw [this, InnerProductGeometry.angle_smul_left_of_neg _ _ (neg_lt_zero.mpr hpos),
            InnerProductGeometry.angle_neg_self_of_ne_zero
              (norm_ne_zero_iff.mp (huB_norm.symm ▸ hR.ne'))]
        exact hCOB_lt.ne hpi
    · intro h0
      have heq : -uC = δA • uA := by simpa [h0] using hneg_uC
      rcases lt_trichotomy δA 0 with hneg | hzero | hpos
      · have hpi : InnerProductGeometry.angle uA uC = 0 := by
          have : uC = (-δA) • uA := by
            calc uC = -(-uC) := (neg_neg uC).symm
            _ = -(δA • uA) := congrArg Neg.neg heq
            _ = (-δA) • uA := (neg_smul δA uA).symm
          rw [this, InnerProductGeometry.angle_smul_right_of_pos _ _ (neg_pos.mpr hneg),
            InnerProductGeometry.angle_self (norm_ne_zero_iff.mp (huA_norm.symm ▸ hR.ne'))]
        have := (Sphere.angle_center_eq_zero_iff_eq hA hC hR.ne').mp hpi
        exact hCA.symm this
      · rw [hzero, zero_smul, neg_eq_zero] at heq
        exact (norm_ne_zero_iff.mp (huC_norm.symm ▸ hR.ne')) heq
      · have hpi : ∠ A O C = π := by
          change InnerProductGeometry.angle uA uC = π
          have : uC = (-δA) • uA := by
            calc uC = -(-uC) := (neg_neg uC).symm
            _ = -(δA • uA) := congrArg Neg.neg heq
            _ = (-δA) • uA := (neg_smul δA uA).symm
          rw [this, InnerProductGeometry.angle_smul_right_of_neg _ _ (neg_lt_zero.mpr hpos),
            InnerProductGeometry.angle_self_neg_of_ne_zero
              (norm_ne_zero_iff.mp (huA_norm.symm ▸ hR.ne'))]
        exact hAOC_lt.ne hpi
  have hδ_pos : 0 < δA ∧ 0 < δB := by
    rw [← angle_add_eq_iff_pos_coeffs hli hAOB_lt hδ_ne.1 hδ_ne.2, ← hneg_uC,
      InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_neg_left]
    change (π - ∠ A O C) + (π - ∠ C O B) = ∠ A O B
    linarith
  let b := triangleAffineBasis T
  let S := δA + δB + 1
  have hS_pos : 0 < S := by linarith [hδ_pos.1, hδ_pos.2]
  have huC_eq : uC = -(δA • uA + δB • uB) := by
    calc uC = -(-uC) := (neg_neg uC).symm
    _ = -(δA • uA + δB • uB) := congrArg Neg.neg hneg_uC
  have hw_sum_O : ∑ i : Fin 3, (![δA / S, δB / S, 1 / S] : Fin 3 → ℝ) i = 1 := by
    rw [Fin.sum_univ_three]
    change δA / S + δB / S + 1 / S = 1
    have hS_ne : S ≠ 0 := hS_pos.ne'
    field_simp
    dsimp [S]
  have hO_comb : Finset.univ.affineCombination ℝ T.points ![δA / S, δB / S, 1 / S] = O := by
    rw [← vsub_eq_zero_iff_eq,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum_O O,
      vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    change (δA / S) • uA + (δB / S) • uB + (1 / S) • uC = 0
    rw [huC_eq]
    have hc1 : δA / S - 1 / S * δA = 0 := by ring
    have hc2 : δB / S - 1 / S * δB = 0 := by ring
    calc
      (δA / S) • uA + (δB / S) • uB + (1 / S) • -(δA • uA + δB • uB)
        = (δA / S - 1 / S * δA) • uA + (δB / S - 1 / S * δB) • uB := by module
      _ = 0 := by rw [hc1, hc2, zero_smul, zero_smul, add_zero]
  have hO_coord2 : b.coord 2 O = 1 / S := by
    rw [← hO_comb]
    exact b.coord_apply_combination_of_mem (Finset.mem_univ 2) hw_sum_O
  have hlin_uA : (b.coord 2).linear uA = -(1 / S) := by
    have h := AffineMap.linear_apply_vsub (b.coord 2) A O
    have hbA : b.coord 2 A = 0 := b.coord_apply_ne (by decide)
    change (b.coord 2).linear uA = b.coord 2 A - b.coord 2 O at h
    linarith
  have hlin_uB : (b.coord 2).linear uB = -(1 / S) := by
    have h := AffineMap.linear_apply_vsub (b.coord 2) B O
    have hbB : b.coord 2 B = 0 := b.coord_apply_ne (by decide)
    change (b.coord 2).linear uB = b.coord 2 B - b.coord 2 O at h
    linarith
  rw [mem_openMinorArc_iff]
  refine ⟨fun ⟨hXω, hXA, hXB, hangle⟩ ↦ ⟨hXω, hXA, hXB, ?_⟩,
    fun ⟨hXω, hXA, hXB, hcoord2⟩ ↦ ⟨hXω, hXA, hXB, ?_⟩⟩
  · let uX : V := X -ᵥ O
    have huX_norm : ‖uX‖ = R := by
      rw [← dist_eq_norm_vsub, mem_sphere.mp hXω]
    set α := Buv.repr uX 0
    set β := Buv.repr uX 1
    have huX_eq : uX = α • uA + β • uB := by
      have h := Buv.sum_repr uX
      change ∑ i : Fin 2, Buv.repr uX i • Buv i = uX at h
      rw [Fin.sum_univ_two, hBuv0, hBuv1] at h
      exact h.symm
    have hβ_ne : β ≠ 0 := by
      intro h0
      have heq : uX = α • uA := by simpa [h0] using huX_eq
      have hnorm : |α| * R = R := by
        simpa [norm_smul, huA_norm, huX_norm] using congrArg norm heq.symm
      have hα_abs : |α| = 1 := mul_right_cancel₀ hR.ne' (by linarith)
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hα_abs with h1 | hneg1
      · have hXA_v : X -ᵥ O = A -ᵥ O := by simpa [uX, uA, h1] using heq
        exact hXA (vsub_left_cancel hXA_v)
      · have hpi : ∠ A O X = π := by
          change InnerProductGeometry.angle uA uX = π
          rw [heq, hneg1, neg_one_smul, InnerProductGeometry.angle_self_neg_of_ne_zero
            (norm_ne_zero_iff.mp (huA_norm.symm ▸ hR.ne'))]
        linarith [EuclideanGeometry.angle_nonneg X O B]
    have hα_ne : α ≠ 0 := by
      intro h0
      have heq : uX = β • uB := by simpa [h0] using huX_eq
      have hnorm : |β| * R = R := by
        simpa [norm_smul, huB_norm, huX_norm] using congrArg norm heq.symm
      have hβ_abs : |β| = 1 := mul_right_cancel₀ hR.ne' (by linarith)
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hβ_abs with h1 | hneg1
      · have hXB_v : X -ᵥ O = B -ᵥ O := by simpa [uX, uB, h1] using heq
        exact hXB (vsub_left_cancel hXB_v)
      · have hpi : ∠ X O B = π := by
          change InnerProductGeometry.angle uX uB = π
          rw [heq, hneg1, neg_one_smul, InnerProductGeometry.angle_neg_self_of_ne_zero
            (norm_ne_zero_iff.mp (huB_norm.symm ▸ hR.ne'))]
        linarith [EuclideanGeometry.angle_nonneg A O X]
    have hαβ_pos : 0 < α ∧ 0 < β := by
      rw [← angle_add_eq_iff_pos_coeffs hli hAOB_lt hα_ne hβ_ne, ← huX_eq]
      exact hangle
    have hinner_lt : ⟪uA, uB⟫ < R ^ 2 := by
      have hcos_lt : Real.cos (InnerProductGeometry.angle uA uB) < 1 := by
        by_contra! hge
        have heq1 : Real.cos (InnerProductGeometry.angle uA uB) = 1 :=
          le_antisymm (Real.cos_le_one _) hge
        exact hAOB_pos.ne' (InnerProductGeometry.cos_eq_one_iff_angle_eq_zero.mp heq1)
      have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm uA uB
      rw [huA_norm, huB_norm] at hcos
      have hlt : Real.cos (InnerProductGeometry.angle uA uB) * (R * R) < 1 * (R * R) :=
        mul_lt_mul_of_pos_right hcos_lt (mul_pos hR hR)
      linarith [show R ^ 2 = 1 * (R * R) by ring]
    have hsum_gt_one : 1 < α + β := by
      have hnorm_sq : ‖uX‖ ^ 2 = R ^ 2 := by rw [huX_norm]
      rw [huX_eq, norm_add_pow_two_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        huA_norm, huB_norm, real_inner_smul_left, inner_smul_right] at hnorm_sq
      have habs : |α| = α ∧ |β| = β := ⟨abs_of_pos hαβ_pos.1, abs_of_pos hαβ_pos.2⟩
      rw [habs.1, habs.2] at hnorm_sq
      have hcross : 2 * (α * (β * ⟪uA, uB⟫)) < 2 * (α * (β * R ^ 2)) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hinner_lt
          hαβ_pos.2) hαβ_pos.1) two_pos
      have hlt_sq : 1 * R ^ 2 < (α + β) ^ 2 * R ^ 2 := by linarith
      have hsq1 : 1 < (α + β) ^ 2 := lt_of_mul_lt_mul_right hlt_sq (by positivity)
      nlinarith [hαβ_pos.1, hαβ_pos.2]
    have hX_coord2 : b.coord 2 X = (1 - α - β) / S := by
      have h := (b.coord 2).map_vadd O uX
      rw [vsub_vadd, hO_coord2, huX_eq, map_add, map_smul, map_smul, hlin_uA, hlin_uB] at h
      simp only [vadd_eq_add, smul_eq_mul] at h
      rw [h]
      ring
    rw [hX_coord2]
    exact div_neg_of_neg_of_pos (by linarith) hS_pos
  · obtain ⟨hw0, hw1⟩ := coord_zero_one_pos_of_coord_two_neg hAcute hInscribed hXω hcoord2
    set w0 := b.coord 0 X
    set w1 := b.coord 1 X
    set w2 := b.coord 2 X
    have hw_sum : ∑ i : Fin 3, b.coord i X = 1 := b.sum_coord_apply_eq_one X
    have hX_comb : Finset.univ.affineCombination ℝ T.points (fun i ↦ b.coord i X) = X :=
      b.affineCombination_coord_eq_self X
    have hX_vsub : X -ᵥ O = ∑ i : Fin 3, b.coord i X • (T.points i -ᵥ O) := by
      conv_lhs => rw [← hX_comb]
      rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum O,
        vadd_vsub, Finset.weightedVSubOfPoint_apply]
    have hX_vsub3 : X -ᵥ O = w0 • uA + w1 • uB + w2 • uC := by
      simpa [Fin.sum_univ_three, w0, w1, w2, uA, uB, uC, A, B, C, add_assoc] using hX_vsub
    have huX_eq : X -ᵥ O = (w0 - δA * w2) • uA + (w1 - δB * w2) • uB := by
      rw [hX_vsub3, huC_eq]
      module
    have hα_pos : 0 < w0 - δA * w2 := by
      have hneg : 0 < δA * (-w2) := mul_pos hδ_pos.1 (neg_pos.mpr hcoord2)
      linarith
    have hβ_pos : 0 < w1 - δB * w2 := by
      have hneg : 0 < δB * (-w2) := mul_pos hδ_pos.2 (neg_pos.mpr hcoord2)
      linarith
    change InnerProductGeometry.angle uA (X -ᵥ O) +
      InnerProductGeometry.angle (X -ᵥ O) uB = InnerProductGeometry.angle uA uB
    rw [huX_eq]
    exact (angle_add_eq_iff_pos_coeffs hli hAOB_lt hα_pos.ne' hβ_pos.ne').mpr ⟨hα_pos, hβ_pos⟩

/-! ### Chord Intersection and Subtriangles -/

/-- The affine intersection point $D$ of the line $CX$ (`line[ℝ, T.points 2, X]`) with the side line
$AB$ (`line[ℝ, T.points 0, T.points 1]`), expressed directly in barycentric coordinates of $T$. -/
noncomputable def chordInter (T : Affine.Triangle ℝ P) (X : P) : P :=
  AffineMap.lineMap (T.points 2) X ((1 - (triangleAffineBasis T).coord 2 X)⁻¹)

/-- Definitional unfolding of `chordInter`. -/
theorem chordInter_def (T : Affine.Triangle ℝ P) (X : P) :
    chordInter T X =
      AffineMap.lineMap (T.points 2) X ((1 - (triangleAffineBasis T).coord 2 X)⁻¹) :=
  rfl

private lemma chordInter_eq_lineMap_AB {T : Affine.Triangle ℝ P} {X : P}
    (h2 : (triangleAffineBasis T).coord 2 X ≠ 1) :
    let b := triangleAffineBasis T
    chordInter T X =
      AffineMap.lineMap (T.points 0) (T.points 1) (b.coord 1 X / (1 - b.coord 2 X)) := by
  intro b
  have h1m : 1 - b.coord 2 X ≠ 0 := sub_ne_zero.mpr h2.symm
  have hsum : b.coord 0 X + b.coord 1 X + b.coord 2 X = 1 := by
    have hs := b.sum_coord_apply_eq_one X
    rw [Fin.sum_univ_three] at hs
    simpa [add_assoc] using hs
  apply b.ext_elem
  intro i
  rw [chordInter_def, AffineMap.apply_lineMap, AffineMap.apply_lineMap]
  fin_cases i
  · have hC : b.coord 0 (T.points 2) = 0 := b.coord_apply_ne (by decide)
    have hA : b.coord 0 (T.points 0) = 1 := b.coord_apply_eq 0
    have hB : b.coord 0 (T.points 1) = 0 := b.coord_apply_ne (by decide)
    simp only [Fin.zero_eta, hC, hA, hB, AffineMap.lineMap_apply_ring]
    have h0 : b.coord 0 X = 1 - b.coord 2 X - b.coord 1 X := by linarith
    change (1 - (1 - b.coord 2 X)⁻¹) * 0 + (1 - b.coord 2 X)⁻¹ * b.coord 0 X =
      (1 - b.coord 1 X / (1 - b.coord 2 X)) * 1 + b.coord 1 X / (1 - b.coord 2 X) * 0
    rw [h0]
    field_simp
    ring
  · have hC : b.coord 1 (T.points 2) = 0 := b.coord_apply_ne (by decide)
    have hA : b.coord 1 (T.points 0) = 0 := b.coord_apply_ne (by decide)
    have hB : b.coord 1 (T.points 1) = 1 := b.coord_apply_eq 1
    simp only [Fin.mk_one, hC, hA, hB, AffineMap.lineMap_apply_ring]
    change (1 - (1 - b.coord 2 X)⁻¹) * 0 + (1 - b.coord 2 X)⁻¹ * b.coord 1 X =
      (1 - b.coord 1 X / (1 - b.coord 2 X)) * 0 + b.coord 1 X / (1 - b.coord 2 X) * 1
    field_simp
    ring
  · have hC : b.coord 2 (T.points 2) = 1 := b.coord_apply_eq 2
    have hA : b.coord 2 (T.points 0) = 0 := b.coord_apply_ne (by decide)
    have hB : b.coord 2 (T.points 1) = 0 := b.coord_apply_ne (by decide)
    simp only [Fin.reduceFinMk, hC, hA, hB, AffineMap.lineMap_apply_ring]
    change (1 - (1 - b.coord 2 X)⁻¹) * 1 + (1 - b.coord 2 X)⁻¹ * b.coord 2 X =
      (1 - b.coord 1 X / (1 - b.coord 2 X)) * 0 + b.coord 1 X / (1 - b.coord 2 X) * 0
    field_simp
    ring

/-- For $X \in \mathrm{openMinorArc}(\omega, A, B)$, `chordInter T X` lies strictly between $C$ and
$X$ and strictly between $A$ and $B$. -/
theorem chordInter_sbtw {T : Affine.Triangle ℝ P} {ω : Sphere P} (hAcute : IsAcuteTriangle T)
    (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    Sbtw ℝ (T.points 2) (chordInter T X) X ∧
      Sbtw ℝ (T.points 0) (chordInter T X) (T.points 1) := by
  obtain ⟨hXω, -, -, h2⟩ := (mem_openMinorArc_iff_coord_two_neg hAcute hInscribed).mp hX
  obtain ⟨h0, h1⟩ := coord_zero_one_pos_of_coord_two_neg hAcute hInscribed hXω h2
  let b := triangleAffineBasis T
  have hsum : b.coord 0 X + b.coord 1 X + b.coord 2 X = 1 := by
    have hs := b.sum_coord_apply_eq_one X
    rw [Fin.sum_univ_three] at hs
    simpa [b, add_assoc] using hs
  have h1m_gt : 1 < 1 - b.coord 2 X := by linarith
  have h1m_pos : 0 < 1 - b.coord 2 X := by linarith
  constructor
  · have hs_mem : (1 - b.coord 2 X)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨inv_pos.mpr h1m_pos, inv_lt_one_of_one_lt₀ h1m_gt⟩
    have hCX : T.points 2 ≠ X := fun h ↦ by
      have : b.coord 2 X = 1 := h ▸ b.coord_apply_eq 2
      linarith
    exact sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨_, hs_mem, rfl⟩, hCX⟩
  · rw [chordInter_eq_lineMap_AB (by linarith : b.coord 2 X ≠ 1)]
    have ht_mem : b.coord 1 X / (1 - b.coord 2 X) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos h1 h1m_pos, (div_lt_one h1m_pos).mpr (by linarith)⟩
    have hAB : T.points 0 ≠ T.points 1 := T.independent.injective.ne (by decide)
    exact sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨_, ht_mem, rfl⟩, hAB⟩

/-- For $X \in \mathrm{openMinorArc}(\omega, A, B)$, `chordInter T X` belongs to both segments
$\overline{CX}$ and $\overline{AB}$. -/
theorem chordInter_spec {T : Affine.Triangle ℝ P} {ω : Sphere P} (hAcute : IsAcuteTriangle T)
    (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    chordInter T X ∈ affineSegment ℝ (T.points 2) X ∧
      chordInter T X ∈ affineSegment ℝ (T.points 0) (T.points 1) := by
  obtain ⟨h1, h2⟩ := chordInter_sbtw hAcute hInscribed hX
  exact ⟨h1.wbtw, h2.wbtw⟩

/-- Uniqueness of the intersection point of segments $\overline{CX}$ and $\overline{AB}$ for
$X \in \mathrm{openMinorArc}(\omega, A, B)$. -/
theorem chordInter_eq {T : Affine.Triangle ℝ P} {ω : Sphere P} (hAcute : IsAcuteTriangle T)
    (hInscribed : ∀ i, T.points i ∈ ω) {X D : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1))
    (hDCX : D ∈ affineSegment ℝ (T.points 2) X)
    (hDAB : D ∈ affineSegment ℝ (T.points 0) (T.points 1)) :
    D = chordInter T X := by
  let b := triangleAffineBasis T
  obtain ⟨-, -, -, h2_neg⟩ := (mem_openMinorArc_iff_coord_two_neg hAcute hInscribed).mp hX
  rcases hDCX with ⟨s, -, rfl⟩
  rcases hDAB with ⟨t, -, hDt⟩
  have hb0 : b.coord 2 (T.points 0) = 0 := b.coord_apply_ne (by decide)
  have hb1 : b.coord 2 (T.points 1) = 0 := b.coord_apply_ne (by decide)
  have hb2 : b.coord 2 (T.points 2) = 1 := b.coord_apply_eq 2
  have hD2_zero : b.coord 2 (AffineMap.lineMap (T.points 2) X s) = 0 := by
    rw [← hDt, AffineMap.apply_lineMap, hb0, hb1]
    simp
  rw [AffineMap.apply_lineMap, hb2, AffineMap.lineMap_apply_ring] at hD2_zero
  have hs_eq : s = (1 - b.coord 2 X)⁻¹ := by
    have hne : 1 - b.coord 2 X ≠ 0 := by linarith
    apply eq_inv_of_mul_eq_one_left
    linarith
  rw [hs_eq, ← chordInter_def]

/-- For $X \in \mathrm{openMinorArc}(\omega, A, B)$, there exists a unique point lying on both
segments $\overline{CX}$ and $\overline{AB}$. -/
theorem existsUnique_mem_segment_inter {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P}
    (hX : X ∈ openMinorArc ω (T.points 0) (T.points 1)) :
    ∃! D : P, D ∈ affineSegment ℝ (T.points 2) X ∧
      D ∈ affineSegment ℝ (T.points 0) (T.points 1) :=
  ⟨chordInter T X, chordInter_spec hAcute hInscribed hX,
    fun _ ⟨h1, h2⟩ ↦ chordInter_eq hAcute hInscribed hX h1 h2⟩

/-- Segment-intersection characterization of the open minor arc: for an acute triangle $T$
inscribed in $\omega$, $X \in \mathrm{openMinorArc}(\omega, A, B)$ if and only if
$X \in \omega \setminus \{A, B\}$ and segments $\overline{CX}$ and $\overline{AB}$ intersect. -/
theorem mem_openMinorArc_iff_segment_inter_nonempty {T : Affine.Triangle ℝ P} {ω : Sphere P}
    (hAcute : IsAcuteTriangle T) (hInscribed : ∀ i, T.points i ∈ ω) {X : P} :
    X ∈ openMinorArc ω (T.points 0) (T.points 1) ↔
      X ∈ ω ∧ X ≠ T.points 0 ∧ X ≠ T.points 1 ∧
        (affineSegment ℝ (T.points 2) X ∩ affineSegment ℝ (T.points 0) (T.points 1)).Nonempty := by
  rw [mem_openMinorArc_iff_coord_two_neg hAcute hInscribed]
  refine ⟨fun ⟨hXω, hXA, hXB, h2⟩ ↦ ⟨hXω, hXA, hXB, ?_⟩,
    fun ⟨hXω, hXA, hXB, ⟨D, hDCX, hDAB⟩⟩ ↦ ⟨hXω, hXA, hXB, ?_⟩⟩
  · have hX : X ∈ openMinorArc ω (T.points 0) (T.points 1) :=
      (mem_openMinorArc_iff_coord_two_neg hAcute hInscribed).mpr ⟨hXω, hXA, hXB, h2⟩
    exact ⟨chordInter T X, chordInter_spec hAcute hInscribed hX⟩
  · let b := triangleAffineBasis T
    rcases hDCX with ⟨s, ⟨hs0, hs1⟩, rfl⟩
    rcases hDAB with ⟨t, ⟨ht0, ht1⟩, hDt⟩
    have hb0 : b.coord 2 (T.points 0) = 0 := b.coord_apply_ne (by decide)
    have hb1 : b.coord 2 (T.points 1) = 0 := b.coord_apply_ne (by decide)
    have hb2 : b.coord 2 (T.points 2) = 1 := b.coord_apply_eq 2
    have hD2 : b.coord 2 (AffineMap.lineMap (T.points 2) X s) = 0 := by
      rw [← hDt, AffineMap.apply_lineMap, hb0, hb1]
      simp
    rw [AffineMap.apply_lineMap, hb2, AffineMap.lineMap_apply_ring] at hD2
    by_contra! h2_nonneg
    have hs_eq1 : s = 1 ∧ b.coord 2 X = 0 := by
      have hmul : (1 - s) + s * b.coord 2 X = 0 := by linarith
      have h1s_nonneg : 0 ≤ 1 - s := sub_nonneg.mpr hs1
      have hsb_nonneg : 0 ≤ s * b.coord 2 X := mul_nonneg hs0 h2_nonneg
      have h1s : 1 - s = 0 := by linarith
      have hsb : s * b.coord 2 X = 0 := by linarith
      have hs1' : s = 1 := by linarith
      refine ⟨hs1', ?_⟩
      simpa [hs1'] using hsb
    have hXD : X = AffineMap.lineMap (T.points 0) (T.points 1) t := by
      simpa [hs_eq1.1] using hDt.symm
    rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
    · exact hXA (by simpa using hXD)
    · rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
      · exact hXB (by simpa using hXD)
      · have hAB : T.points 0 ≠ T.points 1 := T.independent.injective.ne (by decide)
        have hsbtw : Sbtw ℝ (T.points 0) X (T.points 1) :=
          sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨t, ⟨ht0_pos, ht1_lt⟩, hXD.symm⟩, hAB⟩
        have hlt : dist ω.center X < ω.radius :=
          ω.dist_center_lt_radius_of_sbtw (hInscribed 0) (hInscribed 1) hsbtw
        rw [dist_comm] at hlt
        exact hlt.ne (mem_sphere.mp hXω)

end PlanarGeometry

end Papers.arxiv_2404_11639
