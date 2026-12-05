module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandra Koulouri, Mike Brookes, and Ville Rimpilainen, "Vector tomography for reconstructing
electric fields with non-zero divergence in bounded domains", arXiv:2407.17918 (v1),
https://arxiv.org/abs/2407.17918v1 (DOI: 10.1016/j.jcp.2016.10.037). Original paper copyright (c)
2016/2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Triangular Isoparametric Interpolation and Exact Line-Segment Integration

Formalization of the boundary electrode ray-pair count, planar triangular finite-element geometry,
isoparametric affine coordinate mapping, piecewise-linear vector and scalar interpolation, affine
line-segment change of variables, and midpoint chord integration from Sections 3.5, 4.1.1, and 4.2
of Koulouri, Brookes, and Rimpilainen (`arXiv:2407.17918v1`).

## Main declarations

* `Papers.arxiv_2407_17918.boundaryRayCount`,
  `Papers.arxiv_2407_17918.card_powersetCard_two`,
  `Papers.arxiv_2407_17918.boundaryRayCount_thirtyTwo`,
  `Papers.arxiv_2407_17918.card_powersetCard_two_thirtyTwo`:
  Count `m = n(n - 1)/2` of unordered boundary electrode pairs (`m = 496` for `n = 32`).
* `Papers.arxiv_2407_17918.Triangle2D`, `Papers.arxiv_2407_17918.Triangle2D.jacobian`,
  `Papers.arxiv_2407_17918.Triangle2D.IsNondegenerate`,
  `Papers.arxiv_2407_17918.Triangle2D.baryCoords`,
  `Papers.arxiv_2407_17918.Triangle2D.fieldMatrix`,
  `Papers.arxiv_2407_17918.Triangle2D.linearInterp`,
  `Papers.arxiv_2407_17918.Triangle2D.scalarInterp`,
  `Papers.arxiv_2407_17918.Triangle2D.p1Grad`:
  Planar triangle carrier, Jacobian `J_j`, reference coordinates `d(x) = J_j⁻¹(x - v₁)`, vertex
  recovery, translation invariance, and `P₁` scalar potential gradient identities.
* `Papers.arxiv_2407_17918.segment_sub_and_norm_eq`,
  `Papers.arxiv_2407_17918.segmentIntegral_arcLength_eq_unitInterval`,
  `Papers.arxiv_2407_17918.scaledSegmentIntegral_unit_eq_chord`,
  `Papers.arxiv_2407_17918.midpoint_eq_half_add`,
  `Papers.arxiv_2407_17918.segmentIntegral_linearInterp_eq`,
  `Papers.arxiv_2407_17918.scaledSegmentIntegral_linearInterp_eq`,
  `Papers.arxiv_2407_17918.scaledSegmentIntegral_eq_fieldMatrix_split`:
  Affine segment change of variables from arc length `[tA, tB]` to `[0, 1]` and exact midpoint
  evaluation of linearly interpolated element fields.
* `Papers.arxiv_2407_17918.paperLiteralMidpointCoords`,
  `Papers.arxiv_2407_17918.paperLiteralMidpointIntegral`,
  `Papers.arxiv_2407_17918.paperLiteralMidpoint_counterexample`:
  Literal omitted-offset formula `C_{ij} = J_j⁻¹((1/2) Δx_{ij} - x_j^{(1)})` and interior-chord
  counterexample on the standard unit right triangle.

## Source correspondence

From `UNMARKED_revision_koulouri.tex` (`arXiv:2407.17918v1`):
* Section 3.5 (lines 656–659) and Section 4.2 (lines 941–943): `m = n(n - 1)/2` integration lines
  between `n` boundary electrodes (`m = 496` for `n = 32`).
* Section 4.1.1 (`\label{nm}`, lines
  785–864): segment parameterization, affine change of variables, isoparametric linear
  interpolation, and midpoint rule on triangular elements.

## Formalization Notes

* Section 4.1.1 (`arXiv:2407.17918v1`, `\label{eq:longitudlanLineIntegralapproximatio4}` at lines
  850–852 and line 856): when evaluating
  `∫_0^1 ŝ_i · K_j J_j⁻¹ (x_j^{A_i} + Δx_{ij} t - x_j^{(1)}) dt`, the entry point `x_j^{A_i}` is
  omitted in the second line of `\label{eq:longitudlanLineIntegralapproximatio4}` and in
  `C_{ij} = J_j⁻¹((1/2) Δx_{ij} - x_j^{(1)})` on line 856. Because
  `∫_0^1 (x_j^{A_i} + Δx_{ij} t - x_j^{(1)}) dt = x_j^{A_i} + (1/2) Δx_{ij} - x_j^{(1)}`, the
  midpoint weight vector is `c = J_j⁻¹(x_j^{A_i} + (1/2) Δx_{ij} - x_j^{(1)})`. This discrepancy
  is refuted on a nondegenerate triangle with an interior chord by
  `Papers.arxiv_2407_17918.paperLiteralMidpoint_counterexample`.
-/

public section

namespace Papers.arxiv_2407_17918

open scoped InnerProductSpace Matrix Interval
open MeasureTheory

/-! ### Boundary Electrode Pairs and Ray Count (Sections 3.5 & 4.2) -/

section ElectrodePairs

/-- Number of distinct unordered pairs of `n` boundary electrodes, `n * (n - 1) / 2`. -/
def boundaryRayCount (n : ℕ) : ℕ := n * (n - 1) / 2
/-- Definitional unfolding of `boundaryRayCount`. -/
lemma boundaryRayCount_def (n : ℕ) : boundaryRayCount n = n * (n - 1) / 2 := by rfl

/-- The cardinality of `2`-element subsets of `Fin n` equals `boundaryRayCount n`. -/
theorem card_powersetCard_two (n : ℕ) :
    ((Finset.univ : Finset (Fin n)).powersetCard 2).card = boundaryRayCount n := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right,
    boundaryRayCount_def]

/-- Calibration for `32` boundary electrodes: `boundaryRayCount 32 = 496`. -/
theorem boundaryRayCount_thirtyTwo : boundaryRayCount 32 = 496 := by
  norm_num [boundaryRayCount_def]

/-- For `32` boundary electrodes, the number of unordered distinct pairs on `Fin 32` is `496`. -/
theorem card_powersetCard_two_thirtyTwo :
    ((Finset.univ : Finset (Fin 32)).powersetCard 2).card = 496 := by
  rw [card_powersetCard_two, boundaryRayCount_thirtyTwo]

end ElectrodePairs

/-! ### Triangular Element Geometry and Isoparametric Interpolation (Section 4.1.1) -/

section TriangleElement

/-- A planar triangular element with corner vertices `v1, v2, v3 ∈ EuclideanSpace ℝ (Fin 2)`. -/
@[ext]
structure Triangle2D where
  /-- First corner vertex `v₁`. -/
  v1 : EuclideanSpace ℝ (Fin 2)
  /-- Second corner vertex `v₂`. -/
  v2 : EuclideanSpace ℝ (Fin 2)
  /-- Third corner vertex `v₃`. -/
  v3 : EuclideanSpace ℝ (Fin 2)

/-- Isoparametric Jacobian matrix `J = [v₂ - v₁, v₃ - v₁] ∈ ℝ^{2×2}` mapping reference coordinates
`d = (d₀, d₁)` to `v₁ + J d`. -/
def Triangle2D.jacobian (T : Triangle2D) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun k j ↦ if j = 0 then (T.v2 - T.v1).ofLp k else (T.v3 - T.v1).ofLp k
/-- Definitional unfolding of `Triangle2D.jacobian`. -/
lemma Triangle2D.jacobian_def (T : Triangle2D) : T.jacobian =
    Matrix.of fun k j ↦ if j = 0 then (T.v2 - T.v1).ofLp k else (T.v3 - T.v1).ofLp k := by rfl

@[simp, grind =]
theorem Triangle2D.jacobian_apply_zero (T : Triangle2D) (k : Fin 2) :
    T.jacobian k 0 = (T.v2 - T.v1).ofLp k := by rfl

@[simp, grind =]
theorem Triangle2D.jacobian_apply_one (T : Triangle2D) (k : Fin 2) :
    T.jacobian k 1 = (T.v3 - T.v1).ofLp k := by rfl

/-- Nondegeneracy predicate for a planar triangle: `T.jacobian.det ≠ 0`. -/
def Triangle2D.IsNondegenerate (T : Triangle2D) : Prop := T.jacobian.det ≠ 0

@[simp, grind =]
theorem Triangle2D.isNondegenerate_iff (T : Triangle2D) :
    T.IsNondegenerate ↔ T.jacobian.det ≠ 0 := by rfl

/-- Reference / barycentric coordinate pair `d(x) = J⁻¹ (x - v₁) ∈ ℝ²` associated with `T`. -/
noncomputable def Triangle2D.baryCoords (T : Triangle2D)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  T.jacobian⁻¹.mulVec fun k ↦ (x - T.v1).ofLp k
/-- Definitional unfolding of `Triangle2D.baryCoords`. -/
lemma Triangle2D.baryCoords_def (T : Triangle2D) (x : EuclideanSpace ℝ (Fin 2)) :
    T.baryCoords x = T.jacobian⁻¹.mulVec fun k ↦ (x - T.v1).ofLp k := by rfl

private lemma baryCoords_translate_vec (T : Triangle2D) (x w : EuclideanSpace ℝ (Fin 2)) :
    (fun k ↦ ((x + w) - (T.v1 + w)).ofLp k) = fun k ↦ (x - T.v1).ofLp k := by
  ext k; simp only [PiLp.sub_apply, PiLp.add_apply]; ring

/-- Isoparametric position reconstruction: whenever `T.IsNondegenerate`,
`v₁ + d₀(x) • (v₂ - v₁) + d₁(x) • (v₃ - v₁) = x`. -/
theorem Triangle2D.isoparametric_reconstruct {T : Triangle2D} (hT : T.IsNondegenerate)
    (x : EuclideanSpace ℝ (Fin 2)) :
    T.v1 + T.baryCoords x 0 • (T.v2 - T.v1) + T.baryCoords x 1 • (T.v3 - T.v1) = x := by
  have hunit : IsUnit T.jacobian.det := isUnit_iff_ne_zero.mpr hT
  have hmul : T.jacobian.mulVec (T.baryCoords x) = fun k ↦ (x - T.v1).ofLp k := by
    rw [Triangle2D.baryCoords_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]
  ext k
  have hk := congrFun hmul k
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Triangle2D.jacobian_apply_zero, Triangle2D.jacobian_apply_one, PiLp.sub_apply] at hk
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; linarith

/-- Matrix-vector form of isoparametric reconstruction: `v₁ + toLp 2 (J *ᵥ d(x)) = x` whenever
`T.IsNondegenerate`. -/
theorem Triangle2D.isoparametric_reconstruct_jacobian {T : Triangle2D} (hT : T.IsNondegenerate)
    (x : EuclideanSpace ℝ (Fin 2)) :
    T.v1 + WithLp.toLp 2 (T.jacobian.mulVec (T.baryCoords x)) = x := by
  convert T.isoparametric_reconstruct hT x using 1
  ext k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.isValue, Triangle2D.jacobian_apply_zero, Triangle2D.jacobian_apply_one]
  ring

/-- Left inverse of the isoparametric parameterization: whenever `T.IsNondegenerate`,
`T.baryCoords (v₁ + d 0 • (v₂ - v₁) + d 1 • (v₃ - v₁)) = d`. -/
theorem Triangle2D.baryCoords_isoparametric {T : Triangle2D} (hT : T.IsNondegenerate)
    (d : Fin 2 → ℝ) :
    T.baryCoords (T.v1 + d 0 • (T.v2 - T.v1) + d 1 • (T.v3 - T.v1)) = d := by
  have hunit : IsUnit T.jacobian.det := isUnit_iff_ne_zero.mpr hT
  have hvec : (fun k ↦ ((T.v1 + d 0 • (T.v2 - T.v1) + d 1 • (T.v3 - T.v1)) - T.v1).ofLp k) =
      T.jacobian.mulVec d := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Triangle2D.jacobian_apply_zero, Triangle2D.jacobian_apply_one,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [Triangle2D.baryCoords_def, hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
    Matrix.one_mulVec]

/-- Matrix-vector form of left inversion: whenever `T.IsNondegenerate`,
`T.baryCoords (T.v1 + WithLp.toLp 2 (T.jacobian.mulVec d)) = d`. -/
theorem Triangle2D.baryCoords_jacobian_mulVec {T : Triangle2D} (hT : T.IsNondegenerate)
    (d : Fin 2 → ℝ) :
    T.baryCoords (T.v1 + WithLp.toLp 2 (T.jacobian.mulVec d)) = d := by
  have hvec : T.v1 + WithLp.toLp 2 (T.jacobian.mulVec d) =
      T.v1 + d 0 • (T.v2 - T.v1) + d 1 • (T.v3 - T.v1) := by
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, Triangle2D.jacobian_apply_zero, Triangle2D.jacobian_apply_one]
    ring
  rw [hvec]; exact T.baryCoords_isoparametric hT d

/-- Translation invariance of `Triangle2D.baryCoords` under simultaneous shift by `w`. -/
theorem Triangle2D.baryCoords_translate (T : Triangle2D) (x w : EuclideanSpace ℝ (Fin 2)) :
    Triangle2D.baryCoords ⟨T.v1 + w, T.v2 + w, T.v3 + w⟩ (x + w) = T.baryCoords x := by
  have hJ : (⟨T.v1 + w, T.v2 + w, T.v3 + w⟩ : Triangle2D).jacobian = T.jacobian := by
    ext k j; fin_cases j <;> simp
  rw [Triangle2D.baryCoords_def, Triangle2D.baryCoords_def, hJ, baryCoords_translate_vec]

/-- Nodal field difference matrix `[e₂ - e₁, e₃ - e₁] ∈ ℝ^{2×2}`. -/
def Triangle2D.fieldMatrix (e1 e2 e3 : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun k j ↦ if j = 0 then (e2 - e1).ofLp k else (e3 - e1).ofLp k
/-- Definitional unfolding of `Triangle2D.fieldMatrix`. -/
lemma Triangle2D.fieldMatrix_def (e1 e2 e3 : EuclideanSpace ℝ (Fin 2)) :
    Triangle2D.fieldMatrix e1 e2 e3 =
      Matrix.of fun k j ↦ if j = 0 then (e2 - e1).ofLp k else (e3 - e1).ofLp k := by rfl

@[simp, grind =]
theorem Triangle2D.fieldMatrix_apply_zero (e1 e2 e3 : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    Triangle2D.fieldMatrix e1 e2 e3 k 0 = (e2 - e1).ofLp k := by rfl

@[simp, grind =]
theorem Triangle2D.fieldMatrix_apply_one (e1 e2 e3 : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    Triangle2D.fieldMatrix e1 e2 e3 k 1 = (e3 - e1).ofLp k := by rfl

/-- Piecewise-linear element interpolation of nodal field values `e1, e2, e3` on `T` at `x`. -/
noncomputable def Triangle2D.linearInterp (T : Triangle2D)
    (e1 e2 e3 x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  e1 + T.baryCoords x 0 • (e2 - e1) + T.baryCoords x 1 • (e3 - e1)
/-- Definitional unfolding of `Triangle2D.linearInterp`. -/
lemma Triangle2D.linearInterp_def (T : Triangle2D) (e1 e2 e3 x : EuclideanSpace ℝ (Fin 2)) :
    T.linearInterp e1 e2 e3 x =
      e1 + T.baryCoords x 0 • (e2 - e1) + T.baryCoords x 1 • (e3 - e1) := by rfl

/-- Matrix-vector form of `Triangle2D.linearInterp` via `Triangle2D.fieldMatrix`. -/
theorem Triangle2D.linearInterp_eq_fieldMatrix (T : Triangle2D)
    (e1 e2 e3 x : EuclideanSpace ℝ (Fin 2)) :
    T.linearInterp e1 e2 e3 x =
      e1 + WithLp.toLp 2 ((Triangle2D.fieldMatrix e1 e2 e3).mulVec (T.baryCoords x)) := by
  ext k
  simp only [Triangle2D.linearInterp_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Triangle2D.fieldMatrix_apply_zero, Triangle2D.fieldMatrix_apply_one]
  ring

/-- Barycentric combination form `(1 - d₀ - d₁) • e1 + d₀ • e2 + d₁ • e3` of `linearInterp`. -/
theorem Triangle2D.linearInterp_eq_barySum (T : Triangle2D)
    (e1 e2 e3 x : EuclideanSpace ℝ (Fin 2)) :
    T.linearInterp e1 e2 e3 x =
      (1 - T.baryCoords x 0 - T.baryCoords x 1) • e1 +
        T.baryCoords x 0 • e2 + T.baryCoords x 1 • e3 := by
  ext k
  simp only [Triangle2D.linearInterp_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- Interpolation at the first vertex `T.v1` recovers `e1`. -/
theorem Triangle2D.linearInterp_v1 (T : Triangle2D) (e1 e2 e3 : EuclideanSpace ℝ (Fin 2)) :
    T.linearInterp e1 e2 e3 T.v1 = e1 := by
  have hb : T.baryCoords T.v1 = 0 := by
    have hz : (fun k ↦ (T.v1 - T.v1).ofLp k) = 0 := by ext k; simp
    rw [Triangle2D.baryCoords_def, hz, Matrix.mulVec_zero]
  rw [Triangle2D.linearInterp_def, hb]; simp

/-- Interpolation at the second vertex `T.v2` recovers `e2` when `T.IsNondegenerate`. -/
theorem Triangle2D.linearInterp_v2 {T : Triangle2D} (hT : T.IsNondegenerate)
    (e1 e2 e3 : EuclideanSpace ℝ (Fin 2)) : T.linearInterp e1 e2 e3 T.v2 = e2 := by
  have hv : T.v2 = T.v1 + (1 : ℝ) • (T.v2 - T.v1) + (0 : ℝ) • (T.v3 - T.v1) := by simp
  have hb : T.baryCoords T.v2 = ![1, 0] := by
    conv_lhs => rw [hv]
    exact T.baryCoords_isoparametric hT ![1, 0]
  rw [Triangle2D.linearInterp_def, hb]; simp

/-- Interpolation at the third vertex `T.v3` recovers `e3` when `T.IsNondegenerate`. -/
theorem Triangle2D.linearInterp_v3 {T : Triangle2D} (hT : T.IsNondegenerate)
    (e1 e2 e3 : EuclideanSpace ℝ (Fin 2)) : T.linearInterp e1 e2 e3 T.v3 = e3 := by
  have hv : T.v3 = T.v1 + (0 : ℝ) • (T.v2 - T.v1) + (1 : ℝ) • (T.v3 - T.v1) := by simp
  have hb : T.baryCoords T.v3 = ![0, 1] := by
    conv_lhs => rw [hv]
    exact T.baryCoords_isoparametric hT ![0, 1]
  rw [Triangle2D.linearInterp_def, hb]; simp

/-- Translation invariance of `Triangle2D.linearInterp` under simultaneous shift by `w`. -/
theorem Triangle2D.linearInterp_translate (T : Triangle2D)
    (e1 e2 e3 x w : EuclideanSpace ℝ (Fin 2)) :
    Triangle2D.linearInterp ⟨T.v1 + w, T.v2 + w, T.v3 + w⟩ e1 e2 e3 (x + w) =
      T.linearInterp e1 e2 e3 x := by
  simp only [Triangle2D.linearInterp_def, Triangle2D.baryCoords_translate]

/-- Piecewise-linear (`P₁`) scalar potential interpolation on `T` from nodal values `u1, u2, u3`. -/
noncomputable def Triangle2D.scalarInterp (T : Triangle2D) (u1 u2 u3 : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u1 + T.baryCoords x 0 * (u2 - u1) + T.baryCoords x 1 * (u3 - u1)
/-- Definitional unfolding of `Triangle2D.scalarInterp`. -/
lemma Triangle2D.scalarInterp_def (T : Triangle2D) (u1 u2 u3 : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    T.scalarInterp u1 u2 u3 x =
      u1 + T.baryCoords x 0 * (u2 - u1) + T.baryCoords x 1 * (u3 - u1) := by rfl

/-- Constant `P₁` gradient `(J⁻¹)ᵀ [u₂ - u₁, u₃ - u₁]` of `Triangle2D.scalarInterp` on `T`. -/
noncomputable def Triangle2D.p1Grad (T : Triangle2D) (u1 u2 u3 : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (T.jacobian⁻¹ᵀ.mulVec ![u2 - u1, u3 - u1])
/-- Definitional unfolding of `Triangle2D.p1Grad`. -/
lemma Triangle2D.p1Grad_def (T : Triangle2D) (u1 u2 u3 : ℝ) :
    T.p1Grad u1 u2 u3 = WithLp.toLp 2 (T.jacobian⁻¹ᵀ.mulVec ![u2 - u1, u3 - u1]) := by rfl

/-- Directional increment `⟪x - T.v1, T.p1Grad u1 u2 u3⟫_ℝ = T.scalarInterp u1 u2 u3 x - u1`. -/
theorem Triangle2D.inner_sub_p1Grad (T : Triangle2D) (u1 u2 u3 : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x - T.v1, T.p1Grad u1 u2 u3⟫_ℝ = T.scalarInterp u1 u2 u3 x - u1 := by
  have hinner : ⟪x - T.v1, T.p1Grad u1 u2 u3⟫_ℝ =
      dotProduct (fun k ↦ (x - T.v1).ofLp k) (T.jacobian⁻¹ᵀ.mulVec ![u2 - u1, u3 - u1]) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, Triangle2D.p1Grad_def, dotProduct,
      Fin.sum_univ_two]
    ring
  rw [hinner, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  change dotProduct (T.baryCoords x) ![u2 - u1, u3 - u1] = T.scalarInterp u1 u2 u3 x - u1
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Triangle2D.scalarInterp_def]
  ring

/-- Segment potential drop identity for the negative `P₁` gradient `-T.p1Grad`:
`⟪xB - xA, -T.p1Grad u1 u2 u3⟫_ℝ = T.scalarInterp u1 u2 u3 xA - T.scalarInterp u1 u2 u3 xB`. -/
theorem Triangle2D.inner_sub_neg_p1Grad (T : Triangle2D) (u1 u2 u3 : ℝ)
    (xA xB : EuclideanSpace ℝ (Fin 2)) :
    ⟪xB - xA, -T.p1Grad u1 u2 u3⟫_ℝ =
      T.scalarInterp u1 u2 u3 xA - T.scalarInterp u1 u2 u3 xB := by
  have hdiff : xB - xA = (xB - T.v1) - (xA - T.v1) := by abel
  rw [hdiff, inner_neg_right, inner_sub_left, T.inner_sub_p1Grad, T.inner_sub_p1Grad]; ring

end TriangleElement

/-! ### Affine Segment Change of Variables, Midpoint Rule, and Offset Erratum (Section 4.1.1) -/

section SegmentIntegral

/-- Displacement and length identities for a ray segment from `xA = x₀ + tA • s_hat` to
`xB = x₀ + tB • s_hat` with `tA ≤ tB` and `‖s_hat‖ = 1`: `xB - xA = (tB - tA) • s_hat`,
`‖xB - xA‖ = tB - tA`, and `‖xB - xA‖ • s_hat = xB - xA`. -/
theorem segment_sub_and_norm_eq {x₀ xA xB s_hat : EuclideanSpace ℝ (Fin 2)} {tA tB : ℝ}
    (hxA : xA = x₀ + tA • s_hat) (hxB : xB = x₀ + tB • s_hat)
    (ht : tA ≤ tB) (hs : ‖s_hat‖ = 1) :
    xB - xA = (tB - tA) • s_hat ∧ ‖xB - xA‖ = tB - tA ∧ ‖xB - xA‖ • s_hat = xB - xA := by
  have hsub : xB - xA = (tB - tA) • s_hat := by rw [hxA, hxB, sub_smul]; abel
  have hnorm : ‖xB - xA‖ = tB - tA := by
    rw [hsub, norm_smul, hs, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr ht)]
  exact ⟨hsub, hnorm, by rw [hnorm, hsub]⟩

/-- Affine segment change of variables from arc length `s ∈ [tA, tB]` to `t ∈ [0, 1]` for a chord
from `xA = x₀ + tA • s_hat` to `xB = x₀ + tB • s_hat` (`tA ≤ tB`, `‖s_hat‖ = 1`). -/
theorem segmentIntegral_arcLength_eq_unitInterval
    {x₀ xA xB s_hat : EuclideanSpace ℝ (Fin 2)} {tA tB : ℝ}
    (hxA : xA = x₀ + tA • s_hat) (hxB : xB = x₀ + tB • s_hat)
    (ht : tA ≤ tB) (hs : ‖s_hat‖ = 1)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    (∫ s in tA..tB, ⟪s_hat, F (x₀ + s • s_hat)⟫_ℝ) =
      ‖xB - xA‖ * ∫ t in (0 : ℝ)..1, ⟪s_hat, F (xA + t • (xB - xA))⟫_ℝ := by
  obtain ⟨hsub, hnorm, -⟩ := segment_sub_and_norm_eq hxA hxB ht hs
  have hpt : ∀ t : ℝ, xA + t • (xB - xA) = x₀ + ((tB - tA) * t + tA) • s_hat := fun t ↦ by
    rw [hsub, hxA, smul_smul, add_assoc, ← add_smul]
    congr 2; ring
  simp_rw [hnorm, hpt]
  have hmul := intervalIntegral.mul_integral_comp_mul_add
    (a := (0 : ℝ)) (b := 1) (f := fun s ↦ ⟪s_hat, F (x₀ + s • s_hat)⟫_ℝ)
    (c := tB - tA) (d := tA)
  have ha : (tB - tA) * 0 + tA = tA := by ring
  have hb : (tB - tA) * 1 + tA = tB := by ring
  rw [ha, hb] at hmul
  exact hmul.symm

/-- Length-absorbed chord integral identity along a ray segment from `xA = x₀ + tA • s_hat` to
`xB = x₀ + tB • s_hat` (`tA ≤ tB`, `‖s_hat‖ = 1`):
`‖xB - xA‖ * ∫ t in 0..1, ⟪s_hat, F (p t)⟫_ℝ = ∫ t in 0..1, ⟪xB - xA, F (p t)⟫_ℝ`. -/
theorem scaledSegmentIntegral_unit_eq_chord
    {x₀ xA xB s_hat : EuclideanSpace ℝ (Fin 2)} {tA tB : ℝ}
    (hxA : xA = x₀ + tA • s_hat) (hxB : xB = x₀ + tB • s_hat)
    (ht : tA ≤ tB) (hs : ‖s_hat‖ = 1)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ‖xB - xA‖ * (∫ t in (0 : ℝ)..1, ⟪s_hat, F (xA + t • (xB - xA))⟫_ℝ) =
      ∫ t in (0 : ℝ)..1, ⟪xB - xA, F (xA + t • (xB - xA))⟫_ℝ := by
  obtain ⟨-, -, hdir⟩ := segment_sub_and_norm_eq hxA hxB ht hs
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← real_inner_smul_left, hdir]

private lemma baryCoords_lineParam (T : Triangle2D) (xA xB : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    T.baryCoords (xA + t • (xB - xA)) =
      T.jacobian⁻¹.mulVec (fun k ↦ (xA - T.v1).ofLp k) +
        t • T.jacobian⁻¹.mulVec (fun k ↦ (xB - xA).ofLp k) := by
  have hdiff : (fun k ↦ ((xA + t • (xB - xA)) - T.v1).ofLp k) =
      (fun k ↦ (xA - T.v1).ofLp k) + t • (fun k ↦ (xB - xA).ofLp k) := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  rw [Triangle2D.baryCoords_def, hdiff, Matrix.mulVec_add, Matrix.mulVec_smul]

/-- Midpoint identity `xA + (1 / 2) • (xB - xA) = (1 / 2) • (xA + xB)`. -/
theorem midpoint_eq_half_add (xA xB : EuclideanSpace ℝ (Fin 2)) :
    xA + (1 / 2 : ℝ) • (xB - xA) = (1 / 2 : ℝ) • (xA + xB) := by
  ext k; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

/-- Exact `[0, 1]` chord integral of a linearly interpolated vector field on `T`:
evaluates `T.linearInterp e1 e2 e3` at the segment midpoint `xA + (1 / 2) • (xB - xA)` with
barycentric weights `(1 - c 0 - c 1, c 0, c 1)`. -/
theorem segmentIntegral_linearInterp_eq (T : Triangle2D)
    (e1 e2 e3 xA xB dir : EuclideanSpace ℝ (Fin 2)) :
    (∫ t in (0 : ℝ)..1, ⟪dir, T.linearInterp e1 e2 e3 (xA + t • (xB - xA))⟫_ℝ) =
      let c := T.baryCoords (xA + (1 / 2 : ℝ) • (xB - xA))
      ⟪dir, (1 - c 0 - c 1) • e1 + c 0 • e2 + c 1 • e3⟫_ℝ := by
  dsimp only
  set a : Fin 2 → ℝ := T.jacobian⁻¹.mulVec fun k ↦ (xA - T.v1).ofLp k
  set b : Fin 2 → ℝ := T.jacobian⁻¹.mulVec fun k ↦ (xB - xA).ofLp k
  have hc0 : T.baryCoords (xA + (1 / 2 : ℝ) • (xB - xA)) 0 = a 0 + (1 / 2 : ℝ) * b 0 := by
    rw [baryCoords_lineParam]; rfl
  have hc1 : T.baryCoords (xA + (1 / 2 : ℝ) • (xB - xA)) 1 = a 1 + (1 / 2 : ℝ) * b 1 := by
    rw [baryCoords_lineParam]; rfl
  have hint_eq : ∀ t : ℝ,
      ⟪dir, T.linearInterp e1 e2 e3 (xA + t • (xB - xA))⟫_ℝ =
        (⟪dir, e1⟫_ℝ + a 0 * ⟪dir, e2 - e1⟫_ℝ + a 1 * ⟪dir, e3 - e1⟫_ℝ) +
          (b 0 * ⟪dir, e2 - e1⟫_ℝ + b 1 * ⟪dir, e3 - e1⟫_ℝ) * t := fun t ↦ by
    have hb0 : T.baryCoords (xA + t • (xB - xA)) 0 = a 0 + t * b 0 := by
      rw [baryCoords_lineParam]; rfl
    have hb1 : T.baryCoords (xA + t • (xB - xA)) 1 = a 1 + t * b 1 := by
      rw [baryCoords_lineParam]; rfl
    rw [Triangle2D.linearInterp_def, hb0, hb1, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]; ring
  simp_rw [hint_eq]
  set C0 : ℝ := ⟪dir, e1⟫_ℝ + a 0 * ⟪dir, e2 - e1⟫_ℝ + a 1 * ⟪dir, e3 - e1⟫_ℝ
  set C1 : ℝ := b 0 * ⟪dir, e2 - e1⟫_ℝ + b 1 * ⟪dir, e3 - e1⟫_ℝ
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ C0) volume 0 1 := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun t : ℝ ↦ C1 * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  have hrhs :
      ⟪dir, (1 - (a 0 + (1 / 2 : ℝ) * b 0) - (a 1 + (1 / 2 : ℝ) * b 1)) • e1 +
        (a 0 + (1 / 2 : ℝ) * b 0) • e2 + (a 1 + (1 / 2 : ℝ) * b 1) • e3⟫_ℝ =
      C0 + C1 * (1 / 2 : ℝ) := by
    simp only [C0, C1, inner_add_right, real_inner_smul_right, inner_sub_right]; ring
  rw [hc0, hc1, hrhs]; simp only [sub_zero, one_smul]; ring

/-- Length-scaled chord line integral of `T.linearInterp e1 e2 e3` in midpoint barycentric form. -/
theorem scaledSegmentIntegral_linearInterp_eq (T : Triangle2D)
    (e1 e2 e3 xA xB dir : EuclideanSpace ℝ (Fin 2)) :
    ‖xB - xA‖ * (∫ t in (0 : ℝ)..1, ⟪dir, T.linearInterp e1 e2 e3 (xA + t • (xB - xA))⟫_ℝ) =
      let c := T.baryCoords (xA + (1 / 2 : ℝ) • (xB - xA))
      ‖xB - xA‖ * ⟪dir, (1 - c 0 - c 1) • e1 + c 0 • e2 + c 1 • e3⟫_ℝ := by
  dsimp only; rw [segmentIntegral_linearInterp_eq]

/-- Splitting of the length-scaled chord integral into the constant `e1` contribution and the
`Triangle2D.fieldMatrix` increment integral. -/
theorem scaledSegmentIntegral_eq_fieldMatrix_split (T : Triangle2D)
    (e1 e2 e3 xA xB dir : EuclideanSpace ℝ (Fin 2)) :
    ‖xB - xA‖ * (∫ t in (0 : ℝ)..1, ⟪dir, T.linearInterp e1 e2 e3 (xA + t • (xB - xA))⟫_ℝ) =
      ‖xB - xA‖ *
        (⟪dir, e1⟫_ℝ + ∫ t in (0 : ℝ)..1,
          ⟪dir, WithLp.toLp 2 ((Triangle2D.fieldMatrix e1 e2 e3).mulVec
            (T.baryCoords (xA + t • (xB - xA))))⟫_ℝ) := by
  set a : Fin 2 → ℝ := T.jacobian⁻¹.mulVec fun k ↦ (xA - T.v1).ofLp k
  set b : Fin 2 → ℝ := T.jacobian⁻¹.mulVec fun k ↦ (xB - xA).ofLp k
  have hlin : ∀ t : ℝ,
      ⟪dir, T.linearInterp e1 e2 e3 (xA + t • (xB - xA))⟫_ℝ =
        ⟪dir, e1⟫_ℝ + ⟪dir, WithLp.toLp 2 ((Triangle2D.fieldMatrix e1 e2 e3).mulVec
          (T.baryCoords (xA + t • (xB - xA))))⟫_ℝ := fun t ↦ by
    rw [Triangle2D.linearInterp_eq_fieldMatrix, inner_add_right]
  have hcont : Continuous fun t : ℝ ↦
      ⟪dir, WithLp.toLp 2 ((Triangle2D.fieldMatrix e1 e2 e3).mulVec
        (T.baryCoords (xA + t • (xB - xA))))⟫_ℝ := by
    have hform : (fun t : ℝ ↦
        ⟪dir, WithLp.toLp 2 ((Triangle2D.fieldMatrix e1 e2 e3).mulVec
          (T.baryCoords (xA + t • (xB - xA))))⟫_ℝ) =
        fun t : ℝ ↦ (a 0 * ⟪dir, e2 - e1⟫_ℝ + a 1 * ⟪dir, e3 - e1⟫_ℝ) +
          (b 0 * ⟪dir, e2 - e1⟫_ℝ + b 1 * ⟪dir, e3 - e1⟫_ℝ) * t := by
      ext t
      have hb0 : T.baryCoords (xA + t • (xB - xA)) 0 = a 0 + t * b 0 := by
        rw [baryCoords_lineParam]; rfl
      have hb1 : T.baryCoords (xA + t • (xB - xA)) 1 = a 1 + t * b 1 := by
        rw [baryCoords_lineParam]; rfl
      rw [PiLp.inner_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Triangle2D.fieldMatrix_apply_zero, Triangle2D.fieldMatrix_apply_one,
        hb0, hb1, PiLp.sub_apply]
      ring
    rw [hform]; exact continuous_const.add (continuous_const.mul continuous_id)
  simp_rw [hlin]
  rw [intervalIntegral.integral_add intervalIntegrable_const (hcont.intervalIntegrable 0 1),
    intervalIntegral.integral_const, sub_zero, one_smul]

/-- Literal midpoint coordinate vector `J⁻¹ ((1 / 2) • (xB - xA) - v₁)` omitting the segment
entry point `xA`. -/
noncomputable def paperLiteralMidpointCoords (T : Triangle2D)
    (xA xB : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  T.jacobian⁻¹.mulVec fun k ↦ ((1 / 2 : ℝ) • (xB - xA) - T.v1).ofLp k
/-- Definitional unfolding of `paperLiteralMidpointCoords`. -/
lemma paperLiteralMidpointCoords_def (T : Triangle2D) (xA xB : EuclideanSpace ℝ (Fin 2)) :
    paperLiteralMidpointCoords T xA xB =
      T.jacobian⁻¹.mulVec fun k ↦ ((1 / 2 : ℝ) • (xB - xA) - T.v1).ofLp k := by rfl

/-- Literal chord integral value formed from `paperLiteralMidpointCoords`. -/
noncomputable def paperLiteralMidpointIntegral (T : Triangle2D)
    (e1 e2 e3 xA xB dir : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let c := paperLiteralMidpointCoords T xA xB
  ‖xB - xA‖ * ⟪dir, (1 - c 0 - c 1) • e1 + c 0 • e2 + c 1 • e3⟫_ℝ
/-- Definitional unfolding of `paperLiteralMidpointIntegral`. -/
lemma paperLiteralMidpointIntegral_def (T : Triangle2D)
    (e1 e2 e3 xA xB dir : EuclideanSpace ℝ (Fin 2)) :
    paperLiteralMidpointIntegral T e1 e2 e3 xA xB dir =
      let c := paperLiteralMidpointCoords T xA xB
      ‖xB - xA‖ * ⟪dir, (1 - c 0 - c 1) • e1 + c 0 • e2 + c 1 • e3⟫_ℝ := by rfl

/-- Counterexample refuting `paperLiteralMidpointIntegral` on the nondegenerate unit right triangle
`((0, 0), (1, 0), (0, 1))` with interior segment from `xA = (1 / 2, 0)` to `xB = (1 / 2, 1 / 2)`:
every chord point has nonnegative barycentric coordinates summing to at most `1`, `‖xB - xA‖ > 0`,
and the exact scaled integral equals `1 / 4` whereas `paperLiteralMidpointIntegral` gives `0`. -/
theorem paperLiteralMidpoint_counterexample :
    let T : Triangle2D :=
      ⟨WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]⟩
    let xA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let xB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let e2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let dir : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    T.IsNondegenerate ∧ (0 < ‖xB - xA‖) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        let d := T.baryCoords (xA + t • (xB - xA))
        0 ≤ d 0 ∧ 0 ≤ d 1 ∧ d 0 + d 1 ≤ 1) ∧
      (‖xB - xA‖ * ∫ t in (0 : ℝ)..1,
          ⟪dir, T.linearInterp e1 e2 e3 (xA + t • (xB - xA))⟫_ℝ) = 1 / 4 ∧
      paperLiteralMidpointIntegral T e1 e2 e3 xA xB dir = 0 ∧
      (‖xB - xA‖ * ∫ t in (0 : ℝ)..1,
          ⟪dir, T.linearInterp e1 e2 e3 (xA + t • (xB - xA))⟫_ℝ) ≠
        paperLiteralMidpointIntegral T e1 e2 e3 xA xB dir := by
  intro T xA xB e1 e2 e3 dir
  have hJ : T.jacobian = 1 := by ext k j; fin_cases k <;> fin_cases j <;> simp [T]
  have hJinv : T.jacobian⁻¹ = 1 := by rw [hJ, inv_one]
  have hnondeg : T.IsNondegenerate := by
    rw [Triangle2D.isNondegenerate_iff, hJ, Matrix.det_one]; exact one_ne_zero
  have hdiff : xB - xA = WithLp.toLp 2 ![0, 1 / 2] := by ext k; fin_cases k <;> simp [xA, xB]
  have hnorm : ‖xB - xA‖ = 1 / 2 := by
    have hsq : ‖xB - xA‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hdiff]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hnorm_pos : 0 < ‖xB - xA‖ := by rw [hnorm]; norm_num
  have hbary_seg : ∀ t : ℝ, T.baryCoords (xA + t • (xB - xA)) = ![1 / 2, t / 2] := fun t ↦ by
    rw [Triangle2D.baryCoords_def, hJinv, Matrix.one_mulVec]
    ext k; fin_cases k
    · simp [T, xA, xB]
    · simp [T, xA, xB]; ring
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let d := T.baryCoords (xA + t • (xB - xA))
      0 ≤ d 0 ∧ 0 ≤ d 1 ∧ d 0 + d 1 ≤ 1 := fun t ht ↦ by
    dsimp only; rw [hbary_seg t]
    refine ⟨by norm_num, ?_, ?_⟩
    · change 0 ≤ t / 2; linarith [ht.1]
    · change (1 / 2 : ℝ) + t / 2 ≤ 1; linarith [ht.2]
  have hdir_e1 : ⟪dir, e1⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [dir, e1]
  have hdir_e2 : ⟪dir, e2⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [dir, e2]
  have hdir_e3 : ⟪dir, e3⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [dir, e3]
  have hexact : ‖xB - xA‖ *
      (∫ t in (0 : ℝ)..1, ⟪dir, T.linearInterp e1 e2 e3 (xA + t • (xB - xA))⟫_ℝ) = 1 / 4 := by
    rw [scaledSegmentIntegral_linearInterp_eq]; dsimp only
    have hmid : T.baryCoords (xA + (1 / 2 : ℝ) • (xB - xA)) = ![1 / 2, 1 / 4] := by
      rw [hbary_seg (1 / 2)]; ext k; fin_cases k <;> norm_num
    rw [hmid, hnorm]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      inner_add_right, real_inner_smul_right, hdir_e1, hdir_e2, hdir_e3]
    norm_num
  have hpaper : paperLiteralMidpointIntegral T e1 e2 e3 xA xB dir = 0 := by
    rw [paperLiteralMidpointIntegral_def]; dsimp only
    have hcp : paperLiteralMidpointCoords T xA xB = ![0, 1 / 4] := by
      rw [paperLiteralMidpointCoords_def, hJinv, Matrix.one_mulVec]
      ext k; fin_cases k
      · simp [T, hdiff]
      · simp [T, hdiff]; norm_num
    rw [hcp, hnorm]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      inner_add_right, real_inner_smul_right, hdir_e1, hdir_e2, hdir_e3]
    norm_num
  refine ⟨hnondeg, hnorm_pos, hmem, hexact, hpaper, ?_⟩
  rw [hexact, hpaper]; norm_num

end SegmentIntegral

end Papers.arxiv_2407_17918
