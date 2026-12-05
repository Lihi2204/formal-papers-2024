module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, "Numerical cubature and
   hyperinterpolation over Spherical Polygons", arXiv:2403.05733,
   https://arxiv.org/abs/2403.05733. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.LinearIsometry
public import Papers.arxiv_2403_05733.EllipticalSector

import PaperLib.NumericalAnalysis.Approximation.SphericalQuadrature.Lebedev
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Section 2 Centroid-Rotation Discrepancy and Sharp Repaired Statements

Formalization of the Section 2 centroid-rotation claim (`sphpoly.tex`, line 160), an explicit
`SO(3)` counterexample on a triangle strictly contained in a spherical cap of polar radius
`arccos (4 / 13) < π / 2`, and sharp repaired rotation theorems placing any spherical triangle
strictly in the open northern hemisphere:

1. **Counterexample witness (`erratumA`, `erratumB`, `erratumC`)**: linearly independent unit
   vectors strictly inside `closedSphericalCap northPole (4 / 13)` containing `northPole` in the
   interior of their spherical triangle, whose normalized centroid `(A + B + C) / ‖A + B + C‖`
   satisfies `⟪erratumA, C_T⟫ < 0`. Consequently, every linear isometry `U` mapping `C_T` to
   `northPole` (and in particular an explicit proper rotation `det U = 1`) maps `erratumA` into
   the open southern hemisphere.
2. **Sharp repaired statements**: rotating `C_T` to `northPole` guarantees the rotated triangle
   lies strictly in the open northern hemisphere whenever `0 < ⟪Vᵢ, C_T⟫` for all three vertices
   (satisfied automatically when pairwise vertex inner products are nonnegative); alternatively,
   rotating the center `p` of any bounding cap `closedSphericalCap p r` (`r > 0`) to `northPole`
   places the entire triangle strictly in the open northern hemisphere.

## Main declarations

* `Papers.arxiv_2403_05733.sphericalCentroid`,
  `Papers.arxiv_2403_05733.erratumA`, `Papers.arxiv_2403_05733.erratumB`,
  `Papers.arxiv_2403_05733.erratumC`,
  `Papers.arxiv_2403_05733.closedSphericalTriangle_erratumABC_subset_closedSphericalCap`,
  `Papers.arxiv_2403_05733.northPole_mem_sphericalTriangle_erratumABC`,
  `Papers.arxiv_2403_05733.forall_isometry_centroid_to_northPole_erratumA_lt_zero`,
  `Papers.arxiv_2403_05733.exists_rotation_centroid_to_northPole_southern_hemisphere`,
  `Papers.arxiv_2403_05733.closedSphericalTriangle_rotate_centroid_subset_openHemisphere`,
  `Papers.arxiv_2403_05733.inner_centroid_pos_of_pairwise_inner_nonneg`,
  `Papers.arxiv_2403_05733.closedSphericalTriangle_rotate_cap_center_subset_openHemisphere`.

## Source correspondence

* `sphpoly.tex` (`Section 2`, line 160): centroid rotation to
  `northPole` and northern-hemisphere containment.

## Formalization Notes

* `sphpoly.tex` (Section 2, line 160): rotating the normalized
  centroid `C_T = (A + B + C) / ‖A + B + C‖` of a spherical triangle `T` contained in a cap of
  polar angle `< π` to `northPole` does not guarantee that the rotated triangle stays in the
  northern hemisphere; see `exists_rotation_centroid_to_northPole_southern_hemisphere` and the
  repaired statements `closedSphericalTriangle_rotate_centroid_subset_openHemisphere` and
  `closedSphericalTriangle_rotate_cap_center_subset_openHemisphere`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure Metric Set Real
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2403_05733

section CentroidRotationErratum

private lemma eq_of_sq_eq_nonneg_rot {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by nlinarith

private lemma apply_two_eq_inner_northPole_rot (x : E3) : x 2 = ⟪x, (northPole : E3)⟫ := by
  rw [northPole_def, PiLp.inner_apply, Fin.sum_univ_three]
  simp

private lemma apply_two_ge_min_rot {a b c x : Metric.sphere (0 : E3) 1}
    (ha : 0 < a.1 2) (hb : 0 < b.1 2) (hc : 0 < c.1 2)
    (hx : x ∈ closedSphericalTriangle a b c) :
    min (a.1 2) (min (b.1 2) (c.1 2)) ≤ x.1 2 ∧ 0 < x.1 2 := by
  rcases mem_closedSphericalTriangle.mp hx with ⟨c₁, c₂, c₃, hc1, hc2, hc3, _, hx_eq⟩
  set v : E3 := c₁ • (a : E3) + c₂ • (b : E3) + c₃ • (c : E3)
  set m : ℝ := min (a.1 2) (min (b.1 2) (c.1 2))
  have hm_pos : 0 < m := lt_min ha (lt_min hb hc)
  have hvn_pos : 0 < ‖v‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have h1 : ‖(x : E3)‖ = 1 := norm_eq_of_mem_sphere x
    rw [hx_eq] at h1
    change ‖‖v‖⁻¹ • v‖ = 1 at h1
    rw [h0, norm_zero, inv_zero, zero_smul, norm_zero] at h1
    norm_num at h1
  have hv_le : ‖v‖ ≤ c₁ + c₂ + c₃ := by
    calc ‖v‖ ≤ ‖c₁ • (a : E3) + c₂ • (b : E3)‖ + ‖c₃ • (c : E3)‖ := norm_add_le _ _
      _ ≤ (‖c₁ • (a : E3)‖ + ‖c₂ • (b : E3)‖) + ‖c₃ • (c : E3)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = c₁ + c₂ + c₃ := by
          simp only [norm_smul, Real.norm_of_nonneg hc1, Real.norm_of_nonneg hc2,
            Real.norm_of_nonneg hc3, norm_eq_of_mem_sphere a, norm_eq_of_mem_sphere b,
            norm_eq_of_mem_sphere c, mul_one]
  have hv2 : m * (c₁ + c₂ + c₃) ≤ v 2 := by
    have hma : m ≤ a.1 2 := min_le_left _ _
    have hmb : m ≤ b.1 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hmc : m ≤ c.1 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hv_coord : v 2 = c₁ * a.1 2 + c₂ * b.1 2 + c₃ * c.1 2 := by simp [v]
    rw [hv_coord]
    nlinarith
  have hx2 : m ≤ x.1 2 := by
    rw [hx_eq]
    change m ≤ ‖v‖⁻¹ * v 2
    rw [← div_eq_inv_mul, le_div_iff₀ hvn_pos]
    calc m * ‖v‖ ≤ m * (c₁ + c₂ + c₃) := mul_le_mul_of_nonneg_left hv_le hm_pos.le
      _ ≤ v 2 := hv2
  exact ⟨hx2, lt_of_lt_of_le hm_pos hx2⟩

private lemma inner_toLp3_rot (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    ⟪(WithLp.toLp 2 ![a₁, a₂, a₃] : E3), (WithLp.toLp 2 ![b₁, b₂, b₃] : E3)⟫ =
      a₁ * b₁ + a₂ * b₂ + a₃ * b₃ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm, add_assoc]

/-- Normalized spherical centroid `C_T = (a + b + c) / ‖a + b + c‖` of three unit vectors on `S²`
whose ambient sum is nonzero. -/
def sphericalCentroid (a b c : Metric.sphere (0 : E3) 1)
    (hsum : (a : E3) + (b : E3) + (c : E3) ≠ 0) : Metric.sphere (0 : E3) 1 :=
  ⟨‖(a : E3) + (b : E3) + (c : E3)‖⁻¹ • ((a : E3) + (b : E3) + (c : E3)), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hsum)]⟩

/-- Definitional unfolding of `sphericalCentroid`. -/
theorem sphericalCentroid_def (a b c : Metric.sphere (0 : E3) 1)
    (hsum : (a : E3) + (b : E3) + (c : E3) ≠ 0) :
    (sphericalCentroid a b c hsum : E3) =
      ‖(a : E3) + (b : E3) + (c : E3)‖⁻¹ • ((a : E3) + (b : E3) + (c : E3)) := rfl

/-- First counterexample vertex `(12 / 13, 0, 5 / 13)` on `S²`. -/
def erratumA : Metric.sphere (0 : E3) 1 :=
  ⟨WithLp.toLp 2 ![12 / 13, 0, 5 / 13], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![12 / 13, 0, 5 / 13] : E3)‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![12 / 13, 0, 5 / 13] : E3)]⟩

/-- Second counterexample vertex `(-12 / 13, 3 / 13, 4 / 13)` on `S²`. -/
def erratumB : Metric.sphere (0 : E3) 1 :=
  ⟨WithLp.toLp 2 ![-12 / 13, 3 / 13, 4 / 13], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![-12 / 13, 3 / 13, 4 / 13] : E3)‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-12 / 13, 3 / 13, 4 / 13] : E3)]⟩

/-- Third counterexample vertex `(-12 / 13, -3 / 13, 4 / 13)` on `S²`. -/
def erratumC : Metric.sphere (0 : E3) 1 :=
  ⟨WithLp.toLp 2 ![-12 / 13, -3 / 13, 4 / 13], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![-12 / 13, -3 / 13, 4 / 13] : E3)‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-12 / 13, -3 / 13, 4 / 13] : E3)]⟩

/-- Coordinate formula for `erratumA`. -/
theorem erratumA_def : (erratumA : E3) = WithLp.toLp 2 ![12 / 13, 0, 5 / 13] := rfl

/-- Coordinate formula for `erratumB`. -/
theorem erratumB_def : (erratumB : E3) = WithLp.toLp 2 ![-12 / 13, 3 / 13, 4 / 13] := rfl

/-- Coordinate formula for `erratumC`. -/
theorem erratumC_def : (erratumC : E3) = WithLp.toLp 2 ![-12 / 13, -3 / 13, 4 / 13] := rfl

/-- The three counterexample vertices `erratumA`, `erratumB`, `erratumC` are linearly
independent in `E3`. -/
theorem linearIndependent_erratumABC :
    LinearIndependent ℝ ![(erratumA : E3), (erratumB : E3), (erratumC : E3)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : g 0 * (12 / 13 : ℝ) + g 1 * (-12 / 13 : ℝ) + g 2 * (-12 / 13 : ℝ) = 0 := by
    simpa [erratumA_def, erratumB_def, erratumC_def, Fin.sum_univ_three, add_assoc] using
      congrArg (fun v : E3 ↦ v 0) hg
  have h1 : g 1 * (3 / 13 : ℝ) + g 2 * (-3 / 13 : ℝ) = 0 := by
    simpa [erratumA_def, erratumB_def, erratumC_def, Fin.sum_univ_three, add_assoc] using
      congrArg (fun v : E3 ↦ v 1) hg
  have h2 : g 0 * (5 / 13 : ℝ) + g 1 * (4 / 13 : ℝ) + g 2 * (4 / 13 : ℝ) = 0 := by
    simpa [erratumA_def, erratumB_def, erratumC_def, Fin.sum_univ_three, add_assoc] using
      congrArg (fun v : E3 ↦ v 2) hg
  intro i
  fin_cases i <;> dsimp <;> linarith

/-- The counterexample triangle `closedSphericalTriangle erratumA erratumB erratumC` lies inside
the closed northern-hemisphere spherical cap `closedSphericalCap northPole (4 / 13)` (polar radius
`arccos (4 / 13) < π / 2`, full angular diameter `< π`). -/
theorem closedSphericalTriangle_erratumABC_subset_closedSphericalCap :
    closedSphericalTriangle erratumA erratumB erratumC ⊆
      closedSphericalCap (northPole : E3) (4 / 13) := by
  intro x hx
  have ha : (0 : ℝ) < (erratumA : E3) 2 := by rw [erratumA_def]; norm_num
  have hb : (0 : ℝ) < (erratumB : E3) 2 := by rw [erratumB_def]; norm_num
  have hc : (0 : ℝ) < (erratumC : E3) 2 := by rw [erratumC_def]; norm_num
  have hge := (apply_two_ge_min_rot ha hb hc hx).1
  have hmin :
      min ((erratumA : E3) 2) (min ((erratumB : E3) 2) ((erratumC : E3) 2)) = (4 / 13 : ℝ) := by
    rw [erratumA_def, erratumB_def, erratumC_def]
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  rw [Metric.mem_closedSphericalCap, ← apply_two_eq_inner_northPole_rot]
  linarith

/-- `northPole` lies strictly inside
`InnerProductGeometry.sphericalTriangle erratumA erratumB erratumC`. -/
theorem northPole_mem_sphericalTriangle_erratumABC :
    northPole ∈ InnerProductGeometry.sphericalTriangle erratumA erratumB erratumC := by
  rw [sphericalTriangle_eq_posCone linearIndependent_erratumABC, mem_ofPred_eq]
  refine ⟨2, 1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  have hcomb :
      (2 : ℝ) • (erratumA : E3) + (1 : ℝ) • (erratumB : E3) + (1 : ℝ) • (erratumC : E3) =
        (18 / 13 : ℝ) • (northPole : E3) := by
    ext i
    fin_cases i <;> simp [erratumA_def, erratumB_def, erratumC_def, northPole_def] <;> norm_num
  rw [hcomb, norm_smul, Real.norm_of_nonneg (by norm_num), norm_eq_of_mem_sphere northPole, mul_one,
    smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- The ambient vertex sum `erratumA + erratumB + erratumC` equals `(-12/13, 0, 1) ≠ 0`. -/
theorem erratumABC_sum_ne_zero :
    (erratumA : E3) + (erratumB : E3) + (erratumC : E3) ≠ 0 := by
  intro h0
  have h2 := congrArg (fun v : E3 ↦ v 2) h0
  simp [erratumA_def, erratumB_def, erratumC_def] at h2
  norm_num at h2

/-- The inner product of `erratumA` with the normalized centroid of
`erratumA, erratumB, erratumC` is strictly negative. -/
theorem inner_erratumA_sphericalCentroid_lt_zero :
    ⟪(erratumA : E3), (sphericalCentroid erratumA erratumB erratumC erratumABC_sum_ne_zero : E3)⟫ <
      0 := by
  let s : E3 := (erratumA : E3) + (erratumB : E3) + (erratumC : E3)
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr erratumABC_sum_ne_zero
  have hs_eq : s = WithLp.toLp 2 ![-12 / 13, 0, 1] := by
    ext i
    fin_cases i <;> simp [s, erratumA_def, erratumB_def, erratumC_def] <;> norm_num
  have hin : ⟪(erratumA : E3), s⟫ = -79 / 169 := by
    rw [erratumA_def, hs_eq, inner_toLp3_rot]
    norm_num
  rw [sphericalCentroid_def, real_inner_smul_right]
  change ‖s‖⁻¹ * ⟪(erratumA : E3), s⟫ < 0
  rw [hin]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hs_pos) (by norm_num)

/-- **Universal form of the line-160 discrepancy**: for *every* linear isometry equivalence
`U : E3 ≃ₗᵢ[ℝ] E3` mapping the normalized centroid of `erratumA, erratumB, erratumC` to
`northPole`, the third coordinate of `U erratumA` is strictly negative (so the rotated triangle
crosses into the open southern hemisphere). -/
theorem forall_isometry_centroid_to_northPole_erratumA_lt_zero (U : E3 ≃ₗᵢ[ℝ] E3)
    (hU : U (sphericalCentroid erratumA erratumB erratumC erratumABC_sum_ne_zero : E3) =
      (northPole : E3)) :
    (U (erratumA : E3)) 2 < 0 := by
  rw [apply_two_eq_inner_northPole_rot, ← hU, LinearIsometryEquiv.inner_map_map]
  exact inner_erratumA_sphericalCentroid_lt_zero

/-- **Explicit `SO(3)` counterexample to `sphpoly.tex` line 160**: there exists a proper rotation
`U : E3 ≃ₗᵢ[ℝ] E3` (`LinearMap.det U.toLinearMap = 1`) mapping the normalized centroid of the
strictly northern-hemisphere triangle `(erratumA, erratumB, erratumC)` (which lies inside
`closedSphericalCap northPole (4/13)` and contains `northPole` in its interior) to `northPole`,
yet sending `erratumA` strictly into the open southern hemisphere (`(U erratumA) 2 < 0`). -/
theorem exists_rotation_centroid_to_northPole_southern_hemisphere :
    ∃ U : E3 ≃ₗᵢ[ℝ] E3,
      LinearMap.det (U : E3 →ₗ[ℝ] E3) = 1 ∧
      U (sphericalCentroid erratumA erratumB erratumC erratumABC_sum_ne_zero : E3) =
        (northPole : E3) ∧
      (U (erratumA : E3)) 2 < 0 := by
  let s : E3 := (erratumA : E3) + (erratumB : E3) + (erratumC : E3)
  let r : ℝ := ‖s‖
  have hs_eq : s = WithLp.toLp 2 ![-12 / 13, 0, 1] := by
    ext i
    fin_cases i <;> simp [s, erratumA_def, erratumB_def, erratumC_def] <;> norm_num
  have hr_pos : 0 < r := norm_pos_iff.mpr erratumABC_sum_ne_zero
  have hr_sq : r ^ 2 = 313 / 169 := by
    dsimp [r]
    rw [hs_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num
  let c : ℝ := 1 / r
  let d : ℝ := (-12 / 13) / r
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    dsimp [c, d]
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
    linarith [hr_sq]
  let fLin : E3 →ₗ[ℝ] E3 :=
    { toFun := fun v ↦ WithLp.toLp 2 ![c * v 0 - d * v 2, v 1, d * v 0 + c * v 2]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun k v ↦ by
        ext i; fin_cases i <;> simp <;> ring }
  have hnorm : ∀ v : E3, ‖fLin v‖ = ‖v‖ := fun v ↦ by
    refine eq_of_sq_eq_nonneg_rot (norm_nonneg _) (norm_nonneg _) ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (c * v 0 - d * v 2) ^ 2 + v 1 ^ 2 + (d * v 0 + c * v 2) ^ 2 =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
    calc (c * v 0 - d * v 2) ^ 2 + v 1 ^ 2 + (d * v 0 + c * v 2) ^ 2
        = (c ^ 2 + d ^ 2) * v 0 ^ 2 + v 1 ^ 2 + (c ^ 2 + d ^ 2) * v 2 ^ 2 := by ring
      _ = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by rw [hcd, one_mul, one_mul]
  let fIso : E3 →ₗᵢ[ℝ] E3 := ⟨fLin, hnorm⟩
  let gLin : E3 →ₗ[ℝ] E3 :=
    { toFun := fun v ↦ WithLp.toLp 2 ![c * v 0 + d * v 2, v 1, -d * v 0 + c * v 2]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun k v ↦ by ext i; fin_cases i <;> simp <;> ring }
  let U : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.ofLinearIsometry fIso gLin
    (by
      ext v i
      simp only [LinearMap.coe_comp, LinearIsometry.coe_toLinearMap, Function.comp_apply,
        LinearMap.id_coe, id_eq]
      match i with
      | 0 =>
        change c * (c * v 0 + d * v 2) - d * (-d * v 0 + c * v 2) = v 0
        calc c * (c * v 0 + d * v 2) - d * (-d * v 0 + c * v 2) =
              (c ^ 2 + d ^ 2) * v 0 := by ring
          _ = v 0 := by rw [hcd, one_mul]
      | 1 => rfl
      | 2 =>
        change d * (c * v 0 + d * v 2) + c * (-d * v 0 + c * v 2) = v 2
        calc d * (c * v 0 + d * v 2) + c * (-d * v 0 + c * v 2) =
              (c ^ 2 + d ^ 2) * v 2 := by ring
          _ = v 2 := by rw [hcd, one_mul])
    (by
      ext v i
      simp only [LinearMap.coe_comp, LinearIsometry.coe_toLinearMap, Function.comp_apply,
        LinearMap.id_coe, id_eq]
      match i with
      | 0 =>
        change c * (c * v 0 - d * v 2) + d * (d * v 0 + c * v 2) = v 0
        calc c * (c * v 0 - d * v 2) + d * (d * v 0 + c * v 2) =
              (c ^ 2 + d ^ 2) * v 0 := by ring
          _ = v 0 := by rw [hcd, one_mul]
      | 1 => rfl
      | 2 =>
        change -d * (c * v 0 - d * v 2) + c * (d * v 0 + c * v 2) = v 2
        calc -d * (c * v 0 - d * v 2) + c * (d * v 0 + c * v 2) =
              (c ^ 2 + d ^ 2) * v 2 := by ring
          _ = v 2 := by rw [hcd, one_mul])
  have hc_eq : (WithLp.toLp 2 ![d, 0, c] : E3) =
      (sphericalCentroid erratumA erratumB erratumC erratumABC_sum_ne_zero : E3) := by
    rw [sphericalCentroid_def]
    change WithLp.toLp 2 ![d, 0, c] = r⁻¹ • s
    rw [hs_eq]
    ext i
    fin_cases i <;> simp [d, c, div_eq_inv_mul]
  have hUc : U (sphericalCentroid erratumA erratumB erratumC erratumABC_sum_ne_zero : E3) =
      (northPole : E3) := by
    rw [← hc_eq]
    have hU_eq : U (WithLp.toLp 2 ![d, 0, c]) = fLin (WithLp.toLp 2 ![d, 0, c]) := rfl
    rw [hU_eq]
    ext i
    fin_cases i <;> simp [fLin, northPole_def]
    · ring
    · linarith [hcd]
  have hdet : LinearMap.det (U : E3 →ₗ[ℝ] E3) = 1 := by
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b (U : E3 →ₗ[ℝ] E3), Matrix.det_fin_three]
    have hM00 : LinearMap.toMatrix b b (U : E3 →ₗ[ℝ] E3) 0 0 = c := by
      simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, U, fIso, fLin]
    have hM01 : LinearMap.toMatrix b b (U : E3 →ₗ[ℝ] E3) 0 1 = 0 := by
      simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, U, fIso, fLin]
    have hM02 : LinearMap.toMatrix b b (U : E3 →ₗ[ℝ] E3) 0 2 = -d := by
      simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, U, fIso, fLin]
    have hM10 : LinearMap.toMatrix b b (U : E3 →ₗ[ℝ] E3) 1 0 = 0 := by
      simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, U, fIso, fLin]
    have hM11 : LinearMap.toMatrix b b (U : E3 →ₗ[ℝ] E3) 1 1 = 1 := by
      simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, U, fIso, fLin]
    have hM12 : LinearMap.toMatrix b b (U : E3 →ₗ[ℝ] E3) 1 2 = 0 := by
      simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, U, fIso, fLin]
    have hM20 : LinearMap.toMatrix b b (U : E3 →ₗ[ℝ] E3) 2 0 = d := by
      simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, U, fIso, fLin]
    have hM21 : LinearMap.toMatrix b b (U : E3 →ₗ[ℝ] E3) 2 1 = 0 := by
      simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, U, fIso, fLin]
    have hM22 : LinearMap.toMatrix b b (U : E3 →ₗ[ℝ] E3) 2 2 = c := by
      simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, U, fIso, fLin]
    rw [hM00, hM01, hM02, hM10, hM11, hM12, hM20, hM21, hM22]
    linarith [hcd]
  exact ⟨U, hdet, hUc, forall_isometry_centroid_to_northPole_erratumA_lt_zero U hUc⟩

/-- **Repaired centroid-rotation theorem (`sphpoly.tex` line 160, sharp condition)**:
if a spherical triangle `(a, b, c)` satisfies `0 < ⟪a.1, C_T.1⟫`, `0 < ⟪b.1, C_T.1⟫`, and
`0 < ⟪c.1, C_T.1⟫` (for instance, when all pairwise vertex inner products are nonnegative), then
rotating its normalized centroid `C_T` to `northPole` places `U • a`, `U • b`, `U • c` and the
entire rotated triangle `closedSphericalTriangle (U • a) (U • b) (U • c)` strictly in the open
northern hemisphere, with `northPole ∈ sphericalTriangle (U • a) (U • b) (U • c)` when
`LinearIndependent ℝ ![a.1, b.1, c.1]`. -/
theorem closedSphericalTriangle_rotate_centroid_subset_openHemisphere
    {a b c : Metric.sphere (0 : E3) 1} (hsum : (a : E3) + (b : E3) + (c : E3) ≠ 0)
    (ha : 0 < ⟪(a : E3), (sphericalCentroid a b c hsum : E3)⟫)
    (hb : 0 < ⟪(b : E3), (sphericalCentroid a b c hsum : E3)⟫)
    (hc : 0 < ⟪(c : E3), (sphericalCentroid a b c hsum : E3)⟫)
    (U : E3 ≃ₗᵢ[ℝ] E3)
    (hU : U (sphericalCentroid a b c hsum : E3) = (northPole : E3)) :
    (∀ x ∈ closedSphericalTriangle (U • a) (U • b) (U • c), 0 < x.1 2) ∧
      (LinearIndependent ℝ ![a.1, b.1, c.1] →
        northPole ∈ InnerProductGeometry.sphericalTriangle (U • a) (U • b) (U • c)) := by
  have ha2 : 0 < ((U • a : Metric.sphere (0 : E3) 1) : E3) 2 := by
    rw [LinearIsometryEquiv.coe_smul_unitSphere, apply_two_eq_inner_northPole_rot, ← hU,
      LinearIsometryEquiv.inner_map_map]
    exact ha
  have hb2 : 0 < ((U • b : Metric.sphere (0 : E3) 1) : E3) 2 := by
    rw [LinearIsometryEquiv.coe_smul_unitSphere, apply_two_eq_inner_northPole_rot, ← hU,
      LinearIsometryEquiv.inner_map_map]
    exact hb
  have hc2 : 0 < ((U • c : Metric.sphere (0 : E3) 1) : E3) 2 := by
    rw [LinearIsometryEquiv.coe_smul_unitSphere, apply_two_eq_inner_northPole_rot, ← hU,
      LinearIsometryEquiv.inner_map_map]
    exact hc
  refine ⟨fun x hx ↦ (apply_two_ge_min_rot ha2 hb2 hc2 hx).2,
    fun hli ↦ ?_⟩
  have hliU : LinearIndependent ℝ
      ![((U • a : Metric.sphere (0 : E3) 1) : E3),
        ((U • b : Metric.sphere (0 : E3) 1) : E3),
        ((U • c : Metric.sphere (0 : E3) 1) : E3)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : U (∑ i : Fin 3, g i • ![a.1, b.1, c.1] i) = 0 := by
      rw [_root_.map_sum]
      simp_rw [map_smul]
      simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        LinearIsometryEquiv.coe_smul_unitSphere] using hg
    exact Fintype.linearIndependent_iff.mp hli g (U.injective (by simpa using hg0))
  rw [sphericalTriangle_eq_posCone hliU, mem_ofPred_eq]
  have hs_pos : 0 < ‖(a : E3) + (b : E3) + (c : E3)‖ := norm_pos_iff.mpr hsum
  refine ⟨‖(a : E3) + (b : E3) + (c : E3)‖⁻¹, ‖(a : E3) + (b : E3) + (c : E3)‖⁻¹,
    ‖(a : E3) + (b : E3) + (c : E3)‖⁻¹, inv_pos.mpr hs_pos, inv_pos.mpr hs_pos,
    inv_pos.mpr hs_pos, ?_⟩
  have hcomb :
      ‖(a : E3) + (b : E3) + (c : E3)‖⁻¹ • ((U • a : Metric.sphere (0 : E3) 1) : E3) +
        ‖(a : E3) + (b : E3) + (c : E3)‖⁻¹ • ((U • b : Metric.sphere (0 : E3) 1) : E3) +
        ‖(a : E3) + (b : E3) + (c : E3)‖⁻¹ • ((U • c : Metric.sphere (0 : E3) 1) : E3) =
      (northPole : E3) := by
    rw [← hU, sphericalCentroid_def]
    simp only [LinearIsometryEquiv.coe_smul_unitSphere, map_add, map_smul]
    module
  rw [hcomb, norm_eq_of_mem_sphere northPole, inv_one, one_smul]

/-- Sufficient geometric condition for the repaired centroid-rotation hypothesis: when all three
pairwise vertex inner products are nonnegative (e.g. cap polar radius `≤ π / 4`), every vertex
has strictly positive inner product with `sphericalCentroid a b c`. -/
theorem inner_centroid_pos_of_pairwise_inner_nonneg {a b c : Metric.sphere (0 : E3) 1}
    (hab : 0 ≤ ⟪(a : E3), (b : E3)⟫) (hbc : 0 ≤ ⟪(b : E3), (c : E3)⟫)
    (hca : 0 ≤ ⟪(c : E3), (a : E3)⟫)
    (hsum : (a : E3) + (b : E3) + (c : E3) ≠ 0) :
    0 < ⟪(a : E3), (sphericalCentroid a b c hsum : E3)⟫ ∧
      0 < ⟪(b : E3), (sphericalCentroid a b c hsum : E3)⟫ ∧
      0 < ⟪(c : E3), (sphericalCentroid a b c hsum : E3)⟫ := by
  have hs_pos : 0 < ‖(a : E3) + (b : E3) + (c : E3)‖ := norm_pos_iff.mpr hsum
  have ha2 : ⟪(a : E3), (a : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere a, one_pow]
  have hb2 : ⟪(b : E3), (b : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere b, one_pow]
  have hc2 : ⟪(c : E3), (c : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere c, one_pow]
  have h1 : 0 < ⟪(a : E3), (a : E3) + (b : E3) + (c : E3)⟫ := by
    rw [inner_add_right, inner_add_right, ha2]
    linarith [real_inner_comm (a : E3) (c : E3)]
  have h2 : 0 < ⟪(b : E3), (a : E3) + (b : E3) + (c : E3)⟫ := by
    rw [inner_add_right, inner_add_right, hb2]
    linarith [real_inner_comm (a : E3) (b : E3)]
  have h3 : 0 < ⟪(c : E3), (a : E3) + (b : E3) + (c : E3)⟫ := by
    rw [inner_add_right, inner_add_right, hc2]
    linarith [real_inner_comm (b : E3) (c : E3)]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [sphericalCentroid_def, real_inner_smul_right]
    exact mul_pos (inv_pos.mpr hs_pos) (by assumption)

/-- **Repaired cap-center rotation theorem (`sphpoly.tex` line 160)**:
for any triangle `(a, b, c)` contained in a closed spherical cap `closedSphericalCap p.1 r` with
`0 < r` (polar radius `< π / 2`), there exists a linear isometry equivalence `U : E3 ≃ₗᵢ[ℝ] E3`
sending the cap pole `p` to `northPole`, and for every such `U`, the rotated triangle
`closedSphericalTriangle (U • a) (U • b) (U • c)` lies in `closedSphericalCap northPole r` and
strictly in the open northern hemisphere (`∀ x ∈ △, 0 < x.1 2`). -/
theorem closedSphericalTriangle_rotate_cap_center_subset_openHemisphere
    {p a b c : Metric.sphere (0 : E3) 1} {r : ℝ} (hr : 0 < r)
    (ha : a ∈ closedSphericalCap (p : E3) r) (hb : b ∈ closedSphericalCap (p : E3) r)
    (hc : c ∈ closedSphericalCap (p : E3) r) :
    (∃ U : E3 ≃ₗᵢ[ℝ] E3, U (p : E3) = (northPole : E3)) ∧
      (∀ U : E3 ≃ₗᵢ[ℝ] E3, U (p : E3) = (northPole : E3) →
        closedSphericalTriangle (U • a) (U • b) (U • c) ⊆
          closedSphericalCap (northPole : E3) r ∧
          (∀ x ∈ closedSphericalTriangle (U • a) (U • b) (U • c), 0 < x.1 2)) := by
  refine ⟨LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq p.2 northPole.2,
    fun U hU ↦ ?_⟩
  have ha2 : 0 < ((U • a : Metric.sphere (0 : E3) 1) : E3) 2 := by
    rw [LinearIsometryEquiv.coe_smul_unitSphere, apply_two_eq_inner_northPole_rot, ← hU,
      LinearIsometryEquiv.inner_map_map]
    exact hr.trans_le (Metric.mem_closedSphericalCap.mp ha)
  have hb2 : 0 < ((U • b : Metric.sphere (0 : E3) 1) : E3) 2 := by
    rw [LinearIsometryEquiv.coe_smul_unitSphere, apply_two_eq_inner_northPole_rot, ← hU,
      LinearIsometryEquiv.inner_map_map]
    exact hr.trans_le (Metric.mem_closedSphericalCap.mp hb)
  have hc2 : 0 < ((U • c : Metric.sphere (0 : E3) 1) : E3) 2 := by
    rw [LinearIsometryEquiv.coe_smul_unitSphere, apply_two_eq_inner_northPole_rot, ← hU,
      LinearIsometryEquiv.inner_map_map]
    exact hr.trans_le (Metric.mem_closedSphericalCap.mp hc)
  have har : r ≤ ((U • a : Metric.sphere (0 : E3) 1) : E3) 2 := by
    rw [LinearIsometryEquiv.coe_smul_unitSphere, apply_two_eq_inner_northPole_rot, ← hU,
      LinearIsometryEquiv.inner_map_map]
    exact Metric.mem_closedSphericalCap.mp ha
  have hbr : r ≤ ((U • b : Metric.sphere (0 : E3) 1) : E3) 2 := by
    rw [LinearIsometryEquiv.coe_smul_unitSphere, apply_two_eq_inner_northPole_rot, ← hU,
      LinearIsometryEquiv.inner_map_map]
    exact Metric.mem_closedSphericalCap.mp hb
  have hcr : r ≤ ((U • c : Metric.sphere (0 : E3) 1) : E3) 2 := by
    rw [LinearIsometryEquiv.coe_smul_unitSphere, apply_two_eq_inner_northPole_rot, ← hU,
      LinearIsometryEquiv.inner_map_map]
    exact Metric.mem_closedSphericalCap.mp hc
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ (apply_two_ge_min_rot ha2 hb2 hc2 hx).2⟩
  have hge := (apply_two_ge_min_rot ha2 hb2 hc2 hx).1
  rw [Metric.mem_closedSphericalCap, ← apply_two_eq_inner_northPole_rot]
  exact le_trans (le_min har (le_min hbr hcr)) hge

end CentroidRotationErratum

end Papers.arxiv_2403_05733

end
