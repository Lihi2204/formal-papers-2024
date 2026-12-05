module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joscha Prochno, Carsten Schütt, Mathias
   Sonnleitner, Elisabeth M. Werner, "Random approximation of convex bodies in Hausdorff
   metric", arXiv:2404.02870v1, https://arxiv.org/abs/2404.02870v1, DOI:
   https://doi.org/10.1007/s00208-025-03186-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Regular.Basic
public import PaperLib.Geometry.RandomPolytope.HausdorffAttainment
public import Mathlib.Geometry.Euclidean.Volume.Measure

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Planar Polygon Vertex Angles, Boundary Perimeter Measure, and Wedge Localization

Deterministic geometric infrastructure for random boundary approximation of convex planar polygons
(`2024-04-03_convex-app-hausdorff.tex`), connecting strictly
positively convex polygons (`Polygon.IsStrictlyPosConvex`) with planar wedge ball-tangent calculus:
* **Vertex unit directions and interior angles**: `outUnitVec`, `prevUnitVec`,
  `vertexAngle ∈ (0, π)`, and regular `M`-gon value `π * (1 - 2 / M)` (`≥ π / 2` for `4 ≤ M`).
* **Boundary 1D Hausdorff measure and half-edges**: `μHE[1] (frontier (poly.hull ℝ))` equals
  `ENNReal.ofReal poly.perimeter`, vertex-set nullity, and disjointness of `outHalfEdge` and
  `prevHalfEdge`.
* **Wedge intercept, vertex attainment, altitude, and cone tangents**: a.e. equality of
  `paperWedgeIntercept` and `Metric.wedgeIntercept`, vertex attainment, altitude, and cone tangents.
* **Deterministic vertex-wedge localization**: existence of `δ₀ > 0` reducing
  `ρ < infDist (poly i) (convexHull ℝ S)` to the local wedge inequalities at vertex `i`.

## Main declarations

* `Papers.arxiv_2404_02870.outUnitVec`, `Papers.arxiv_2404_02870.prevUnitVec`,
  `Papers.arxiv_2404_02870.vertexAngle`, `Papers.arxiv_2404_02870.vertexAngle_mem_Ioo`,
  `Papers.arxiv_2404_02870.vertexAngle_regular`,
  `Papers.arxiv_2404_02870.vertexAngle_of_isRegular`.
* `Papers.arxiv_2404_02870.outHalfEdge`, `Papers.arxiv_2404_02870.prevHalfEdge`,
  `Papers.arxiv_2404_02870.euclideanHausdorffMeasure_frontier_hull_eq_perimeter`,
  `Papers.arxiv_2404_02870.disjoint_outHalfEdge_prevHalfEdge`.
* `Papers.arxiv_2404_02870.paperWedgeIntercept`,
  `Papers.arxiv_2404_02870.paperWedgeIntercept_ae_eq_wedgeIntercept`,
  `Papers.arxiv_2404_02870.hausdorffDist_polytope_eq_sup_vertices`,
  `Papers.arxiv_2404_02870.hausdorffDist_hull_eq_sup_vertices`,
  `Papers.arxiv_2404_02870.hausdorffDist_hull_le_iff`,
  `Papers.arxiv_2404_02870.triangle_altitude_eq`,
  `Papers.arxiv_2404_02870.triangle_segment_altitude_eq`,
  `Papers.arxiv_2404_02870.not_exists_tangent_intercept_obtuse_at_r`,
  `Papers.arxiv_2404_02870.cone_tangent_intercept_iff`,
  `Papers.arxiv_2404_02870.existsUnique_cone_tangent_intercept`.
* `Papers.arxiv_2404_02870.minOutDist`, `Papers.arxiv_2404_02870.minPrevDist`,
  `Papers.arxiv_2404_02870.exists_localization_radius`.

## Source correspondence

Source paper: `2024-04-03_convex-app-hausdorff.tex`:
* Theorem 1 (definitions of $\ell_\alpha$ and $h(y, \alpha)$) and Corollary 4: `outUnitVec`,
  `prevUnitVec`, `vertexAngle`, `vertexAngle_mem_Ioo`, `vertexAngle_regular`,
  `pi_div_two_le_vertexAngle_regular`, `vertexAngle_of_isRegular`,
  `euclideanHausdorffMeasure_frontier_hull_eq_perimeter`, `paperWedgeIntercept`,
  `paperWedgeIntercept_ae_eq_wedgeIntercept`.
* Lemma 5 and Lemma 6: `hausdorffDist_polytope_eq_sup_vertices`,
  `hausdorffDist_hull_eq_sup_vertices`, `hausdorffDist_hull_le_iff`, `triangle_altitude_eq`,
  `triangle_segment_altitude_eq`.
* Lemma 7 and Theorem 1: `not_exists_tangent_intercept_obtuse_at_r`,
  `cone_tangent_intercept_iff`, `existsUnique_cone_tangent_intercept`, `outHalfEdge`,
  `prevHalfEdge`, `minOutDist`, `minPrevDist`, `exists_localization_radius`.
-/

@[expose] public section

open MeasureTheory Module Set
open scoped ENNReal RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2404_02870
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Vertex unit edge directions and interior angle -/
section VertexAngles
variable {M : ℕ} {o : Orientation ℝ E₂ (Fin 2)} {poly : Polygon E₂ M}

/-- Outgoing unit edge direction `‖poly.edgeVec i‖⁻¹ • poly.edgeVec i` from vertex `i`. -/
noncomputable def outUnitVec (poly : Polygon E₂ M) (i : Fin M) : E₂ :=
  ‖poly.edgeVec i‖⁻¹ • poly.edgeVec i
/-- Definitional unfolding of `outUnitVec`. -/
theorem outUnitVec_def (poly : Polygon E₂ M) (i : Fin M) :
    outUnitVec poly i = ‖poly.edgeVec i‖⁻¹ • poly.edgeVec i := rfl
/-- Incoming unit edge direction from vertex `i` toward `poly ((finRotate M).symm i)`. -/
noncomputable def prevUnitVec (poly : Polygon E₂ M) (i : Fin M) : E₂ :=
  ‖poly ((finRotate M).symm i) -ᵥ poly i‖⁻¹ • (poly ((finRotate M).symm i) -ᵥ poly i)
/-- Definitional unfolding of `prevUnitVec`. -/
theorem prevUnitVec_def (poly : Polygon E₂ M) (i : Fin M) : prevUnitVec poly i =
    ‖poly ((finRotate M).symm i) -ᵥ poly i‖⁻¹ • (poly ((finRotate M).symm i) -ᵥ poly i) := rfl
@[simp, grind =]
theorem prevUnitVec_eq_neg_outUnitVec (poly : Polygon E₂ M) (i : Fin M) :
    prevUnitVec poly i = -outUnitVec poly ((finRotate M).symm i) := by
  have hv : poly ((finRotate M).symm i) -ᵥ poly i = -poly.edgeVec ((finRotate M).symm i) := by
    rw [Polygon.edgeVec_def, Equiv.apply_symm_apply, neg_vsub_eq_vsub_rev]
  rw [prevUnitVec_def, outUnitVec_def, hv, norm_neg, smul_neg]
/-- Interior angle `arccos ⟪outUnitVec poly i, prevUnitVec poly i⟫` at vertex `i`. -/
noncomputable def vertexAngle (poly : Polygon E₂ M) (i : Fin M) : ℝ :=
  Real.arccos ⟪outUnitVec poly i, prevUnitVec poly i⟫
/-- Definitional unfolding of `vertexAngle`. -/
theorem vertexAngle_def (poly : Polygon E₂ M) (i : Fin M) :
    vertexAngle poly i = Real.arccos ⟪outUnitVec poly i, prevUnitVec poly i⟫ := rfl
private theorem outUnitVec_reverse (poly : Polygon E₂ M) (i : Fin M) :
    outUnitVec poly.reverse i = prevUnitVec poly (-i) := by
  have hsymm := (finRotate M).symm_apply_eq.mpr (Fin.finRotate_neg_finRotate i).symm
  rw [outUnitVec_def, Polygon.edgeVec_reverse, prevUnitVec_eq_neg_outUnitVec, hsymm, outUnitVec_def,
    norm_neg, smul_neg]
@[simp, grind =]
theorem vertexAngle_reverse (poly : Polygon E₂ M) (i : Fin M) :
    vertexAngle poly.reverse i = vertexAngle poly (-i) := by
  have hp : prevUnitVec poly.reverse i = outUnitVec poly (-i) := by
    have h := outUnitVec_reverse poly.reverse (-i)
    rw [Polygon.reverse_reverse, neg_neg] at h; exact h.symm
  rw [vertexAngle_def, vertexAngle_def, outUnitVec_reverse, hp, real_inner_comm]
/-- Every edge of a strictly positively convex polygon has strictly positive length. -/
theorem edgeLength_pos_of_isStrictlyPosConvex (hpoly : poly.IsStrictlyPosConvex o) (i : Fin M) :
    0 < poly.edgeLength i :=
  (poly.hasNondegenerateEdges_iff_edgeLength_pos.mp hpoly.isWeaklyPosConvex.hasNondegenerateEdges) i
@[simp, grind =]
theorem edgeLength_smul_outUnitVec (poly : Polygon E₂ M) (i : Fin M) :
    poly.edgeLength i • outUnitVec poly i = poly.edgeVec i := by
  rw [outUnitVec_def, poly.edgeLength_eq_norm_edgeVec, smul_smul]
  by_cases h0 : poly.edgeVec i = 0 <;>
    [simp [h0]; rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]]
/-- For a strictly positively convex polygon, `outUnitVec poly i` has unit norm. -/
theorem norm_outUnitVec_eq_one (hpoly : poly.IsStrictlyPosConvex o) (i : Fin M) :
    ‖outUnitVec poly i‖ = 1 := by
  have hpos := poly.edgeLength_eq_norm_edgeVec i ▸ edgeLength_pos_of_isStrictlyPosConvex hpoly i
  rw [outUnitVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']
/-- For a strictly positively convex polygon, `prevUnitVec poly i` has unit norm. -/
theorem norm_prevUnitVec_eq_one (hpoly : poly.IsStrictlyPosConvex o) (i : Fin M) :
    ‖prevUnitVec poly i‖ = 1 := by
  rw [prevUnitVec_eq_neg_outUnitVec, norm_neg, norm_outUnitVec_eq_one hpoly]
/-- Inner product of outgoing and incoming unit edge vectors equals `cos (vertexAngle poly i)`. -/
theorem inner_outUnitVec_prevUnitVec_eq_cos (hpoly : poly.IsStrictlyPosConvex o) (i : Fin M) :
    ⟪outUnitVec poly i, prevUnitVec poly i⟫ = Real.cos (vertexAngle poly i) := by
  have habs : |⟪outUnitVec poly i, prevUnitVec poly i⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans_eq
    (by rw [norm_outUnitVec_eq_one hpoly, norm_prevUnitVec_eq_one hpoly, mul_one])
  rw [vertexAngle_def, Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2]
/-- Strictly positive oriented area spanned by `outUnitVec poly i` and `prevUnitVec poly i`. -/
theorem areaForm_outUnitVec_prevUnitVec_pos (hpoly : poly.IsStrictlyPosConvex o) (i : Fin M) :
    0 < o.areaForm (outUnitVec poly i) (prevUnitVec poly i) := by
  let j := (finRotate M).symm i
  have hturn : 0 < o.areaForm (poly.edgeVec j) (poly.edgeVec i) :=
    (Equiv.apply_symm_apply (finRotate M) i) ▸ hpoly.areaForm_edgeVec_pos j
  have hi_pos := poly.edgeLength_eq_norm_edgeVec i ▸ edgeLength_pos_of_isStrictlyPosConvex hpoly i
  have hj_pos := poly.edgeLength_eq_norm_edgeVec j ▸ edgeLength_pos_of_isStrictlyPosConvex hpoly j
  change 0 < (o.areaForm (outUnitVec poly i)) (prevUnitVec poly i)
  rw [prevUnitVec_eq_neg_outUnitVec, outUnitVec_def, outUnitVec_def, map_neg, map_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    o.areaForm_swap (poly.edgeVec i) (poly.edgeVec j)]
  linarith [show 0 < ‖poly.edgeVec i‖⁻¹ * (‖poly.edgeVec j‖⁻¹ *
    o.areaForm (poly.edgeVec j) (poly.edgeVec i)) by positivity]
/-- Every interior angle of a strictly positively convex polygon lies strictly in `(0, π)`. -/
theorem vertexAngle_mem_Ioo (hpoly : poly.IsStrictlyPosConvex o) (i : Fin M) :
    vertexAngle poly i ∈ Set.Ioo 0 Real.pi := by
  have hsq := o.inner_sq_add_areaForm_sq (outUnitVec poly i) (prevUnitVec poly i)
  rw [norm_outUnitVec_eq_one hpoly, norm_prevUnitVec_eq_one hpoly, one_pow, mul_one] at hsq
  have harea := sq_pos_of_pos (areaForm_outUnitVec_prevUnitVec_pos hpoly i)
  obtain ⟨hgt, hlt⟩ := abs_lt_of_sq_lt_sq'
    (by linarith : ⟪outUnitVec poly i, prevUnitVec poly i⟫ ^ 2 < 1 ^ 2) zero_le_one
  exact ⟨Real.arccos_pos.mpr hlt, Real.arccos_lt_pi.mpr hgt⟩
private lemma regularOfBasis_cos_sin_step (θ₀ : ℝ) (k : Fin M) :
    let α := θ₀ + 2 * Real.pi * (k : ℕ) / M; let δ := 2 * Real.pi / (M : ℝ)
    Real.cos (θ₀ + 2 * Real.pi * (finRotate M k : ℕ) / M) = Real.cos (α + δ) ∧
      Real.sin (θ₀ + 2 * Real.pi * (finRotate M k : ℕ) / M) = Real.sin (α + δ) := by
  intro α δ; have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  rw [Fin.coe_finRotate_eq_ite]; split_ifs with h
  · have hk' : (M : ℝ) = (k : ℝ) + 1 := by exact_mod_cast h.symm
    rw [Nat.cast_zero, mul_zero, zero_div, add_zero,
      show α + δ = θ₀ + 2 * Real.pi by dsimp [α, δ]; rw [hk']; field_simp [hM0]; ring]
    exact ⟨(Real.cos_add_two_pi θ₀).symm, (Real.sin_add_two_pi θ₀).symm⟩
  · rw [Nat.cast_add, Nat.cast_one,
      show θ₀ + 2 * Real.pi * ((k : ℝ) + 1) / M = α + δ by dsimp [α, δ]; ring]
    exact ⟨rfl, rfl⟩
/-- Interior angle of `Polygon.regularOfBasis b M c r θ₀` (`3 ≤ M`, `0 < r`) equals
`π * (1 - 2 / M)`. -/
theorem vertexAngle_regularOfBasis (b : OrthonormalBasis (Fin 2) ℝ E₂) (hM : 3 ≤ M) (c : E₂)
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) (i : Fin M) :
    vertexAngle (Polygon.regularOfBasis b M c r θ₀) i = Real.pi * (1 - 2 / (M : ℝ)) := by
  set p := Polygon.regularOfBasis b M c r θ₀
  let j := (finRotate M).symm i; have hj_rot : finRotate M j = i := Equiv.apply_symm_apply _ i
  set β := θ₀ + 2 * Real.pi * (j : ℕ) / M; set δ := 2 * Real.pi / (M : ℝ)
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < M := by linarith
  have hsin_pos : 0 < Real.sin (Real.pi / M) := Real.sin_pos_of_pos_of_lt_pi
    (div_pos Real.pi_pos hM_pos) ((div_lt_iff₀ hM_pos).mpr (by nlinarith [Real.pi_pos]))
  have hlen := Polygon.edgeLength_regularOfBasis b (n := M) (by omega) c hr.le θ₀
  have hlen_pos : 0 < 2 * r * Real.sin (Real.pi / M) := by positivity
  obtain ⟨hci, hsi⟩ := regularOfBasis_cos_sin_step θ₀ j; rw [hj_rot] at hci hsi
  obtain ⟨hcn, hsn⟩ := regularOfBasis_cos_sin_step θ₀ i
  have hcn' : Real.cos (θ₀ + 2 * Real.pi * (finRotate M i : ℕ) / M) = Real.cos (β + 2 * δ) := by
    rw [hcn, Real.cos_add, hci, hsi, ← Real.cos_add, show β + δ + δ = β + 2 * δ by ring]
  have hsn' : Real.sin (θ₀ + 2 * Real.pi * (finRotate M i : ℕ) / M) = Real.sin (β + 2 * δ) := by
    rw [hsn, Real.sin_add, hci, hsi, ← Real.sin_add, show β + δ + δ = β + 2 * δ by ring]
  have he_out : p.edgeVec i = (r * (Real.cos (β + 2 * δ) - Real.cos (β + δ))) • b 0 +
      (r * (Real.sin (β + 2 * δ) - Real.sin (β + δ))) • b 1 := by
    rw [Polygon.edgeVec_def, ← vsub_sub_vsub_cancel_right _ _ c, Polygon.regularOfBasis_apply,
      Polygon.regularOfBasis_apply, vadd_vsub, vadd_vsub, hcn', hsn', hci, hsi]; module
  have he_prev : p j -ᵥ p i = (r * (Real.cos β - Real.cos (β + δ))) • b 0 +
      (r * (Real.sin β - Real.sin (β + δ))) • b 1 := by
    rw [← vsub_sub_vsub_cancel_right _ _ c, Polygon.regularOfBasis_apply,
      Polygon.regularOfBasis_apply, vadd_vsub, vadd_vsub, hci, hsi]; dsimp [β]; module
  have hinner_raw : ⟪p.edgeVec i, p j -ᵥ p i⟫ =
      (2 * r * Real.sin (Real.pi / M)) ^ 2 * (-Real.cos δ) := by
    rw [he_out, he_prev, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1), b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, b.orthonormal.1 0, b.orthonormal.1 1]
    have hc_p : Real.cos (β + 2 * δ) * Real.cos (β + δ) +
        Real.sin (β + 2 * δ) * Real.sin (β + δ) = Real.cos δ := by
      simpa [show β + 2 * δ - (β + δ) = δ by ring] using (Real.cos_sub (β + 2 * δ) (β + δ)).symm
    have hc_m : Real.cos (β + δ) * Real.cos β + Real.sin (β + δ) * Real.sin β = Real.cos δ := by
      simpa [add_sub_cancel_left] using (Real.cos_sub (β + δ) β).symm
    have hc_2 : Real.cos (β + 2 * δ) * Real.cos β + Real.sin (β + 2 * δ) * Real.sin β =
        Real.cos (2 * δ) := by simpa [add_sub_cancel_left] using (Real.cos_sub (β + 2 * δ) β).symm
    have hsh : Real.cos δ = 1 - 2 * Real.sin (Real.pi / M) ^ 2 := by
      rw [show δ = 2 * (Real.pi / M) by dsimp [δ]; ring, Real.cos_two_mul']
      linear_combination Real.sin_sq_add_cos_sq (Real.pi / M)
    linear_combination r ^ 2 * hc_2 - r ^ 2 * hc_p - r ^ 2 * hc_m +
      r ^ 2 * Real.cos_sq_add_sin_sq (β + δ) + r ^ 2 * Real.cos_two_mul δ +
      2 * r ^ 2 * Real.cos δ * hsh
  have hnorm_out := (p.edgeLength_eq_norm_edgeVec i).symm.trans (hlen i)
  have hnorm_prev : ‖p j -ᵥ p i‖ = 2 * r * Real.sin (Real.pi / M) := by
    rw [show p j -ᵥ p i = -p.edgeVec j by rw [Polygon.edgeVec_def, hj_rot, neg_vsub_eq_vsub_rev],
      norm_neg, ← p.edgeLength_eq_norm_edgeVec, hlen]
  rw [vertexAngle_def, outUnitVec_def, prevUnitVec_def, show (finRotate M).symm i = j from rfl,
    real_inner_smul_left, real_inner_smul_right, hnorm_out, hnorm_prev, hinner_raw,
    show (2 * r * Real.sin (Real.pi / M))⁻¹ * ((2 * r * Real.sin (Real.pi / M))⁻¹ *
      ((2 * r * Real.sin (Real.pi / M)) ^ 2 * -Real.cos δ)) =
      Real.cos (Real.pi * (1 - 2 / (M : ℝ))) by
      rw [show Real.pi * (1 - 2 / (M : ℝ)) = Real.pi - δ by dsimp [δ]; ring, Real.cos_pi_sub]
      field_simp [hlen_pos.ne']]
  have hle : 2 / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
  exact Real.arccos_cos (mul_nonneg Real.pi_pos.le (by linarith))
    (by nlinarith [Real.pi_pos, show (0 : ℝ) ≤ 2 / M by positivity])
/-- Interior angle of a canonical regular `M`-gon (`3 ≤ M`, `0 < r`) equals `π * (1 - 2 / M)`. -/
theorem vertexAngle_regular (hM : 3 ≤ M) (c : E₂) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) (i : Fin M) :
    vertexAngle (Polygon.regular M c r θ₀) i = Real.pi * (1 - 2 / (M : ℝ)) :=
  Polygon.regular_def M c r θ₀ ▸ vertexAngle_regularOfBasis _ hM c hr θ₀ i
/-- For `4 ≤ M` and `0 < r`, every interior angle of `Polygon.regular M c r θ₀` is `≥ π / 2`. -/
theorem pi_div_two_le_vertexAngle_regular (hM : 4 ≤ M) (c : E₂) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    (i : Fin M) : Real.pi / 2 ≤ vertexAngle (Polygon.regular M c r θ₀) i := by
  rw [vertexAngle_regular (by omega) c hr θ₀ i]; have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
  nlinarith [Real.pi_pos, (div_le_div_iff₀ (by positivity : (0 : ℝ) < M) two_pos).mpr
    (by linarith : 2 * (2 : ℝ) ≤ 1 * M)]
/-- Every nondegenerate regular `M`-gon (`3 ≤ M`, `poly.HasNondegenerateEdges`, `poly.IsRegular o`)
has constant interior angle `π * (1 - 2 / M)` at all vertices. -/
theorem vertexAngle_of_isRegular (hM : 3 ≤ M) (hnd : poly.HasNondegenerateEdges)
    (hreg : poly.IsRegular o) (i : Fin M) : vertexAngle poly i = Real.pi * (1 - 2 / (M : ℝ)) := by
  let b : OrthonormalBasis (Fin 2) ℝ E₂ := o.finOrthonormalBasis (by decide) Fact.out
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation (by decide) Fact.out
  let i₀ : Fin M := ⟨0, by omega⟩
  rcases (Polygon.isRegular_iff_exists_regularOfBasis hb).mp hreg with
      ⟨c, r, θ₀, hr, rfl⟩ | ⟨c, r, θ₀, hr, hrev⟩
  · exact vertexAngle_regularOfBasis b hM c
      (hr.lt_of_ne' fun hr0 ↦ hnd i₀ (by subst hr0; simp [Polygon.regularOfBasis_apply])) θ₀ i
  · have hr_pos : 0 < r := hr.lt_of_ne' fun hr0 ↦ by
      subst hr0; have hk := hnd (-finRotate M i₀); rw [Fin.finRotate_neg_finRotate] at hk
      have h1 : poly (-i₀) = c := by
        simpa [Polygon.reverse_apply, Polygon.regularOfBasis_apply] using
          congrArg (fun p : Polygon E₂ M ↦ p i₀) hrev
      have h2 : poly (-finRotate M i₀) = c := by
        simpa [Polygon.reverse_apply, Polygon.regularOfBasis_apply] using
          congrArg (fun p : Polygon E₂ M ↦ p (finRotate M i₀)) hrev
      exact hk (h2.trans h1.symm)
    have heq := vertexAngle_regularOfBasis b hM c hr_pos θ₀ (-i)
    rwa [← hrev, vertexAngle_reverse, neg_neg] at heq
end VertexAngles

/-! ### 2. 1D boundary Hausdorff measure and disjoint half-edge parameterization -/

section BoundaryMeasureAndHalfEdges
variable {M : ℕ} {o : Orientation ℝ E₂ (Fin 2)} {poly : Polygon E₂ M}

/-- Half-open segment `{poly i + t • outUnitVec poly i | t ∈ (0, s]}` along outgoing edge `i`. -/
noncomputable def outHalfEdge (poly : Polygon E₂ M) (i : Fin M) (s : ℝ) : Set E₂ :=
  {x : E₂ | ∃ t ∈ Set.Ioc 0 s, poly i + t • outUnitVec poly i = x}
/-- Definitional unfolding of `outHalfEdge`. -/
theorem outHalfEdge_def (poly : Polygon E₂ M) (i : Fin M) (s : ℝ) :
    outHalfEdge poly i s = {x : E₂ | ∃ t ∈ Set.Ioc 0 s, poly i + t • outUnitVec poly i = x} := rfl
@[simp, grind =]
theorem mem_outHalfEdge_iff {i : Fin M} {s : ℝ} {x : E₂} :
    x ∈ outHalfEdge poly i s ↔ ∃ t ∈ Set.Ioc 0 s, poly i + t • outUnitVec poly i = x := Iff.rfl
/-- Half-open segment `{poly i + t • prevUnitVec poly i | t ∈ (0, s]}` on incoming edge `i`. -/
noncomputable def prevHalfEdge (poly : Polygon E₂ M) (i : Fin M) (s : ℝ) : Set E₂ :=
  {x : E₂ | ∃ t ∈ Set.Ioc 0 s, poly i + t • prevUnitVec poly i = x}
/-- Definitional unfolding of `prevHalfEdge`. -/
theorem prevHalfEdge_def (poly : Polygon E₂ M) (i : Fin M) (s : ℝ) :
    prevHalfEdge poly i s = {x : E₂ | ∃ t ∈ Set.Ioc 0 s, poly i + t • prevUnitVec poly i = x} := rfl
@[simp, grind =]
theorem mem_prevHalfEdge_iff {i : Fin M} {s : ℝ} {x : E₂} :
    x ∈ prevHalfEdge poly i s ↔ ∃ t ∈ Set.Ioc 0 s, poly i + t • prevUnitVec poly i = x := Iff.rfl
private lemma isometry_rayMap (p : E₂) {u : E₂} (hu : ‖u‖ = 1) : Isometry (fun t : ℝ ↦ p + t • u) :=
  Isometry.of_dist_eq fun t₁ t₂ ↦ by
    rw [dist_eq_norm, Real.dist_eq, show (p + t₁ • u) - (p + t₂ • u) = (t₁ - t₂) • u by module,
      norm_smul, Real.norm_eq_abs, hu, mul_one]
private lemma euclideanHausdorffMeasure_one_real : (μHE[1] : Measure ℝ) = volume := by
  simpa [Module.finrank_self] using InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ)
private lemma euclideanHausdorffMeasure_one_singleton (x : E₂) :
    (μHE[1] : Measure E₂) ({x} : Set E₂) = 0 := by
  let u : E₂ := EuclideanSpace.single 0 1; have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have himg : (fun t : ℝ ↦ x + t • u) '' ({0} : Set ℝ) = {x} := by simp
  rw [← himg, (isometry_rayMap x hu).euclideanHausdorffMeasure_image,
    euclideanHausdorffMeasure_one_real, Real.volume_singleton]
/-- The finite vertex set `poly.vertexSet` has zero 1D Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_vertexSet_eq_zero (poly : Polygon E₂ M) :
    (μHE[1] : Measure E₂) poly.vertexSet = 0 := by
  have heq : poly.vertexSet = ⋃ i : Fin M, ({poly i} : Set E₂) := by
    ext x; simp [Polygon.mem_vertexSet_iff, eq_comm]
  rw [heq]; exact measure_iUnion_null fun i ↦ euclideanHausdorffMeasure_one_singleton (poly i)
private lemma edgePath_out_eq {i : Fin M} {t : ℝ} (hL : 0 < poly.edgeLength i) :
    poly.edgePath ℝ i (t / poly.edgeLength i) = poly i + t • outUnitVec poly i := by
  change AffineMap.lineMap (poly i) (poly (finRotate M i)) (t / poly.edgeLength i) = _
  rw [AffineMap.lineMap_apply, vadd_eq_add, ← Polygon.edgeVec_def,
    ← edgeLength_smul_outUnitVec poly i, smul_smul, div_mul_cancel₀ _ hL.ne', add_comm]
private lemma edgePath_prev_eq {i : Fin M} {t : ℝ}
    (hL : 0 < poly.edgeLength ((finRotate M).symm i)) :
    let j := (finRotate M).symm i
    poly.edgePath ℝ j (1 - t / poly.edgeLength j) = poly i + t • prevUnitVec poly i := by
  intro j
  have hpj : poly i = poly j + poly.edgeLength j • outUnitVec poly j := by
    rw [edgeLength_smul_outUnitVec, Polygon.edgeVec_def, Equiv.apply_symm_apply, vsub_eq_sub,
      add_sub_cancel]
  change AffineMap.lineMap (poly j) (poly (finRotate M j)) (1 - t / poly.edgeLength j) = _
  rw [AffineMap.lineMap_apply, vadd_eq_add, ← Polygon.edgeVec_def,
    ← edgeLength_smul_outUnitVec poly j, prevUnitVec_eq_neg_outUnitVec,
    show (finRotate M).symm i = j from rfl, hpj, smul_neg, smul_smul, sub_mul, one_mul,
    div_mul_cancel₀ _ hL.ne']; module
/-- Exact 1D Euclidean Hausdorff measure of any polygon edge segment `poly.edgeSet ℝ i`. -/
theorem euclideanHausdorffMeasure_edgeSet (poly : Polygon E₂ M) (i : Fin M) :
    (μHE[1] : Measure E₂) (poly.edgeSet ℝ i) = ENNReal.ofReal (poly.edgeLength i) := by
  by_cases hlen : poly i = poly (finRotate M i)
  · have hedge : poly.edgeSet ℝ i = {poly i} := by
      change affineSegment ℝ (poly i) (poly (finRotate M i)) = {poly i}
      rw [hlen, affineSegment_same]
    rw [hedge, Polygon.edgeLength_def, hlen, dist_self, ENNReal.ofReal_zero,
      euclideanHausdorffMeasure_one_singleton]
  · have hpos : 0 < poly.edgeLength i := (poly.edgeLength_pos_iff i).mpr hlen
    have hv_pos : 0 < ‖poly.edgeVec i‖ := by rwa [← poly.edgeLength_eq_norm_edgeVec]
    have hu : ‖outUnitVec poly i‖ = 1 := by
      rw [outUnitVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne']
    have himg : (fun t : ℝ ↦ poly i + t • outUnitVec poly i) '' Set.Icc 0 (poly.edgeLength i) =
        poly.edgeSet ℝ i := by
      ext x; rw [Polygon.edgeSet_eq_image_edgePath]; simp only [Set.mem_image, Set.mem_Icc]
      exact ⟨fun ⟨t, ⟨ht0, htL⟩, htx⟩ ↦ ⟨t / poly.edgeLength i,
        ⟨div_nonneg ht0 hpos.le, (div_le_one hpos).mpr htL⟩, htx ▸ edgePath_out_eq hpos⟩,
        fun ⟨u, ⟨hu0, hu1⟩, hux⟩ ↦ ⟨u * poly.edgeLength i,
          ⟨mul_nonneg hu0 hpos.le, mul_le_of_le_one_left hpos.le hu1⟩, hux ▸ by
            simpa [mul_div_cancel_right₀ u hpos.ne'] using
              (edgePath_out_eq (t := u * poly.edgeLength i) hpos).symm⟩⟩
    rw [← himg, (isometry_rayMap (poly i) hu).euclideanHausdorffMeasure_image,
      euclideanHausdorffMeasure_one_real, Real.volume_Icc, sub_zero]
/-- For any strictly positively convex polygon, `0 < poly.perimeter`. -/
theorem perimeter_pos (hpoly : poly.IsStrictlyPosConvex o) : 0 < poly.perimeter := by
  let i₀ : Fin M := ⟨0, by have := hpoly.three_le; omega⟩; rw [Polygon.perimeter_def]
  exact Finset.sum_pos (fun i _ ↦ edgeLength_pos_of_isStrictlyPosConvex hpoly i)
    ⟨i₀, Finset.mem_univ i₀⟩
/-- Boundary 1D Hausdorff measure `μHE[1] (frontier (poly.hull ℝ))` equals
`ENNReal.ofReal poly.perimeter`. -/
theorem euclideanHausdorffMeasure_frontier_hull_eq_perimeter (hpoly : poly.IsStrictlyPosConvex o) :
    (μHE[1] : Measure E₂) (frontier (poly.hull ℝ)) = ENNReal.ofReal poly.perimeter := by
  rw [hpoly.frontier_hull_eq_boundary]
  have hbnd : poly.boundary ℝ = ⋃ i ∈ (Finset.univ : Finset (Fin M)), poly.edgeSet ℝ i := by
    ext x; simp [Polygon.mem_boundary_iff, Polygon.edgeSet_eq_image_edgePath]
  rw [hbnd, measure_biUnion_finset₀
    (fun i _ j _ hij ↦ by
      change (μHE[1] : Measure E₂) (poly.edgeSet ℝ i ∩ poly.edgeSet ℝ j) = 0
      rcases (poly.edgeSet ℝ i ∩ poly.edgeSet ℝ j).eq_empty_or_nonempty with h | ⟨x, hx⟩
      · rw [h, measure_empty]
      · rw [(hpoly.isSimple.subsingleton_edgeSet_inter hij).eq_singleton_of_mem hx]
        exact euclideanHausdorffMeasure_one_singleton x)
    (fun i _ ↦ by
      rw [Polygon.edgeSet_eq_image_edgePath]
      exact (isCompact_Icc.image AffineMap.lineMap_continuous).measurableSet.nullMeasurableSet)]
  simp_rw [euclideanHausdorffMeasure_edgeSet]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ poly.edgeLength_nonneg i), Polygon.perimeter_def]
/-- Real-valued 1D Hausdorff measure `(μHE[1] (frontier (poly.hull ℝ))).toReal` equals
`poly.perimeter`. -/
theorem euclideanHausdorffMeasure_frontier_hull_toReal_eq_perimeter
    (hpoly : poly.IsStrictlyPosConvex o) :
    ((μHE[1] : Measure E₂) (frontier (poly.hull ℝ))).toReal = poly.perimeter := by
  rw [euclideanHausdorffMeasure_frontier_hull_eq_perimeter hpoly,
    ENNReal.toReal_ofReal poly.perimeter_nonneg]
private lemma measure_ray_Ioc (p : E₂) {u : E₂} (hu : ‖u‖ = 1) (s : ℝ) :
    (μHE[1] : Measure E₂) {x : E₂ | ∃ t ∈ Set.Ioc 0 s, p + t • u = x} = ENNReal.ofReal s := by
  change (μHE[1] : Measure E₂) ((fun t : ℝ ↦ p + t • u) '' Set.Ioc 0 s) = _
  rw [(isometry_rayMap p hu).euclideanHausdorffMeasure_image,
    euclideanHausdorffMeasure_one_real, Real.volume_Ioc, sub_zero]
/-- Exact 1D Euclidean Hausdorff measure of `outHalfEdge poly i s`. -/
theorem euclideanHausdorffMeasure_outHalfEdge (hpoly : poly.IsStrictlyPosConvex o) (i : Fin M)
    (s : ℝ) : (μHE[1] : Measure E₂) (outHalfEdge poly i s) = ENNReal.ofReal s :=
  measure_ray_Ioc (poly i) (norm_outUnitVec_eq_one hpoly i) s
/-- Exact 1D Euclidean Hausdorff measure of `prevHalfEdge poly i s`. -/
theorem euclideanHausdorffMeasure_prevHalfEdge (hpoly : poly.IsStrictlyPosConvex o) (i : Fin M)
    (s : ℝ) : (μHE[1] : Measure E₂) (prevHalfEdge poly i s) = ENNReal.ofReal s :=
  measure_ray_Ioc (poly i) (norm_prevUnitVec_eq_one hpoly i) s
/-- When `s ≤ poly.edgeLength i`, `outHalfEdge poly i s ⊆ frontier (poly.hull ℝ)`. -/
theorem outHalfEdge_subset_frontier_hull (hpoly : poly.IsStrictlyPosConvex o) (i : Fin M) {s : ℝ}
    (hs : s ≤ poly.edgeLength i) : outHalfEdge poly i s ⊆ frontier (poly.hull ℝ) := by
  rw [hpoly.frontier_hull_eq_boundary]; rintro x ⟨t, ⟨ht0, hts⟩, rfl⟩
  have hL : 0 < poly.edgeLength i := (ht0.trans_le hts).trans_le hs
  exact Set.mem_iUnion.mpr ⟨i, edgePath_out_eq hL ▸
    poly.edgePath_mem_edgeSet i ⟨div_nonneg ht0.le hL.le, (div_le_one hL).mpr (hts.trans hs)⟩⟩
/-- When `s ≤ poly.edgeLength ((finRotate M).symm i)`,
`prevHalfEdge poly i s ⊆ frontier (poly.hull ℝ)`. -/
theorem prevHalfEdge_subset_frontier_hull (hpoly : poly.IsStrictlyPosConvex o) (i : Fin M) {s : ℝ}
    (hs : s ≤ poly.edgeLength ((finRotate M).symm i)) :
    prevHalfEdge poly i s ⊆ frontier (poly.hull ℝ) := by
  rw [hpoly.frontier_hull_eq_boundary]; rintro x ⟨t, ⟨ht0, hts⟩, rfl⟩
  have hL : 0 < poly.edgeLength ((finRotate M).symm i) := (ht0.trans_le hts).trans_le hs
  exact Set.mem_iUnion.mpr ⟨(finRotate M).symm i, edgePath_prev_eq hL ▸
    poly.edgePath_mem_edgeSet _ ⟨sub_nonneg.mpr ((div_le_one hL).mpr (hts.trans hs)),
      sub_le_self _ (div_nonneg ht0.le hL.le)⟩⟩
private lemma edgePath_open_mem (hpoly : poly.IsStrictlyPosConvex o) {k : Fin M} {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) :
    poly.edgePath ℝ k u ∈ poly.edgeSet ℝ k ∧ poly.edgePath ℝ k u ≠ poly k := by
  have hinj := AffineMap.lineMap_injective ℝ (hpoly.isWeaklyPosConvex.hasNondegenerateEdges k)
  exact ⟨poly.edgePath_mem_edgeSet k ⟨hu0.le, hu1.le⟩,
    fun h ↦ hu0.ne' (hinj (by simpa [Polygon.edgePath] using h))⟩
private lemma edgePath_outHalfEdge_param (hpoly : poly.IsStrictlyPosConvex o) {i : Fin M} {s δ : ℝ}
    (hδ : 2 * δ < poly.edgeLength i) (hs : s ≤ δ) {x : E₂} (hx : x ∈ outHalfEdge poly i s) :
    ∃ u : ℝ, u < 2⁻¹ ∧ poly.edgePath ℝ i u = x ∧ x ∈ poly.edgeSet ℝ i ∧ x ≠ poly i := by
  obtain ⟨t, ⟨ht0, hts⟩, rfl⟩ := hx; have hL := edgeLength_pos_of_isStrictlyPosConvex hpoly i
  have hu_half : t / poly.edgeLength i < 2⁻¹ := (div_lt_iff₀ hL).mpr (by linarith)
  have hp := edgePath_out_eq (poly := poly) (i := i) (t := t) hL
  obtain ⟨hmem, hne⟩ := edgePath_open_mem hpoly (k := i) (div_pos ht0 hL) (by linarith)
  exact ⟨t / poly.edgeLength i, hu_half, hp, hp ▸ hmem, hp ▸ hne⟩
private lemma edgePath_prevHalfEdge_param (hpoly : poly.IsStrictlyPosConvex o) {i : Fin M} {s δ : ℝ}
    (hδ : 2 * δ < poly.edgeLength ((finRotate M).symm i)) (hs : s ≤ δ) {x : E₂}
    (hx : x ∈ prevHalfEdge poly i s) :
    let j := (finRotate M).symm i
    ∃ u : ℝ, 2⁻¹ < u ∧ poly.edgePath ℝ j u = x ∧ x ∈ poly.edgeSet ℝ j ∧ x ≠ poly j := by
  intro j; obtain ⟨t, ⟨ht0, hts⟩, rfl⟩ := hx
  have hL := edgeLength_pos_of_isStrictlyPosConvex hpoly j
  have hu_half : 2⁻¹ < 1 - t / poly.edgeLength j := by
    linarith [(div_lt_iff₀ hL).mpr (by linarith : t < 2⁻¹ * poly.edgeLength j)]
  have hp := edgePath_prev_eq (poly := poly) (i := i) (t := t) hL
  obtain ⟨hmem, hne⟩ := edgePath_open_mem hpoly (k := j) (by linarith)
    (sub_lt_self _ (div_pos ht0 hL))
  exact ⟨1 - t / poly.edgeLength j, hu_half, hp, hp ▸ hmem, hp ▸ hne⟩
/-- Distinct outgoing half-edges are disjoint when `2 * δ < poly.edgeLength k` and `s₁, s₂ ≤ δ`. -/
theorem disjoint_outHalfEdge_outHalfEdge (hpoly : poly.IsStrictlyPosConvex o) {δ s₁ s₂ : ℝ}
    (hδ : ∀ k : Fin M, 2 * δ < poly.edgeLength k) (hs₁ : s₁ ≤ δ) (hs₂ : s₂ ≤ δ) {i j : Fin M}
    (hij : i ≠ j) : Disjoint (outHalfEdge poly i s₁) (outHalfEdge poly j s₂) := by
  rw [Set.disjoint_left]; intro x hxi hxj
  obtain ⟨_, _, _, hmi, hni⟩ := edgePath_outHalfEdge_param hpoly (hδ i) hs₁ hxi
  obtain ⟨_, _, _, hmj, hnj⟩ := edgePath_outHalfEdge_param hpoly (hδ j) hs₂ hxj
  exact (hpoly.isSimple.eq_vertex_of_mem_edgeSet hij hmi hmj).elim (fun h ↦ hnj h.2) fun h ↦ hni h.2
/-- Distinct incoming half-edges are disjoint when `2 * δ < poly.edgeLength k` and `s₁, s₂ ≤ δ`. -/
theorem disjoint_prevHalfEdge_prevHalfEdge (hpoly : poly.IsStrictlyPosConvex o) {δ s₁ s₂ : ℝ}
    (hδ : ∀ k : Fin M, 2 * δ < poly.edgeLength k) (hs₁ : s₁ ≤ δ) (hs₂ : s₂ ≤ δ) {i j : Fin M}
    (hij : i ≠ j) : Disjoint (prevHalfEdge poly i s₁) (prevHalfEdge poly j s₂) := by
  rw [Set.disjoint_left]; intro x hxi hxj
  obtain ⟨_, _, _, hmi, hni⟩ := edgePath_prevHalfEdge_param hpoly (hδ _) hs₁ hxi
  obtain ⟨_, _, _, hmj, hnj⟩ := edgePath_prevHalfEdge_param hpoly (hδ _) hs₂ hxj
  exact (hpoly.isSimple.eq_vertex_of_mem_edgeSet ((finRotate M).symm.injective.ne hij) hmi hmj).elim
    (fun h ↦ hnj h.2) fun h ↦ hni h.2
/-- Outgoing and incoming half-edges are disjoint when `2 * δ < poly.edgeLength k` and
`s₁, s₂ ≤ δ`. -/
theorem disjoint_outHalfEdge_prevHalfEdge (hpoly : poly.IsStrictlyPosConvex o) {δ s₁ s₂ : ℝ}
    (hδ : ∀ k : Fin M, 2 * δ < poly.edgeLength k) (hs₁ : s₁ ≤ δ) (hs₂ : s₂ ≤ δ) (i j : Fin M) :
    Disjoint (outHalfEdge poly i s₁) (prevHalfEdge poly j s₂) := by
  rw [Set.disjoint_left]; intro x hxi hxj
  obtain ⟨u₁, hu₁_h, hp₁, hmi, hni⟩ := edgePath_outHalfEdge_param hpoly (hδ i) hs₁ hxi
  obtain ⟨u₂, hu₂_h, hp₂, hmj, hnj⟩ := edgePath_prevHalfEdge_param hpoly (hδ _) hs₂ hxj
  by_cases heq : i = (finRotate M).symm j
  · have hinj := AffineMap.lineMap_injective ℝ (hpoly.isWeaklyPosConvex.hasNondegenerateEdges i)
    subst heq; linarith [hinj (hp₁.trans hp₂.symm)]
  · exact (hpoly.isSimple.eq_vertex_of_mem_edgeSet heq hmi hmj).elim
      (fun h ↦ hnj h.2) fun h ↦ hni h.2
end BoundaryMeasureAndHalfEdges

/-! ### 3. Rationalized wedge intercept, vertex attainment, altitude, and cone tangents -/

section PaperLemmas

/-- Rationalized wedge intercept formula with acute saturation `1` above `(cos α)⁻¹`. -/
noncomputable def paperWedgeIntercept (y α : ℝ) : ℝ :=
  if α < Real.pi / 2 ∧ (Real.cos α)⁻¹ < y then 1
  else y * (Real.sin α * Real.sqrt (y ^ 2 - 1) - Real.cos α) / (Real.sin α ^ 2 * y ^ 2 - 1)
/-- Definitional unfolding of `paperWedgeIntercept`. -/
theorem paperWedgeIntercept_def (y α : ℝ) :
    paperWedgeIntercept y α = if α < Real.pi / 2 ∧ (Real.cos α)⁻¹ < y then 1
      else y * (Real.sin α * Real.sqrt (y ^ 2 - 1) - Real.cos α) /
        (Real.sin α ^ 2 * y ^ 2 - 1) := rfl
@[simp, grind =]
theorem paperWedgeIntercept_of_lt_of_gt {y α : ℝ} (hα : α < Real.pi / 2)
    (hy : (Real.cos α)⁻¹ < y) : paperWedgeIntercept y α = 1 := by
  simp [paperWedgeIntercept_def, hα, hy]
@[simp, grind =]
theorem paperWedgeIntercept_of_pi_div_two_le {y α : ℝ} (hα : Real.pi / 2 ≤ α) :
    paperWedgeIntercept y α =
      y * (Real.sin α * Real.sqrt (y ^ 2 - 1) - Real.cos α) / (Real.sin α ^ 2 * y ^ 2 - 1) := by
  rw [paperWedgeIntercept_def]; simp [not_lt_of_ge hα]
/-- Pointwise agreement of `paperWedgeIntercept` and `Metric.wedgeIntercept` away from
`(sin α)⁻¹`. -/
theorem paperWedgeIntercept_eq_wedgeIntercept {y α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi)
    (hy : Metric.wedgeThreshold α < y) (hne : y ≠ (Real.sin α)⁻¹) :
    paperWedgeIntercept y α = Metric.wedgeIntercept y α := by
  by_cases hcond : α < Real.pi / 2 ∧ (Real.cos α)⁻¹ < y
  · rw [paperWedgeIntercept_of_lt_of_gt hcond.1 hcond.2,
      Metric.wedgeIntercept_of_lt_of_gt hcond.1 hcond.2]
  · have helse : paperWedgeIntercept y α =
        y * (Real.sin α * Real.sqrt (y ^ 2 - 1) - Real.cos α) / (Real.sin α ^ 2 * y ^ 2 - 1) := by
      rw [paperWedgeIntercept_def]; simp [hcond]
    rw [helse]; by_cases hlt : α < Real.pi / 2
    · have hle : y ≤ (Real.cos α)⁻¹ := not_lt.mp fun hgt ↦ hcond ⟨hlt, hgt⟩
      have hy1 : 1 < y := by rwa [Metric.wedgeThreshold_of_lt hlt] at hy
      rw [Metric.wedgeIntercept_of_le_inv_cos hle]
      exact (Metric.div_wedgeDenom_eq_rationalized (Or.inl ⟨⟨hα.1, hlt⟩, hy1.le⟩) hne).symm
    · have hge : Real.pi / 2 ≤ α := not_lt.mp hlt
      have hgt : (Real.sin α)⁻¹ < y := by rwa [Metric.wedgeThreshold_of_le hge] at hy
      rw [Metric.wedgeIntercept_of_pi_div_two_le hge]
      exact (Metric.div_wedgeDenom_eq_rationalized (Or.inr ⟨⟨hge, hα.2⟩, hgt⟩) hne).symm
/-- Almost-everywhere agreement of `paperWedgeIntercept` with `Metric.wedgeIntercept` on
`(Metric.wedgeThreshold α, ∞)`. -/
theorem paperWedgeIntercept_ae_eq_wedgeIntercept {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    (fun y ↦ paperWedgeIntercept y α) =ᵐ[volume.restrict (Set.Ioi (Metric.wedgeThreshold α))]
      (fun y ↦ Metric.wedgeIntercept y α) := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  exact (ae_iff.mpr (by simp) : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ (Real.sin α)⁻¹).mono
    fun y hy hy_mem ↦ paperWedgeIntercept_eq_wedgeIntercept hα hy_mem hy
/-- Integrals over `(Metric.wedgeThreshold α, ∞)` agree under `paperWedgeIntercept` and
`Metric.wedgeIntercept`. -/
theorem setIntegral_congr_paperWedgeIntercept {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) (F : ℝ → ℝ → ℝ) :
    ∫ y in Set.Ioi (Metric.wedgeThreshold α), F y (paperWedgeIntercept y α) =
      ∫ y in Set.Ioi (Metric.wedgeThreshold α), F y (Metric.wedgeIntercept y α) :=
  integral_congr_ae
    ((paperWedgeIntercept_ae_eq_wedgeIntercept hα).mono fun y hy ↦ congrArg (F y) hy)

section VertexAttainment
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : ℕ} [NeZero M]

/-- For a convex polytope `Q` with extreme-point map `v : Fin M → E` (`[NeZero M]`) and nonempty
convex `K ⊆ Q`, the Hausdorff distance `δ_H(Q, K)` is attained at a vertex `v i`. -/
theorem hausdorffDist_polytope_eq_sup_vertices {Q K : Set E} {v : Fin M → E}
    (hQ : Convex.IsPolytope Q) (hv : Q.extremePoints ℝ = Set.range v) (hKc : Convex ℝ K)
    (hKne : K.Nonempty) (hKQ : K ⊆ Q) :
    Metric.hausdorffDist Q K =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.infDist (v i) K) := by
  classical
  have hQ_eq : Q = convexHull ℝ ↑(Finset.univ.image v) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← hv]; exact hQ.convexHull_extremePoints
  rw [hQ_eq, Metric.hausdorffDist_convexHull_eq_sup' (Finset.univ_nonempty.image v) hKc hKne
    (hQ_eq ▸ hKQ), Finset.sup'_image]; rfl
/-- For `poly : Polygon E M` (`[NeZero M]`) and nonempty convex `K ⊆ poly.hull ℝ`,
`δ_H(poly.hull ℝ, K)` equals `sup_i infDist (poly i) K`. -/
theorem hausdorffDist_hull_eq_sup_vertices (poly : Polygon E M) {K : Set E} (hKc : Convex ℝ K)
    (hKne : K.Nonempty) (hK : K ⊆ poly.hull ℝ) :
    Metric.hausdorffDist (poly.hull ℝ) K =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.infDist (poly i) K) := by
  classical
  have hhull : poly.hull ℝ = convexHull ℝ ↑(Finset.univ.image poly) := by
    rw [Polygon.hull_def, Polygon.vertexSet_def, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [hhull, Metric.hausdorffDist_convexHull_eq_sup' (Finset.univ_nonempty.image poly) hKc hKne
    (hhull ▸ hK), Finset.sup'_image]; rfl
/-- Sublevel characterization `δ_H(poly.hull ℝ, K) ≤ r ↔ ∀ i, infDist (poly i) K ≤ r`. -/
theorem hausdorffDist_hull_le_iff (poly : Polygon E M) {K : Set E} (hKc : Convex ℝ K)
    (hKne : K.Nonempty) (hK : K ⊆ poly.hull ℝ) {r : ℝ} :
    Metric.hausdorffDist (poly.hull ℝ) K ≤ r ↔ ∀ i : Fin M, Metric.infDist (poly i) K ≤ r := by
  rw [hausdorffDist_hull_eq_sup_vertices poly hKc hKne hK, Finset.sup'_le_iff]; simp
end VertexAttainment

section AltitudeAndTangent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Altitude from vertex `p₀` to `aff{p₁, p₂}` in terms of `dist p₁ p₀`, `dist p₂ p₀`, and `α`. -/
theorem triangle_altitude_eq {p₀ p₁ p₂ : E} {α : ℝ} (hb : 0 < dist p₁ p₀) (hc : 0 < dist p₂ p₀)
    (hα : α ∈ Set.Ioo 0 Real.pi)
    (hcos : ⟪p₁ - p₀, p₂ - p₀⟫ = dist p₁ p₀ * dist p₂ p₀ * Real.cos α) :
    Metric.infDist p₀ (affineSpan ℝ ({p₁, p₂} : Set E) : Set E) =
      dist p₁ p₀ * dist p₂ p₀ * Real.sin α / Real.sqrt (dist p₁ p₀ ^ 2 + dist p₂ p₀ ^ 2 -
        2 * dist p₁ p₀ * dist p₂ p₀ * Real.cos α) := by
  simpa [dist_eq_norm] using Metric.infDist_affineSpan_pair_eq
    (by simpa [dist_eq_norm] using hb) (by simpa [dist_eq_norm] using hc) hα
    (by simpa [dist_eq_norm] using hcos)
/-- Altitude from `p₀` to segment `[p₁, p₂]` when both base angles are non-obtuse. -/
theorem triangle_segment_altitude_eq {p₀ p₁ p₂ : E} {α : ℝ} (hb : 0 < dist p₁ p₀)
    (hc : 0 < dist p₂ p₀) (hα : α ∈ Set.Ioo 0 Real.pi)
    (hcos : ⟪p₁ - p₀, p₂ - p₀⟫ = dist p₁ p₀ * dist p₂ p₀ * Real.cos α)
    (hproj₁ : dist p₂ p₀ * Real.cos α ≤ dist p₁ p₀)
    (hproj₂ : dist p₁ p₀ * Real.cos α ≤ dist p₂ p₀) :
    Metric.infDist p₀ (segment ℝ p₁ p₂) =
      dist p₁ p₀ * dist p₂ p₀ * Real.sin α / Real.sqrt (dist p₁ p₀ ^ 2 + dist p₂ p₀ ^ 2 -
        2 * dist p₁ p₀ * dist p₂ p₀ * Real.cos α) := by
  simpa [dist_eq_norm] using Metric.infDist_segment_eq_of_le_mul_cos
    (by simpa [dist_eq_norm] using hb) (by simpa [dist_eq_norm] using hc) hα
    (by simpa [dist_eq_norm] using hcos) (by simpa [dist_eq_norm] using hproj₁)
    (by simpa [dist_eq_norm] using hproj₂)
/-- Concrete counterexample at `u = (1, 0)`, `v = (0, 1)`, `α = π / 2`, `r = t = 1` where
`paperWedgeIntercept (t / r) α = 0` and no `s > 0` makes `aff{t • u, s • v} ∩ C` avoid
`ball 0 r`. -/
theorem not_exists_tangent_intercept_obtuse_at_r :
    let u : E₂ := EuclideanSpace.single 0 1; let v : E₂ := EuclideanSpace.single 1 1
    let C : Set E₂ := {z : E₂ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • u + b • v}
    let α : ℝ := Real.pi / 2; let r : ℝ := 1; let t : ℝ := 1
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ α ∈ Set.Ioo 0 Real.pi ∧ ⟪u, v⟫ = Real.cos α ∧
      0 < r ∧ r ≤ t ∧ paperWedgeIntercept (t / r) α = 0 ∧
      ¬ ∃ s : ℝ, 0 < s ∧
        ∀ z ∈ (affineSpan ℝ ({t • u, s • v} : Set E₂) : Set E₂) ∩ C, r ≤ ‖z‖ := by
  intro u v C α r t; have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  have huv0 : ⟪u, v⟫ = 0 := by simp [u, v, EuclideanSpace.inner_single_left]
  refine ⟨hu, hv, ⟨by dsimp [α]; linarith [Real.pi_pos], by dsimp [α]; linarith [Real.pi_pos]⟩,
    by simp [huv0, α, Real.cos_pi_div_two], zero_lt_one, le_rfl, ?_, ?_⟩
  · rw [paperWedgeIntercept_of_pi_div_two_le (le_refl _)]
    simp [r, t, Real.sin_pi_div_two, Real.cos_pi_div_two]
  rintro ⟨s, hs, hmin⟩
  let lam : ℝ := (1 + s ^ 2)⁻¹; have hden : (0 : ℝ) < 1 + s ^ 2 := by positivity
  let z : E₂ := AffineMap.lineMap (t • u) (s • v) lam
  have hlam_nn : 0 ≤ lam := inv_nonneg.mpr hden.le
  have hlam_le : lam ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hzC : z ∈ C := ⟨1 - lam, lam * s, sub_nonneg.mpr hlam_le, mul_nonneg hlam_nn hs.le, by
    dsimp [z, t]; rw [AffineMap.lineMap_apply_module, one_smul, smul_smul]⟩
  have hge : (1 : ℝ) ≤ ‖z‖ :=
    hmin z ⟨AffineMap.lineMap_mem_affineSpan_pair lam (t • u) (s • v), hzC⟩
  have hz_sq : ‖z‖ ^ 2 = s ^ 2 / (1 + s ^ 2) := by
    dsimp [z, t]
    rw [AffineMap.lineMap_apply_module, one_smul, norm_add_sq_real, norm_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, hu, hv, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, huv0]
    dsimp [lam]; rw [mul_pow, sq_abs, sq_abs, sq_abs]; field_simp [hden.ne']; ring
  nlinarith [show ‖z‖ ^ 2 < 1 by rw [hz_sq, div_lt_one hden]; linarith]
private lemma affineSpan_pair_inter_cone_eq_segment {u v : E} {α t s : ℝ} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hα : α ∈ Set.Ioo 0 Real.pi) (huv : ⟪u, v⟫ = Real.cos α) (ht : 0 < t)
    (hs : 0 < s) :
    (affineSpan ℝ ({t • u, s • v} : Set E) : Set E) ∩
      {z : E | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • u + b • v} = segment ℝ (t • u) (s • v) := by
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  ext z; refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨haff, a, b, ha, hb, hz_eq⟩; change z ∈ line[ℝ, t • u, s • v] at haff
    obtain ⟨lam, hlam_eq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp haff
    rw [AffineMap.lineMap_apply_module, smul_smul, smul_smul] at hlam_eq
    let c₁ := (1 - lam) * t - a; let c₂ := lam * s - b
    have h0 : ‖c₁ • u + c₂ • v‖ ^ 2 = 0 := by
      rw [show c₁ • u + c₂ • v = (((1 - lam) * t) • u + (lam * s) • v) - (a • u + b • v) by
        dsimp [c₁, c₂]; module, hlam_eq, hz_eq, sub_self, norm_zero, sq_eq_zero_iff]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, hv,
      mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, huv] at h0
    have hsq : (c₁ + c₂ * Real.cos α) ^ 2 + (c₂ * Real.sin α) ^ 2 = 0 := by
      nlinarith [Real.sin_sq_add_cos_sq α]
    have hc₂ : c₂ = 0 := (mul_eq_zero.mp (by nlinarith [sq_nonneg (c₁ + c₂ * Real.cos α)] :
      c₂ * Real.sin α = 0)).resolve_right hsin.ne'
    have hc₁ : c₁ = 0 := sq_eq_zero_iff.mp (by rw [hc₂] at hsq; simpa using hsq)
    rw [segment_eq_image_lineMap]
    exact ⟨lam, ⟨by nlinarith [sub_eq_zero.mp hc₂], by nlinarith [sub_eq_zero.mp hc₁]⟩, by
      rw [AffineMap.lineMap_apply_module, smul_smul, smul_smul, hlam_eq]⟩
  · rw [segment_eq_image_lineMap] at hz; obtain ⟨lam, ⟨h0, h1⟩, rfl⟩ := hz
    exact ⟨AffineMap.lineMap_mem_affineSpan_pair lam (t • u) (s • v), (1 - lam) * t, lam * s,
      mul_nonneg (sub_nonneg.mpr h1) ht.le, mul_nonneg h0 hs.le, by
        rw [AffineMap.lineMap_apply_module, smul_smul, smul_smul]⟩
/-- Sharp adjusted cone-tangent characterization: for `r > 0` and `r * wedgeThreshold α < t`, a
positive intercept `s > 0` makes the affine line `aff{t • u, s • v}` support `closedBall 0 r ∩ C`
across the cone `C` spanned by unit vectors `u, v` at angle `α ∈ (0, π)` if and only if
`s = r * Metric.wedgeIntercept (t / r) α`. -/
theorem cone_tangent_intercept_iff {u v : E} {α r t s : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hα : α ∈ Set.Ioo 0 Real.pi) (huv : ⟪u, v⟫ = Real.cos α) (hr : 0 < r)
    (ht : r * Metric.wedgeThreshold α < t) :
    let C : Set E := {z : E | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • u + b • v}
    (0 < s ∧
      ((affineSpan ℝ ({t • u, s • v} : Set E) : Set E) ∩ Metric.closedBall (0 : E) r ∩ C).Nonempty ∧
      ∀ z ∈ (affineSpan ℝ ({t • u, s • v} : Set E) : Set E) ∩ C, r ≤ ‖z‖) ↔
      s = r * Metric.wedgeIntercept (t / r) α := by
  intro C; have ht_pos : 0 < t := by nlinarith [Metric.one_le_wedgeThreshold hα]
  have hy_gt : Metric.wedgeThreshold α < t / r :=
    (lt_div_iff₀ hr).mpr (by simpa [mul_comm] using ht)
  let s₀ := r * Metric.wedgeIntercept (t / r) α
  have hs₀_pos : 0 < s₀ := mul_pos hr (zero_lt_one.trans_le (Metric.one_le_wedgeIntercept hα hy_gt))
  have hrewrite (s' : ℝ) (hs' : 0 < s') :
      (((affineSpan ℝ ({t • u, s' • v} : Set E) : Set E) ∩
          Metric.closedBall (0 : E) r ∩ C).Nonempty ∧
        ∀ z ∈ (affineSpan ℝ ({t • u, s' • v} : Set E) : Set E) ∩ C, r ≤ ‖z‖) ↔
      ((segment ℝ (t • u) (s' • v) ∩ Metric.closedBall (0 : E) r).Nonempty ∧
        ∀ z ∈ segment ℝ (t • u) (s' • v), r ≤ ‖z‖) := by
    have hsec := affineSpan_pair_inter_cone_eq_segment hu hv hα huv ht_pos hs'
    rw [Set.inter_right_comm,
      show (affineSpan ℝ ({t • u, s' • v} : Set E) : Set E) ∩ C = _ from hsec]
  constructor
  · rintro ⟨hs, hprop⟩
    obtain ⟨hne_int, hmin⟩ := (hrewrite s hs).mp hprop
    have hs_le : s ≤ s₀ := not_lt.mp fun hgt ↦ Set.not_disjoint_iff_nonempty_inter.mpr hne_int
      ((Metric.disjoint_segment_closedBall_iff_wedge hu hv hα huv hr ht_pos.le hs.le).mpr ⟨ht, hgt⟩)
    have hcont : ContinuousAt (fun r' : ℝ ↦ r' * Metric.wedgeIntercept (t / r') α) r :=
      continuousAt_id.mul (((Metric.continuousOn_wedgeIntercept hα).continuousAt
        (isOpen_Ioi.mem_nhds hy_gt)).comp (continuousAt_const.div continuousAt_id hr.ne'))
    have hev : ∀ᶠ r' in nhdsWithin r (Set.Iio r), r' * Metric.wedgeIntercept (t / r') α ≤ s := by
      have hopen : IsOpen {r' : ℝ | 0 < r' ∧ r' * Metric.wedgeThreshold α < t} :=
        isOpen_Ioi.inter (isOpen_lt (continuous_id.mul continuous_const) continuous_const)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds ⟨hr, ht⟩)] with
        r' hr'_lt ⟨hr'0, _⟩
      have hdisj : Disjoint (segment ℝ (t • u) (s • v)) (Metric.closedBall (0 : E) r') := by
        simp only [Set.disjoint_left, Metric.mem_closedBall, dist_zero_right, not_le]
        exact fun z hz ↦ (Set.mem_Iio.mp hr'_lt).trans_le (hmin z hz)
      exact ((Metric.disjoint_segment_closedBall_iff_wedge hu hv hα huv hr'0 ht_pos.le hs.le).mp
        hdisj).2.le
    exact le_antisymm hs_le (le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev)
  · rintro rfl
    refine ⟨hs₀_pos, (hrewrite s₀ hs₀_pos).mpr ⟨?_, ?_⟩⟩
    · rw [← Set.not_disjoint_iff_nonempty_inter,
        Metric.disjoint_segment_closedBall_iff_wedge hu hv hα huv hr ht_pos.le hs₀_pos.le]
      exact fun ⟨_, hlt⟩ ↦ lt_irrefl s₀ hlt
    · intro z hz; rw [segment_eq_image_lineMap] at hz; obtain ⟨lam, hlam, rfl⟩ := hz
      let g : ℝ → ℝ := fun x ↦ ‖AffineMap.lineMap (t • u) (x • v) lam‖
      have hg_cont : Continuous g := by
        dsimp [g]; simp_rw [AffineMap.lineMap_apply_module]; fun_prop
      have hseq : Filter.Tendsto (fun n : ℕ ↦ s₀ + ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds s₀) := by
        simpa [one_div, add_zero] using
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine ge_of_tendsto (hg_cont.continuousAt.tendsto.comp hseq)
        (Filter.Eventually.of_forall fun n ↦ ?_)
      have hdisj := (Metric.disjoint_segment_closedBall_iff_wedge hu hv hα huv hr ht_pos.le
        (by positivity : 0 ≤ s₀ + ((n : ℝ) + 1)⁻¹)).mpr ⟨ht, lt_add_of_pos_right _ (by positivity)⟩
      exact (not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using
        Set.disjoint_left.mp hdisj (lineMap_mem_segment _ _ _ hlam))).le

/-- Whenever `r * Metric.wedgeThreshold α < t`, `s = r * Metric.wedgeIntercept (t / r) α` is the
unique `s > 0` whose affine line `aff{t • u, s • v}` supports `closedBall 0 r ∩ C` across the
cone `C` spanned by unit vectors `u, v` at angle `α ∈ (0, π)`. -/
theorem existsUnique_cone_tangent_intercept {u v : E} {α r t : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hα : α ∈ Set.Ioo 0 Real.pi) (huv : ⟪u, v⟫ = Real.cos α) (hr : 0 < r)
    (ht : r * Metric.wedgeThreshold α < t) :
    let C : Set E := {z : E | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • u + b • v}
    ∃! s : ℝ, 0 < s ∧
      ((affineSpan ℝ ({t • u, s • v} : Set E) : Set E) ∩ Metric.closedBall (0 : E) r ∩ C).Nonempty ∧
      ∀ z ∈ (affineSpan ℝ ({t • u, s • v} : Set E) : Set E) ∩ C, r ≤ ‖z‖ :=
  ⟨r * Metric.wedgeIntercept (t / r) α,
    (cone_tangent_intercept_iff hu hv hα huv hr ht).mpr rfl,
    fun _ hs ↦ (cone_tangent_intercept_iff hu hv hα huv hr ht).mp hs⟩
end AltitudeAndTangent
end PaperLemmas

/-! ### 4. Deterministic vertex-wedge localization -/

section VertexWedgeLocalization
variable {M : ℕ} {o : Orientation ℝ E₂ (Fin 2)} {poly : Polygon E₂ M}

/-- Minimum outgoing ray distance `sInf {t ∈ (0, δ] | poly i + t • outUnitVec poly i ∈ S}`. -/
noncomputable def minOutDist (poly : Polygon E₂ M) (S : Set E₂) (δ : ℝ) (i : Fin M) : ℝ :=
  sInf {t ∈ Set.Ioc 0 δ | poly i + t • outUnitVec poly i ∈ S}
/-- Definitional unfolding of `minOutDist`. -/
theorem minOutDist_def (poly : Polygon E₂ M) (S : Set E₂) (δ : ℝ) (i : Fin M) :
    minOutDist poly S δ i = sInf {t ∈ Set.Ioc 0 δ | poly i + t • outUnitVec poly i ∈ S} := rfl
/-- Minimum incoming ray distance `sInf {t ∈ (0, δ] | poly i + t • prevUnitVec poly i ∈ S}`. -/
noncomputable def minPrevDist (poly : Polygon E₂ M) (S : Set E₂) (δ : ℝ) (i : Fin M) : ℝ :=
  sInf {t ∈ Set.Ioc 0 δ | poly i + t • prevUnitVec poly i ∈ S}
/-- Definitional unfolding of `minPrevDist`. -/
theorem minPrevDist_def (poly : Polygon E₂ M) (S : Set E₂) (δ : ℝ) (i : Fin M) :
    minPrevDist poly S δ i = sInf {t ∈ Set.Ioc 0 δ | poly i + t • prevUnitVec poly i ∈ S} := rfl
private lemma ray_csInf_mem {p u : E₂} (hu : ‖u‖ = 1) {S : Set E₂} (hS : S.Finite) {δ : ℝ}
    (hne : (S ∩ {x : E₂ | ∃ t ∈ Set.Ioc 0 δ, p + t • u = x}).Nonempty) :
    sInf {t ∈ Set.Ioc 0 δ | p + t • u ∈ S} ∈ {t ∈ Set.Ioc 0 δ | p + t • u ∈ S} := by
  let T := {t ∈ Set.Ioc 0 δ | p + t • u ∈ S}
  have hfin : T.Finite :=
    (hS.preimage (isometry_rayMap p hu).injective.injOn).subset fun _ ht ↦ ht.2
  obtain ⟨_, hxS, t, ht, rfl⟩ := hne; exact hfin.isClosed.csInf_mem ⟨t, ht, hxS⟩ hfin.bddBelow
/-- When finite `S` meets `outHalfEdge poly i δ`, `minOutDist` is attained in `S ∩ (0, δ]`. -/
theorem minOutDist_mem_and_add_mem (hpoly : poly.IsStrictlyPosConvex o) {S : Set E₂} (hS : S.Finite)
    {δ : ℝ} {i : Fin M} (hne : (S ∩ outHalfEdge poly i δ).Nonempty) :
    minOutDist poly S δ i ∈ Set.Ioc 0 δ ∧ poly i + minOutDist poly S δ i • outUnitVec poly i ∈ S :=
  ray_csInf_mem (norm_outUnitVec_eq_one hpoly i) hS hne
/-- When finite `S` meets `prevHalfEdge poly i δ`, `minPrevDist` is attained in `S ∩ (0, δ]`. -/
theorem minPrevDist_mem_and_add_mem (hpoly : poly.IsStrictlyPosConvex o) {S : Set E₂}
    (hS : S.Finite) {δ : ℝ} {i : Fin M} (hne : (S ∩ prevHalfEdge poly i δ).Nonempty) :
    minPrevDist poly S δ i ∈ Set.Ioc 0 δ ∧
      poly i + minPrevDist poly S δ i • prevUnitVec poly i ∈ S :=
  ray_csInf_mem (norm_prevUnitVec_eq_one hpoly i) hS hne
private lemma vertex_cone_coords (hpoly : poly.IsStrictlyPosConvex o) (i m : Fin M) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ‖poly m - poly i‖ ≤ a + b ∧
      poly m - poly i = a • outUnitVec poly i + b • prevUnitVec poly i := by
  let u := outUnitVec poly i; let v := prevUnitVec poly i
  let w := poly m - poly i; let Δ := o.areaForm u v
  have hΔ : 0 < Δ := areaForm_outUnitVec_prevUnitVec_pos hpoly i
  let a := o.areaForm w v / Δ; let b := o.areaForm u w / Δ; let d := a • u + b • v - w
  have hdv : o.areaForm d v = 0 := by
    dsimp [d, a, b]; rw [map_sub, map_add, map_smul, map_smul, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, o.areaForm_apply_self,
      smul_zero, add_zero, smul_eq_mul, div_mul_cancel₀ _ hΔ.ne', sub_self]
  have hdu : o.areaForm d u = 0 := by
    rw [o.areaForm_swap d u]; dsimp [d, a, b]; rw [map_sub, map_add, map_smul, map_smul,
      o.areaForm_apply_self, smul_zero, zero_add, smul_eq_mul, div_mul_cancel₀ _ hΔ.ne',
      sub_self, neg_zero]
  have hd_eq := o.inner_mul_areaForm_sub d u v
  rw [hdv, hdu, mul_zero, zero_mul, sub_self, show o.areaForm u v = Δ from rfl] at hd_eq
  have hw_eq : w = a • u + b • v := (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hd_eq.symm).resolve_right hΔ.ne')))).symm
  have hb_nn : 0 ≤ b := by
    have hm := Polygon.mem_closedEdgeHalfPlane_iff.mp
      (hpoly.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i m)
    rw [← edgeLength_smul_outUnitVec poly i, vsub_eq_sub, map_smul, LinearMap.smul_apply,
      smul_eq_mul] at hm
    exact div_nonneg (nonneg_of_mul_nonneg_right hm (edgeLength_pos_of_isStrictlyPosConvex hpoly i))
      hΔ.le
  have ha_nn : 0 ≤ a := by
    let j := (finRotate M).symm i
    have hm := Polygon.mem_closedEdgeHalfPlane_iff.mp
      (hpoly.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane j m)
    have hej : poly.edgeVec j = -(poly.edgeLength j • v) := by
      dsimp [v]; rw [prevUnitVec_eq_neg_outUnitVec, show (finRotate M).symm i = j from rfl,
        smul_neg, neg_neg, edgeLength_smul_outUnitVec]
    have hmj : poly m -ᵥ poly j = w + poly.edgeVec j := by
      rw [Polygon.edgeVec_def, Equiv.apply_symm_apply]; dsimp [w]; abel
    rw [hmj, map_add, o.areaForm_apply_self, add_zero, hej, map_neg, map_smul, LinearMap.neg_apply,
      LinearMap.smul_apply, smul_eq_mul, o.areaForm_swap v w] at hm
    exact div_nonneg (nonneg_of_mul_nonneg_right
      (by linarith : 0 ≤ poly.edgeLength j * o.areaForm w v)
      (edgeLength_pos_of_isStrictlyPosConvex hpoly j)) hΔ.le
  refine ⟨a, b, ha_nn, hb_nn, (congrArg norm hw_eq).trans_le ((norm_add_le _ _).trans_eq ?_), hw_eq⟩
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha_nn, Real.norm_of_nonneg hb_nn,
    norm_outUnitVec_eq_one hpoly i, norm_prevUnitVec_eq_one hpoly i, mul_one, mul_one]
private lemma boundary_sep_of_wedge (hpoly : poly.IsStrictlyPosConvex o) {δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀) (hdist_gt : ∀ i m : Fin M, m ≠ i → 3 * δ₀ < ‖poly m - poly i‖) {S : Set E₂}
    (hS_sub : S ⊆ frontier (poly.hull ℝ)) (hS_vtx : Disjoint S poly.vertexSet) {i : Fin M}
    (ht_out : minOutDist poly S δ₀ i ∈ Set.Ioc 0 δ₀)
    (ht_prev : minPrevDist poly S δ₀ i ∈ Set.Ioc 0 δ₀) {f : StrongDual ℝ E₂} {c₂ : ℝ}
    (hc₂_pos : 0 < c₂) (hfu : c₂ < minOutDist poly S δ₀ i * f (outUnitVec poly i))
    (hfv : c₂ < minPrevDist poly S δ₀ i * f (prevUnitVec poly i)) :
    S ⊆ {q : E₂ | c₂ ≤ f (q - poly i)} := by
  let u := outUnitVec poly i; let v := prevUnitVec poly i
  have hfu_pos : 0 < f u := pos_of_mul_pos_right (hc₂_pos.trans hfu) ht_out.1.le
  have hfv_pos : 0 < f v := pos_of_mul_pos_right (hc₂_pos.trans hfv) ht_prev.1.le
  have hray : ∀ {w : E₂} {tm t : ℝ}, c₂ < tm * f w → 0 < f w → tm ≤ δ₀ → (t ≤ δ₀ → tm ≤ t) →
      c₂ ≤ f (t • w) := fun hfw hfw_pos htm hmin ↦ by
    rw [map_smul, smul_eq_mul]
    exact hfw.le.trans (mul_le_mul_of_nonneg_right
      ((le_or_gt _ δ₀).elim hmin fun hgt ↦ htm.trans hgt.le) hfw_pos.le)
  intro q hqS; have hqb := hS_sub hqS
  rw [hpoly.frontier_hull_eq_boundary, Polygon.mem_boundary_iff] at hqb
  obtain ⟨k, s, ⟨hs0, hs1⟩, rfl⟩ := hqb
  have hnv : ∀ m : Fin M, poly.edgePath ℝ k s ≠ poly m := fun m heq ↦
    Set.disjoint_left.mp hS_vtx hqS ⟨m, heq.symm⟩
  change c₂ ≤ f (poly.edgePath ℝ k s - poly i)
  by_cases hki : k = i
  · subst hki; let t := s * poly.edgeLength k
    have hL := edgeLength_pos_of_isStrictlyPosConvex hpoly k
    have hp : poly.edgePath ℝ k s = poly k + t • u := by
      simpa [t, mul_div_cancel_right₀ s hL.ne'] using
        edgePath_out_eq (poly := poly) (i := k) (t := t) hL
    have ht0 : 0 < t := mul_pos (hs0.lt_of_ne' fun h0 ↦ hnv k (by
      rw [hp]; dsimp [t]; rw [h0, zero_mul, zero_smul, add_zero])) hL
    rw [hp, add_sub_cancel_left]
    exact hray hfu hfu_pos ht_out.2 fun hle ↦
      csInf_le ⟨0, fun _ h ↦ h.1.1.le⟩ ⟨⟨ht0, hle⟩, hp ▸ hqS⟩
  · by_cases hkj : k = (finRotate M).symm i
    · let t := (1 - s) * poly.edgeLength k
      have hL := edgeLength_pos_of_isStrictlyPosConvex hpoly k
      have hp : poly.edgePath ℝ k s = poly i + t • v := by
        have h := edgePath_prev_eq (poly := poly) (i := i) (t := t) (hkj ▸ hL); dsimp only at h
        rwa [← hkj, show 1 - t / poly.edgeLength k = s by
          dsimp [t]; rw [mul_div_cancel_right₀ _ hL.ne']; ring] at h
      have ht0 : 0 < t := mul_pos ((sub_nonneg.mpr hs1).lt_of_ne' fun h1 ↦ hnv i (by
        rw [hp]; dsimp [t]; rw [h1, zero_mul, zero_smul, add_zero])) hL
      rw [hp, add_sub_cancel_left]
      exact hray hfv hfv_pos ht_prev.2 fun hle ↦
        csInf_le ⟨0, fun _ h ↦ h.1.1.le⟩ ⟨⟨ht0, hle⟩, hp ▸ hqS⟩
    · have hrot_ne : finRotate M k ≠ i := fun hrot ↦
        hkj (((finRotate M).symm_apply_eq.mpr hrot.symm).symm)
      have hvtx : ∀ m : Fin M, m ≠ i → c₂ ≤ f (poly m - poly i) := fun m hmi ↦ by
        obtain ⟨a, b, ha, hb, hnorm_le, hcomb⟩ := vertex_cone_coords hpoly i m
        have hab_gt : 3 * δ₀ < a + b := (hdist_gt i m hmi).trans_le hnorm_le
        have ha_bd : a * c₂ ≤ a * (δ₀ * f u) := (mul_le_mul_of_nonneg_left hfu.le ha).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_out.2 hfu_pos.le) ha)
        have hb_bd : b * c₂ ≤ b * (δ₀ * f v) := (mul_le_mul_of_nonneg_left hfv.le hb).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_prev.2 hfv_pos.le) hb)
        rw [hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hsum_bd : (a + b) * c₂ ≤ δ₀ * (a * f u + b * f v) := by linarith
        have h3 : 3 * δ₀ * c₂ < (a + b) * c₂ := mul_lt_mul_of_pos_right hab_gt hc₂_pos
        have hp_prod : 0 < δ₀ * ((a * f u + b * f v) - c₂) := by linarith [mul_pos hδ₀_pos hc₂_pos]
        exact (sub_pos.mp (pos_of_mul_pos_right hp_prod hδ₀_pos.le)).le
      change c₂ ≤ f (AffineMap.lineMap (poly k) (poly (finRotate M k)) s - poly i)
      rw [show AffineMap.lineMap (poly k) (poly (finRotate M k)) s - poly i =
          (1 - s) • (poly k - poly i) + s • (poly (finRotate M k) - poly i) by
        rw [AffineMap.lineMap_apply_module]; module,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      nlinarith [hvtx k hki, hvtx (finRotate M k) hrot_ne, sub_nonneg.mpr hs1]
/-- For any strictly positively convex polygon, there exists `δ₀ > 0` with
`2 * δ₀ < poly.edgeLength i` for all `i` such that for every finite boundary sample
`S ⊆ frontier (poly.hull ℝ)` disjoint from `poly.vertexSet` meeting all `2 * M` half-edges, every
`i : Fin M`, and every `ρ > 0`, `ρ < infDist (poly i) (convexHull ℝ S)` holds iff `minOutDist` and
`minPrevDist` satisfy the planar wedge inequalities at `vertexAngle poly i`. -/
theorem exists_localization_radius (hpoly : poly.IsStrictlyPosConvex o) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ (∀ i : Fin M, 2 * δ₀ < poly.edgeLength i) ∧
      ∀ ⦃S : Set E₂⦄, S.Finite → S ⊆ frontier (poly.hull ℝ) → Disjoint S poly.vertexSet →
        (∀ i : Fin M, (S ∩ outHalfEdge poly i δ₀).Nonempty ∧
          (S ∩ prevHalfEdge poly i δ₀).Nonempty) →
        ∀ (i : Fin M) ⦃ρ : ℝ⦄, 0 < ρ →
          (ρ < Metric.infDist (poly i) (convexHull ℝ S) ↔
            ρ * Metric.wedgeThreshold (vertexAngle poly i) < minOutDist poly S δ₀ i ∧
              ρ * Metric.wedgeIntercept (minOutDist poly S δ₀ i / ρ) (vertexAngle poly i) <
                minPrevDist poly S δ₀ i) := by
  classical
  have hM : 3 ≤ M := hpoly.three_le
  let pairs : Finset (Fin M × Fin M) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hpairs_ne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩
  let dmin : ℝ := pairs.inf' hpairs_ne fun p ↦ dist (poly p.1) (poly p.2)
  have hdmin_pos : 0 < dmin := by
    rw [Finset.lt_inf'_iff]; rintro ⟨i, m⟩ hm
    exact dist_pos.mpr (hpoly.injective.ne (Finset.mem_filter.mp hm).2)
  let δ₀ : ℝ := dmin / 4; have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hdist_gt : ∀ i m : Fin M, m ≠ i → 3 * δ₀ < ‖poly m - poly i‖ := fun i m hmi ↦ by
    have hle : dmin ≤ dist (poly i) (poly m) := pairs.inf'_le
      (f := fun p ↦ dist (poly p.1) (poly p.2))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, m), hmi.symm⟩)
    rw [dist_comm, dist_eq_norm] at hle; dsimp [δ₀]; linarith
  have hedge_gt : ∀ i : Fin M, 2 * δ₀ < poly.edgeLength i := fun i ↦ by
    have h := hdist_gt i (finRotate M i) (hpoly.injective.ne_iff.mp
      (hpoly.isWeaklyPosConvex.hasNondegenerateEdges i)).symm
    rw [← dist_eq_norm, dist_comm, ← Polygon.edgeLength_def] at h; linarith
  refine ⟨δ₀, hδ₀_pos, hedge_gt, fun S hSfin hS_sub hS_vtx hS_hit i ρ hρ ↦ ?_⟩
  let u := outUnitVec poly i; let v := prevUnitVec poly i; let α := vertexAngle poly i
  have hu := norm_outUnitVec_eq_one hpoly i; have hv := norm_prevUnitVec_eq_one hpoly i
  have hα := vertexAngle_mem_Ioo hpoly i; have huv := inner_outUnitVec_prevUnitVec_eq_cos hpoly i
  obtain ⟨ht_out_mem, hp_out⟩ := minOutDist_mem_and_add_mem hpoly hSfin (hS_hit i).1
  obtain ⟨ht_prev_mem, hp_prev⟩ := minPrevDist_mem_and_add_mem hpoly hSfin (hS_hit i).2
  set t₁ := minOutDist poly S δ₀ i; set t₂ := minPrevDist poly S δ₀ i
  have hseg_cpct : IsCompact (segment ℝ (t₁ • u) (t₂ • v)) :=
    segment_eq_image_lineMap ℝ (t₁ • u) (t₂ • v) ▸ isCompact_Icc.image AffineMap.lineMap_continuous
  refine ⟨fun hlt ↦ ?_, fun hwedge ↦ ?_⟩
  · obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ :=
      hseg_cpct.exists_infDist_eq_dist ⟨t₁ • u, left_mem_segment ℝ _ _⟩ (0 : E₂)
    have hmem_hull : poly i + z₀ ∈ convexHull ℝ S := by
      rw [segment_eq_image_lineMap] at hz₀_mem; obtain ⟨lam, hlam, rfl⟩ := hz₀_mem
      rw [show poly i + AffineMap.lineMap (t₁ • u) (t₂ • v) lam =
          AffineMap.lineMap (poly i + t₁ • u) (poly i + t₂ • v) lam by
        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]; module]
      exact (convex_convexHull ℝ S).segment_subset
        (subset_convexHull ℝ S hp_out) (subset_convexHull ℝ S hp_prev)
        (lineMap_mem_segment _ _ _ hlam)
    have hle : Metric.infDist (poly i) (convexHull ℝ S) ≤
        Metric.infDist (0 : E₂) (segment ℝ (t₁ • u) (t₂ • v)) :=
      (Metric.infDist_le_dist_of_mem hmem_hull).trans_eq
        ((by simp [dist_eq_norm] : dist (poly i) (poly i + z₀) = dist (0 : E₂) z₀).trans
          hz₀_eq.symm)
    exact (Metric.r_lt_infDist_segment_iff_wedge hu hv hα huv hρ
      ht_out_mem.1.le ht_prev_mem.1.le).mp (hlt.trans_le hle)
  · have hdisj := (Metric.disjoint_segment_closedBall_iff_wedge hu hv hα huv hρ
      ht_out_mem.1.le ht_prev_mem.1.le).mpr hwedge
    obtain ⟨f, c₁, c₂, hball_lt, hc₁₂, hseg_gt⟩ := geometric_hahn_banach_compact_closed
      (convex_closedBall (0 : E₂) ρ) (isCompact_closedBall (0 : E₂) ρ)
      (convex_segment _ _) hseg_cpct.isClosed hdisj.symm
    have hc₁_pos : 0 < c₁ := by simpa using hball_lt 0 (Metric.mem_closedBall_self hρ.le)
    have hfu : c₂ < t₁ * f u := by
      have h := hseg_gt (t₁ • u) (left_mem_segment ℝ _ _); rwa [map_smul, smul_eq_mul] at h
    have hfv : c₂ < t₂ * f v := by
      have h := hseg_gt (t₂ • v) (right_mem_segment ℝ _ _); rwa [map_smul, smul_eq_mul] at h
    have hhull_sep : convexHull ℝ S ⊆ {z : E₂ | c₂ ≤ f (z - poly i)} :=
      convexHull_min (boundary_sep_of_wedge hpoly hδ₀_pos hdist_gt hS_sub hS_vtx ht_out_mem
        ht_prev_mem (hc₁_pos.trans hc₁₂) hfu hfv) fun x hx y hy a b ha hb hab ↦ by
          change c₂ ≤ f (x - poly i) at hx; change c₂ ≤ f (y - poly i) at hy
          change c₂ ≤ f ((a • x + b • y) - poly i)
          rw [show (a • x + b • y) - poly i = a • (x - poly i) + b • (y - poly i) by
            calc (a • x + b • y) - poly i = (a • x + b • y) - (a + b) • poly i := by
                  rw [hab, one_smul]
              _ = a • (x - poly i) + b • (y - poly i) := by module,
            map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          nlinarith
    let μ : ℝ := (c₁ + c₂) / (2 * c₁)
    have hμ_gt1 : 1 < μ := by dsimp [μ]; rw [one_lt_div (by positivity)]; linarith
    have hμ_pos : 0 < μ := zero_lt_one.trans hμ_gt1
    refine (lt_mul_of_one_lt_right hρ hμ_gt1).trans_le
      ((Metric.le_infDist ⟨_, subset_convexHull ℝ S hp_out⟩).mpr fun z hz ↦ ?_)
    rw [dist_comm, dist_eq_norm]; by_contra hle
    have hmem_ball : μ⁻¹ • (z - poly i) ∈ Metric.closedBall (0 : E₂) ρ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le)]
      exact (inv_mul_le_iff₀ hμ_pos).mpr (by linarith [not_le.mp hle])
    have hlt_c₁ := hball_lt _ hmem_ball; rw [map_smul, smul_eq_mul] at hlt_c₁
    have hfz_lt : f (z - poly i) < μ * c₁ := (inv_mul_lt_iff₀ hμ_pos).mp hlt_c₁
    have hμc₁_eq : μ * c₁ = (c₁ + c₂) / 2 := by dsimp [μ]; field_simp [hc₁_pos.ne']
    have hfz_ge : c₂ ≤ f (z - poly i) := hhull_sep hz
    linarith
end VertexWedgeLocalization
end Papers.arxiv_2404_02870
