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

public import Papers.arxiv_2404_02870.PolygonAsymptotics
public import Papers.arxiv_2404_02870.PolygonDistribution

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Expected Hausdorff Distance, Higher Moments, and Asymptotic Corollaries on Polygons

Main limit theorems for random boundary approximation of convex planar polygons
(`2024-04-03_convex-app-hausdorff.tex`), combining the
distributional convergence of `PolygonDistribution` with a uniform exponential tail bound and the
asymptotic integral bounds of `PolygonAsymptotics`:
* **Limiting moment constants**: `polygonLimitMomentConst`, `polygonLimitConst`, integrability of
  `r ↦ r ^ (γ - 1) * (1 - polygonLimitCdf poly r)` on `(0, ∞)`, and agreement with the explicit
  rationalized wedge-intercept formula `paperWedgeIntercept` (Theorem 1).
* **Uniform exponential tail bound**: an explicit rate `uniformTailDecay poly δ₀ > 0` yielding
  `ℙ(n * δ_H(poly.hull ℝ, K_n) > r) ≤ M * exp (-c * r)` uniformly for all `n ≥ 1` and `r > 0`.
* **Higher-moment and expected-value convergence (Theorem 1)**:
  `n ^ γ * 𝔼[δ_H(poly.hull ℝ, K_n) ^ γ] → polygonLimitMomentConst poly γ` for every `γ > 0`, and
  the `γ = 1` specialization `n * 𝔼[δ_H(poly.hull ℝ, K_n)] → polygonLimitConst poly`.
* **Obtuse-angle and regular `M`-gon asymptotics (Corollary 3, Corollary 4)**:
  two-sided inclusion-exclusion bounds
  `(1 / 5) * A(Q) ≤ lim_{n → ∞} n * 𝔼[δ_H(Q, Q_n)] ≤ A(Q)` for polygons with all interior angles
  `≥ π / 2`, and uniform regular `M`-gon asymptotics
  `lim_{n → ∞} n * 𝔼[δ_H(Q_M^reg, Q_{M,n})] ≍ |∂ Q_M^reg| * (log M / M)` (`4 ≤ M`, both
  orientations), together with a concrete non-vacuity witness on the unit square
  `Polygon.regular 4 0 1 0`.

## Main declarations

* `Papers.arxiv_2404_02870.polygonLimitMomentConst`,
  `Papers.arxiv_2404_02870.polygonLimitMomentConst_def`,
  `Papers.arxiv_2404_02870.polygonLimitConst`,
  `Papers.arxiv_2404_02870.polygonLimitConst_def`,
  `Papers.arxiv_2404_02870.polygonLimitMomentConst_one`,
  `Papers.arxiv_2404_02870.polygonLimitConst_eq_integral`,
  `Papers.arxiv_2404_02870.polygonLimitConst_eq_wedgeIntercept`,
  `Papers.arxiv_2404_02870.polygonLimitConst_eq_paperWedgeIntercept`,
  `Papers.arxiv_2404_02870.polygonLimitMomentConst_eq_paperWedgeIntercept`,
  `Papers.arxiv_2404_02870.integrableOn_rpow_mul_one_sub_polygonLimitCdf`.
* `Papers.arxiv_2404_02870.uniformTailDecay`,
  `Papers.arxiv_2404_02870.uniformTailDecay_def`,
  `Papers.arxiv_2404_02870.uniformTailDecay_pos`,
  `Papers.arxiv_2404_02870.boundarySampleMeasure_lt_mul_hausdorffDist_toReal_le`,
  `Papers.arxiv_2404_02870.exists_uniform_exponential_tail_bound`.
* `Papers.arxiv_2404_02870.tendsto_rpow_mul_integral_hausdorffDist_polygon`,
  `Papers.arxiv_2404_02870.tendsto_rpow_mul_integral_hausdorffDist_paperWedgeIntercept`,
  `Papers.arxiv_2404_02870.tendsto_mul_integral_hausdorffDist_polygon`,
  `Papers.arxiv_2404_02870.tendsto_mul_integral_hausdorffDist_paperWedgeIntercept`,
  `Papers.arxiv_2404_02870.tendsto_mul_integral_hausdorffDist_polygon_limUnder`.
* `Papers.arxiv_2404_02870.corollary_asymptotics_polygon`,
  `Papers.arxiv_2404_02870.corollary_asymptotics_polygon_limUnder`,
  `Papers.arxiv_2404_02870.isStrictlyPosConvex_or_neg_of_isRegular`,
  `Papers.arxiv_2404_02870.tendsto_rpow_mul_integral_hausdorffDist_of_isRegular`,
  `Papers.arxiv_2404_02870.tendsto_mul_integral_hausdorffDist_of_isRegular`,
  `Papers.arxiv_2404_02870.corollary_regular_polygon_asymptotics`,
  `Papers.arxiv_2404_02870.corollary_regular_polygon_asymptotics_limUnder`,
  `Papers.arxiv_2404_02870.corollary_regular_polygon_exists_constants`,
  `Papers.arxiv_2404_02870.regular_four_strictlyPosConvex_and_limit`.

## Source correspondence

Source paper: `2024-04-03_convex-app-hausdorff.tex`:
* Theorem 1 (lines 164–188, proof lines 442–565):
  `polygonLimitConst`, `polygonLimitConst_eq_paperWedgeIntercept`,
  `boundarySampleMeasure_lt_mul_hausdorffDist_toReal_le`,
  `tendsto_mul_integral_hausdorffDist_polygon`,
  `tendsto_mul_integral_hausdorffDist_paperWedgeIntercept`,
  `tendsto_mul_integral_hausdorffDist_polygon_limUnder`.
* Higher-moment remark (lines 326–337): `polygonLimitMomentConst`,
  `polygonLimitMomentConst_eq_paperWedgeIntercept`,
  `tendsto_rpow_mul_integral_hausdorffDist_polygon`,
  `tendsto_rpow_mul_integral_hausdorffDist_paperWedgeIntercept`.
* Corollary 3 (lines 261–273): `corollary_asymptotics_polygon`,
  `corollary_asymptotics_polygon_limUnder`.
* Corollary 4 (lines 277–303): `isStrictlyPosConvex_or_neg_of_isRegular`,
  `tendsto_mul_integral_hausdorffDist_of_isRegular`, `corollary_regular_polygon_asymptotics`,
  `corollary_regular_polygon_asymptotics_limUnder`, `corollary_regular_polygon_exists_constants`,
  `regular_four_strictlyPosConvex_and_limit`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology EuclideanGeometry

namespace Papers.arxiv_2404_02870

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Limiting moment constants and integrability -/

section LimitConstants

variable {M : ℕ} {o : Orientation ℝ E₂ (Fin 2)} {poly : Polygon E₂ M}

/-- Limiting `γ`-th moment constant
`γ * |∂Q| ^ γ * ∫ r in (0, ∞), r ^ (γ - 1) * (1 - polygonLimitCdf poly r)` of the rescaled
Hausdorff distance on `poly`. -/
noncomputable def polygonLimitMomentConst (poly : Polygon E₂ M) (γ : ℝ) : ℝ :=
  γ * poly.perimeter ^ γ *
    ∫ r in Set.Ioi (0 : ℝ), r ^ (γ - 1) * (1 - polygonLimitCdf poly r)

/-- Definitional unfolding of `polygonLimitMomentConst`. -/
theorem polygonLimitMomentConst_def (poly : Polygon E₂ M) (γ : ℝ) :
    polygonLimitMomentConst poly γ =
      γ * poly.perimeter ^ γ *
        ∫ r in Set.Ioi (0 : ℝ), r ^ (γ - 1) * (1 - polygonLimitCdf poly r) := rfl

/-- Limiting first-moment constant of `n * 𝔼[δ_H(poly.hull ℝ, K_n)]` for planar polygons. -/
noncomputable def polygonLimitConst (poly : Polygon E₂ M) : ℝ :=
  polygonLimitMomentConst poly 1

/-- Definitional unfolding of `polygonLimitConst`. -/
theorem polygonLimitConst_def (poly : Polygon E₂ M) :
    polygonLimitConst poly = polygonLimitMomentConst poly 1 := rfl

@[simp, grind =]
theorem polygonLimitMomentConst_one (poly : Polygon E₂ M) :
    polygonLimitMomentConst poly 1 =
      poly.perimeter * ∫ r in Set.Ioi (0 : ℝ), (1 - polygonLimitCdf poly r) := by
  simp [polygonLimitMomentConst_def]

/-- Integral representation of `polygonLimitConst poly`. -/
theorem polygonLimitConst_eq_integral (poly : Polygon E₂ M) :
    polygonLimitConst poly =
      poly.perimeter * ∫ r in Set.Ioi (0 : ℝ), (1 - polygonLimitCdf poly r) :=
  polygonLimitMomentConst_one poly

/-- Explicit wedge-intercept integral formula for `polygonLimitConst poly`. -/
theorem polygonLimitConst_eq_wedgeIntercept (poly : Polygon E₂ M) :
    polygonLimitConst poly =
      poly.perimeter * ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M,
        (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (vertexAngle poly i)),
          Real.exp (-(r * (y + Metric.wedgeIntercept y (vertexAngle poly i)))))) := by
  simp [polygonLimitConst_eq_integral, polygonLimitCdf_def, vertexTailProb_def]

/-- Explicit integral representation of `polygonLimitMomentConst poly γ` using the rationalized
formula `paperWedgeIntercept`. -/
theorem polygonLimitMomentConst_eq_paperWedgeIntercept (hpoly : poly.IsStrictlyPosConvex o)
    (γ : ℝ) :
    polygonLimitMomentConst poly γ =
      γ * poly.perimeter ^ γ * ∫ r in Set.Ioi (0 : ℝ), r ^ (γ - 1) * (1 - ∏ i : Fin M,
        (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (vertexAngle poly i)),
          Real.exp (-(r * (y + paperWedgeIntercept y (vertexAngle poly i)))))) := by
  rw [polygonLimitMomentConst_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [polygonLimitCdf_def]
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [vertexTailProb_eq_paperWedgeIntercept (vertexAngle_mem_Ioo hpoly i)]

/-- Explicit integral representation of `polygonLimitConst poly` using the rationalized formula
`paperWedgeIntercept`. -/
theorem polygonLimitConst_eq_paperWedgeIntercept (hpoly : poly.IsStrictlyPosConvex o) :
    polygonLimitConst poly =
      poly.perimeter * ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M,
        (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (vertexAngle poly i)),
          Real.exp (-(r * (y + paperWedgeIntercept y (vertexAngle poly i)))))) := by
  simpa [polygonLimitConst_def] using polygonLimitMomentConst_eq_paperWedgeIntercept hpoly 1

private lemma integrableOn_rpow_mul_exp_neg_mul {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    IntegrableOn (fun r : ℝ ↦ r ^ (γ - 1) * Real.exp (-(c * r))) (Set.Ioi (0 : ℝ)) := by
  have hgam : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (γ - 1)) (Set.Ioi (0 : ℝ)) :=
    Real.GammaIntegral_convergent hγ
  have hcomp : IntegrableOn (fun r : ℝ ↦ Real.exp (-(c * r)) * (c * r) ^ (γ - 1))
      (Set.Ioi (0 : ℝ)) := by
    rw [integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ Real.exp (-x) * x ^ (γ - 1)) 0 hc,
      mul_zero]
    exact hgam
  refine IntegrableOn.congr_fun (hcomp.const_mul (c ^ (γ - 1))⁻¹) (fun r hr ↦ ?_) measurableSet_Ioi
  have hr_nn : 0 ≤ r := (Set.mem_Ioi.mp hr).le
  have hc_pow : c ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  rw [Real.mul_rpow hc.le hr_nn]
  field_simp [hc_pow]

/-- Integrability of `r ↦ r ^ (γ - 1) * (1 - polygonLimitCdf poly r)` on `(0, ∞)` for every
`γ > 0` and strictly positively convex planar polygon `poly`. -/
theorem integrableOn_rpow_mul_one_sub_polygonLimitCdf (hpoly : poly.IsStrictlyPosConvex o)
    {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun r : ℝ ↦ r ^ (γ - 1) * (1 - polygonLimitCdf poly r)) (Set.Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (γ - 1) * (1 - polygonLimitCdf poly r))
      (Set.Ioi (0 : ℝ)) :=
    (continuousOn_id.rpow_const fun r hr ↦ Or.inl (Set.mem_Ioi.mp hr).ne').mul
      (continuousOn_const.sub (continuousOn_polygonLimitCdf hpoly))
  have hdom : IntegrableOn (fun r : ℝ ↦ (M : ℝ) * (r ^ (γ - 1) * Real.exp (-r)))
      (Set.Ioi (0 : ℝ)) := by
    have hbase : IntegrableOn (fun r : ℝ ↦ r ^ (γ - 1) * Real.exp (-r)) (Set.Ioi (0 : ℝ)) := by
      simpa only [one_mul] using integrableOn_rpow_mul_exp_neg_mul hγ zero_lt_one
    exact hbase.const_mul (M : ℝ)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr_pos : 0 < r := Set.mem_Ioi.mp hr
  have hsub_nn : 0 ≤ 1 - polygonLimitCdf poly r :=
    sub_nonneg.mpr (polygonLimitCdf_le_one hpoly hr_pos.le)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le _) hsub_nn)]
  have hle := one_sub_polygonLimitCdf_le hpoly hr_pos.le
  calc r ^ (γ - 1) * (1 - polygonLimitCdf poly r)
      ≤ r ^ (γ - 1) * ((M : ℝ) * Real.exp (-r)) :=
        mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hr_pos.le _)
    _ = (M : ℝ) * (r ^ (γ - 1) * Real.exp (-r)) := by ring

end LimitConstants

/-! ### 2. Uniform exponential tail bound for `n * δ_H(poly.hull ℝ, K_n)` -/

section UniformTailBound

variable {M : ℕ} {o : Orientation ℝ E₂ (Fin 2)} {poly : Polygon E₂ M}

/-- Explicit positive exponential tail decay rate `c > 0` for the rescaled Hausdorff distance
`n * δ_H(poly.hull ℝ, K_n)` associated with a local half-edge radius `δ₀ > 0`. -/
noncomputable def uniformTailDecay (poly : Polygon E₂ M) (δ₀ : ℝ) : ℝ :=
  min (2 / poly.perimeter) (2 * δ₀ / (poly.perimeter * max 1 (Metric.diam (poly.hull ℝ))))

/-- Definitional unfolding of `uniformTailDecay`. -/
theorem uniformTailDecay_def (poly : Polygon E₂ M) (δ₀ : ℝ) :
    uniformTailDecay poly δ₀ =
      min (2 / poly.perimeter) (2 * δ₀ / (poly.perimeter * max 1 (Metric.diam (poly.hull ℝ)))) :=
  rfl

/-- `uniformTailDecay poly δ₀` is strictly positive whenever `poly` is strictly positively convex
and `δ₀ > 0`. -/
theorem uniformTailDecay_pos (hpoly : poly.IsStrictlyPosConvex o) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    0 < uniformTailDecay poly δ₀ := by
  have hP : 0 < poly.perimeter := perimeter_pos hpoly
  have hmax : 0 < max (1 : ℝ) (Metric.diam (poly.hull ℝ)) := lt_max_of_lt_left zero_lt_one
  rw [uniformTailDecay_def]
  exact lt_min (by positivity) (by positivity)

private lemma uniformTailDecay_mul_le (hpoly : poly.IsStrictlyPosConvex o) {δ₀ r : ℝ} {n : ℕ}
    (hδ₀ : 0 < δ₀) (hn : 1 ≤ n) (hr : 0 < r)
    (hρ_le_diam : r / (n : ℝ) ≤ Metric.diam (poly.hull ℝ)) :
    uniformTailDecay poly δ₀ * r ≤ 2 * (n : ℝ) * min (r / (n : ℝ)) δ₀ / poly.perimeter := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hP_pos : 0 < poly.perimeter := perimeter_pos hpoly
  rw [uniformTailDecay_def]
  by_cases hcmp : r / (n : ℝ) ≤ δ₀
  · rw [min_eq_left hcmp]
    calc min (2 / poly.perimeter)
            (2 * δ₀ / (poly.perimeter * max 1 (Metric.diam (poly.hull ℝ)))) * r
        ≤ (2 / poly.perimeter) * r := mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
      _ = 2 * (n : ℝ) * (r / (n : ℝ)) / poly.perimeter := by
          field_simp [hn_pos.ne', hP_pos.ne']
  · rw [min_eq_right (le_of_not_ge hcmp)]
    have hD_pos : 0 < max (1 : ℝ) (Metric.diam (poly.hull ℝ)) := lt_max_of_lt_left zero_lt_one
    have hr_le : r ≤ (n : ℝ) * max (1 : ℝ) (Metric.diam (poly.hull ℝ)) := by
      have h1 : r = (n : ℝ) * (r / (n : ℝ)) := by field_simp [hn_pos.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hρ_le_diam.trans (le_max_right _ _)) hn_pos.le
    calc min (2 / poly.perimeter)
            (2 * δ₀ / (poly.perimeter * max 1 (Metric.diam (poly.hull ℝ)))) * r
        ≤ (2 * δ₀ / (poly.perimeter * max 1 (Metric.diam (poly.hull ℝ)))) *
            ((n : ℝ) * max 1 (Metric.diam (poly.hull ℝ))) :=
          mul_le_mul (min_le_right _ _) hr_le hr.le (by positivity)
      _ = 2 * (n : ℝ) * δ₀ / poly.perimeter := by
          field_simp [hP_pos.ne', hD_pos.ne']

private lemma hausdorffDist_gt_inter_frontier_subset_iUnion_vertexAvoidEvent
    (hpoly : poly.IsStrictlyPosConvex o) {n : ℕ} (hn : 1 ≤ n) {r s : ℝ} (hs_le : s ≤ r / (n : ℝ)) :
    {ω : Fin n → E₂ | r < (n : ℝ) * Metric.hausdorffDist (poly.hull ℝ)
        (Convex.randomBoundaryHull n ω)} ∩
      {ω : Fin n → E₂ | Set.range ω ⊆ frontier (poly.hull ℝ)} ⊆
      ⋃ i : Fin M, vertexAvoidEvent poly n i s s := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hhull_conv : Convex ℝ (poly.hull ℝ) := convex_convexHull ℝ _
  have hhull_cpct : IsCompact (poly.hull ℝ) := (Set.finite_range poly).isCompact_convexHull ℝ
  rintro ω ⟨hEω, hFω⟩
  have hKsub : Convex.randomBoundaryHull n ω ⊆ poly.hull ℝ :=
    Convex.randomBoundaryHull_subset_of_range_subset hhull_conv
      (hFω.trans hhull_cpct.isClosed.frontier_subset)
  have hρ_lt : r / (n : ℝ) < Metric.hausdorffDist (poly.hull ℝ) (Convex.randomBoundaryHull n ω) :=
    (div_lt_iff₀' hn_pos).mpr hEω
  have hex_i : ∃ i : Fin M,
      r / (n : ℝ) < Metric.infDist (poly i) (Convex.randomBoundaryHull n ω) := by
    have : NeZero M := ⟨by have := hpoly.three_le; omega⟩
    by_contra hnot
    push Not at hnot
    exact not_le_of_gt hρ_lt ((hausdorffDist_hull_le_iff poly
      (Convex.convex_randomBoundaryHull n ω) (Convex.nonempty_randomBoundaryHull n ω) hKsub).mpr
      hnot)
  obtain ⟨i, hi⟩ := hex_i
  refine Set.mem_iUnion.mpr ⟨i, fun k ↦ ⟨?_, ?_⟩⟩
  · intro hmem
    obtain ⟨t, ⟨ht0, hts⟩, hteq⟩ := mem_outHalfEdge_iff.mp hmem
    have hdist : dist (poly i) (ω k) ≤ r / (n : ℝ) := by
      rw [← hteq, dist_eq_norm, show poly i - (poly i + t • outUnitVec poly i) =
          -(t • outUnitVec poly i) by module, norm_neg, norm_smul, Real.norm_of_nonneg ht0.le,
        norm_outUnitVec_eq_one hpoly i, mul_one]
      exact hts.trans hs_le
    exact not_le_of_gt hi ((Metric.infDist_le_dist_of_mem
      (subset_convexHull ℝ _ (Set.mem_range_self k))).trans hdist)
  · intro hmem
    obtain ⟨t, ⟨ht0, hts⟩, hteq⟩ := mem_prevHalfEdge_iff.mp hmem
    have hdist : dist (poly i) (ω k) ≤ r / (n : ℝ) := by
      rw [← hteq, dist_eq_norm, show poly i - (poly i + t • prevUnitVec poly i) =
          -(t • prevUnitVec poly i) by module, norm_neg, norm_smul, Real.norm_of_nonneg ht0.le,
        norm_prevUnitVec_eq_one hpoly i, mul_one]
      exact hts.trans hs_le
    exact not_le_of_gt hi ((Metric.infDist_le_dist_of_mem
      (subset_convexHull ℝ _ (Set.mem_range_self k))).trans hdist)

private lemma boundarySampleMeasure_vertexAvoidEvent_diag (hpoly : poly.IsStrictlyPosConvex o)
    {δ₀ s : ℝ} (hδ₀_edge : ∀ i : Fin M, 2 * δ₀ < poly.edgeLength i) (hs_pos : 0 < s)
    (hs_le_δ₀ : s ≤ δ₀) (n : ℕ) (i : Fin M) :
    Convex.boundarySampleMeasure (poly.hull ℝ) n (vertexAvoidEvent poly n i s s) =
      ENNReal.ofReal ((1 - 2 * s / poly.perimeter) ^ n) := by
  have hP_pos : 0 < poly.perimeter := perimeter_pos hpoly
  have : IsProbabilityMeasure (Convex.boundaryUniformMeasure (poly.hull ℝ)) :=
    isProbabilityMeasure_boundaryUniformMeasure_hull hpoly
  have h2s_le_P : 2 * s ≤ poly.perimeter := by
    have h1 : 2 * s ≤ poly.edgeLength i := by linarith [hδ₀_edge i]
    have h2 : poly.edgeLength i ≤ poly.perimeter := by
      rw [Polygon.perimeter_def]
      exact Finset.single_le_sum (fun j _ ↦ (edgeLength_pos_of_isStrictlyPosConvex hpoly j).le)
        (Finset.mem_univ i)
    exact h1.trans h2
  have h1sub_nn : 0 ≤ 1 - 2 * s / poly.perimeter :=
    sub_nonneg.mpr ((div_le_one hP_pos).mpr h2s_le_P)
  let μ := Convex.boundaryUniformMeasure (poly.hull ℝ)
  let U_i : Set E₂ := outHalfEdge poly i s ∪ prevHalfEdge poly i s
  have hU_meas : MeasurableSet U_i :=
    (measurableSet_outHalfEdge hpoly i s).union (measurableSet_prevHalfEdge hpoly i s)
  have hdisj : Disjoint (outHalfEdge poly i s) (prevHalfEdge poly i s) :=
    disjoint_outHalfEdge_prevHalfEdge hpoly hδ₀_edge hs_le_δ₀ hs_le_δ₀ i i
  have hU_val : μ U_i = ENNReal.ofReal (2 * s / poly.perimeter) := by
    rw [measure_union hdisj (measurableSet_prevHalfEdge hpoly i s),
      boundaryUniformMeasure_outHalfEdge hpoly i (by linarith [hδ₀_edge i]),
      boundaryUniformMeasure_prevHalfEdge hpoly i (by linarith [hδ₀_edge ((finRotate M).symm i)]),
      ← ENNReal.ofReal_add (div_nonneg hs_pos.le hP_pos.le) (div_nonneg hs_pos.le hP_pos.le)]
    congr 1; ring
  have hUc_val : μ U_iᶜ = ENNReal.ofReal (1 - 2 * s / poly.perimeter) := by
    rw [measure_compl hU_meas (measure_ne_top μ U_i), measure_univ, hU_val,
      ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (by positivity)]
  rw [vertexAvoidEvent_eq_pi, show Convex.boundarySampleMeasure (poly.hull ℝ) n =
      Measure.pi (fun _ : Fin n ↦ μ) from rfl, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow h1sub_nn]
  change μ U_iᶜ ^ n = _
  rw [hUc_val]

/-- **Uniform exponential tail bound**: for any strictly positively convex planar polygon `poly`,
any local half-edge radius `δ₀ > 0` satisfying `∀ i, 2 * δ₀ < poly.edgeLength i`, every `1 ≤ n`,
and every `r > 0`,
`ℙ(n * δ_H(poly.hull ℝ, K_n) > r) ≤ M * exp (-uniformTailDecay poly δ₀ * r)`. -/
theorem boundarySampleMeasure_lt_mul_hausdorffDist_toReal_le (hpoly : poly.IsStrictlyPosConvex o)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀_edge : ∀ i : Fin M, 2 * δ₀ < poly.edgeLength i)
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    (Convex.boundarySampleMeasure (poly.hull ℝ) n
      {ω : Fin n → E₂ | r < (n : ℝ) * Metric.hausdorffDist (poly.hull ℝ)
        (Convex.randomBoundaryHull n ω)}).toReal ≤
      (M : ℝ) * Real.exp (-(uniformTailDecay poly δ₀ * r)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hP_pos : 0 < poly.perimeter := perimeter_pos hpoly
  let μ_n := Convex.boundarySampleMeasure (poly.hull ℝ) n
  let E : Set (Fin n → E₂) :=
    {ω | r < (n : ℝ) * Metric.hausdorffDist (poly.hull ℝ) (Convex.randomBoundaryHull n ω)}
  set ρ : ℝ := r / (n : ℝ)
  have hhull_conv : Convex ℝ (poly.hull ℝ) := convex_convexHull ℝ _
  have hhull_cpct : IsCompact (poly.hull ℝ) := (Set.finite_range poly).isCompact_convexHull ℝ
  by_cases hdiam : Metric.diam (poly.hull ℝ) < ρ
  · have hae := Convex.ae_hausdorffDist_randomBoundaryHull_le_diam hhull_conv hhull_cpct hn
    have hE_zero : μ_n E = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      change ¬ Metric.hausdorffDist (poly.hull ℝ) (Convex.randomBoundaryHull n ω) ≤
        Metric.diam (poly.hull ℝ)
      exact not_le_of_gt (hdiam.trans ((div_lt_iff₀' hn_pos).mpr hω))
    change (μ_n E).toReal ≤ _
    rw [hE_zero, ENNReal.toReal_zero]; positivity
  · have hρ_le_diam : ρ ≤ Metric.diam (poly.hull ℝ) := not_lt.mp hdiam
    set s : ℝ := min ρ δ₀
    have hs_pos : 0 < s := lt_min (div_pos hr hn_pos) hδ₀
    have hexp_le : uniformTailDecay poly δ₀ * r ≤ 2 * (n : ℝ) * s / poly.perimeter :=
      uniformTailDecay_mul_le hpoly hδ₀ hn hr hρ_le_diam
    let F : Set (Fin n → E₂) := {ω | Set.range ω ⊆ frontier (poly.hull ℝ)}
    have hFc_zero : μ_n Fᶜ = 0 :=
      ae_iff.mp (Convex.ae_range_subset_frontier_boundarySampleMeasure (poly.hull ℝ) n)
    have hsub := hausdorffDist_gt_inter_frontier_subset_iUnion_vertexAvoidEvent hpoly hn
      (min_le_left ρ δ₀)
    have h2s_le_P : 2 * s ≤ poly.perimeter := by
      have i0 : Fin M := ⟨0, by have := hpoly.three_le; omega⟩
      have h1 : 2 * s ≤ poly.edgeLength i0 := by linarith [hδ₀_edge i0, min_le_right ρ δ₀]
      have h2 : poly.edgeLength i0 ≤ poly.perimeter := by
        rw [Polygon.perimeter_def]
        exact Finset.single_le_sum (fun j _ ↦ (edgeLength_pos_of_isStrictlyPosConvex hpoly j).le)
          (Finset.mem_univ i0)
      exact h1.trans h2
    have h1sub_nn : 0 ≤ 1 - 2 * s / poly.perimeter :=
      sub_nonneg.mpr ((div_le_one hP_pos).mpr h2s_le_P)
    have hmeas_le : μ_n E ≤ ENNReal.ofReal ((M : ℝ) * (1 - 2 * s / poly.perimeter) ^ n) := by
      calc μ_n E ≤ μ_n (E ∩ F ∪ Fᶜ) := measure_mono fun ω hω ↦
              (Classical.em (ω ∈ F)).elim (fun hf ↦ Or.inl ⟨hω, hf⟩) Or.inr
        _ ≤ μ_n (E ∩ F) + μ_n Fᶜ := measure_union_le _ _
        _ = μ_n (E ∩ F) := by rw [hFc_zero, add_zero]
        _ ≤ μ_n (⋃ i : Fin M, vertexAvoidEvent poly n i s s) := measure_mono hsub
        _ ≤ ∑ i : Fin M, μ_n (vertexAvoidEvent poly n i s s) := measure_iUnion_fintype_le _ _
        _ = ∑ _i : Fin M, ENNReal.ofReal ((1 - 2 * s / poly.perimeter) ^ n) :=
            Finset.sum_congr rfl fun i _ ↦
              boundarySampleMeasure_vertexAvoidEvent_diag hpoly hδ₀_edge hs_pos
                (min_le_right ρ δ₀) n i
        _ = ENNReal.ofReal ((M : ℝ) * (1 - 2 * s / poly.perimeter) ^ n) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
    have htoReal_le : (μ_n E).toReal ≤ (M : ℝ) * (1 - 2 * s / poly.perimeter) ^ n := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
      rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg M) (pow_nonneg h1sub_nn n))] at h
    have hpow_le : (1 - 2 * s / poly.perimeter) ^ n ≤
        Real.exp (-(uniformTailDecay poly δ₀ * r)) := by
      have hstep : 1 - 2 * s / poly.perimeter ≤ Real.exp (-(2 * s / poly.perimeter)) := by
        linarith [Real.add_one_le_exp (-(2 * s / poly.perimeter))]
      calc (1 - 2 * s / poly.perimeter) ^ n
          ≤ (Real.exp (-(2 * s / poly.perimeter))) ^ n := pow_le_pow_left₀ h1sub_nn hstep n
        _ = Real.exp (-(2 * (n : ℝ) * s / poly.perimeter)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(uniformTailDecay poly δ₀ * r)) :=
            Real.exp_le_exp.mpr (neg_le_neg hexp_le)
    exact htoReal_le.trans (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg M))

/-- Existence of a uniform exponential tail decay rate `c > 0` for `n * δ_H(poly.hull ℝ, K_n)`. -/
theorem exists_uniform_exponential_tail_bound (hpoly : poly.IsStrictlyPosConvex o) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 1 ≤ n → ∀ {r : ℝ}, 0 < r →
      (Convex.boundarySampleMeasure (poly.hull ℝ) n
        {ω : Fin n → E₂ | r < (n : ℝ) * Metric.hausdorffDist (poly.hull ℝ)
          (Convex.randomBoundaryHull n ω)}).toReal ≤ (M : ℝ) * Real.exp (-(c * r)) := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_edge, -⟩ := exists_localization_radius hpoly
  exact ⟨uniformTailDecay poly δ₀, uniformTailDecay_pos hpoly hδ₀_pos,
    fun _ hn _ hr ↦ boundarySampleMeasure_lt_mul_hausdorffDist_toReal_le hpoly hδ₀_pos hδ₀_edge
      hn hr⟩

end UniformTailBound

/-! ### 3. Convergence of all positive moments and expected Hausdorff distance -/

section MomentConvergence

variable {M : ℕ} {o : Orientation ℝ E₂ (Fin 2)} {poly : Polygon E₂ M}

/-- Layer-cake identity for the `γ`-th moment of the rescaled Hausdorff distance
`n * δ_H(poly.hull ℝ, K_n)`. -/
private lemma rpow_mul_integral_eq_tail_integral (hpoly : poly.IsStrictlyPosConvex o)
    {γ : ℝ} (hγ : 0 < γ) {c : ℝ} (hc : 0 < c)
    (htail : ∀ (n : ℕ), 1 ≤ n → ∀ {r : ℝ}, 0 < r →
      (Convex.boundarySampleMeasure (poly.hull ℝ) n
        {ω : Fin n → E₂ | r < (n : ℝ) * Metric.hausdorffDist (poly.hull ℝ)
          (Convex.randomBoundaryHull n ω)}).toReal ≤ (M : ℝ) * Real.exp (-(c * r)))
    {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ γ *
        ∫ ω : Fin n → E₂, (Metric.hausdorffDist (poly.hull ℝ)
          (Convex.randomBoundaryHull n ω)) ^ γ ∂Convex.boundarySampleMeasure (poly.hull ℝ) n =
      γ * ∫ r in Set.Ioi (0 : ℝ), r ^ (γ - 1) *
        (Convex.boundarySampleMeasure (poly.hull ℝ) n
          {ω : Fin n → E₂ | r < (n : ℝ) * Metric.hausdorffDist (poly.hull ℝ)
            (Convex.randomBoundaryHull n ω)}).toReal := by
  let μ_n := Convex.boundarySampleMeasure (poly.hull ℝ) n
  have : IsProbabilityMeasure μ_n := isProbabilityMeasure_boundarySampleMeasure_hull hpoly n
  let X : (Fin n → E₂) → ℝ := fun ω ↦
    (n : ℝ) * Metric.hausdorffDist (poly.hull ℝ) (Convex.randomBoundaryHull n ω)
  have hX_meas : Measurable X :=
    measurable_const.mul (Convex.measurable_hausdorffDist_randomBoundaryHull (poly.hull ℝ) n)
  have hX_nn : ∀ ω, 0 ≤ X ω := fun ω ↦
    mul_nonneg (Nat.cast_nonneg n) Metric.hausdorffDist_nonneg
  have hpow_eq : (n : ℝ) ^ γ * ∫ ω, (Metric.hausdorffDist (poly.hull ℝ)
        (Convex.randomBoundaryHull n ω)) ^ γ ∂μ_n = ∫ ω, (X ω) ^ γ ∂μ_n := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact (Real.mul_rpow (Nat.cast_nonneg n) Metric.hausdorffDist_nonneg).symm
  let g : ℝ → ℝ := fun r ↦ r ^ (γ - 1) * (μ_n {ω | r < X ω}).toReal
  have hg_meas : Measurable g := by
    have hanti : Antitone (fun r : ℝ ↦ (μ_n {ω | r < X ω}).toReal) := fun r₁ r₂ hr ↦
      ENNReal.toReal_mono (measure_ne_top μ_n _)
        (measure_mono fun ω (hω : r₂ < X ω) ↦ hr.trans_lt hω)
    exact (measurable_id.pow_const (γ - 1)).mul hanti.measurable
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    refine ((integrableOn_rpow_mul_exp_neg_mul hγ hc).const_mul (M : ℝ)).mono'
      hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_pos : 0 < r := Set.mem_Ioi.mp hr
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le _) ENNReal.toReal_nonneg)]
    have hle := htail n hn hr_pos
    calc r ^ (γ - 1) * (μ_n {ω | r < X ω}).toReal
        ≤ r ^ (γ - 1) * ((M : ℝ) * Real.exp (-(c * r))) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hr_pos.le _)
      _ = (M : ℝ) * (r ^ (γ - 1) * Real.exp (-(c * r))) := by ring
  have hlint_eq : ∫⁻ r in Set.Ioi (0 : ℝ), μ_n {ω | r < X ω} * ENNReal.ofReal (r ^ (γ - 1)) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (g r) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ_n _),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm]
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hr).le _) ENNReal.toReal_nonneg
  rw [hpow_eq,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hX_nn ω) γ)
      (hX_meas.pow_const γ).aestronglyMeasurable,
    lintegral_rpow_eq_lintegral_meas_lt_mul μ_n (Filter.Eventually.of_forall hX_nn)
      hX_meas.aemeasurable hγ,
    hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ.le,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hr).le _) ENNReal.toReal_nonneg)]

/-- Higher-moment convergence: for any strictly positively convex planar polygon `poly` and every
`γ > 0`, `n ^ γ * 𝔼[δ_H(poly.hull ℝ, K_n) ^ γ] → polygonLimitMomentConst poly γ` as `n → ∞`. -/
theorem tendsto_rpow_mul_integral_hausdorffDist_polygon (hpoly : poly.IsStrictlyPosConvex o)
    {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ γ *
        ∫ ω : Fin n → E₂, (Metric.hausdorffDist (poly.hull ℝ)
          (Convex.randomBoundaryHull n ω)) ^ γ ∂Convex.boundarySampleMeasure (poly.hull ℝ) n)
      Filter.atTop
      (nhds (polygonLimitMomentConst poly γ)) := by
  obtain ⟨c, hc_pos, htail⟩ := exists_uniform_exponential_tail_bound hpoly
  set P : ℝ := poly.perimeter
  have hP_pos : 0 < P := perimeter_pos hpoly
  let F : ℕ → ℝ → ℝ := fun n r ↦ r ^ (γ - 1) *
    (Convex.boundarySampleMeasure (poly.hull ℝ) n
      {ω : Fin n → E₂ | r < (n : ℝ) * Metric.hausdorffDist (poly.hull ℝ)
        (Convex.randomBoundaryHull n ω)}).toReal
  let f : ℝ → ℝ := fun r ↦ r ^ (γ - 1) * (1 - polygonLimitCdf poly (r / P))
  have hF_lim : Filter.Tendsto (fun n : ℕ ↦ ∫ r in Set.Ioi (0 : ℝ), F (n + 1) r) Filter.atTop
      (nhds (∫ r in Set.Ioi (0 : ℝ), f r)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun r : ℝ ↦ (M : ℝ) * (r ^ (γ - 1) * Real.exp (-(c * r)))) ?_ ?_ ?_ ?_
    · intro n
      have : IsProbabilityMeasure (Convex.boundarySampleMeasure (poly.hull ℝ) (n + 1)) :=
        isProbabilityMeasure_boundarySampleMeasure_hull hpoly (n + 1)
      have hanti : Antitone (fun r : ℝ ↦
          (Convex.boundarySampleMeasure (poly.hull ℝ) (n + 1)
            {ω : Fin (n + 1) → E₂ | r < ((n + 1 : ℕ) : ℝ) * Metric.hausdorffDist (poly.hull ℝ)
              (Convex.randomBoundaryHull (n + 1) ω)}).toReal) := fun r₁ r₂ hr ↦
        ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono fun ω (hω : r₂ < _) ↦ hr.trans_lt hω)
      exact ((measurable_id.pow_const (γ - 1)).mul hanti.measurable).aestronglyMeasurable
    · exact (integrableOn_rpow_mul_exp_neg_mul hγ hc_pos).const_mul (M : ℝ)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := Set.mem_Ioi.mp hr
      dsimp only [F]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le _) ENNReal.toReal_nonneg)]
      have hle := htail (n + 1) (Nat.succ_pos n) hr_pos
      calc r ^ (γ - 1) * _
          ≤ r ^ (γ - 1) * ((M : ℝ) * Real.exp (-(c * r))) :=
            mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hr_pos.le _)
        _ = (M : ℝ) * (r ^ (γ - 1) * Real.exp (-(c * r))) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := Set.mem_Ioi.mp hr
      have hcpl : ∀ n : ℕ,
          (Convex.boundarySampleMeasure (poly.hull ℝ) n
            {ω : Fin n → E₂ | r < (n : ℝ) * Metric.hausdorffDist (poly.hull ℝ)
              (Convex.randomBoundaryHull n ω)}).toReal =
            1 - (Convex.boundarySampleMeasure (poly.hull ℝ) n
              {ω : Fin n → E₂ | (n : ℝ) * Metric.hausdorffDist (poly.hull ℝ)
                (Convex.randomBoundaryHull n ω) ≤ r}).toReal := fun n ↦ by
        have : IsProbabilityMeasure (Convex.boundarySampleMeasure (poly.hull ℝ) n) :=
          isProbabilityMeasure_boundarySampleMeasure_hull hpoly n
        let S : Set (Fin n → E₂) :=
          {ω | (n : ℝ) * Metric.hausdorffDist (poly.hull ℝ) (Convex.randomBoundaryHull n ω) ≤ r}
        have hS_meas : MeasurableSet S := measurableSet_le
          (measurable_const.mul
            (Convex.measurable_hausdorffDist_randomBoundaryHull (poly.hull ℝ) n))
          measurable_const
        have heq : {ω : Fin n → E₂ | r < (n : ℝ) * Metric.hausdorffDist (poly.hull ℝ)
            (Convex.randomBoundaryHull n ω)} = Sᶜ := by
          ext ω; simp [S, not_le]
        rw [heq, measure_compl hS_meas (measure_ne_top _ S), measure_univ,
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      have hprob_lim := tendsto_boundarySampleMeasure_hausdorffDist_le_toReal hpoly hr_pos
      have htail_lim : Filter.Tendsto
          (fun n : ℕ ↦ (Convex.boundarySampleMeasure (poly.hull ℝ) n
            {ω : Fin n → E₂ | r < (n : ℝ) * Metric.hausdorffDist (poly.hull ℝ)
              (Convex.randomBoundaryHull n ω)}).toReal)
          Filter.atTop (nhds (1 - polygonLimitCdf poly (r / P))) := by
        simp_rw [hcpl]
        exact tendsto_const_nhds.sub hprob_lim
      exact (tendsto_const_nhds.mul htail_lim).comp (Filter.tendsto_add_atTop_nat 1)
  -- Change variable `r = P * u` to match `polygonLimitMomentConst poly γ`
  have hchange : γ * ∫ r in Set.Ioi (0 : ℝ), f r = polygonLimitMomentConst poly γ := by
    have hcomp := integral_comp_mul_left_Ioi f 0 hP_pos
    rw [mul_zero, smul_eq_mul] at hcomp
    have hscaled : ∫ r in Set.Ioi (0 : ℝ), f r = P * ∫ u in Set.Ioi (0 : ℝ), f (P * u) := by
      have hmul := congrArg (P * ·) hcomp
      rw [← mul_assoc, mul_inv_cancel₀ hP_pos.ne', one_mul] at hmul
      exact hmul.symm
    have hcongr : ∫ u in Set.Ioi (0 : ℝ), f (P * u) =
        P ^ (γ - 1) * ∫ u in Set.Ioi (0 : ℝ), u ^ (γ - 1) * (1 - polygonLimitCdf poly u) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_nn : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      dsimp only [f]
      rw [Real.mul_rpow hP_pos.le hu_nn, mul_div_cancel_left₀ u hP_pos.ne', mul_assoc]
    have hPpow : P * P ^ (γ - 1) = P ^ γ := by
      calc P * P ^ (γ - 1) = P ^ (1 : ℝ) * P ^ (γ - 1) := by rw [Real.rpow_one]
        _ = P ^ (1 + (γ - 1)) := (Real.rpow_add hP_pos 1 (γ - 1)).symm
        _ = P ^ γ := by rw [add_sub_cancel]
    rw [hscaled, hcongr, polygonLimitMomentConst_def]
    calc γ * (P * (P ^ (γ - 1) *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (γ - 1) * (1 - polygonLimitCdf poly u)))
        = γ * (P * P ^ (γ - 1)) *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (γ - 1) * (1 - polygonLimitCdf poly u) := by ring
      _ = γ * P ^ γ *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (γ - 1) * (1 - polygonLimitCdf poly u) := by rw [hPpow]
  rw [← Filter.tendsto_add_atTop_iff_nat 1, ← hchange]
  refine (tendsto_const_nhds.mul hF_lim).congr fun n ↦ ?_
  exact (rpow_mul_integral_eq_tail_integral hpoly hγ hc_pos htail (Nat.succ_pos n)).symm

/-- Higher-moment convergence (explicit rationalized formula): convergence of
`n ^ γ * 𝔼[δ_H(poly.hull ℝ, K_n) ^ γ]` to the `paperWedgeIntercept` integral formula. -/
theorem tendsto_rpow_mul_integral_hausdorffDist_paperWedgeIntercept
    (hpoly : poly.IsStrictlyPosConvex o) {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ γ *
        ∫ ω : Fin n → E₂, (Metric.hausdorffDist (poly.hull ℝ)
          (Convex.randomBoundaryHull n ω)) ^ γ ∂Convex.boundarySampleMeasure (poly.hull ℝ) n)
      Filter.atTop
      (nhds (γ * poly.perimeter ^ γ * ∫ r in Set.Ioi (0 : ℝ), r ^ (γ - 1) * (1 - ∏ i : Fin M,
        (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (vertexAngle poly i)),
          Real.exp (-(r * (y + paperWedgeIntercept y (vertexAngle poly i)))))))) := by
  rw [← polygonLimitMomentConst_eq_paperWedgeIntercept hpoly γ]
  exact tendsto_rpow_mul_integral_hausdorffDist_polygon hpoly hγ

/-- Expected Hausdorff distance limit on planar polygons: for any strictly positively convex planar
polygon `poly`, `n * 𝔼[δ_H(poly.hull ℝ, K_n)] → polygonLimitConst poly` as `n → ∞`. -/
theorem tendsto_mul_integral_hausdorffDist_polygon (hpoly : poly.IsStrictlyPosConvex o) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) *
        ∫ ω : Fin n → E₂, Metric.hausdorffDist (poly.hull ℝ)
          (Convex.randomBoundaryHull n ω) ∂Convex.boundarySampleMeasure (poly.hull ℝ) n)
      Filter.atTop
      (nhds (polygonLimitConst poly)) := by
  simpa [polygonLimitConst_def] using
    tendsto_rpow_mul_integral_hausdorffDist_polygon hpoly zero_lt_one

/-- Expected Hausdorff distance limit (explicit rationalized formula): for any strictly positively
convex planar polygon `poly`, `n * 𝔼[δ_H(poly.hull ℝ, K_n)]` converges to
`|∂Q| * ∫_0^∞ (1 - ∏_i (1 - r * ∫_{ℓ_{α_i}}^∞ exp (-r * (y + h(y, α_i))) dy)) dr`
with `h = paperWedgeIntercept`. -/
theorem tendsto_mul_integral_hausdorffDist_paperWedgeIntercept
    (hpoly : poly.IsStrictlyPosConvex o) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) *
        ∫ ω : Fin n → E₂, Metric.hausdorffDist (poly.hull ℝ)
          (Convex.randomBoundaryHull n ω) ∂Convex.boundarySampleMeasure (poly.hull ℝ) n)
      Filter.atTop
      (nhds (poly.perimeter * ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M,
        (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (vertexAngle poly i)),
          Real.exp (-(r * (y + paperWedgeIntercept y (vertexAngle poly i)))))))) := by
  rw [← polygonLimitConst_eq_paperWedgeIntercept hpoly]
  exact tendsto_mul_integral_hausdorffDist_polygon hpoly

/-- `Filter.limUnder` evaluation of the expected Hausdorff distance limit on planar polygons. -/
theorem tendsto_mul_integral_hausdorffDist_polygon_limUnder (hpoly : poly.IsStrictlyPosConvex o) :
    Filter.limUnder Filter.atTop
        (fun n : ℕ ↦ (n : ℝ) *
          ∫ ω : Fin n → E₂, Metric.hausdorffDist (poly.hull ℝ)
            (Convex.randomBoundaryHull n ω) ∂Convex.boundarySampleMeasure (poly.hull ℝ) n) =
      polygonLimitConst poly :=
  (tendsto_mul_integral_hausdorffDist_polygon hpoly).limUnder_eq

end MomentConvergence

/-! ### 4. Obtuse-angle and regular `M`-gon asymptotics, and concrete square witness -/

section Corollaries

variable {M : ℕ} {o : Orientation ℝ E₂ (Fin 2)} {poly : Polygon E₂ M}

/-- Two-sided asymptotics for polygons with all interior angles `≥ π / 2`: for any strictly
positively convex planar polygon `poly` satisfying `π / 2 ≤ vertexAngle poly i`,
`n * 𝔼[δ_H(poly.hull ℝ, K_n)] → polygonLimitConst poly` with
`(1 / 5) * polygonObtuseAsymptoticConst poly ≤ polygonLimitConst poly ≤
polygonObtuseAsymptoticConst poly`. -/
theorem corollary_asymptotics_polygon (hpoly : poly.IsStrictlyPosConvex o)
    (hα : ∀ i : Fin M, Real.pi / 2 ≤ vertexAngle poly i) :
    Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ) *
          ∫ ω : Fin n → E₂, Metric.hausdorffDist (poly.hull ℝ)
            (Convex.randomBoundaryHull n ω) ∂Convex.boundarySampleMeasure (poly.hull ℝ) n)
        Filter.atTop (nhds (polygonLimitConst poly)) ∧
      (1 / 5 : ℝ) * polygonObtuseAsymptoticConst poly ≤ polygonLimitConst poly ∧
      polygonLimitConst poly ≤ polygonObtuseAsymptoticConst poly := by
  obtain ⟨hlo, hhi⟩ := polygon_obtuse_limit_integral_bounds hpoly hα
  rw [← polygonLimitConst_eq_wedgeIntercept] at hlo hhi
  exact ⟨tendsto_mul_integral_hausdorffDist_polygon hpoly, hlo, hhi⟩

/-- `Filter.limUnder` form of the two-sided asymptotics for polygons with interior angles
`≥ π / 2`. -/
theorem corollary_asymptotics_polygon_limUnder (hpoly : poly.IsStrictlyPosConvex o)
    (hα : ∀ i : Fin M, Real.pi / 2 ≤ vertexAngle poly i) :
    (1 / 5 : ℝ) * polygonObtuseAsymptoticConst poly ≤
        Filter.limUnder Filter.atTop
          (fun n : ℕ ↦ (n : ℝ) *
            ∫ ω : Fin n → E₂, Metric.hausdorffDist (poly.hull ℝ)
              (Convex.randomBoundaryHull n ω) ∂Convex.boundarySampleMeasure (poly.hull ℝ) n) ∧
      Filter.limUnder Filter.atTop
          (fun n : ℕ ↦ (n : ℝ) *
            ∫ ω : Fin n → E₂, Metric.hausdorffDist (poly.hull ℝ)
              (Convex.randomBoundaryHull n ω) ∂Convex.boundarySampleMeasure (poly.hull ℝ) n) ≤
        polygonObtuseAsymptoticConst poly := by
  rw [tendsto_mul_integral_hausdorffDist_polygon_limUnder hpoly]
  exact (corollary_asymptotics_polygon hpoly hα).2

/-- Every nondegenerate regular `M`-gon (`3 ≤ M`, `poly.HasNondegenerateEdges`, `poly.IsRegular o`)
is strictly positively convex with respect to either `o` or `-o`. -/
theorem isStrictlyPosConvex_or_neg_of_isRegular (hM : 3 ≤ M) (hnd : poly.HasNondegenerateEdges)
    (hreg : poly.IsRegular o) :
    poly.IsStrictlyPosConvex o ∨ poly.IsStrictlyPosConvex (-o) := by
  let b : OrthonormalBasis (Fin 2) ℝ E₂ := o.finOrthonormalBasis (by decide) Fact.out
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation (by decide) Fact.out
  let i₀ : Fin M := ⟨0, by omega⟩
  rcases (Polygon.isRegular_iff_exists_regularOfBasis hb).mp hreg with
      ⟨c, r, θ₀, hr, rfl⟩ | ⟨c, r, θ₀, hr, hrev⟩
  · have hr_pos : 0 < r := hr.lt_of_ne' fun hr0 ↦
      hnd i₀ (by subst hr0; simp [Polygon.regularOfBasis_apply])
    exact Or.inl (Polygon.isStrictlyPosConvex_regularOfBasis hb hM c hr_pos θ₀)
  · have hr_pos : 0 < r := hr.lt_of_ne' fun hr0 ↦ by
      subst hr0
      have hk := hnd (-finRotate M i₀)
      rw [Fin.finRotate_neg_finRotate] at hk
      apply hk
      have h1 : poly.reverse (finRotate M i₀) = c := by
        rw [hrev]; simp [Polygon.regularOfBasis_apply]
      have h2 : poly.reverse i₀ = c := by
        rw [hrev]; simp [Polygon.regularOfBasis_apply]
      simpa [Polygon.reverse_apply] using h1.trans h2.symm
    have hrev_conv : poly.reverse.IsStrictlyPosConvex o :=
      hrev ▸ Polygon.isStrictlyPosConvex_regularOfBasis hb hM c hr_pos θ₀
    have hneg_conv : poly.IsStrictlyPosConvex (-o) := by
      have hiff := Polygon.isStrictlyPosConvex_reverse_neg_orientation_iff (-o) poly
      rw [neg_neg] at hiff
      exact hiff.mp hrev_conv
    exact Or.inr hneg_conv

/-- Higher-moment convergence for any nondegenerate regular `M`-gon (`3 ≤ M`, either
orientation). -/
theorem tendsto_rpow_mul_integral_hausdorffDist_of_isRegular (hM : 3 ≤ M)
    (hnd : poly.HasNondegenerateEdges) (hreg : poly.IsRegular o) {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ γ *
        ∫ ω : Fin n → E₂, (Metric.hausdorffDist (poly.hull ℝ)
          (Convex.randomBoundaryHull n ω)) ^ γ ∂Convex.boundarySampleMeasure (poly.hull ℝ) n)
      Filter.atTop
      (nhds (polygonLimitMomentConst poly γ)) := by
  rcases isStrictlyPosConvex_or_neg_of_isRegular hM hnd hreg with hpos | hneg
  · exact tendsto_rpow_mul_integral_hausdorffDist_polygon hpos hγ
  · exact tendsto_rpow_mul_integral_hausdorffDist_polygon hneg hγ

/-- First-moment convergence for any nondegenerate regular `M`-gon (`3 ≤ M`, either
orientation). -/
theorem tendsto_mul_integral_hausdorffDist_of_isRegular (hM : 3 ≤ M)
    (hnd : poly.HasNondegenerateEdges) (hreg : poly.IsRegular o) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) *
        ∫ ω : Fin n → E₂, Metric.hausdorffDist (poly.hull ℝ)
          (Convex.randomBoundaryHull n ω) ∂Convex.boundarySampleMeasure (poly.hull ℝ) n)
      Filter.atTop
      (nhds (polygonLimitConst poly)) := by
  simpa [polygonLimitConst_def] using
    tendsto_rpow_mul_integral_hausdorffDist_of_isRegular hM hnd hreg zero_lt_one

/-- Regular `M`-gon asymptotics (explicit constants): for every nondegenerate regular `M`-gon
(`4 ≤ M`, either orientation), `n * 𝔼[δ_H(poly.hull ℝ, K_n)] → polygonLimitConst poly` and
`(4 / 5) * |∂poly| * (log M / M) ≤ polygonLimitConst poly ≤ (4 * π) * |∂poly| * (log M / M)`. -/
theorem corollary_regular_polygon_asymptotics (hM : 4 ≤ M) (hnd : poly.HasNondegenerateEdges)
    (hreg : poly.IsRegular o) :
    Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ) *
          ∫ ω : Fin n → E₂, Metric.hausdorffDist (poly.hull ℝ)
            (Convex.randomBoundaryHull n ω) ∂Convex.boundarySampleMeasure (poly.hull ℝ) n)
        Filter.atTop (nhds (polygonLimitConst poly)) ∧
      (4 / 5 : ℝ) * poly.perimeter * (Real.log (M : ℝ) / (M : ℝ)) ≤ polygonLimitConst poly ∧
      polygonLimitConst poly ≤ (4 * Real.pi) * poly.perimeter * (Real.log (M : ℝ) / (M : ℝ)) := by
  obtain ⟨hlo, hhi⟩ := regular_polygon_limit_integral_bounds hM hnd hreg
  rw [← polygonLimitConst_eq_wedgeIntercept] at hlo hhi
  exact ⟨tendsto_mul_integral_hausdorffDist_of_isRegular (by omega) hnd hreg, hlo, hhi⟩

/-- `Filter.limUnder` form of the regular `M`-gon asymptotics. -/
theorem corollary_regular_polygon_asymptotics_limUnder (hM : 4 ≤ M)
    (hnd : poly.HasNondegenerateEdges) (hreg : poly.IsRegular o) :
    (4 / 5 : ℝ) * poly.perimeter * (Real.log (M : ℝ) / (M : ℝ)) ≤
        Filter.limUnder Filter.atTop
          (fun n : ℕ ↦ (n : ℝ) *
            ∫ ω : Fin n → E₂, Metric.hausdorffDist (poly.hull ℝ)
              (Convex.randomBoundaryHull n ω) ∂Convex.boundarySampleMeasure (poly.hull ℝ) n) ∧
      Filter.limUnder Filter.atTop
          (fun n : ℕ ↦ (n : ℝ) *
            ∫ ω : Fin n → E₂, Metric.hausdorffDist (poly.hull ℝ)
              (Convex.randomBoundaryHull n ω) ∂Convex.boundarySampleMeasure (poly.hull ℝ) n) ≤
        (4 * Real.pi) * poly.perimeter * (Real.log (M : ℝ) / (M : ℝ)) := by
  have hlim := (tendsto_mul_integral_hausdorffDist_of_isRegular (by omega) hnd hreg).limUnder_eq
  rw [hlim]
  exact (corollary_regular_polygon_asymptotics hM hnd hreg).2

/-- Regular `M`-gon asymptotics (uniform absolute constants): there exist absolute constants
`0 < c₁ ≤ c₂` independent of `M` and the regular polygon such that for every nondegenerate regular
`M`-gon (`4 ≤ M`), `n * 𝔼[δ_H(poly.hull ℝ, K_n)] → polygonLimitConst poly` with
`c₁ * |∂poly| * (log M / M) ≤ polygonLimitConst poly ≤ c₂ * |∂poly| * (log M / M)`. -/
theorem corollary_regular_polygon_exists_constants :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (M : ℕ), 4 ≤ M → ∀ (o : Orientation ℝ E₂ (Fin 2)) (poly : Polygon E₂ M),
        poly.HasNondegenerateEdges → poly.IsRegular o →
          Filter.Tendsto
              (fun n : ℕ ↦ (n : ℝ) *
                ∫ ω : Fin n → E₂, Metric.hausdorffDist (poly.hull ℝ)
                  (Convex.randomBoundaryHull n ω) ∂Convex.boundarySampleMeasure (poly.hull ℝ) n)
              Filter.atTop (nhds (polygonLimitConst poly)) ∧
            c₁ * poly.perimeter * (Real.log (M : ℝ) / (M : ℝ)) ≤ polygonLimitConst poly ∧
            polygonLimitConst poly ≤ c₂ * poly.perimeter * (Real.log (M : ℝ) / (M : ℝ)) :=
  ⟨4 / 5, 4 * Real.pi, by norm_num, by linarith [Real.two_le_pi],
    fun _ hM _ _ hnd hreg ↦ corollary_regular_polygon_asymptotics hM hnd hreg⟩

/-- Concrete active non-vacuity witness on the unit-circumradius square `Polygon.regular 4 0 1 0`:
jointly satisfies strict positive convexity, edge nondegeneracy, regularity, expected Hausdorff
distance convergence, and both the obtuse-angle and regular `M`-gon asymptotic bounds. -/
theorem regular_four_strictlyPosConvex_and_limit :
    let Q := Polygon.regular 4 (0 : E₂) 1 0
    Q.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation ∧
      Q.HasNondegenerateEdges ∧
      Q.IsRegular EuclideanGeometry.stdPlaneOrientation ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ) *
          ∫ ω : Fin n → E₂, Metric.hausdorffDist (Q.hull ℝ)
            (Convex.randomBoundaryHull n ω) ∂Convex.boundarySampleMeasure (Q.hull ℝ) n)
        Filter.atTop (nhds (polygonLimitConst Q)) ∧
      ((1 / 5 : ℝ) * ((25 / 3 : ℝ) * Real.sqrt 2) ≤ polygonLimitConst Q ∧
        polygonLimitConst Q ≤ (25 / 3 : ℝ) * Real.sqrt 2) ∧
      ((4 / 5 : ℝ) * (4 * Real.sqrt 2) * (Real.log (4 : ℝ) / (4 : ℝ)) ≤ polygonLimitConst Q ∧
        polygonLimitConst Q ≤
          (4 * Real.pi) * (4 * Real.sqrt 2) * (Real.log (4 : ℝ) / (4 : ℝ))) := by
  intro Q
  have hsq : Q.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation :=
    Polygon.isStrictlyPosConvex_regular (n := 4) (by omega) 0 zero_lt_one 0
  have hnd : Q.HasNondegenerateEdges :=
    fun i h ↦ (edgeLength_pos_of_isStrictlyPosConvex hsq i).ne'
      (by rw [Polygon.edgeLength_def, h, dist_self])
  have hreg : Q.IsRegular EuclideanGeometry.stdPlaneOrientation :=
    Polygon.isRegular_regular 4 0 zero_le_one 0
  obtain ⟨hper, hang, hconst, _, _, _⟩ := regular_four_asymptotics_witness
  obtain ⟨hlim, hcor3_lo, hcor3_hi⟩ := corollary_asymptotics_polygon hsq (fun i ↦ (hang i).ge)
  obtain ⟨_, hcor4_lo, hcor4_hi⟩ := corollary_regular_polygon_asymptotics (M := 4) le_rfl hnd hreg
  rw [hconst] at hcor3_lo hcor3_hi
  rw [hper, Nat.cast_ofNat] at hcor4_lo hcor4_hi
  exact ⟨hsq, hnd, hreg, hlim, ⟨hcor3_lo, hcor3_hi⟩, ⟨hcor4_lo, hcor4_hi⟩⟩

end Corollaries

end Papers.arxiv_2404_02870
