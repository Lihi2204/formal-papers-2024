module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Fiedorowicz, Muthu Veerappan
   Ramalingam, "An Elementary Proof of a Remarkable Relation Between the Squircle and
   Lemniscate", arXiv:2411.19864 (v4), https://arxiv.org/abs/2411.19864, DOI:
   https://doi.org/10.1080/0025570X.2026.2649689. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19864.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Polar Equations, Main Geometric Relation, and Squircle Area

This module formalizes Sections 1–2 and the parametric arc-length identities of Section 3 in
Z. Fiedorowicz and M. V. Ramalingam, *An Elementary Proof of a Remarkable Relation Between
the Squircle and Lemniscate* (`arXiv:2411.19864v4`).

## Main results

* `Papers.arxiv_2411_19864.squirclePolarRadiusSq_eq_tan`: the tangent-secant polar equation of
  the squircle `r² = (1 + tan² θ) / √(1 + tan⁴ θ) = sec² θ / √(1 + tan⁴ θ)`.
* `Papers.arxiv_2411_19864.lemniscate_polar_speed` and `lemniscate_radial_speed`: polar and
  radial arc-length elements on the first-quadrant lemniscate.
* `Papers.arxiv_2411_19864.main_result_polar` and `main_result`: if `B` lies in the first
  quadrant of the lemniscate `(x² + y²)² = x² - y²`, `B'` is its radial projection onto the
  squircle `x⁴ + y⁴ = 1`, and `C` lies in the first quadrant of the lemniscate with `OC = OB²`,
  then `l - 2 a √2 = 0`, where `l` is the lemniscate arc length from `C` to `P = (1, 0)` and
  `a` is the area of the squircular sector `OPB'`.
* `Papers.arxiv_2411_19864.squircle_area_eq` and `squircle_cartesian_area_eq`: the area
  enclosed by the squircle is `ϖ √2`, where `ϖ = TauCeti.Real.lemniscateConstant` is the arc
  length of one lobe of the lemniscate (using
  `setIntegral_Ioo_lemniscate_radial_eq_intervalIntegral` to bridge `Ioo` and interval integrals).
* `Papers.arxiv_2411_19864.lemnisquircle_eqn`, `historic_eqn`, and `keplerian_p_norm_integral`:
  Legendre–Dirichlet Gamma/Beta identities and the generalized `p`-norm integral relation.
* `Papers.arxiv_2411_19864.lemniscateConstant_approx` and `squircleArea_approx`: certified
  numerical approximations `ϖ ≈ 2.62205755` and `ϖ √2 ≈ 3.70814935`.

## Source correspondence

* `lemni_squircle_v7.tex`: Theorem, Corollary,
  Remarks,
  and Equations.
-/

public section

open Real MeasureTheory Set Filter Topology

namespace Papers.arxiv_2411_19864

/-! ### Curve parameterizations and radial projection -/

/-- For `r ∈ [0, 1]`, the radial parameterization `(r √((1 + r²) / 2), r √((1 - r²) / 2))`
lies in the first-quadrant lemniscate. -/
theorem lemniscateRadialParam_mem_firstQuadLemniscate {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    lemniscateRadialParam r ∈ firstQuadLemniscate := by
  have h1 : 0 ≤ (1 + r ^ 2) / 2 := by positivity
  have h2 : 0 ≤ (1 - r ^ 2) / 2 := by nlinarith
  rw [mem_firstQuadLemniscate_iff, mem_lemniscateSet_iff]
  simp only [lemniscateRadialParam_zero_coord, lemniscateRadialParam_one_coord]
  refine ⟨?_, mul_nonneg hr0 (Real.sqrt_nonneg _), mul_nonneg hr0 (Real.sqrt_nonneg _)⟩
  have hsq1 : √((1 + r ^ 2) / 2) ^ 2 = (1 + r ^ 2) / 2 := Real.sq_sqrt h1
  have hsq2 : √((1 - r ^ 2) / 2) ^ 2 = (1 - r ^ 2) / 2 := Real.sq_sqrt h2
  calc
    ((r * √((1 + r ^ 2) / 2)) ^ 2 + (r * √((1 - r ^ 2) / 2)) ^ 2) ^ 2
      = (r ^ 2 * (√((1 + r ^ 2) / 2) ^ 2 + √((1 - r ^ 2) / 2) ^ 2)) ^ 2 := by ring
    _ = r ^ 4 := by rw [hsq1, hsq2]; ring
    _ = r ^ 2 * (√((1 + r ^ 2) / 2) ^ 2 - √((1 - r ^ 2) / 2) ^ 2) := by rw [hsq1, hsq2]; ring
    _ = (r * √((1 + r ^ 2) / 2)) ^ 2 - (r * √((1 - r ^ 2) / 2)) ^ 2 := by ring

/-- The Euclidean norm of `lemniscateRadialParam r` is `r` for `r ∈ [0, 1]`. -/
theorem norm_lemniscateRadialParam {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖lemniscateRadialParam r‖ = r := by
  have hsq : ‖lemniscateRadialParam r‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_plane]
    simp only [lemniscateRadialParam_zero_coord, lemniscateRadialParam_one_coord]
    have h1 : √((1 + r ^ 2) / 2) ^ 2 = (1 + r ^ 2) / 2 := Real.sq_sqrt (by positivity)
    have h2 : √((1 - r ^ 2) / 2) ^ 2 = (1 - r ^ 2) / 2 := Real.sq_sqrt (by nlinarith)
    calc
      (r * √((1 + r ^ 2) / 2)) ^ 2 + (r * √((1 - r ^ 2) / 2)) ^ 2
        = r ^ 2 * (√((1 + r ^ 2) / 2) ^ 2 + √((1 - r ^ 2) / 2) ^ 2) := by ring
      _ = r ^ 2 := by rw [h1, h2]; ring
  nlinarith [norm_nonneg (lemniscateRadialParam r)]

/-- Every point `p` in the first-quadrant lemniscate has norm `‖p‖ ∈ [0, 1]` and equals
`lemniscateRadialParam ‖p‖`. -/
theorem lemniscateRadialParam_norm_eq {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ firstQuadLemniscate) :
    ‖p‖ ∈ Icc (0 : ℝ) 1 ∧ lemniscateRadialParam ‖p‖ = p := by
  rw [mem_firstQuadLemniscate_iff, mem_lemniscateSet_iff] at hp
  rcases hp with ⟨heq, hx0, hy0⟩
  set r := ‖p‖
  have hr0 : 0 ≤ r := norm_nonneg p
  have hr2 : r ^ 2 = p 0 ^ 2 + p 1 ^ 2 := norm_sq_plane p
  have hr4 : r ^ 4 = p 0 ^ 2 - p 1 ^ 2 := by
    calc
      r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (p 0 ^ 2 + p 1 ^ 2) ^ 2 := by rw [hr2]
      _ = p 0 ^ 2 - p 1 ^ 2 := heq
  have hr1 : r ≤ 1 := by
    have hr4_le : r ^ 4 ≤ r ^ 2 := by nlinarith [sq_nonneg (p 1)]
    have hr2_le : r ^ 2 ≤ 1 := by nlinarith [sq_nonneg (r ^ 2 - 1), sq_nonneg r]
    nlinarith [sq_nonneg (r - 1)]
  refine ⟨⟨hr0, hr1⟩, ?_⟩
  ext
  · simp only [lemniscateRadialParam_zero_coord]
    have hx_sq : (r * √((1 + r ^ 2) / 2)) ^ 2 = p 0 ^ 2 := by
      have h1 : √((1 + r ^ 2) / 2) ^ 2 = (1 + r ^ 2) / 2 := Real.sq_sqrt (by positivity)
      calc
        (r * √((1 + r ^ 2) / 2)) ^ 2 = r ^ 2 * √((1 + r ^ 2) / 2) ^ 2 := by ring
        _ = (r ^ 2 + r ^ 4) / 2 := by rw [h1]; ring
        _ = p 0 ^ 2 := by rw [hr2, hr4]; ring
    nlinarith [mul_nonneg hr0 (Real.sqrt_nonneg ((1 + r ^ 2) / 2))]
  · simp only [lemniscateRadialParam_one_coord]
    have hy_sq : (r * √((1 - r ^ 2) / 2)) ^ 2 = p 1 ^ 2 := by
      have h2 : √((1 - r ^ 2) / 2) ^ 2 = (1 - r ^ 2) / 2 := Real.sq_sqrt (by nlinarith)
      calc
        (r * √((1 - r ^ 2) / 2)) ^ 2 = r ^ 2 * √((1 - r ^ 2) / 2) ^ 2 := by ring
        _ = (r ^ 2 - r ^ 4) / 2 := by rw [h2]; ring
        _ = p 1 ^ 2 := by rw [hr2, hr4]; ring
    nlinarith [mul_nonneg hr0 (Real.sqrt_nonneg ((1 - r ^ 2) / 2))]

/-- For `θ ∈ [0, π / 4]`, the polar parameterization `(√(cos (2θ)) cos θ, √(cos (2θ)) sin θ)`
lies in `firstQuadLemniscate`. -/
theorem lemniscatePolarParam_mem_firstQuadLemniscate {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ π / 4) :
    lemniscatePolarParam θ ∈ firstQuadLemniscate := by
  have h2θ : 0 ≤ Real.cos (2 * θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcosθ : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsinθ : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ0, by linarith⟩
  rw [mem_firstQuadLemniscate_iff, mem_lemniscateSet_iff]
  simp only [lemniscatePolarParam_zero_coord, lemniscatePolarParam_one_coord]
  refine ⟨?_, mul_nonneg (Real.sqrt_nonneg _) hcosθ, mul_nonneg (Real.sqrt_nonneg _) hsinθ⟩
  have hsq : √(Real.cos (2 * θ)) ^ 2 = Real.cos (2 * θ) := Real.sq_sqrt h2θ
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h2cos : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  calc
    ((√(Real.cos (2 * θ)) * Real.cos θ) ^ 2 + (√(Real.cos (2 * θ)) * Real.sin θ) ^ 2) ^ 2
      = (√(Real.cos (2 * θ)) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) ^ 2 := by ring
    _ = Real.cos (2 * θ) ^ 2 := by rw [hsq, hcs]; ring
    _ = √(Real.cos (2 * θ)) ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by rw [hsq, ← h2cos]; ring
    _ = (√(Real.cos (2 * θ)) * Real.cos θ) ^ 2 - (√(Real.cos (2 * θ)) * Real.sin θ) ^ 2 := by ring

/-- The Euclidean norm of `lemniscatePolarParam θ` is `√(cos (2θ))` for `θ ∈ [0, π / 4]`. -/
theorem norm_lemniscatePolarParam {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ π / 4) :
    ‖lemniscatePolarParam θ‖ = √(Real.cos (2 * θ)) := by
  have h2θ : 0 ≤ Real.cos (2 * θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsq : ‖lemniscatePolarParam θ‖ ^ 2 = √(Real.cos (2 * θ)) ^ 2 := by
    rw [norm_sq_plane]
    simp only [lemniscatePolarParam_zero_coord, lemniscatePolarParam_one_coord]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    calc
      (√(Real.cos (2 * θ)) * Real.cos θ) ^ 2 + (√(Real.cos (2 * θ)) * Real.sin θ) ^ 2
        = √(Real.cos (2 * θ)) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = √(Real.cos (2 * θ)) ^ 2 := by rw [hcs]; ring
  nlinarith [norm_nonneg (lemniscatePolarParam θ), Real.sqrt_nonneg (Real.cos (2 * θ))]

/-- Positivity of `squirclePolarRadiusSq θ` for every real `θ`. -/
theorem squirclePolarRadiusSq_pos (θ : ℝ) : 0 < squirclePolarRadiusSq θ := by
  rw [squirclePolarRadiusSq_def]
  positivity

/-- Tangent-secant polar equation of the squircle:
`r² = (1 + tan² θ) / √(1 + tan⁴ θ) = (Real.cos θ)⁻² / √(1 + tan⁴ θ)`. -/
theorem squirclePolarRadiusSq_eq_tan {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    squirclePolarRadiusSq θ = (1 + Real.tan θ ^ 2) / √(1 + Real.tan θ ^ 4) := by
  rw [squirclePolarRadiusSq_def, Real.tan_eq_sin_div_cos]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h2cos : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hcos_pos : 0 < Real.cos θ ^ 2 := sq_pos_of_ne_zero hcos
  have hcos4_pos : 0 < Real.cos θ ^ 4 := by positivity
  have hid1 : 1 + (Real.sin θ / Real.cos θ) ^ 2 = 1 / Real.cos θ ^ 2 := by
    field_simp
    linarith
  have hid2 : 1 + (Real.sin θ / Real.cos θ) ^ 4 =
      (1 + Real.cos (2 * θ) ^ 2) / (2 * Real.cos θ ^ 4) := by
    rw [h2cos]
    field_simp
    calc
      (Real.cos θ ^ 4 + Real.sin θ ^ 4) * 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 + (Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 := by ring
      _ = 1 + (Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 := by rw [hcs]; ring
  rw [hid1, hid2, Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two,
    show Real.cos θ ^ 4 = (Real.cos θ ^ 2) ^ 2 by ring, Real.sqrt_sq hcos_pos.le]
  have hsq1 : 0 < √(1 + Real.cos (2 * θ) ^ 2) := by positivity
  have hsq2 : 0 < √2 := by positivity
  field_simp

/-- For `s ∈ [0, π / 2]`, the Cartesian parameterization `(√(cos s), √(sin s))` lies on
`firstQuadSquircle`. -/
theorem squircle_cartesian_param_mem_firstQuadSquircle {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ π / 2) :
    mkPlane (√(Real.cos s)) (√(Real.sin s)) ∈ firstQuadSquircle := by
  have hcos : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hs1⟩
  have hsin : 0 ≤ Real.sin s := Real.sin_nonneg_of_mem_Icc ⟨hs0, by linarith⟩
  rw [mem_firstQuadSquircle_iff, mem_squircleSet_iff]
  simp only [mkPlane_zero, mkPlane_one]
  refine ⟨?_, Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩
  calc
    √(Real.cos s) ^ 4 + √(Real.sin s) ^ 4
      = (√(Real.cos s) ^ 2) ^ 2 + (√(Real.sin s) ^ 2) ^ 2 := by ring
    _ = Real.cos s ^ 2 + Real.sin s ^ 2 := by rw [Real.sq_sqrt hcos, Real.sq_sqrt hsin]
    _ = 1 := Real.cos_sq_add_sin_sq s

/-- For `θ ∈ [0, π / 2]`, `squirclePolarParam θ` lies on `firstQuadSquircle`. -/
theorem squirclePolarParam_mem_firstQuadSquircle {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ π / 2) :
    squirclePolarParam θ ∈ firstQuadSquircle := by
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ0, by linarith⟩
  rw [mem_firstQuadSquircle_iff, mem_squircleSet_iff]
  simp only [squirclePolarParam_zero_coord, squirclePolarParam_one_coord]
  refine ⟨?_, mul_nonneg (Real.sqrt_nonneg _) hcos, mul_nonneg (Real.sqrt_nonneg _) hsin⟩
  have hr2 : √(squirclePolarRadiusSq θ) ^ 2 = squirclePolarRadiusSq θ :=
    Real.sq_sqrt (squirclePolarRadiusSq_pos θ).le
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h2cos : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hden_pos : 0 < 1 + Real.cos (2 * θ) ^ 2 := by positivity
  calc
    (√(squirclePolarRadiusSq θ) * Real.cos θ) ^ 4 +
        (√(squirclePolarRadiusSq θ) * Real.sin θ) ^ 4
      = (√(squirclePolarRadiusSq θ) ^ 2) ^ 2 * (Real.cos θ ^ 4 + Real.sin θ ^ 4) := by ring
    _ = squirclePolarRadiusSq θ ^ 2 * (Real.cos θ ^ 4 + Real.sin θ ^ 4) := by rw [hr2]
    _ = (2 / (1 + Real.cos (2 * θ) ^ 2)) * (Real.cos θ ^ 4 + Real.sin θ ^ 4) := by
          rw [squirclePolarRadiusSq_def, div_pow, Real.sq_sqrt zero_le_two,
            Real.sq_sqrt hden_pos.le]
    _ = 1 := by
          rw [h2cos]
          have halg : 2 * (Real.cos θ ^ 4 + Real.sin θ ^ 4) =
              (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 + (Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 := by
            ring
          have hnum : 2 * (Real.cos θ ^ 4 + Real.sin θ ^ 4) =
              1 + (Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 := by
            rw [halg, hcs]; ring
          field_simp
          linarith

/-- Radial projection maps every first-quadrant point onto `firstQuadSquircle`. -/
theorem radialSquircleProj_mem_firstQuadSquircle {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 ≤ p 0) (hp1 : 0 ≤ p 1) :
    radialSquircleProj p ∈ firstQuadSquircle := by
  by_cases hp : p = 0
  · subst hp
    rw [radialSquircleProj_zero, mem_firstQuadSquircle_iff, mem_squircleSet_iff]
    simp only [mkPlane_zero, mkPlane_one]
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-1 / 4 : ℝ) := by positivity
    refine ⟨?_, h2, h2⟩
    calc
      ((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ 4 + ((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ 4
        = 2 * ((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ (4 : ℝ) := by norm_cast; ring
      _ = 2 * (2 : ℝ) ^ ((-1 / 4 : ℝ) * 4) := by rw [← Real.rpow_mul zero_le_two]
      _ = 1 := by norm_num
  · rw [radialSquircleProj_of_ne_zero hp, mem_firstQuadSquircle_iff, mem_squircleSet_iff]
    have hsum_pos : 0 < p 0 ^ 4 + p 1 ^ 4 := by
      by_contra hle
      push Not at hle
      have hx2 : p 0 ^ 2 = 0 := by nlinarith [sq_nonneg (p 0 ^ 2), sq_nonneg (p 1 ^ 2)]
      have hy2 : p 1 ^ 2 = 0 := by nlinarith [sq_nonneg (p 0 ^ 2), sq_nonneg (p 1 ^ 2)]
      exact hp (plane_ext (sq_eq_zero_iff.mp hx2) (sq_eq_zero_iff.mp hy2))
    have hscale_nonneg : 0 ≤ (p 0 ^ 4 + p 1 ^ 4) ^ (-1 / 4 : ℝ) := by positivity
    simp only [PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, mul_nonneg hscale_nonneg hp0, mul_nonneg hscale_nonneg hp1⟩
    set s := p 0 ^ 4 + p 1 ^ 4
    calc
      (s ^ (-1 / 4 : ℝ) * p 0) ^ 4 + (s ^ (-1 / 4 : ℝ) * p 1) ^ 4
        = ((s ^ (-1 / 4 : ℝ)) ^ (4 : ℝ)) * s := by norm_cast; ring
      _ = s ^ ((-1 / 4 : ℝ) * 4) * s := by rw [← Real.rpow_mul hsum_pos.le]
      _ = s ^ (-1 : ℝ) * s := by norm_num
      _ = 1 := by rw [Real.rpow_neg_one]; exact inv_mul_cancel₀ hsum_pos.ne'

/-- For `θ ∈ [0, π / 4)`, the radial projection of `lemniscatePolarParam θ` onto the squircle
equals `squirclePolarParam θ`. -/
theorem radialSquircleProj_lemniscatePolarParam {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < π / 4) :
    radialSquircleProj (lemniscatePolarParam θ) = squirclePolarParam θ := by
  have h2θ_pos : 0 < Real.cos (2 * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hp_ne : lemniscatePolarParam θ ≠ 0 := by
    intro h0
    have hx : (lemniscatePolarParam θ) 0 = 0 := by rw [h0]; rfl
    simp only [lemniscatePolarParam_zero_coord] at hx
    have : 0 < √(Real.cos (2 * θ)) * Real.cos θ := mul_pos (Real.sqrt_pos.mpr h2θ_pos) hcos_pos
    linarith
  have h4 : (lemniscatePolarParam θ 0) ^ 4 + (lemniscatePolarParam θ 1) ^ 4 =
      Real.cos (2 * θ) ^ 2 * ((1 + Real.cos (2 * θ) ^ 2) / 2) := by
    simp only [lemniscatePolarParam_zero_coord, lemniscatePolarParam_one_coord]
    have hsq : √(Real.cos (2 * θ)) ^ 2 = Real.cos (2 * θ) := Real.sq_sqrt h2θ_pos.le
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have h2cos : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
    have hsum4 : Real.cos θ ^ 4 + Real.sin θ ^ 4 =
        (1 + (Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2) / 2 := by
      have halg : 2 * (Real.cos θ ^ 4 + Real.sin θ ^ 4) =
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 + (Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 := by
        ring
      rw [hcs] at halg
      linarith
    calc
      (√(Real.cos (2 * θ)) * Real.cos θ) ^ 4 + (√(Real.cos (2 * θ)) * Real.sin θ) ^ 4
        = (√(Real.cos (2 * θ)) ^ 2) ^ 2 * (Real.cos θ ^ 4 + Real.sin θ ^ 4) := by ring
      _ = Real.cos (2 * θ) ^ 2 * (Real.cos θ ^ 4 + Real.sin θ ^ 4) := by rw [hsq]
      _ = Real.cos (2 * θ) ^ 2 * ((1 + Real.cos (2 * θ) ^ 2) / 2) := by rw [hsum4, ← h2cos]
  have hscale : (Real.cos (2 * θ) ^ 2 * ((1 + Real.cos (2 * θ) ^ 2) / 2)) ^ (-1 / 4 : ℝ) *
      √(Real.cos (2 * θ)) = √(squirclePolarRadiusSq θ) := by
    have ha : 0 < Real.cos (2 * θ) ^ 2 := by positivity
    have hb : 0 < (1 + Real.cos (2 * θ) ^ 2) / 2 := by positivity
    rw [Real.mul_rpow ha.le hb.le, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (Real.cos (2 * θ)) 2, ← Real.rpow_mul h2θ_pos.le,
      mul_right_comm, ← Real.rpow_add h2θ_pos]
    norm_num
    rw [squirclePolarRadiusSq_def, ← Real.sqrt_div zero_le_two, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (2 : ℝ) / (1 + Real.cos (2 * θ) ^ 2) =
        ((1 + Real.cos (2 * θ) ^ 2) / 2)⁻¹ by field_simp,
      Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]
    norm_num
  rw [radialSquircleProj_of_ne_zero hp_ne, h4]
  ext
  · simp only [PiLp.smul_apply, smul_eq_mul, lemniscatePolarParam_zero_coord,
      squirclePolarParam_zero_coord, ← mul_assoc, hscale]
  · simp only [PiLp.smul_apply, smul_eq_mul, lemniscatePolarParam_one_coord,
      squirclePolarParam_one_coord, ← mul_assoc, hscale]

/-! ### Polar and radial arc-length elements -/

/-- Polar arc-length speed `√(r² + (dr/dθ)²) = (cos (2θ))⁻¹/²` for `r = √(cos (2θ))` on
`[0, π / 4)`. -/
theorem lemniscate_polar_speed {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < π / 4) :
    √(√(Real.cos (2 * θ)) ^ 2 + (-Real.sin (2 * θ) / √(Real.cos (2 * θ))) ^ 2) =
      1 / √(Real.cos (2 * θ)) := by
  have h2θ : 0 < Real.cos (2 * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsq : √(Real.cos (2 * θ)) ^ 2 = Real.cos (2 * θ) := Real.sq_sqrt h2θ.le
  have hcs : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ)
  have hinner : √(Real.cos (2 * θ)) ^ 2 + (-Real.sin (2 * θ) / √(Real.cos (2 * θ))) ^ 2 =
      1 / Real.cos (2 * θ) := by
    rw [div_pow, neg_sq, hsq]
    field_simp
    linarith
  rw [hinner, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Derivative of `lemniscateRadialParam` on `(0, 1)`. -/
theorem hasDerivAt_lemniscateRadialParam_coords {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun t ↦ lemniscateRadialParam t 0)
      (√((1 + r ^ 2) / 2) + r ^ 2 / (2 * √((1 + r ^ 2) / 2))) r ∧
    HasDerivAt (fun t ↦ lemniscateRadialParam t 1)
      (√((1 - r ^ 2) / 2) - r ^ 2 / (2 * √((1 - r ^ 2) / 2))) r := by
  have h1 : 0 < (1 + r ^ 2) / 2 := by positivity
  have h2 : 0 < (1 - r ^ 2) / 2 := by nlinarith
  have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
    have h := (hasDerivAt_id' r).pow 2
    norm_num at h
    exact h
  have hd1 : HasDerivAt (fun t ↦ (1 + t ^ 2) / 2) r r := by
    convert (hd_sq.const_add 1).div_const 2 using 1
    ring
  have hd2 : HasDerivAt (fun t ↦ (1 - t ^ 2) / 2) (-r) r := by
    convert (hd_sq.const_sub 1).div_const 2 using 1
    ring
  refine ⟨?_, ?_⟩
  · have h : HasDerivAt (fun t : ℝ ↦ t * √((1 + t ^ 2) / 2))
        (1 * √((1 + r ^ 2) / 2) + r * (r / (2 * √((1 + r ^ 2) / 2)))) r :=
      (hasDerivAt_id' r).mul (HasDerivAt.sqrt hd1 h1.ne')
    rw [funext lemniscateRadialParam_zero_coord]
    convert h using 1
    ring
  · have h : HasDerivAt (fun t : ℝ ↦ t * √((1 - t ^ 2) / 2))
        (1 * √((1 - r ^ 2) / 2) + r * (-r / (2 * √((1 - r ^ 2) / 2)))) r :=
      (hasDerivAt_id' r).mul (HasDerivAt.sqrt hd2 h2.ne')
    rw [funext lemniscateRadialParam_one_coord]
    convert h using 1
    ring

/-- Radial arc-length speed `√((dX/dr)² + (dY/dr)²) = (1 - r⁴)⁻¹/²` for `r ∈ (0, 1)`. -/
theorem lemniscate_radial_speed {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    √((√((1 + r ^ 2) / 2) + r ^ 2 / (2 * √((1 + r ^ 2) / 2))) ^ 2 +
      (√((1 - r ^ 2) / 2) - r ^ 2 / (2 * √((1 - r ^ 2) / 2))) ^ 2) =
      1 / √(1 - r ^ 4) := by
  have h1 : 0 < (1 + r ^ 2) / 2 := by positivity
  have h2 : 0 < (1 - r ^ 2) / 2 := by nlinarith
  have hsq1 : √((1 + r ^ 2) / 2) ^ 2 = (1 + r ^ 2) / 2 := Real.sq_sqrt h1.le
  have hsq2 : √((1 - r ^ 2) / 2) ^ 2 = (1 - r ^ 2) / 2 := Real.sq_sqrt h2.le
  have ha_ne : √((1 + r ^ 2) / 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hb_ne : √((1 - r ^ 2) / 2) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  have h1p : 1 + r ^ 2 ≠ 0 := by positivity
  have h1m : 1 - r ^ 2 ≠ 0 := by nlinarith
  have h14 : 1 - r ^ 4 ≠ 0 := by nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
  have hinner :
      (√((1 + r ^ 2) / 2) + r ^ 2 / (2 * √((1 + r ^ 2) / 2))) ^ 2 +
      (√((1 - r ^ 2) / 2) - r ^ 2 / (2 * √((1 - r ^ 2) / 2))) ^ 2 =
      1 / (1 - r ^ 4) := by
    have hterm1 : (√((1 + r ^ 2) / 2) + r ^ 2 / (2 * √((1 + r ^ 2) / 2))) ^ 2 =
        (1 + r ^ 2) / 2 + r ^ 2 + r ^ 4 / (2 * (1 + r ^ 2)) := by
      calc
        (√((1 + r ^ 2) / 2) + r ^ 2 / (2 * √((1 + r ^ 2) / 2))) ^ 2
          = √((1 + r ^ 2) / 2) ^ 2 +
              2 * √((1 + r ^ 2) / 2) * (r ^ 2 / (2 * √((1 + r ^ 2) / 2))) +
              r ^ 4 / (4 * √((1 + r ^ 2) / 2) ^ 2) := by ring
        _ = (1 + r ^ 2) / 2 + r ^ 2 + r ^ 4 / (2 * (1 + r ^ 2)) := by
              rw [hsq1]
              field_simp
              ring
    have hterm2 : (√((1 - r ^ 2) / 2) - r ^ 2 / (2 * √((1 - r ^ 2) / 2))) ^ 2 =
        (1 - r ^ 2) / 2 - r ^ 2 + r ^ 4 / (2 * (1 - r ^ 2)) := by
      calc
        (√((1 - r ^ 2) / 2) - r ^ 2 / (2 * √((1 - r ^ 2) / 2))) ^ 2
          = √((1 - r ^ 2) / 2) ^ 2 -
              2 * √((1 - r ^ 2) / 2) * (r ^ 2 / (2 * √((1 - r ^ 2) / 2))) +
              r ^ 4 / (4 * √((1 - r ^ 2) / 2) ^ 2) := by ring
        _ = (1 - r ^ 2) / 2 - r ^ 2 + r ^ 4 / (2 * (1 - r ^ 2)) := by
              rw [hsq2]
              field_simp
              ring
    rw [hterm1, hterm2]
    field_simp
    ring
  rw [hinner, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Integrability of `r ↦ 1 / √(1 - r⁴)` on `Ioo 0 1`, bridged from
`TauCeti.Real.intervalIntegrable_one_sub_pow_four_rpow`. -/
theorem integrableOn_Ioo_lemniscate_radial :
    IntegrableOn (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) (Ioo 0 1) := by
  have hi : IntegrableOn (fun r : ℝ ↦ (1 - r ^ 4) ^ (-1 / 2 : ℝ)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      TauCeti.Real.intervalIntegrable_one_sub_pow_four_rpow
  refine hi.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
  have hpos : 0 < 1 - r ^ 4 := by
    have : r ^ 4 < 1 := pow_lt_one₀ hr.1.le hr.2 (by norm_num)
    linarith
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hpos.le]
  norm_num

/-- For `a ≤ b`, `∫ r in Ioo a b, 1 / √(1 - r⁴) = ∫ r in a..b, 1 / √(1 - r⁴)`. -/
theorem setIntegral_Ioo_lemniscate_radial_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) :
    ∫ r in Ioo a b, 1 / √(1 - r ^ 4) = ∫ r in a..b, 1 / √(1 - r ^ 4) := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Change of variables `r = √(cos (2θ))` relating the polar arc length from `P = (1, 0)` to
polar angle `β ∈ [0, π / 4]` with the radial arc length `∫_{(√(cos (2β)), 1)} (1 - r⁴)⁻¹/² dr`. -/
theorem lemniscateArcLengthFromP_eq_radial {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ π / 4) :
    lemniscateArcLengthFromP β = ∫ r in Ioo (√(Real.cos (2 * β))) 1, 1 / √(1 - r ^ 4) := by
  rw [lemniscateArcLengthFromP_def]
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · simp
  let f : ℝ → ℝ := fun θ ↦ √(Real.cos (2 * θ))
  let f' : ℝ → ℝ := fun θ ↦ -Real.sin (2 * θ) / √(Real.cos (2 * θ))
  have hf_deriv : ∀ θ ∈ Ioo 0 β, HasDerivWithinAt f (f' θ) (Ioo 0 β) θ := by
    intro θ hθ
    have h2θ : 0 < Real.cos (2 * θ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hd : HasDerivAt f (f' θ) θ := by
      have h1 : HasDerivAt (fun t ↦ Real.cos (2 * t)) (-Real.sin (2 * θ) * (2 * 1)) θ :=
        (Real.hasDerivAt_cos (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)
      convert HasDerivAt.sqrt h1 h2θ.ne' using 1
      dsimp [f']
      ring
    exact hd.hasDerivWithinAt
  have hf_anti : StrictAntiOn f (Icc 0 β) := by
    intro x hx y hy hxy
    dsimp [f]
    refine Real.sqrt_lt_sqrt
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1], by linarith [hy.2]⟩) ?_
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hy.2]) (by linarith)
  have hf_inj : InjOn f (Ioo 0 β) := hf_anti.injOn.mono Ioo_subset_Icc_self
  have himg : f '' Ioo 0 β = Ioo (√(Real.cos (2 * β))) 1 := by
    have hcont : ContinuousOn f (Icc 0 β) := by
      refine ContinuousOn.sqrt
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
    ext r
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hlt1 : f β < f θ := hf_anti ⟨hθ.1.le, hθ.2.le⟩ ⟨hβ0, le_rfl⟩ hθ.2
      have hlt2 : f θ < f 0 := hf_anti ⟨le_rfl, hβ0⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
      dsimp [f] at hlt1 hlt2
      simp only [mul_zero, Real.cos_zero, Real.sqrt_one] at hlt2
      exact ⟨hlt1, hlt2⟩
    · rintro ⟨hr1, hr2⟩
      have hmem : r ∈ Icc (f β) (f 0) := by
        dsimp [f]
        simp only [mul_zero, Real.cos_zero, Real.sqrt_one]
        exact ⟨hr1.le, hr2.le⟩
      obtain ⟨θ, hθ_icc, hθ_eq⟩ := intermediate_value_Icc' hβ0 hcont hmem
      refine ⟨θ, ⟨?_, ?_⟩, hθ_eq⟩
      · by_contra hle
        have hθ0 : θ = 0 := le_antisymm (not_lt.mp hle) hθ_icc.1
        rw [hθ0] at hθ_eq
        dsimp [f] at hθ_eq
        simp at hθ_eq
        linarith
      · by_contra hge
        have hθβ : θ = β := le_antisymm hθ_icc.2 (not_lt.mp hge)
        rw [hθβ] at hθ_eq
        linarith
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hf_deriv hf_inj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have h2θ_pos : 0 < Real.cos (2 * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hsin_pos : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hf'_abs : |f' θ| = Real.sin (2 * θ) / √(Real.cos (2 * θ)) := by
    dsimp [f']
    rw [abs_div, abs_neg, abs_of_pos hsin_pos, abs_of_pos (Real.sqrt_pos.mpr h2θ_pos)]
  have h1mf4 : 1 - (f θ) ^ 4 = Real.sin (2 * θ) ^ 2 := by
    dsimp [f]
    have hsq : √(Real.cos (2 * θ)) ^ 2 = Real.cos (2 * θ) := Real.sq_sqrt h2θ_pos.le
    have hcs : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ)
    calc
      1 - √(Real.cos (2 * θ)) ^ 4 = 1 - (√(Real.cos (2 * θ)) ^ 2) ^ 2 := by ring
      _ = 1 - Real.cos (2 * θ) ^ 2 := by rw [hsq]
      _ = Real.sin (2 * θ) ^ 2 := by linarith
  rw [smul_eq_mul, hf'_abs, h1mf4, Real.sqrt_sq hsin_pos.le]
  have hsq_ne : √(Real.cos (2 * θ)) ≠ 0 := (Real.sqrt_pos.mpr h2θ_pos).ne'
  have hsin_ne : Real.sin (2 * θ) ≠ 0 := hsin_pos.ne'
  field_simp

/-- At `β = π / 4` (the origin `O = (0, 0)`), the polar arc length from `P` to `O` equals
half the lemniscate constant `ϖ / 2`. -/
theorem lemniscateArcLengthFromP_pi_div_four :
    lemniscateArcLengthFromP (π / 4) = TauCeti.Real.lemniscateConstant / 2 := by
  rw [lemniscateArcLengthFromP_eq_radial (by positivity) le_rfl]
  have hcos : Real.cos (2 * (π / 4)) = 0 := by
    rw [show 2 * (π / 4) = π / 2 by ring, Real.cos_pi_div_two]
  rw [hcos, Real.sqrt_zero,
    setIntegral_Ioo_lemniscate_radial_eq_intervalIntegral zero_le_one,
    TauCeti.Real.lemniscateConstant_def]
  have heq : ∫ r in (0 : ℝ)..1, 1 / √(1 - r ^ 4) =
      ∫ t in (0 : ℝ)..1, (1 - t ^ 4) ^ (-1 / 2 : ℝ) := by
    refine intervalIntegral.integral_congr_uIoo fun r hr ↦ ?_
    rw [uIoo_of_lt zero_lt_one] at hr
    have hpos : 0 < 1 - r ^ 4 := by
      have : r ^ 4 < 1 := pow_lt_one₀ hr.1.le hr.2 (by norm_num)
      linarith
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hpos.le]
    norm_num
  rw [heq]
  ring

/-- For `0 ≤ β`, `lemniscateArcLengthFromP β` equals the interval integral
`∫ θ in 0..β, 1 / √(cos (2θ))`. -/
theorem lemniscateArcLengthFromP_eq_intervalIntegral {β : ℝ} (hβ0 : 0 ≤ β) :
    lemniscateArcLengthFromP β = ∫ θ in (0 : ℝ)..β, 1 / √(Real.cos (2 * θ)) := by
  rw [lemniscateArcLengthFromP_def, intervalIntegral.integral_of_le hβ0,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-! ### Main theorem (`Theorem \ref{main_result}`) -/

/-- Bounds on `correspondingLemniscateAngle α = (1 / 2) arccos (cos²(2α))` for `α ∈ [0, π / 4]`. -/
theorem correspondingLemniscateAngle_mem_Icc {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ π / 4) :
    correspondingLemniscateAngle α ∈ Icc (0 : ℝ) (π / 4) := by
  rw [correspondingLemniscateAngle_def, mem_Icc]
  have hcos_nonneg : 0 ≤ Real.cos (2 * α) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcos_le1 : Real.cos (2 * α) ≤ 1 := Real.cos_le_one (2 * α)
  have hsq0 : 0 ≤ Real.cos (2 * α) ^ 2 := sq_nonneg _
  have hsq1 : Real.cos (2 * α) ^ 2 ≤ 1 := by nlinarith
  have ha1 : Real.arccos (Real.cos (2 * α) ^ 2) ≤ π / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_le_arccos hsq0
  have ha0 : 0 ≤ Real.arccos (Real.cos (2 * α) ^ 2) := Real.arccos_nonneg _
  exact ⟨by linarith, by linarith⟩

/-- Cosine of `2 * correspondingLemniscateAngle α` equals `cos²(2α)` for every real `α`. -/
theorem cos_two_mul_correspondingLemniscateAngle (α : ℝ) :
    Real.cos (2 * correspondingLemniscateAngle α) = Real.cos (2 * α) ^ 2 := by
  rw [correspondingLemniscateAngle_def,
    show 2 * ((1 / 2) * Real.arccos (Real.cos (2 * α) ^ 2)) =
      Real.arccos (Real.cos (2 * α) ^ 2) by ring]
  have hcos_le1 : Real.cos (2 * α) ≤ 1 := Real.cos_le_one (2 * α)
  have hcos_ge : -1 ≤ Real.cos (2 * α) := Real.neg_one_le_cos (2 * α)
  exact Real.cos_arccos (by nlinarith) (by nlinarith)

/-- Derivative `dβ / dα = 2 cos (2α) / √(1 + cos²(2α))` for `α ∈ (0, π / 4)`. -/
theorem hasDerivAt_correspondingLemniscateAngle {α : ℝ} (hα0 : 0 < α) (hα1 : α < π / 4) :
    HasDerivAt correspondingLemniscateAngle
      (2 * Real.cos (2 * α) / √(1 + Real.cos (2 * α) ^ 2)) α := by
  have h2α_pos : 0 < Real.cos (2 * α) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_pos : 0 < Real.sin (2 * α) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_lt1 : Real.cos (2 * α) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  have hsq_lt1 : Real.cos (2 * α) ^ 2 < 1 := by nlinarith
  have hsq_gt_neg1 : -1 < Real.cos (2 * α) ^ 2 := by nlinarith [sq_nonneg (Real.cos (2 * α))]
  have hd_inner : HasDerivAt (fun t ↦ Real.cos (2 * t) ^ 2)
      (-4 * Real.cos (2 * α) * Real.sin (2 * α)) α := by
    have h1 : HasDerivAt (fun t ↦ Real.cos (2 * t)) (-Real.sin (2 * α) * (2 * 1)) α :=
      (Real.hasDerivAt_cos (2 * α)).comp α ((hasDerivAt_id α).const_mul 2)
    convert h1.pow 2 using 1
    ring
  have hd_arccos_pt : HasDerivAt Real.arccos
      (-(1 / √(1 - (Real.cos (2 * α) ^ 2) ^ 2))) (Real.cos (2 * α) ^ 2) :=
    Real.hasDerivAt_arccos (ne_of_gt hsq_gt_neg1) (ne_of_lt hsq_lt1)
  have hd_arccos : HasDerivAt (fun t ↦ Real.arccos (Real.cos (2 * t) ^ 2))
      (-(1 / √(1 - (Real.cos (2 * α) ^ 2) ^ 2)) * (-4 * Real.cos (2 * α) * Real.sin (2 * α))) α :=
    HasDerivAt.comp (h₂ := Real.arccos) α hd_arccos_pt hd_inner
  have hd_beta : HasDerivAt correspondingLemniscateAngle
      ((1 / 2) * (-(1 / √(1 - (Real.cos (2 * α) ^ 2) ^ 2)) *
        (-4 * Real.cos (2 * α) * Real.sin (2 * α)))) α := by
    rw [funext correspondingLemniscateAngle_def]
    exact hd_arccos.const_mul (1 / 2)
  convert hd_beta using 1
  have hcs : Real.cos (2 * α) ^ 2 + Real.sin (2 * α) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * α)
  have h1m : 1 - Real.cos (2 * α) ^ 2 = Real.sin (2 * α) ^ 2 := by linarith
  have hfac : 1 - (Real.cos (2 * α) ^ 2) ^ 2 =
      Real.sin (2 * α) ^ 2 * (1 + Real.cos (2 * α) ^ 2) := by
    calc
      1 - (Real.cos (2 * α) ^ 2) ^ 2 = (1 - Real.cos (2 * α) ^ 2) * (1 + Real.cos (2 * α) ^ 2) := by
        ring
      _ = Real.sin (2 * α) ^ 2 * (1 + Real.cos (2 * α) ^ 2) := by rw [h1m]
  rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsin_pos.le]
  have hsin_ne : Real.sin (2 * α) ≠ 0 := hsin_pos.ne'
  have hsq_ne : √(1 + Real.cos (2 * α) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp
  ring

private lemma measurable_inv_sqrt_cos_two :
    Measurable (fun θ : ℝ ↦ 1 / √(Real.cos (2 * θ))) :=
  measurable_const.div (Continuous.measurable (by fun_prop))

/-- Polar-angle form of the main geometric relation (`Theorem \ref{main_result}`):
for every `α ∈ [0, π / 4]`, `l - 2 a √2 = 0` where `β = correspondingLemniscateAngle α`,
`l = lemniscateArcLengthFromP β`, and `a = squircleSectorArea α`. -/
theorem main_result_polar {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ π / 4) :
    lemniscateArcLengthFromP (correspondingLemniscateAngle α) -
      2 * squircleSectorArea α * √2 = 0 := by
  let g : ℝ → ℝ := fun t ↦
    lemniscateArcLengthFromP (correspondingLemniscateAngle t) - 2 * squircleSectorArea t * √2
  have hg_lt : ∀ t ∈ Ico (0 : ℝ) (π / 4), g t = 0 := by
    intro t ht
    have h_eq : ∀ u ∈ Ico (0 : ℝ) (π / 4),
        g u = (∫ θ in (0 : ℝ)..correspondingLemniscateAngle u, 1 / √(Real.cos (2 * θ))) -
          ∫ θ in (0 : ℝ)..u, 2 / √(1 + Real.cos (2 * θ) ^ 2) := by
      intro u hu
      have hβ_mem := correspondingLemniscateAngle_mem_Icc hu.1 hu.2.le
      have hmul : 2 * squircleSectorArea u * √2 =
          ∫ θ in (0 : ℝ)..u, 2 / √(1 + Real.cos (2 * θ) ^ 2) := by
        have h2_ne : (√2 : ℝ) ≠ 0 := by positivity
        have hc : 2 * (1 / √2) * √2 = 2 := by field_simp
        rw [squircleSectorArea_def, ← mul_assoc, mul_right_comm, hc,
          ← intervalIntegral.integral_const_mul (2 : ℝ)]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        ring
      dsimp [g]
      rw [lemniscateArcLengthFromP_eq_intervalIntegral hβ_mem.1, hmul]
    have hg0 : g 0 = 0 := by
      dsimp [g]
      simp
    have h_deriv : ∀ u ∈ Ioo (0 : ℝ) (π / 4),
        HasDerivAt (fun x ↦
          (∫ θ in (0 : ℝ)..correspondingLemniscateAngle x, 1 / √(Real.cos (2 * θ))) -
            ∫ θ in (0 : ℝ)..x, 2 / √(1 + Real.cos (2 * θ) ^ 2)) 0 u := by
      intro u hu
      have hβ_mem := correspondingLemniscateAngle_mem_Icc hu.1.le hu.2.le
      have hβ_lt : correspondingLemniscateAngle u < π / 4 := by
        by_contra hge
        have hβ_eq : correspondingLemniscateAngle u = π / 4 := le_antisymm hβ_mem.2 (not_lt.mp hge)
        have hcos_eq := cos_two_mul_correspondingLemniscateAngle u
        rw [hβ_eq, show 2 * (π / 4) = π / 2 by ring, Real.cos_pi_div_two] at hcos_eq
        have h2u : 0 < Real.cos (2 * u) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩
        nlinarith
      have h2β_pos : 0 < Real.cos (2 * correspondingLemniscateAngle u) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ_mem.1], by linarith [hβ_lt]⟩
      have hcont1 : ContinuousOn (fun θ : ℝ ↦ 1 / √(Real.cos (2 * θ)))
          (uIcc 0 (correspondingLemniscateAngle u)) := by
        rw [uIcc_of_le hβ_mem.1]
        refine ContinuousOn.div continuousOn_const ?_ fun θ hθ ↦
          (Real.sqrt_pos.mpr (Real.cos_pos_of_mem_Ioo
            ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩)).ne'
        exact ContinuousOn.sqrt
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
      have hftc1 : HasDerivAt (fun y ↦ ∫ θ in (0 : ℝ)..y, 1 / √(Real.cos (2 * θ)))
          (1 / √(Real.cos (2 * correspondingLemniscateAngle u)))
          (correspondingLemniscateAngle u) := by
        refine intervalIntegral.integral_hasDerivAt_right
          hcont1.intervalIntegrable
          measurable_inv_sqrt_cos_two.stronglyMeasurable.stronglyMeasurableAtFilter ?_
        refine ContinuousAt.div continuousAt_const ?_ (Real.sqrt_pos.mpr h2β_pos).ne'
        exact ContinuousAt.sqrt (Real.continuous_cos.continuousAt.comp
          (continuousAt_const.mul continuousAt_id))
      have hd1 := hftc1.comp u (hasDerivAt_correspondingLemniscateAngle hu.1 hu.2)
      have hcont2 : Continuous (fun θ : ℝ ↦ 2 / √(1 + Real.cos (2 * θ) ^ 2)) := by
        refine Continuous.div continuous_const ?_ fun θ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
        exact Continuous.sqrt (continuous_const.add
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2))
      have hftc2 : HasDerivAt (fun x ↦ ∫ θ in (0 : ℝ)..x, 2 / √(1 + Real.cos (2 * θ) ^ 2))
          (2 / √(1 + Real.cos (2 * u) ^ 2)) u :=
        intervalIntegral.integral_hasDerivAt_right
          (hcont2.intervalIntegrable 0 u)
          hcont2.stronglyMeasurable.stronglyMeasurableAtFilter
          hcont2.continuousAt
      have hsub := hd1.sub hftc2
      have h2u_pos : 0 < Real.cos (2 * u) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hcos_eq := cos_two_mul_correspondingLemniscateAngle u
      have hval : 1 / √(Real.cos (2 * correspondingLemniscateAngle u)) *
          (2 * Real.cos (2 * u) / √(1 + Real.cos (2 * u) ^ 2)) -
          2 / √(1 + Real.cos (2 * u) ^ 2) = 0 := by
        rw [hcos_eq, Real.sqrt_sq h2u_pos.le]
        have hcos_ne : Real.cos (2 * u) ≠ 0 := h2u_pos.ne'
        have hsq_ne : √(1 + Real.cos (2 * u) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp
        ring
      rw [hval] at hsub
      exact hsub
    have hcont_g : ContinuousOn
        (fun x ↦ (∫ θ in (0 : ℝ)..correspondingLemniscateAngle x, 1 / √(Real.cos (2 * θ))) -
          ∫ θ in (0 : ℝ)..x, 2 / √(1 + Real.cos (2 * θ) ^ 2)) (Icc 0 t) := by
      refine ContinuousOn.sub ?_ ?_
      · intro x hx
        have hx_lt : x < π / 4 := lt_of_le_of_lt hx.2 ht.2
        have hβ_mem := correspondingLemniscateAngle_mem_Icc hx.1 hx_lt.le
        have hβ_lt : correspondingLemniscateAngle x < π / 4 := by
          by_contra hge
          have hβ_eq : correspondingLemniscateAngle x = π / 4 :=
            le_antisymm hβ_mem.2 (not_lt.mp hge)
          have hcos_eq := cos_two_mul_correspondingLemniscateAngle x
          rw [hβ_eq, show 2 * (π / 4) = π / 2 by ring, Real.cos_pi_div_two] at hcos_eq
          have h2x : 0 < Real.cos (2 * x) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx_lt]⟩
          nlinarith
        have hcont_inner : ContinuousOn (fun θ : ℝ ↦ 1 / √(Real.cos (2 * θ)))
            (uIcc 0 (correspondingLemniscateAngle x)) := by
          rw [uIcc_of_le hβ_mem.1]
          refine ContinuousOn.div continuousOn_const ?_ fun θ hθ ↦
            (Real.sqrt_pos.mpr (Real.cos_pos_of_mem_Ioo
              ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩)).ne'
          exact ContinuousOn.sqrt
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
        have h2β_pos : 0 < Real.cos (2 * correspondingLemniscateAngle x) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ_mem.1], by linarith [hβ_lt]⟩
        have hftc : HasDerivAt (fun y ↦ ∫ θ in (0 : ℝ)..y, 1 / √(Real.cos (2 * θ)))
            (1 / √(Real.cos (2 * correspondingLemniscateAngle x)))
            (correspondingLemniscateAngle x) := by
          refine intervalIntegral.integral_hasDerivAt_right
            hcont_inner.intervalIntegrable
            measurable_inv_sqrt_cos_two.stronglyMeasurable.stronglyMeasurableAtFilter ?_
          refine ContinuousAt.div continuousAt_const ?_ (Real.sqrt_pos.mpr h2β_pos).ne'
          exact ContinuousAt.sqrt (Real.continuous_cos.continuousAt.comp
            (continuousAt_const.mul continuousAt_id))
        have hcont_β : Continuous correspondingLemniscateAngle := by
          rw [funext correspondingLemniscateAngle_def]
          fun_prop
        exact (hftc.continuousAt.comp hcont_β.continuousAt).continuousWithinAt
      · have hcont2 : Continuous (fun θ : ℝ ↦ 2 / √(1 + Real.cos (2 * θ) ^ 2)) := by
          refine Continuous.div continuous_const ?_ fun θ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
          exact Continuous.sqrt (continuous_const.add
            ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2))
        have hftc2 : ∀ x : ℝ,
            HasDerivAt (fun y ↦ ∫ θ in (0 : ℝ)..y, 2 / √(1 + Real.cos (2 * θ) ^ 2))
              (2 / √(1 + Real.cos (2 * x) ^ 2)) x := fun x ↦
          intervalIntegral.integral_hasDerivAt_right (hcont2.intervalIntegrable 0 x)
            hcont2.stronglyMeasurable.stronglyMeasurableAtFilter hcont2.continuousAt
        exact (continuous_iff_continuousAt.mpr fun x ↦ (hftc2 x).continuousAt).continuousOn
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hg0
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun x ↦ (∫ θ in (0 : ℝ)..correspondingLemniscateAngle x, 1 / √(Real.cos (2 * θ))) -
          ∫ θ in (0 : ℝ)..x, 2 / √(1 + Real.cos (2 * θ) ^ 2))
        (fun _ ↦ 0) ht_pos hcont_g
        (fun x hx ↦ h_deriv x ⟨hx.1, lt_trans hx.2 ht.2⟩)
      have ht_ne : t - 0 ≠ 0 := sub_ne_zero.mpr ht_pos.ne'
      have h0_mem : (0 : ℝ) ∈ Ico 0 (π / 4) := ⟨le_rfl, lt_trans ht_pos ht.2⟩
      rw [eq_comm, div_eq_iff ht_ne, zero_mul, ← h_eq t ht, ← h_eq 0 h0_mem, hg0] at hslope
      linarith
  rcases lt_or_eq_of_le hα1 with hα_lt | rfl
  · exact hg_lt α ⟨hα0, hα_lt⟩
  · have h_lim_area : Tendsto (fun t ↦ 2 * squircleSectorArea t * √2)
        (𝓝[<] (π / 4)) (𝓝 (2 * squircleSectorArea (π / 4) * √2)) := by
      have hcont2 : Continuous (fun θ : ℝ ↦ 1 / √(1 + Real.cos (2 * θ) ^ 2)) := by
        refine Continuous.div continuous_const ?_ fun θ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
        exact Continuous.sqrt (continuous_const.add
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2))
      have hcont_area : Continuous squircleSectorArea := by
        rw [funext squircleSectorArea_def]
        refine continuous_const.mul (continuous_iff_continuousAt.mpr fun x ↦ ?_)
        exact (intervalIntegral.integral_hasDerivAt_right (hcont2.intervalIntegrable 0 x)
          hcont2.stronglyMeasurable.stronglyMeasurableAtFilter hcont2.continuousAt).continuousAt
      exact ((continuous_const.mul hcont_area).mul continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have h_lim_arc : Tendsto (fun t ↦ lemniscateArcLengthFromP (correspondingLemniscateAngle t))
        (𝓝[<] (π / 4)) (𝓝 (lemniscateArcLengthFromP (π / 4))) := by
      rw [lemniscateArcLengthFromP_pi_div_four]
      have heq_f : ∀ᶠ t in 𝓝[<] (π / 4),
          lemniscateArcLengthFromP (correspondingLemniscateAngle t) =
            ∫ r in Ioo (0 : ℝ) 1, (Ioo (Real.cos (2 * t)) 1).indicator
              (fun r ↦ 1 / √(1 - r ^ 4)) r := by
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < π / 4 by positivity)] with t ht
        have hβ_mem := correspondingLemniscateAngle_mem_Icc ht.1.le ht.2.le
        have hcos_nn : 0 ≤ Real.cos (2 * t) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
        rw [lemniscateArcLengthFromP_eq_radial hβ_mem.1 hβ_mem.2,
          cos_two_mul_correspondingLemniscateAngle,
          Real.sqrt_sq hcos_nn,
          MeasureTheory.setIntegral_indicator measurableSet_Ioo,
          inter_eq_self_of_subset_right (Ioo_subset_Ioo_left hcos_nn)]
      have hmeas_rad : Measurable (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) :=
        measurable_const.div (Continuous.measurable (by fun_prop))
      have hdom : Tendsto (fun t ↦ ∫ r in Ioo (0 : ℝ) 1,
          (Ioo (Real.cos (2 * t)) 1).indicator (fun r ↦ 1 / √(1 - r ^ 4)) r)
          (𝓝[<] (π / 4)) (𝓝 (∫ r in Ioo (0 : ℝ) 1, 1 / √(1 - r ^ 4))) := by
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun r ↦ 1 / √(1 - r ^ 4)) ?_ ?_ integrableOn_Ioo_lemniscate_radial ?_
        · filter_upwards with t
          exact (hmeas_rad.indicator measurableSet_Ioo).aestronglyMeasurable
        · filter_upwards with t
          filter_upwards with r
          by_cases hr : r ∈ Ioo (Real.cos (2 * t)) 1
          · rw [indicator_of_mem hr, Real.norm_of_nonneg (by positivity)]
          · rw [indicator_of_notMem hr, norm_zero]
            positivity
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          have hcos_t : Tendsto (fun t ↦ Real.cos (2 * t)) (𝓝[<] (π / 4)) (𝓝 0) := by
            have h0 : Real.cos (2 * (π / 4)) = 0 := by
              rw [show 2 * (π / 4) = π / 2 by ring, Real.cos_pi_div_two]
            rw [← h0]
            exact (Real.continuous_cos.comp
              (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          refine Filter.tendsto_iff_eventually.mpr fun s hs ↦ ?_
          filter_upwards [hcos_t.eventually (gt_mem_nhds hr.1)] with t ht
          rw [indicator_of_mem (show r ∈ Ioo (Real.cos (2 * t)) 1 from ⟨ht, hr.2⟩)]
          exact mem_of_mem_nhds hs
      have hvarpi : ∫ r in Ioo (0 : ℝ) 1, 1 / √(1 - r ^ 4) =
          TauCeti.Real.lemniscateConstant / 2 := by
        rw [← lemniscateArcLengthFromP_pi_div_four,
          lemniscateArcLengthFromP_eq_radial (by positivity) le_rfl]
        have hcos : Real.cos (2 * (π / 4)) = 0 := by
          rw [show 2 * (π / 4) = π / 2 by ring, Real.cos_pi_div_two]
        rw [hcos, Real.sqrt_zero]
      rw [← hvarpi]
      exact hdom.congr' (heq_f.mono fun t ht ↦ ht.symm)
    have h_zero : Tendsto
        (fun t ↦ lemniscateArcLengthFromP (correspondingLemniscateAngle t) -
          2 * squircleSectorArea t * √2) (𝓝[<] (π / 4)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < π / 4 by positivity)] with t ht
      exact (hg_lt t ⟨ht.1.le, ht.2⟩).symm
    have h_diff := h_lim_arc.sub h_lim_area
    rw [correspondingLemniscateAngle_pi_div_four]
    exact tendsto_nhds_unique h_diff h_zero

/-- Geometric point-level statement of `Theorem \ref{main_result}`: given any point `B` in the
first quadrant of the lemniscate `(x² + y²)² = x² - y²` with polar angle `α ∈ [0, π / 4]`, its
radial projection `B'` onto the squircle `x⁴ + y⁴ = 1`, and the point `C` in the first quadrant
of the lemniscate with polar angle `β ∈ [0, π / 4]` satisfying `‖C‖ = ‖B‖²`, the lemniscate
arc length `l` from `C` to `P = (1, 0)` and squircular sector area `a` of `OPB'` satisfy
`l - 2 a √2 = 0`. -/
theorem main_result {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ π / 4) (hβ0 : 0 ≤ β) (hβ1 : β ≤ π / 4)
    (hOC : ‖lemniscatePolarParam β‖ = ‖lemniscatePolarParam α‖ ^ 2) :
    lemniscateArcLengthFromP β - 2 * squircleSectorArea α * √2 = 0 := by
  have hcos_eq : Real.cos (2 * β) = Real.cos (2 * α) ^ 2 := by
    rw [norm_lemniscatePolarParam hβ0 hβ1, norm_lemniscatePolarParam hα0 hα1] at hOC
    have h2β : 0 ≤ Real.cos (2 * β) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have h2α : 0 ≤ Real.cos (2 * α) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    calc
      Real.cos (2 * β) = √(Real.cos (2 * β)) ^ 2 := (Real.sq_sqrt h2β).symm
      _ = (√(Real.cos (2 * α)) ^ 2) ^ 2 := by rw [hOC]
      _ = Real.cos (2 * α) ^ 2 := by rw [Real.sq_sqrt h2α]
  have hβ_eq : β = correspondingLemniscateAngle α := by
    rw [correspondingLemniscateAngle_def, ← hcos_eq,
      Real.arccos_cos (by linarith) (by linarith)]
    ring
  rw [hβ_eq]
  exact main_result_polar hα0 hα1

/-! ### Squircle area (`Corollary \ref{squircle_area}`), historical identities, and bounds -/

/-- `Corollary \ref{squircle_area}` (polar octant form): the full area `8 a(π / 4)` enclosed by
the squircle `x⁴ + y⁴ = 1` is `ϖ √2`, where `ϖ = TauCeti.Real.lemniscateConstant` is the arc
length of one lobe of the lemniscate. -/
theorem squircle_area_eq :
    8 * squircleSectorArea (π / 4) = TauCeti.Real.lemniscateConstant * √2 := by
  have h := main_result_polar (by positivity) le_rfl
  rw [correspondingLemniscateAngle_pi_div_four, lemniscateArcLengthFromP_pi_div_four] at h
  have hval : 2 * squircleSectorArea (π / 4) * √2 = TauCeti.Real.lemniscateConstant / 2 := by
    linarith
  calc
    8 * squircleSectorArea (π / 4) = 2 * √2 * (2 * squircleSectorArea (π / 4) * √2) := by
      ring_nf
      rw [Real.sq_sqrt zero_le_two]
      ring
    _ = 2 * √2 * (TauCeti.Real.lemniscateConstant / 2) := by rw [hval]
    _ = TauCeti.Real.lemniscateConstant * √2 := by ring

/-- Generalized `p`-norm integral relation (`Remark \ref{keplerian_conjecture}`, Eq. 8):
for every `p > 0`, `∫₀¹ (1 - r^p)⁻¹/² dr = 2^(2/p) ∫₀¹ (1 - x^p)^(1/p) dx`. -/
theorem keplerian_p_norm_integral {p : ℝ} (hp : 0 < p) :
    ∫ r in (0 : ℝ)..1, (1 - r ^ p) ^ (-1 / 2 : ℝ) =
      (2 : ℝ) ^ (2 / p) * ∫ x in (0 : ℝ)..1, (1 - x ^ p) ^ (1 / p) := by
  have h1 : ∫ r in (0 : ℝ)..1, (1 - r ^ p) ^ (-1 / 2 : ℝ) =
      ProbabilityTheory.beta p⁻¹ (1 / 2) / p := by
    convert TauCeti.integral_one_sub_rpow_rpow hp (show (0 : ℝ) < 1 / 2 by norm_num) using 2
    norm_num
  have h2 : ∫ x in (0 : ℝ)..1, (1 - x ^ p) ^ (1 / p) =
      ProbabilityTheory.beta p⁻¹ (1 + p⁻¹) / p := by
    convert TauCeti.integral_one_sub_rpow_rpow hp (by positivity : 0 < 1 + p⁻¹) using 2
    ring_nf
  have hbeta_step : ProbabilityTheory.beta p⁻¹ (1 + p⁻¹) =
      (1 / 2) * ProbabilityTheory.beta p⁻¹ p⁻¹ := by
    rw [ProbabilityTheory.beta_comm p⁻¹ (1 + p⁻¹), add_comm,
      ProbabilityTheory.beta_add_one_left (by positivity) (by positivity)]
    have hp_inv_ne : p⁻¹ ≠ 0 := inv_ne_zero hp.ne'
    field_simp
    ring
  have hdup : ProbabilityTheory.beta p⁻¹ (1 / 2) =
      (2 : ℝ) ^ (2 / p) * ProbabilityTheory.beta p⁻¹ (1 + p⁻¹) := by
    rw [ProbabilityTheory.beta_comm p⁻¹ (1 / 2),
      ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self p⁻¹,
      hbeta_step, show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← mul_assoc, ← Real.rpow_add zero_lt_two]
    congr 1
  rw [h1, h2, hdup]
  ring

/-- Legendre–Dirichlet identity (`\label{lemnisquircle_eqn}`, Eq. 5):
`∫₀¹ (1 - u⁴)⁻¹/² du = √2 ∫₀¹ (1 - u⁴)^(1/4) du`. -/
theorem lemnisquircle_eqn :
    ∫ u in (0 : ℝ)..1, (1 - u ^ 4) ^ (-1 / 2 : ℝ) =
      √2 * ∫ u in (0 : ℝ)..1, (1 - u ^ 4) ^ (1 / 4 : ℝ) := by
  have h := keplerian_p_norm_integral (show (0 : ℝ) < 4 by norm_num)
  have h2 : (2 : ℝ) ^ ((2 : ℝ) / 4) = √2 := by
    rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [h2] at h
  simpa using h

/-- `Corollary \ref{squircle_area}` (Cartesian area integral form):
`4 ∫₀¹ (1 - x⁴)^(1/4) dx = ϖ √2`. -/
theorem squircle_cartesian_area_eq :
    4 * ∫ x in (0 : ℝ)..1, (1 - x ^ 4) ^ (1 / 4 : ℝ) =
      TauCeti.Real.lemniscateConstant * √2 := by
  have h := lemnisquircle_eqn
  rw [TauCeti.Real.lemniscateConstant_def]
  calc
    4 * ∫ x in (0 : ℝ)..1, (1 - x ^ 4) ^ (1 / 4 : ℝ)
      = 2 * √2 * (√2 * ∫ x in (0 : ℝ)..1, (1 - x ^ 4) ^ (1 / 4 : ℝ)) := by
          ring_nf
          rw [Real.sq_sqrt zero_le_two]
          ring
    _ = 2 * √2 * ∫ u in (0 : ℝ)..1, (1 - u ^ 4) ^ (-1 / 2 : ℝ) := by rw [← h]
    _ = (2 * ∫ t in (0 : ℝ)..1, (1 - t ^ 4) ^ (-1 / 2 : ℝ)) * √2 := by ring

/-- Legendre's Gamma evaluation (`\label{historic_eqn}`, Eq. 7):
`4 ∫₀¹ (1 - r⁴)⁻¹/² dr = (1 / √(2π)) [Γ(1/4)]²`. -/
theorem historic_eqn :
    4 * ∫ r in (0 : ℝ)..1, (1 - r ^ 4) ^ (-1 / 2 : ℝ) =
      (1 / √(2 * π)) * Real.Gamma (1 / 4) ^ 2 := by
  have h := TauCeti.Real.lemniscateConstant_eq_Gamma
  rw [TauCeti.Real.lemniscateConstant_def] at h
  calc
    4 * ∫ r in (0 : ℝ)..1, (1 - r ^ 4) ^ (-1 / 2 : ℝ)
      = 2 * (2 * ∫ r in (0 : ℝ)..1, (1 - r ^ 4) ^ (-1 / 2 : ℝ)) := by ring
    _ = 2 * (Real.Gamma (1 / 4) ^ 2 / (2 * √(2 * π))) := by rw [h]
    _ = (1 / √(2 * π)) * Real.Gamma (1 / 4) ^ 2 := by ring

/-- Rational lower bound `p ≤ (1 - x) ^ (1 / 4 : ℝ)` from `0 ≤ p` and `p ^ 4 ≤ 1 - x`. -/
private lemma le_rpow_quarter_of_pow_four_le {x p : ℝ} (hp0 : 0 ≤ p) (hp4 : p ^ 4 ≤ 1 - x) :
    p ≤ (1 - x) ^ (1 / 4 : ℝ) := by
  have hx : 0 ≤ 1 - x := le_trans (pow_nonneg hp0 4) hp4
  have h := Real.rpow_le_rpow (pow_nonneg hp0 4) hp4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  rw [← Real.rpow_natCast p 4, ← Real.rpow_mul hp0] at h
  norm_num at h
  exact h

/-- Rational upper bound `(1 - x) ^ (1 / 4 : ℝ) ≤ q` from `0 ≤ 1 - x`, `0 ≤ q`, and
`1 - x ≤ q ^ 4`. -/
private lemma rpow_quarter_le_of_le_pow_four {x q : ℝ} (hx : 0 ≤ 1 - x) (hq0 : 0 ≤ q)
    (hq4 : 1 - x ≤ q ^ 4) :
    (1 - x) ^ (1 / 4 : ℝ) ≤ q := by
  have h := Real.rpow_le_rpow hx hq4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  rw [← Real.rpow_natCast q 4, ← Real.rpow_mul hq0] at h
  norm_num at h
  exact h

/-- Monotonicity of `u ↦ (1 - u ^ 4) ^ (1 / 4 : ℝ)` on `[0, 1]`. -/
private lemma antitoneOn_squircle_integrand :
    AntitoneOn (fun u : ℝ ↦ (1 - u ^ 4) ^ (1 / 4 : ℝ)) (Icc 0 1) := by
  intro a ha b hb hab
  have hb1 : 0 ≤ 1 - b ^ 4 := by
    have : b ^ 4 ≤ 1 := pow_le_one₀ hb.1 hb.2
    linarith
  have ha4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha.1 hab 4
  exact Real.rpow_le_rpow hb1 (by linarith) (show (0 : ℝ) ≤ 1 / 4 by norm_num)

/-- Step-interval integral bound `c * (b - a) ≤ ∫ u in a..b, (1 - u⁴)^(1/4) ≤ d * (b - a)`
for `0 ≤ a ≤ b ≤ 1`. -/
private lemma integral_squircle_step_bounds (a b : ℝ) {c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (hc : c ≤ (1 - b ^ 4) ^ (1 / 4 : ℝ)) (hd : (1 - a ^ 4) ^ (1 / 4 : ℝ) ≤ d) :
    c * (b - a) ≤ ∫ u in a..b, (1 - u ^ 4) ^ (1 / 4 : ℝ) ∧
      ∫ u in a..b, (1 - u ^ 4) ^ (1 / 4 : ℝ) ≤ d * (b - a) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 - u ^ 4) ^ (1 / 4 : ℝ)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (continuous_const.sub (continuous_id.pow 4)).continuousOn.rpow_const
      (fun _ _ ↦ Or.inr (by norm_num))
  have hint : IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 4) ^ (1 / 4 : ℝ)) volume a b :=
    hcont.intervalIntegrable
  refine ⟨?_, ?_⟩
  · have h := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint
      (fun u hu ↦ le_trans hc (antitoneOn_squircle_integrand ⟨le_trans ha hu.1, le_trans hu.2 hb⟩
        ⟨le_trans ha hab, hb⟩ hu.2))
    simpa [smul_eq_mul, mul_comm] using h
  · have h := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
      (fun u hu ↦ le_trans (antitoneOn_squircle_integrand ⟨ha, le_trans hab hb⟩
        ⟨le_trans ha hu.1, le_trans hu.2 hb⟩ hu.1) hd)
    simpa [smul_eq_mul, mul_comm] using h

/-- Certified 8-subinterval bounds `0.830 ≤ ∫₀¹ (1 - u⁴)^(1/4) du ≤ 0.957` for the first-quadrant
squircle integral. -/
private lemma integral_squircle_quarter_bounds :
    (830 / 1000 : ℝ) ≤ ∫ u in (0 : ℝ)..1, (1 - u ^ 4) ^ (1 / 4 : ℝ) ∧
      ∫ u in (0 : ℝ)..1, (1 - u ^ 4) ^ (1 / 4 : ℝ) ≤ (957 / 1000 : ℝ) := by
  have hcont : Continuous (fun u : ℝ ↦ (1 - u ^ 4) ^ (1 / 4 : ℝ)) :=
    (continuous_const.sub (continuous_id.pow 4)).rpow_const (fun _ ↦ Or.inr (by norm_num))
  have hi : ∀ x y : ℝ, IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 4) ^ (1 / 4 : ℝ)) volume x y :=
    fun x y ↦ hcont.intervalIntegrable x y
  have hsplit : ∫ u in (0 : ℝ)..1, (1 - u ^ 4) ^ (1 / 4 : ℝ) =
      (∫ u in (0 : ℝ)..(1 / 8 : ℝ), (1 - u ^ 4) ^ (1 / 4 : ℝ)) +
      (∫ u in (1 / 8 : ℝ)..(2 / 8 : ℝ), (1 - u ^ 4) ^ (1 / 4 : ℝ)) +
      (∫ u in (2 / 8 : ℝ)..(3 / 8 : ℝ), (1 - u ^ 4) ^ (1 / 4 : ℝ)) +
      (∫ u in (3 / 8 : ℝ)..(4 / 8 : ℝ), (1 - u ^ 4) ^ (1 / 4 : ℝ)) +
      (∫ u in (4 / 8 : ℝ)..(5 / 8 : ℝ), (1 - u ^ 4) ^ (1 / 4 : ℝ)) +
      (∫ u in (5 / 8 : ℝ)..(6 / 8 : ℝ), (1 - u ^ 4) ^ (1 / 4 : ℝ)) +
      (∫ u in (6 / 8 : ℝ)..(7 / 8 : ℝ), (1 - u ^ 4) ^ (1 / 4 : ℝ)) +
      (∫ u in (7 / 8 : ℝ)..1, (1 - u ^ 4) ^ (1 / 4 : ℝ)) := by
    have h01 := (intervalIntegral.integral_add_adjacent_intervals
      (hi 0 (1 / 8)) (hi (1 / 8) (2 / 8))).symm
    have h02 := (intervalIntegral.integral_add_adjacent_intervals
      (hi 0 (2 / 8)) (hi (2 / 8) (3 / 8))).symm
    have h03 := (intervalIntegral.integral_add_adjacent_intervals
      (hi 0 (3 / 8)) (hi (3 / 8) (4 / 8))).symm
    have h04 := (intervalIntegral.integral_add_adjacent_intervals
      (hi 0 (4 / 8)) (hi (4 / 8) (5 / 8))).symm
    have h05 := (intervalIntegral.integral_add_adjacent_intervals
      (hi 0 (5 / 8)) (hi (5 / 8) (6 / 8))).symm
    have h06 := (intervalIntegral.integral_add_adjacent_intervals
      (hi 0 (6 / 8)) (hi (6 / 8) (7 / 8))).symm
    have h07 := (intervalIntegral.integral_add_adjacent_intervals
      (hi 0 (7 / 8)) (hi (7 / 8) 1)).symm
    linarith
  have hs0 := integral_squircle_step_bounds 0 (1 / 8) (by norm_num) (by norm_num) (by norm_num)
    (le_rpow_quarter_of_pow_four_le (by norm_num)
      (by norm_num : (9999 / 10000 : ℝ) ^ 4 ≤ _))
    (rpow_quarter_le_of_le_pow_four (by norm_num) (by norm_num) (by norm_num : _ ≤ (1 : ℝ) ^ 4))
  have hs1 := integral_squircle_step_bounds (1 / 8) (2 / 8) (by norm_num) (by norm_num)
    (by norm_num)
    (le_rpow_quarter_of_pow_four_le (by norm_num)
      (by norm_num : (9990 / 10000 : ℝ) ^ 4 ≤ _))
    (rpow_quarter_le_of_le_pow_four (by norm_num) (by norm_num) (by norm_num : _ ≤ (1 : ℝ) ^ 4))
  have hs2 := integral_squircle_step_bounds (2 / 8) (3 / 8) (by norm_num) (by norm_num)
    (by norm_num)
    (le_rpow_quarter_of_pow_four_le (by norm_num)
      (by norm_num : (9950 / 10000 : ℝ) ^ 4 ≤ _))
    (rpow_quarter_le_of_le_pow_four (by norm_num) (by norm_num)
      (by norm_num : _ ≤ (9991 / 10000 : ℝ) ^ 4))
  have hs3 := integral_squircle_step_bounds (3 / 8) (4 / 8) (by norm_num) (by norm_num)
    (by norm_num)
    (le_rpow_quarter_of_pow_four_le (by norm_num)
      (by norm_num : (9839 / 10000 : ℝ) ^ 4 ≤ _))
    (rpow_quarter_le_of_le_pow_four (by norm_num) (by norm_num)
      (by norm_num : _ ≤ (9951 / 10000 : ℝ) ^ 4))
  have hs4 := integral_squircle_step_bounds (4 / 8) (5 / 8) (by norm_num) (by norm_num)
    (by norm_num)
    (le_rpow_quarter_of_pow_four_le (by norm_num)
      (by norm_num : (9590 / 10000 : ℝ) ^ 4 ≤ _))
    (rpow_quarter_le_of_le_pow_four (by norm_num) (by norm_num)
      (by norm_num : _ ≤ (9840 / 10000 : ℝ) ^ 4))
  have hs5 := integral_squircle_step_bounds (5 / 8) (6 / 8) (by norm_num) (by norm_num)
    (by norm_num)
    (le_rpow_quarter_of_pow_four_le (by norm_num)
      (by norm_num : (9090 / 10000 : ℝ) ^ 4 ≤ _))
    (rpow_quarter_le_of_le_pow_four (by norm_num) (by norm_num)
      (by norm_num : _ ≤ (9595 / 10000 : ℝ) ^ 4))
  have hs6 := integral_squircle_step_bounds (6 / 8) (7 / 8) (by norm_num) (by norm_num)
    (by norm_num)
    (le_rpow_quarter_of_pow_four_le (by norm_num)
      (by norm_num : (8020 / 10000 : ℝ) ^ 4 ≤ _))
    (rpow_quarter_le_of_le_pow_four (by norm_num) (by norm_num)
      (by norm_num : _ ≤ (9093 / 10000 : ℝ) ^ 4))
  have hs7 := integral_squircle_step_bounds (7 / 8) 1 (by norm_num) (by norm_num) (by norm_num)
    (le_rpow_quarter_of_pow_four_le (by norm_num) (by norm_num : (0 : ℝ) ^ 4 ≤ _))
    (rpow_quarter_le_of_le_pow_four (by norm_num) (by norm_num)
      (by norm_num : _ ≤ (8021 / 10000 : ℝ) ^ 4))
  norm_num at hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7
  rw [hsplit]
  refine ⟨by linarith [hs0.1, hs1.1, hs2.1, hs3.1, hs4.1, hs5.1, hs6.1, hs7.1],
    by linarith [hs0.2, hs1.2, hs2.2, hs3.2, hs4.2, hs5.2, hs6.2, hs7.2]⟩

/-- Certified numerical approximation `|ϖ - 2.62205755| < 0.29` for the lemniscate constant
(`Corollary \ref{squircle_area}`). -/
theorem lemniscateConstant_approx :
    |TauCeti.Real.lemniscateConstant - 2.62205755| < 29 / 100 := by
  have h1 : TauCeti.Real.lemniscateConstant =
      2 * √2 * ∫ u in (0 : ℝ)..1, (1 - u ^ 4) ^ (1 / 4 : ℝ) := by
    rw [TauCeti.Real.lemniscateConstant_def, lemnisquircle_eqn]
    ring
  have h2_lo : (14142 / 10000 : ℝ) ≤ √2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14142 / 10000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h2_hi : √2 ≤ (14143 / 10000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14143 / 10000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  obtain ⟨hi_lo, hi_hi⟩ := integral_squircle_quarter_bounds
  rw [h1, abs_lt]
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Certified numerical approximation `|ϖ √2 - 3.70814935| < 0.40` for the area of the
squircle (`Corollary \ref{squircle_area}`). -/
theorem squircleArea_approx :
    |TauCeti.Real.lemniscateConstant * √2 - 3.70814935| < 40 / 100 := by
  have h1 : TauCeti.Real.lemniscateConstant * √2 =
      4 * ∫ u in (0 : ℝ)..1, (1 - u ^ 4) ^ (1 / 4 : ℝ) :=
    squircle_cartesian_area_eq.symm
  obtain ⟨hi_lo, hi_hi⟩ := integral_squircle_quarter_bounds
  rw [h1, abs_lt]
  refine ⟨by linarith, by linarith⟩

end Papers.arxiv_2411_19864
