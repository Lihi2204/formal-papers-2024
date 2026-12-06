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


public import Papers.arxiv_2403_05270.CircularArcs

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Triple-Intersection Arc Analysis on Four Pairwise Intersecting Circles

Formalizes the three-circle common-point analysis of Section 2 (lines 314–402) of Rom Pinchasi,
*"A note on lenses in arrangements of pairwise intersecting circles in the plane"*
(`arXiv:2403.05270`, Figures `\ref{fig:s_i}`–`\ref{fig:special_conf}`):

* **Opposite external tangency (`externallyTouching_opposite_of_triple_mem`)**:
  for four pairwise intersecting circles `C₁, C₂, C₃, C₄` with `NoNestedDiscs`, clockwise strictly
  convex centers, edges `(C₁, C₂)` and `(C₃, C₄)`, and `M ∈ C₁ ∩ C₂ ∩ C₃`, analyzing the arcs
  `s₁, s₃, s₄` on `C₂` proves `s₁ ∩ s₃ = {M}`, `M ∉ relint s₄`, and `s₄ = {M}`, forcing
  `AreExternallyTouching C₂ C₄` and `M ∈ C₄`.
* **Full `ℤ₂ × ℤ₂` triple-intersection characterization (`triple_mem_characterization`)**:
  reflection and half-turn symmetry extend opposite tangency to all four triple-membership cases,
  forcing `M ∈ C₁ ∩ C₂ ∩ C₃ ∩ C₄`, `AreExternallyTouching C₁ C₃`, `AreExternallyTouching C₂ C₄`,
  and lens status for both `(C₁, C₂)` and `(C₃, C₄)`.

## Main declarations

* `Papers.arxiv_2403_05270.triple_mem_characterization`

## Source correspondence

* `lenses_int_circles.tex` (Section 2, lines 314–402).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_05270

open EuclideanGeometry Set
open scoped EuclideanGeometry

private lemma eq_linComb_of_areaForm {u v : Plane}
    (huv : stdPlaneOrientation.areaForm u v ≠ 0) (w : Plane) :
    w = (stdPlaneOrientation.areaForm w v / stdPlaneOrientation.areaForm u v) • u +
      (stdPlaneOrientation.areaForm u w / stdPlaneOrientation.areaForm u v) • v := by
  have hmul : stdPlaneOrientation.areaForm u v • w =
      stdPlaneOrientation.areaForm w v • u + stdPlaneOrientation.areaForm u w • v := by
    ext i; fin_cases i <;>
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        stdPlaneOrientation_areaForm_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one]
      ring
  apply smul_right_injective Plane huv
  change stdPlaneOrientation.areaForm u v • w =
    stdPlaneOrientation.areaForm u v •
      ((stdPlaneOrientation.areaForm w v / stdPlaneOrientation.areaForm u v) • u +
        (stdPlaneOrientation.areaForm u w / stdPlaneOrientation.areaForm u v) • v)
  rw [hmul, smul_add, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> rw [mul_comm, div_mul_cancel₀ _ huv]

private lemma inner_lt_of_pos_comb_unit {u v w : Plane}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv_gt : -1 < @inner ℝ Plane _ u v) (huv_lt : @inner ℝ Plane _ u v < 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hw_eq : w = a • u + b • v) :
    @inner ℝ Plane _ u v < @inner ℝ Plane _ w v := by
  set c : ℝ := @inner ℝ Plane _ u v
  have hab_norm : a ^ 2 + 2 * a * b * c + b ^ 2 = 1 := by
    have h1 : ‖a • u + b • v‖ ^ 2 = 1 := by rw [← hw_eq, hw, one_pow]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt ha),
      Real.norm_of_nonneg (le_of_lt hb), hu, hv, real_inner_smul_left,
      real_inner_smul_right] at h1
    dsimp only [c]; linarith
  have hab_gt1 : 1 < a + b := by nlinarith [mul_pos ha hb]
  have hab_diff : a - b < 1 := by nlinarith [mul_pos ha hb]
  have hval : @inner ℝ Plane _ w v = a * c + b := by
    rw [hw_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv]
    dsimp only [c]; ring
  rw [hval]
  rcases le_total a 1 with ha1 | ha1 <;> nlinarith

private lemma eq_of_areaForm_zero_of_gt_neg_one {u e : Plane}
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hgt : -1 < @inner ℝ Plane _ u e)
    (hz : stdPlaneOrientation.areaForm u e = 0) : u = e := by
  have hsq := areaForm_sq_add_inner_sq u e
  rw [hz, hu, he] at hsq
  have hc1 : @inner ℝ Plane _ u e = 1 := by nlinarith
  have hd : ‖u - e‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hu, he, hc1]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))

private lemma sphere_param_mem_iff {C₂ C : Circle} (hr₂ : 0 < C₂.radius)
    {d : ℝ} (hd : d = dist C₂.center C.center) (hd_pos : 0 < d) (hCr : 0 < C.radius)
    {w : Plane} (hw : ‖w‖ = 1) :
    (C₂.radius • w +ᵥ C₂.center ∈ Metric.closedBall C.center C.radius ↔
      (C₂.radius ^ 2 + d ^ 2 - C.radius ^ 2) / (2 * d * C₂.radius) ≤
        @inner ℝ Plane _ w ((1 / d) • (C.center -ᵥ C₂.center))) ∧
    (C₂.radius • w +ᵥ C₂.center ∈ Metric.ball C.center C.radius ↔
      (C₂.radius ^ 2 + d ^ 2 - C.radius ^ 2) / (2 * d * C₂.radius) <
        @inner ℝ Plane _ w ((1 / d) • (C.center -ᵥ C₂.center))) ∧
    (C₂.radius • w +ᵥ C₂.center ∈ (C : Set Plane) ↔
      (C₂.radius ^ 2 + d ^ 2 - C.radius ^ 2) / (2 * d * C₂.radius) =
        @inner ℝ Plane _ w ((1 / d) • (C.center -ᵥ C₂.center))) := by
  set p : Plane := C₂.radius • w +ᵥ C₂.center
  have hp2 : p ∈ (C₂ : Set Plane) := by
    change dist p C₂.center = C₂.radius
    rw [dist_eq_norm_vsub]; simp only [p, vadd_vsub, norm_smul,
      Real.norm_of_nonneg (le_of_lt hr₂), hw, mul_one]
  have hdsq := dist_sq_on_sphere_eq hr₂ hd hd_pos rfl hp2
  have hw_eq : (1 / C₂.radius) • (p -ᵥ C₂.center) = w := by
    simp only [p, vadd_vsub, smul_smul, one_div_mul_cancel (ne_of_gt hr₂), one_smul]
  rw [hw_eq] at hdsq
  have hden : 0 < 2 * d * C₂.radius := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg (le_of_lt hCr), div_le_iff₀ hden]
    constructor <;> (intro h; linarith)
  · rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (le_of_lt hCr), div_lt_iff₀ hden]
    constructor <;> (intro h; linarith)
  · change dist p C.center = C.radius ↔ _
    rw [← sq_eq_sq₀ dist_nonneg (le_of_lt hCr), div_eq_iff (ne_of_gt hden)]
    constructor <;> (intro h; linarith)

private lemma cosine_threshold_bounds {F : Finset Circle}
    (hpi : IsPairwiseIntersecting F) (hnest : NoNestedDiscs F)
    {C₂ C : Circle} (h2F : C₂ ∈ F) (hCF : C ∈ F) (hC2 : C ≠ C₂)
    {d : ℝ} (hd : d = dist C₂.center C.center) (hd_pos : 0 < d) :
    -1 < (C₂.radius ^ 2 + d ^ 2 - C.radius ^ 2) / (2 * d * C₂.radius) ∧
      (C₂.radius ^ 2 + d ^ 2 - C.radius ^ 2) / (2 * d * C₂.radius) ≤ 1 ∧
      ((C₂.radius ^ 2 + d ^ 2 - C.radius ^ 2) / (2 * d * C₂.radius) = 1 ↔
        AreExternallyTouching C₂ C) := by
  obtain ⟨hFrad, _⟩ := isPairwiseIntersecting_iff.mp hpi
  have hr₂ : 0 < C₂.radius := hFrad C₂ h2F
  have hCr : 0 < C.radius := hFrad C hCF
  have hden : 0 < 2 * d * C₂.radius := by positivity
  rcases hnest.externallyTouching_or_crossing hpi h2F hCF hC2.symm with hext | hcross
  · obtain ⟨_, _, hd_eq⟩ := areExternallyTouching_iff.mp hext
    have hc1 : (C₂.radius ^ 2 + d ^ 2 - C.radius ^ 2) / (2 * d * C₂.radius) = 1 := by
      rw [div_eq_iff (ne_of_gt hden), hd, hd_eq]; ring
    exact ⟨by linarith, le_of_eq hc1, ⟨fun _ ↦ hext, fun _ ↦ hc1⟩⟩
  · obtain ⟨_, _, hlt_abs, hlt_sum⟩ := areCrossingCircles_iff.mp hcross
    have h1 : C.radius - C₂.radius < d := by linarith [(abs_lt.mp hlt_abs).1]
    have h2 : C₂.radius - C.radius < d := hd.symm ▸ (abs_lt.mp hlt_abs).2
    have hlt1 : (C₂.radius ^ 2 + d ^ 2 - C.radius ^ 2) / (2 * d * C₂.radius) < 1 := by
      rw [div_lt_iff₀ hden]; rw [hd] at *; nlinarith
    have hgt_neg1 : -1 < (C₂.radius ^ 2 + d ^ 2 - C.radius ^ 2) / (2 * d * C₂.radius) := by
      rw [lt_div_iff₀ hden]; rw [hd] at *; nlinarith
    refine ⟨hgt_neg1, le_of_lt hlt1, ⟨fun h ↦ (ne_of_lt hlt1 h).elim, fun hext ↦ ?_⟩⟩
    obtain ⟨_, _, hd_eq⟩ := areExternallyTouching_iff.mp hext
    linarith

private lemma reflected_unit_vec {u e : Plane} (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    {c : ℝ} (hue : @inner ℝ Plane _ u e = c) (f : Plane) :
    ‖(2 * c) • e - u‖ = 1 ∧
      @inner ℝ Plane _ ((2 * c) • e - u) e = c ∧
      @inner ℝ Plane _ ((2 * c) • e - u) f =
        @inner ℝ Plane _ u f -
          2 * stdPlaneOrientation.areaForm u e * stdPlaneOrientation.areaForm f e := by
  have hnorm : ‖(2 * c) • e - u‖ = 1 := by
    have hsq : ‖(2 * c) • e - u‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        he, hu, real_inner_smul_left, real_inner_comm u e, hue]; ring
    nlinarith [norm_nonneg ((2 * c) • e - u)]
  have hin_e : @inner ℝ Plane _ ((2 * c) • e - u) e = c := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, hue]; ring
  have hin_f : @inner ℝ Plane _ ((2 * c) • e - u) f =
      @inner ℝ Plane _ u f -
        2 * stdPlaneOrientation.areaForm u e * stdPlaneOrientation.areaForm f e := by
    have hlag := lagrange_areaForm_identity u e f
    rw [he, one_pow, one_mul, hue, stdPlaneOrientation.areaForm_swap e f] at hlag
    rw [inner_sub_left, real_inner_smul_left]; linarith
  exact ⟨hnorm, hin_e, hin_f⟩

private lemma inner_linComb_right (x u v : Plane) (a b : ℝ) :
    @inner ℝ Plane _ x (a • u + b • v) =
      a * @inner ℝ Plane _ x u + b * @inner ℝ Plane _ x v := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- Given four pairwise intersecting circles `C₁, C₂, C₃, C₄` with `NoNestedDiscs`, clockwise
strictly convex centers `(C₁.center, C₂.center, C₃.center, C₄.center)`, edges `(C₁, C₂)` and
`(C₃, C₄)` in `circleGraph {C₁, C₂, C₃, C₄}`, and a common point `M ∈ C₁ ∩ C₂ ∩ C₃`, the opposite
circles `C₂` and `C₄` must touch externally at `M`. -/
private lemma externallyTouching_opposite_of_triple_mem {C₁ C₂ C₃ C₄ : Circle} [DecidableEq Circle]
    (hpi : IsPairwiseIntersecting ({C₁, C₂, C₃, C₄} : Finset Circle))
    (hnest : NoNestedDiscs ({C₁, C₂, C₃, C₄} : Finset Circle))
    (hcw : (⟨![C₁.center, C₂.center, C₃.center, C₄.center]⟩ :
      Polygon Plane 4).reverse.IsStrictlyPosConvex stdPlaneOrientation)
    (he12 : IsLensIn ({C₁, C₂, C₃, C₄} : Finset Circle) C₁ C₂ ∨ AreExternallyTouching C₁ C₂)
    (he34 : IsLensIn ({C₁, C₂, C₃, C₄} : Finset Circle) C₃ C₄ ∨ AreExternallyTouching C₃ C₄)
    {M : Plane} (hM1 : M ∈ (C₁ : Set Plane)) (hM2 : M ∈ (C₂ : Set Plane))
    (hM3 : M ∈ (C₃ : Set Plane)) :
    AreExternallyTouching C₂ C₄ ∧ M ∈ (C₄ : Set Plane) := by
  let F : Finset Circle := {C₁, C₂, C₃, C₄}
  have h1F : C₁ ∈ F := by simp [F]
  have h2F : C₂ ∈ F := by simp [F]
  have h3F : C₃ ∈ F := by simp [F]
  have h4F : C₄ ∈ F := by simp [F]
  obtain ⟨hFrad, _⟩ := isPairwiseIntersecting_iff.mp hpi
  have hr₁ : 0 < C₁.radius := hFrad C₁ h1F
  have hr₂ : 0 < C₂.radius := hFrad C₂ h2F
  have hr₃ : 0 < C₃.radius := hFrad C₃ h3F
  have hr₄ : 0 < C₄.radius := hFrad C₄ h4F
  obtain ⟨hω13, hω14, hω43, _, _, _, _⟩ := clockwise_quad_areaForms hcw
  have hA12_ne : C₁.center ≠ C₂.center := fun h ↦ by
    rw [h, vsub_self, map_zero, LinearMap.zero_apply] at hω13; exact lt_irrefl 0 hω13
  have hA32_ne : C₃.center ≠ C₂.center := fun h ↦ by
    rw [h, vsub_self, map_zero] at hω13; exact lt_irrefl 0 hω13
  have hA42_ne : C₄.center ≠ C₂.center := fun h ↦ by
    rw [h, vsub_self, map_zero] at hω14; exact lt_irrefl 0 hω14
  have hA13_ne : C₁.center ≠ C₃.center := fun h ↦ by
    rw [h, stdPlaneOrientation.areaForm_apply_self] at hω13; exact lt_irrefl 0 hω13
  have hA14_ne : C₁.center ≠ C₄.center := fun h ↦ by
    rw [h, stdPlaneOrientation.areaForm_apply_self] at hω14; exact lt_irrefl 0 hω14
  have hC12 : C₁ ≠ C₂ := fun h ↦ hA12_ne (congrArg Sphere.center h)
  have hC32 : C₃ ≠ C₂ := fun h ↦ hA32_ne (congrArg Sphere.center h)
  have hC42 : C₄ ≠ C₂ := fun h ↦ hA42_ne (congrArg Sphere.center h)
  have hC13 : C₁ ≠ C₃ := fun h ↦ hA13_ne (congrArg Sphere.center h)
  have hC14 : C₁ ≠ C₄ := fun h ↦ hA14_ne (congrArg Sphere.center h)
  set d₁ : ℝ := dist C₂.center C₁.center
  set d₃ : ℝ := dist C₂.center C₃.center
  set d₄ : ℝ := dist C₂.center C₄.center
  have hd₁ : 0 < d₁ := dist_pos.mpr hA12_ne.symm
  have hd₃ : 0 < d₃ := dist_pos.mpr hA32_ne.symm
  have hd₄ : 0 < d₄ := dist_pos.mpr hA42_ne.symm
  set e₁ : Plane := (1 / d₁) • (C₁.center -ᵥ C₂.center)
  set e₃ : Plane := (1 / d₃) • (C₃.center -ᵥ C₂.center)
  set e₄ : Plane := (1 / d₄) • (C₄.center -ᵥ C₂.center)
  have he₁ : ‖e₁‖ = 1 := norm_inv_dist_smul_vsub hA12_ne
  have he₃ : ‖e₃‖ = 1 := norm_inv_dist_smul_vsub hA32_ne
  have he₄ : ‖e₄‖ = 1 := norm_inv_dist_smul_vsub hA42_ne
  have hωe13 : 0 < stdPlaneOrientation.areaForm e₁ e₃ := by
    dsimp only [e₁, e₃]
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_pos (one_div_pos.mpr hd₃) (mul_pos (one_div_pos.mpr hd₁) hω13)
  have hωe14 : 0 < stdPlaneOrientation.areaForm e₁ e₄ := by
    dsimp only [e₁, e₄]
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_pos (one_div_pos.mpr hd₄) (mul_pos (one_div_pos.mpr hd₁) hω14)
  have hωe43 : 0 < stdPlaneOrientation.areaForm e₄ e₃ := by
    dsimp only [e₄, e₃]
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_pos (one_div_pos.mpr hd₃) (mul_pos (one_div_pos.mpr hd₄) hω43)
  -- Express `e₄` as a strictly positive linear combination of `e₁` and `e₃`.
  set α : ℝ := stdPlaneOrientation.areaForm e₄ e₃ / stdPlaneOrientation.areaForm e₁ e₃
  set β : ℝ := stdPlaneOrientation.areaForm e₁ e₄ / stdPlaneOrientation.areaForm e₁ e₃
  have hα : 0 < α := div_pos hωe43 hωe13
  have hβ : 0 < β := div_pos hωe14 hωe13
  have he₄_comb : e₄ = α • e₁ + β • e₃ := eq_linComb_of_areaForm (ne_of_gt hωe13) e₄
  -- Cosine thresholds `cᵢ` characterizing `C₂ ∩ Dᵢ` (`⟪w, eᵢ⟫ ≥ cᵢ`) and `C₂ ∩ ball Cᵢ` (`> cᵢ`).
  set c₁ : ℝ := (C₂.radius ^ 2 + d₁ ^ 2 - C₁.radius ^ 2) / (2 * d₁ * C₂.radius)
  set c₃ : ℝ := (C₂.radius ^ 2 + d₃ ^ 2 - C₃.radius ^ 2) / (2 * d₃ * C₂.radius)
  set c₄ : ℝ := (C₂.radius ^ 2 + d₄ ^ 2 - C₄.radius ^ 2) / (2 * d₄ * C₂.radius)
  obtain ⟨hc₁_gt, hc₁_le, hc₁_ext⟩ :
      -1 < c₁ ∧ c₁ ≤ 1 ∧ (c₁ = 1 ↔ AreExternallyTouching C₂ C₁) :=
    cosine_threshold_bounds (d := d₁) hpi hnest h2F h1F hC12 rfl hd₁
  obtain ⟨hc₃_gt, hc₃_le, hc₃_ext⟩ :
      -1 < c₃ ∧ c₃ ≤ 1 ∧ (c₃ = 1 ↔ AreExternallyTouching C₂ C₃) :=
    cosine_threshold_bounds (d := d₃) hpi hnest h2F h3F hC32 rfl hd₃
  obtain ⟨hc₄_gt, hc₄_le, hc₄_ext⟩ :
      -1 < c₄ ∧ c₄ ≤ 1 ∧ (c₄ = 1 ↔ AreExternallyTouching C₂ C₄) :=
    cosine_threshold_bounds (d := d₄) hpi hnest h2F h4F hC42 rfl hd₄
  -- Unit vector `u` corresponding to `M ∈ C₁ ∩ C₂ ∩ C₃`.
  set u : Plane := (1 / C₂.radius) • (M -ᵥ C₂.center)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (le_of_lt hr₂)),
      ← dist_eq_norm_vsub, Metric.mem_sphere.mp hM2, one_div_mul_cancel (ne_of_gt hr₂)]
  have hM_eq : C₂.radius • u +ᵥ C₂.center = M := by
    have hv : C₂.radius • u = M -ᵥ C₂.center := by
      simp only [u, smul_smul, mul_one_div, div_self (ne_of_gt hr₂), one_smul]
    rw [hv, vsub_vadd]
  have hu_e1 : @inner ℝ Plane _ u e₁ = c₁ :=
    ((sphere_param_mem_iff hr₂ rfl hd₁ hr₁ hu_norm).2.2.mp (hM_eq.symm ▸ hM1)).symm
  have hu_e3 : @inner ℝ Plane _ u e₃ = c₃ :=
    ((sphere_param_mem_iff hr₂ rfl hd₃ hr₃ hu_norm).2.2.mp (hM_eq.symm ▸ hM3)).symm
  -- Helper: no point `p ∈ C₂` can lie in `closedBall C₃ ∩ ball C₄` or `ball C₃ ∩ closedBall C₄`.
  have hno_C2_in_34 : ∀ {w : Plane}, ‖w‖ = 1 →
      (c₃ ≤ @inner ℝ Plane _ w e₃ ∧ c₄ < @inner ℝ Plane _ w e₄) ∨
      (c₃ < @inner ℝ Plane _ w e₃ ∧ c₄ ≤ @inner ℝ Plane _ w e₄) → False := by
    intro w hw hcase
    set p : Plane := C₂.radius • w +ᵥ C₂.center
    have hp2 : p ∈ (C₂ : Set Plane) := by
      change dist p C₂.center = C₂.radius
      rw [dist_eq_norm_vsub]; simp only [p, vadd_vsub, norm_smul,
        Real.norm_of_nonneg (le_of_lt hr₂), hw, mul_one]
    have hcl3 : p ∈ Metric.closedBall C₃.center C₃.radius :=
      (sphere_param_mem_iff hr₂ rfl hd₃ hr₃ hw).1.mpr
        (hcase.elim (fun h ↦ h.1) (fun h ↦ le_of_lt h.1))
    have hcl4 : p ∈ Metric.closedBall C₄.center C₄.radius :=
      (sphere_param_mem_iff hr₂ rfl hd₄ hr₄ hw).1.mpr
        (hcase.elim (fun h ↦ le_of_lt h.2) (fun h ↦ h.2))
    rcases he34 with hl34 | hext34
    · obtain ⟨hp3, hp4⟩ := (isLensIn_iff.mp hl34).2.2.2 C₂ h2F hC32.symm hC42.symm p
        ⟨hcl3, hcl4⟩ hp2
      rcases hcase with ⟨_, hlt4⟩ | ⟨hlt3, _⟩
      · have h4 := (sphere_param_mem_iff hr₂ rfl hd₄ hr₄ hw).2.2.mp hp4; linarith
      · have h3 := (sphere_param_mem_iff hr₂ rfl hd₃ hr₃ hw).2.2.mp hp3; linarith
    · have hsing := hext34.closedBall_inter_eq_singleton
      have hp_eq : p = hext34.touchingPoint := mem_singleton_iff.mp (hsing ▸ ⟨hcl3, hcl4⟩)
      rcases hcase with ⟨_, hlt4⟩ | ⟨hlt3, _⟩
      · have hball4 : p ∈ Metric.ball C₄.center C₄.radius :=
          (sphere_param_mem_iff hr₂ rfl hd₄ hr₄ hw).2.1.mpr hlt4
        have hmem4 := hp_eq ▸ hext34.touchingPoint_mem_right
        linarith [Metric.mem_ball.mp hball4, Metric.mem_sphere.mp hmem4]
      · have hball3 : p ∈ Metric.ball C₃.center C₃.radius :=
          (sphere_param_mem_iff hr₂ rfl hd₃ hr₃ hw).2.1.mpr hlt3
        have hmem3 := hp_eq ▸ hext34.touchingPoint_mem_left
        linarith [Metric.mem_ball.mp hball3, Metric.mem_sphere.mp hmem3]
  -- Helper: no point `p ∈ C₂ ∩ C₃` or `C₂ ∩ C₄` can lie in `ball C₁` (since `(C₁, C₂)` is an edge).
  have hno_in_ball1 : ∀ {w : Plane}, ‖w‖ = 1 →
      (@inner ℝ Plane _ w e₃ = c₃ ∨ @inner ℝ Plane _ w e₄ = c₄) →
      c₁ < @inner ℝ Plane _ w e₁ → False := by
    intro w hw h34 hlt1
    set p : Plane := C₂.radius • w +ᵥ C₂.center
    have hp2 : p ∈ (C₂ : Set Plane) := by
      change dist p C₂.center = C₂.radius
      rw [dist_eq_norm_vsub]; simp only [p, vadd_vsub, norm_smul,
        Real.norm_of_nonneg (le_of_lt hr₂), hw, mul_one]
    have hball1 : p ∈ Metric.ball C₁.center C₁.radius :=
      (sphere_param_mem_iff hr₂ rfl hd₁ hr₁ hw).2.1.mpr hlt1
    rcases he12 with hl12 | hext12
    · rcases h34 with h3 | h4
      · have hp3 : p ∈ (C₃ : Set Plane) :=
          (sphere_param_mem_iff hr₂ rfl hd₃ hr₃ hw).2.2.mpr h3.symm
        exact Set.disjoint_left.mp (hl12.symm.disjoint_left_arc h3F hC32 hC13.symm) hp3
          ⟨hp2, hball1⟩
      · have hp4 : p ∈ (C₄ : Set Plane) :=
          (sphere_param_mem_iff hr₂ rfl hd₄ hr₄ hw).2.2.mpr h4.symm
        exact Set.disjoint_left.mp (hl12.symm.disjoint_left_arc h4F hC42 hC14.symm) hp4
          ⟨hp2, hball1⟩
    · have hc1_eq : c₁ = 1 := hc₁_ext.mpr hext12.symm
      have hcs : @inner ℝ Plane _ w e₁ ≤ 1 := by
        have := real_inner_le_norm w e₁; rw [hw, he₁, mul_one] at this; exact this
      linarith
  -- Step A: `M ∉ ball C₄` (equivalently `⟪u, e₄⟫ ≤ c₄`).
  have hu_e4_le : @inner ℝ Plane _ u e₄ ≤ c₄ := by
    by_contra hgt
    push Not at hgt
    exact hno_C2_in_34 hu_norm (Or.inl ⟨le_of_eq hu_e3.symm, hgt⟩)
  -- Step B: `0 ≤ ω u e₃` unconditionally (via the reflected endpoint `u₃'` of `s₃`),
  -- and `ω u e₁ ≤ 0` (`s₁ ∩ s₃ = {M}`, ruling out `s₁ ⊂ s₃`).
  have hωu3_nonneg : 0 ≤ stdPlaneOrientation.areaForm u e₃ := by
    by_contra hneg
    push Not at hneg
    obtain ⟨hu₃'_norm, hu₃'_e3, hu₃'_e1⟩ := reflected_unit_vec hu_norm he₃ hu_e3 e₁
    rw [hu_e1] at hu₃'_e1
    exact hno_in_ball1 hu₃'_norm (Or.inl hu₃'_e3)
      (by linarith [mul_neg_of_neg_of_pos hneg hωe13])
  have hωu1_le : stdPlaneOrientation.areaForm u e₁ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hωu3_pos : 0 < stdPlaneOrientation.areaForm u e₃ := by
      refine lt_of_le_of_ne hωu3_nonneg fun hz ↦ ?_
      have hue3 := eq_of_areaForm_zero_of_gt_neg_one hu_norm he₃ (hu_e3 ▸ hc₃_gt) hz.symm
      rw [hue3, stdPlaneOrientation.areaForm_swap e₃ e₁] at hpos
      linarith
    set a : ℝ := stdPlaneOrientation.areaForm e₁ e₃ / stdPlaneOrientation.areaForm u e₃
    set b : ℝ := stdPlaneOrientation.areaForm u e₁ / stdPlaneOrientation.areaForm u e₃
    have ha : 0 < a := div_pos hωe13 hωu3_pos
    have hb : 0 < b := div_pos hpos hωu3_pos
    have he₁_comb : e₁ = a • u + b • e₃ := eq_linComb_of_areaForm (ne_of_gt hωu3_pos) e₁
    have hc₃_lt1 : c₃ < 1 := by
      refine lt_of_le_of_ne hc₃_le fun hc3_1 ↦ ?_
      have hsq := areaForm_sq_add_inner_sq u e₃
      rw [hu_norm, he₃, hu_e3, hc3_1] at hsq
      have hz : stdPlaneOrientation.areaForm u e₃ ^ 2 = 0 := by linarith
      exact ne_of_gt hωu3_pos (sq_eq_zero_iff.mp hz)
    have he1_e3 : c₃ < @inner ℝ Plane _ e₁ e₃ :=
      hu_e3 ▸ inner_lt_of_pos_comb_unit hu_norm he₃ he₁
        (hu_e3 ▸ hc₃_gt) (hu_e3 ▸ hc₃_lt1) ha hb he₁_comb
    have he13_lt1 : @inner ℝ Plane _ e₁ e₃ < 1 := by
      have hsq := areaForm_sq_add_inner_sq e₁ e₃
      rw [he₁, he₃] at hsq
      by_contra hge; push Not at hge
      have h1 : @inner ℝ Plane _ e₁ e₃ ≤ 1 := by
        have := real_inner_le_norm e₁ e₃; rw [he₁, he₃, mul_one] at this; exact this
      have heq1 : @inner ℝ Plane _ e₁ e₃ = 1 := le_antisymm h1 hge
      rw [heq1] at hsq
      have hz : stdPlaneOrientation.areaForm e₁ e₃ ^ 2 = 0 := by linarith
      exact ne_of_gt hωe13 (sq_eq_zero_iff.mp hz)
    have he13_gt_neg1 : -1 < @inner ℝ Plane _ e₁ e₃ := lt_trans hc₃_gt he1_e3
    have he4_e3 : c₃ < @inner ℝ Plane _ e₄ e₃ :=
      lt_trans he1_e3
        (inner_lt_of_pos_comb_unit he₁ he₃ he₄ he13_gt_neg1 he13_lt1 hα hβ he₄_comb)
    have he4_e4 : c₄ ≤ @inner ℝ Plane _ e₄ e₄ := by
      rw [real_inner_self_eq_norm_sq, he₄, one_pow]; exact hc₄_le
    exact hno_C2_in_34 he₄ (Or.inr ⟨he4_e3, he4_e4⟩)
  -- Step C: Show `ω u e₄ = 0` (`S₄ = M`, forcing `s₄ = {M}`).
  -- First rule out `ω u e₄ < 0` (Case 1 of Section 2, `s₄ ⊂ s₁`):
  have hωu4_nonneg : 0 ≤ stdPlaneOrientation.areaForm u e₄ := by
    by_contra hneg
    push Not at hneg
    have hωu1_neg : stdPlaneOrientation.areaForm u e₁ < 0 := by
      refine lt_of_le_of_ne hωu1_le fun hz ↦ ?_
      have hue1 := eq_of_areaForm_zero_of_gt_neg_one hu_norm he₁ (hu_e1 ▸ hc₁_gt) hz
      rw [hue1] at hneg; linarith
    have hω1u_pos : 0 < stdPlaneOrientation.areaForm e₁ u := by
      rw [stdPlaneOrientation.areaForm_swap e₁ u]; linarith
    have hω4u_pos : 0 < stdPlaneOrientation.areaForm e₄ u := by
      rw [stdPlaneOrientation.areaForm_swap e₄ u]; linarith
    set p₁ : ℝ := stdPlaneOrientation.areaForm e₄ u / stdPlaneOrientation.areaForm e₁ u
    set q₁ : ℝ := stdPlaneOrientation.areaForm e₁ e₄ / stdPlaneOrientation.areaForm e₁ u
    have hp₁ : 0 < p₁ := div_pos hω4u_pos hω1u_pos
    have hq₁ : 0 < q₁ := div_pos hωe14 hω1u_pos
    have he₄_eq : e₄ = p₁ • e₁ + q₁ • u := eq_linComb_of_areaForm (ne_of_gt hω1u_pos) e₄
    have h_contra : ∀ w : Plane, ‖w‖ = 1 → @inner ℝ Plane _ w e₄ = c₄ → w ≠ u → False := by
      intro w hw hwe4 hwu
      have hwu_lt : @inner ℝ Plane _ w u < 1 := by
        have hpos_sq : 0 < ‖w - u‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwu))
        rw [norm_sub_sq_real, hw, hu_norm] at hpos_sq
        linarith
      have h1 : @inner ℝ Plane _ w e₄ = p₁ * @inner ℝ Plane _ w e₁ + q₁ * @inner ℝ Plane _ w u := by
        rw [he₄_eq, inner_linComb_right]
      have h2 : @inner ℝ Plane _ u e₄ = p₁ * c₁ + q₁ := by
        rw [he₄_eq, inner_linComb_right, hu_e1, real_inner_self_eq_norm_sq, hu_norm]; ring
      have hdiff : p₁ * (@inner ℝ Plane _ w e₁ - c₁) ≥ q₁ * (1 - @inner ℝ Plane _ w u) := by
        linarith
      have hq_pos : 0 < q₁ * (1 - @inner ℝ Plane _ w u) := mul_pos hq₁ (sub_pos.mpr hwu_lt)
      have hlt1 : c₁ < @inner ℝ Plane _ w e₁ := by
        have hp_pos : 0 < p₁ * (@inner ℝ Plane _ w e₁ - c₁) := lt_of_lt_of_le hq_pos hdiff
        linarith [(mul_pos_iff_of_pos_left hp₁).mp hp_pos]
      exact hno_in_ball1 hw (Or.inr hwe4) hlt1
    rcases eq_or_lt_of_le hc₄_le with hc₄_1 | hc₄_lt1
    · refine h_contra e₄ he₄ (by rw [real_inner_self_eq_norm_sq, he₄, one_pow, hc₄_1]) ?_
      intro h; rw [h, stdPlaneOrientation.areaForm_apply_self] at hneg; exact lt_irrefl 0 hneg
    · obtain ⟨w₀, hw₀_norm, hw₀_e4, hw₀_ne⟩ := exists_unit_inner_eq_ne he₄ u hc₄_gt hc₄_lt1
      exact h_contra w₀ hw₀_norm hw₀_e4 hw₀_ne
  -- Next rule out `0 < ω u e₄` (Case 2 of Section 2, `s₄ ⊂ s₃`):
  have hωu4_nonpos : stdPlaneOrientation.areaForm u e₄ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hωu3_pos : 0 < stdPlaneOrientation.areaForm u e₃ := by
      refine lt_of_le_of_ne hωu3_nonneg fun hz ↦ ?_
      have hue3 := eq_of_areaForm_zero_of_gt_neg_one hu_norm he₃ (hu_e3 ▸ hc₃_gt) hz.symm
      rw [hue3, stdPlaneOrientation.areaForm_swap e₃ e₄] at hpos; linarith
    set p₃ : ℝ := stdPlaneOrientation.areaForm u e₄ / stdPlaneOrientation.areaForm u e₃
    set q₃ : ℝ := stdPlaneOrientation.areaForm e₄ e₃ / stdPlaneOrientation.areaForm u e₃
    have hp₃ : 0 < p₃ := div_pos hpos hωu3_pos
    have hq₃ : 0 < q₃ := div_pos hωe43 hωu3_pos
    have he₄_eq : e₄ = p₃ • e₃ + q₃ • u := by
      rw [add_comm]; exact eq_linComb_of_areaForm (ne_of_gt hωu3_pos) e₄
    have h_contra : ∀ w : Plane, ‖w‖ = 1 → @inner ℝ Plane _ w e₄ = c₄ → w ≠ u → False := by
      intro w hw hwe4 hwu
      have hwu_lt : @inner ℝ Plane _ w u < 1 := by
        have hpos_sq : 0 < ‖w - u‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwu))
        rw [norm_sub_sq_real, hw, hu_norm] at hpos_sq
        linarith
      have h1 : @inner ℝ Plane _ w e₄ = p₃ * @inner ℝ Plane _ w e₃ + q₃ * @inner ℝ Plane _ w u := by
        rw [he₄_eq, inner_linComb_right]
      have h2 : @inner ℝ Plane _ u e₄ = p₃ * c₃ + q₃ := by
        rw [he₄_eq, inner_linComb_right, hu_e3, real_inner_self_eq_norm_sq, hu_norm]; ring
      have hdiff : p₃ * (@inner ℝ Plane _ w e₃ - c₃) ≥ q₃ * (1 - @inner ℝ Plane _ w u) := by
        linarith
      have hq_pos : 0 < q₃ * (1 - @inner ℝ Plane _ w u) := mul_pos hq₃ (sub_pos.mpr hwu_lt)
      have hlt3 : c₃ < @inner ℝ Plane _ w e₃ := by
        have hp_pos : 0 < p₃ * (@inner ℝ Plane _ w e₃ - c₃) := lt_of_lt_of_le hq_pos hdiff
        linarith [(mul_pos_iff_of_pos_left hp₃).mp hp_pos]
      exact hno_C2_in_34 hw (Or.inr ⟨hlt3, le_of_eq hwe4.symm⟩)
    rcases eq_or_lt_of_le hc₄_le with hc₄_1 | hc₄_lt1
    · refine h_contra e₄ he₄ (by rw [real_inner_self_eq_norm_sq, he₄, one_pow, hc₄_1]) ?_
      intro h; rw [h, stdPlaneOrientation.areaForm_apply_self] at hpos; exact lt_irrefl 0 hpos
    · obtain ⟨w₀, hw₀_norm, hw₀_e4, hw₀_ne⟩ := exists_unit_inner_eq_ne he₄ u hc₄_gt hc₄_lt1
      exact h_contra w₀ hw₀_norm hw₀_e4 hw₀_ne
  -- Conclusion: `ω u e₄ = 0`, so `u = e₄` (`u = -e₄` contradicts `ω u e₁ ≤ 0 < ω e₁ e₄`).
  have hωu4_zero : stdPlaneOrientation.areaForm u e₄ = 0 := le_antisymm hωu4_nonpos hωu4_nonneg
  have hue4_eq1 : @inner ℝ Plane _ u e₄ = 1 := by
    have hsq := areaForm_sq_add_inner_sq u e₄
    rw [hωu4_zero, hu_norm, he₄] at hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show @inner ℝ Plane _ u e₄ ^ 2 = 1 ^ 2 by linarith) with
      h1 | hneg1
    · exact h1
    · exfalso
      have hu_neg : u = -e₄ := by
        have hd : ‖u + e₄‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, hu_norm, he₄, hneg1]; ring
        exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))
      rw [hu_neg, map_neg, LinearMap.neg_apply, stdPlaneOrientation.areaForm_swap e₄ e₁] at hωu1_le
      linarith
  have hc₄_eq1 : c₄ = 1 := le_antisymm hc₄_le (hue4_eq1 ▸ hu_e4_le)
  refine ⟨hc₄_ext.mp hc₄_eq1, ?_⟩
  rw [← hM_eq]
  exact (sphere_param_mem_iff hr₂ rfl hd₄ hr₄ hu_norm).2.2.mpr (hc₄_eq1.trans hue4_eq1.symm)

/-! ### 3. Symmetry on Four Circles (`ℤ₂ × ℤ₂`) and Full Triple-Intersection Characterization -/

private def reflPlane (p : Plane) : Plane := !₂[p 0, -(p 1)]

private lemma reflPlane_involutive (p : Plane) : reflPlane (reflPlane p) = p := by
  ext i; fin_cases i <;> simp [reflPlane]

private lemma dist_reflPlane (p q : Plane) : dist (reflPlane p) (reflPlane q) = dist p q := by
  have hsq : dist (reflPlane p) (reflPlane q) ^ 2 = dist p q ^ 2 := by
    rw [dist_eq_norm_vsub, dist_eq_norm_vsub, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, reflPlane, vsub_eq_sub, Real.norm_eq_abs, sq_abs]; ring
  nlinarith [dist_nonneg (x := reflPlane p) (y := reflPlane q), dist_nonneg (x := p) (y := q)]

private def reflCircle (C : Circle) : Circle where
  center := reflPlane C.center
  radius := C.radius

private lemma reflCircle_involutive (C : Circle) : reflCircle (reflCircle C) = C :=
  Sphere.ext (reflPlane_involutive C.center) rfl

private lemma reflCircle_injective : Function.Injective reflCircle :=
  Function.LeftInverse.injective reflCircle_involutive

private lemma mem_reflCircle_iff {C : Circle} {p : Plane} :
    reflPlane p ∈ (reflCircle C : Set Plane) ↔ p ∈ (C : Set Plane) := by
  change dist (reflPlane p) (reflPlane C.center) = C.radius ↔ dist p C.center = C.radius
  rw [dist_reflPlane]

private lemma mem_closedBall_reflCircle_iff {C : Circle} {p : Plane} :
    reflPlane p ∈ Metric.closedBall (reflCircle C).center (reflCircle C).radius ↔
      p ∈ Metric.closedBall C.center C.radius := by
  simp only [Metric.mem_closedBall, reflCircle, dist_reflPlane]

private lemma areExternallyTouching_reflCircle_iff {C₁ C₂ : Circle} :
    AreExternallyTouching (reflCircle C₁) (reflCircle C₂) ↔ AreExternallyTouching C₁ C₂ := by
  simp only [areExternallyTouching_iff, reflCircle, dist_reflPlane]

private lemma areCrossingCircles_reflCircle_iff {C₁ C₂ : Circle} :
    AreCrossingCircles (reflCircle C₁) (reflCircle C₂) ↔ AreCrossingCircles C₁ C₂ := by
  simp only [areCrossingCircles_iff, reflCircle, dist_reflPlane]

private lemma isPairwiseIntersecting_reflCircle {F : Finset Circle} [DecidableEq Circle]
    (hF : IsPairwiseIntersecting F) :
    IsPairwiseIntersecting (F.image reflCircle) := by
  obtain ⟨hr, hi⟩ := isPairwiseIntersecting_iff.mp hF
  rw [isPairwiseIntersecting_iff]
  refine ⟨?_, ?_⟩
  · intro C hC; obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC; exact hr D hD
  · intro C₁ h1 C₂ h2
    obtain ⟨D₁, hD1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨D₂, hD2, rfl⟩ := Finset.mem_image.mp h2
    obtain ⟨p, hp1, hp2⟩ := hi D₁ hD1 D₂ hD2
    exact ⟨reflPlane p, mem_reflCircle_iff.mpr hp1, mem_reflCircle_iff.mpr hp2⟩

private lemma noNestedDiscs_reflCircle {F : Finset Circle} [DecidableEq Circle]
    (hn : NoNestedDiscs F) :
    NoNestedDiscs (F.image reflCircle) := by
  rw [noNestedDiscs_iff] at hn ⊢
  intro C₁ h1 C₂ h2 hne hsub
  obtain ⟨D₁, hD1, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨D₂, hD2, rfl⟩ := Finset.mem_image.mp h2
  refine hn D₁ hD1 D₂ hD2 (fun h ↦ hne (congrArg reflCircle h)) fun p hp ↦ ?_
  have h1 := hsub (mem_closedBall_reflCircle_iff.mpr hp)
  exact mem_closedBall_reflCircle_iff.mp h1

private lemma isLensIn_reflCircle {F : Finset Circle} [DecidableEq Circle] {C₁ C₂ : Circle}
    (hl : IsLensIn F C₁ C₂) :
    IsLensIn (F.image reflCircle) (reflCircle C₁) (reflCircle C₂) := by
  obtain ⟨h1, h2, hcr, hav⟩ := isLensIn_iff.mp hl
  rw [isLensIn_iff]
  refine ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2,
    areCrossingCircles_reflCircle_iff.mpr hcr, ?_⟩
  intro C₃ h3 h31 h32 p ⟨hp1, hp2⟩ hp3
  obtain ⟨D₃, hD3, rfl⟩ := Finset.mem_image.mp h3
  have hD31 : D₃ ≠ C₁ := fun h ↦ h31 (congrArg reflCircle h)
  have hD32 : D₃ ≠ C₂ := fun h ↦ h32 (congrArg reflCircle h)
  set q := reflPlane p
  have hpq : reflPlane q = p := reflPlane_involutive p
  rw [← hpq, mem_closedBall_reflCircle_iff] at hp1 hp2
  rw [← hpq, mem_reflCircle_iff] at hp3
  obtain ⟨hq1, hq2⟩ := hav D₃ hD3 hD31 hD32 q ⟨hp1, hp2⟩ hp3
  exact ⟨hpq ▸ mem_reflCircle_iff.mpr hq1, hpq ▸ mem_reflCircle_iff.mpr hq2⟩

private lemma reflPlane_clockwise_quad {A₁ A₂ A₃ A₄ : Plane}
    (hcw : (⟨![A₁, A₂, A₃, A₄]⟩ : Polygon Plane 4).reverse.IsStrictlyPosConvex
      stdPlaneOrientation) :
    (⟨![reflPlane A₂, reflPlane A₁, reflPlane A₄, reflPlane A₃]⟩ :
      Polygon Plane 4).reverse.IsStrictlyPosConvex stdPlaneOrientation := by
  have hneg : (⟨![A₁, A₂, A₃, A₄]⟩ : Polygon Plane 4).IsStrictlyPosConvex
      (-stdPlaneOrientation) := by
    have h := (Polygon.isStrictlyPosConvex_reverse_neg_orientation_iff
      stdPlaneOrientation (⟨![A₁, A₂, A₃, A₄]⟩ : Polygon Plane 4).reverse).mpr hcw
    rwa [Polygon.reverse_reverse] at h
  suffices hgoal : (⟨![reflPlane A₂, reflPlane A₁, reflPlane A₄, reflPlane A₃]⟩ :
      Polygon Plane 4).IsStrictlyPosConvex (-stdPlaneOrientation) by
    have h := (Polygon.isStrictlyPosConvex_reverse_neg_orientation_iff
      (-stdPlaneOrientation)
      (⟨![reflPlane A₂, reflPlane A₁, reflPlane A₄, reflPlane A₃]⟩ : Polygon Plane 4)).mpr hgoal
    rwa [neg_neg] at h
  have hv := fun (j l : Fin 4) (hlj : l ≠ j) (hlr : l ≠ finRotate 4 j) ↦
    hneg.vertex_mem_openEdgeHalfPlane j l hlj hlr
  have h02 := hv 0 2 (by decide) (by decide)
  have h03 := hv 0 3 (by decide) (by decide)
  have h13 := hv 1 3 (by decide) (by decide)
  have h10 := hv 1 0 (by decide) (by decide)
  have h20 := hv 2 0 (by decide) (by decide)
  have h21 := hv 2 1 (by decide) (by decide)
  have h31 := hv 3 1 (by decide) (by decide)
  have h32 := hv 3 2 (by decide) (by decide)
  simp only [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def,
    Orientation.areaForm_neg_orientation, LinearMap.neg_apply, neg_pos,
    Fin.isValue, finRotate_apply, Fin.reduceAdd,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h02 h03 h13 h10 h20 h21 h31 h32
  rw [Polygon.isStrictlyPosConvex_iff]
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  simp only [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def,
    Orientation.areaForm_neg_orientation, LinearMap.neg_apply, neg_pos]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      finRotate_apply, Fin.reduceAdd] at hki hkr ⊢
  all_goals try exact (hki rfl).elim
  all_goals try exact (hkr rfl).elim
  all_goals
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      stdPlaneOrientation_areaForm_apply, reflPlane, vsub_eq_sub, PiLp.sub_apply,
      Fin.isValue] at h02 h03 h13 h10 h20 h21 h31 h32 ⊢
    linarith

private lemma rotate2_clockwise_quad {A₁ A₂ A₃ A₄ : Plane}
    (hcw : (⟨![A₁, A₂, A₃, A₄]⟩ : Polygon Plane 4).reverse.IsStrictlyPosConvex
      stdPlaneOrientation) :
    (⟨![A₃, A₄, A₁, A₂]⟩ : Polygon Plane 4).reverse.IsStrictlyPosConvex
      stdPlaneOrientation := by
  have heq : (⟨![A₃, A₄, A₁, A₂]⟩ : Polygon Plane 4).reverse =
      (⟨![A₁, A₂, A₃, A₄]⟩ : Polygon Plane 4).reverse.rotate.rotate := by
    apply Polygon.ext; intro i
    fin_cases i <;> simp [Polygon.rotate_apply, Polygon.reverse_apply, finRotate_apply]
  rwa [heq, Polygon.isStrictlyPosConvex_rotate_iff, Polygon.isStrictlyPosConvex_rotate_iff]

/-- Given a four-circle pairwise intersecting family `F` with `(F : Set Circle) = {C₁, C₂, C₃, C₄}`,
`NoNestedDiscs F`, clockwise strictly convex centers `(C₁.center, C₂.center, C₃.center, C₄.center)`,
and edges `(C₁, C₂)` and `(C₃, C₄)` in `circleGraph F`, if `M` lies on any three of
`C₁, C₂, C₃, C₄`, then `M` lies on all four, `C₁` touches `C₃` externally at `M`, `C₂` touches `C₄`
externally at `M`, and both `(C₁, C₂)` and `(C₃, C₄)` are lenses in `F`. -/
theorem triple_mem_characterization {F : Finset Circle} {C₁ C₂ C₃ C₄ : Circle}
    (hF : (F : Set Circle) = {C₁, C₂, C₃, C₄})
    (hpi : IsPairwiseIntersecting F)
    (hnest : NoNestedDiscs F)
    (hcw : (⟨![C₁.center, C₂.center, C₃.center, C₄.center]⟩ :
      Polygon Plane 4).reverse.IsStrictlyPosConvex stdPlaneOrientation)
    (he12 : IsLensIn F C₁ C₂ ∨ AreExternallyTouching C₁ C₂)
    (he34 : IsLensIn F C₃ C₄ ∨ AreExternallyTouching C₃ C₄)
    {M : Plane}
    (htriple :
      (M ∈ (C₁ : Set Plane) ∧ M ∈ (C₂ : Set Plane) ∧ M ∈ (C₃ : Set Plane)) ∨
      (M ∈ (C₁ : Set Plane) ∧ M ∈ (C₂ : Set Plane) ∧ M ∈ (C₄ : Set Plane)) ∨
      (M ∈ (C₁ : Set Plane) ∧ M ∈ (C₃ : Set Plane) ∧ M ∈ (C₄ : Set Plane)) ∨
      (M ∈ (C₂ : Set Plane) ∧ M ∈ (C₃ : Set Plane) ∧ M ∈ (C₄ : Set Plane))) :
    M ∈ (C₁ : Set Plane) ∧ M ∈ (C₂ : Set Plane) ∧ M ∈ (C₃ : Set Plane) ∧ M ∈ (C₄ : Set Plane) ∧
      AreExternallyTouching C₁ C₃ ∧ AreExternallyTouching C₂ C₄ ∧
      IsLensIn F C₁ C₂ ∧ IsLensIn F C₃ C₄ := by
  classical
  have hF_eq : F = ({C₁, C₂, C₃, C₄} : Finset Circle) :=
    Finset.coe_injective (by simpa using hF)
  subst hF_eq
  -- Step 1: reduce all 4 triple-membership cases to `{C₁, C₂, C₃}` via `ℤ₂ × ℤ₂` symmetry.
  have h123 : ∀ {D₁ D₂ D₃ D₄ : Circle} {P : Plane},
      IsPairwiseIntersecting ({D₁, D₂, D₃, D₄} : Finset Circle) →
      NoNestedDiscs ({D₁, D₂, D₃, D₄} : Finset Circle) →
      (⟨![D₁.center, D₂.center, D₃.center, D₄.center]⟩ :
        Polygon Plane 4).reverse.IsStrictlyPosConvex stdPlaneOrientation →
      (IsLensIn ({D₁, D₂, D₃, D₄} : Finset Circle) D₁ D₂ ∨ AreExternallyTouching D₁ D₂) →
      (IsLensIn ({D₁, D₂, D₃, D₄} : Finset Circle) D₃ D₄ ∨ AreExternallyTouching D₃ D₄) →
      P ∈ (D₁ : Set Plane) → P ∈ (D₂ : Set Plane) → P ∈ (D₃ : Set Plane) →
      P ∈ (D₄ : Set Plane) ∧ AreExternallyTouching D₁ D₃ ∧ AreExternallyTouching D₂ D₄ := by
    intro D₁ D₂ D₃ D₄ P hpi' hnest' hcw' he12' he34' hP1 hP2 hP3
    obtain ⟨hext24, hP4⟩ :=
      externallyTouching_opposite_of_triple_mem hpi' hnest' hcw' he12' he34' hP1 hP2 hP3
    -- Apply reflection `(D₂, D₁, D₄, D₃)` with `reflPlane P ∈ refl(D₂) ∩ refl(D₁) ∩ refl(D₄)`.
    have hF_refl : ({reflCircle D₂, reflCircle D₁, reflCircle D₄, reflCircle D₃} : Finset Circle) =
        ({D₁, D₂, D₃, D₄} : Finset Circle).image reflCircle := by
      ext x; simp [or_comm, or_left_comm]
    have hpi_r : IsPairwiseIntersecting
        ({reflCircle D₂, reflCircle D₁, reflCircle D₄, reflCircle D₃} : Finset Circle) :=
      hF_refl ▸ isPairwiseIntersecting_reflCircle hpi'
    have hnest_r : NoNestedDiscs
        ({reflCircle D₂, reflCircle D₁, reflCircle D₄, reflCircle D₃} : Finset Circle) :=
      hF_refl ▸ noNestedDiscs_reflCircle hnest'
    have he21_r : IsLensIn
        ({reflCircle D₂, reflCircle D₁, reflCircle D₄, reflCircle D₃} : Finset Circle)
        (reflCircle D₂) (reflCircle D₁) ∨
        AreExternallyTouching (reflCircle D₂) (reflCircle D₁) := by
      rw [hF_refl]
      exact he12'.imp (fun hl ↦ isLensIn_reflCircle hl.symm)
        (fun ht ↦ areExternallyTouching_reflCircle_iff.mpr ht.symm)
    have he43_r : IsLensIn
        ({reflCircle D₂, reflCircle D₁, reflCircle D₄, reflCircle D₃} : Finset Circle)
        (reflCircle D₄) (reflCircle D₃) ∨
        AreExternallyTouching (reflCircle D₄) (reflCircle D₃) := by
      rw [hF_refl]
      exact he34'.imp (fun hl ↦ isLensIn_reflCircle hl.symm)
        (fun ht ↦ areExternallyTouching_reflCircle_iff.mpr ht.symm)
    obtain ⟨hext13_r, _⟩ := externallyTouching_opposite_of_triple_mem hpi_r hnest_r
      (reflPlane_clockwise_quad hcw') he21_r he43_r
      (mem_reflCircle_iff.mpr hP2) (mem_reflCircle_iff.mpr hP1) (mem_reflCircle_iff.mpr hP4)
    exact ⟨hP4, areExternallyTouching_reflCircle_iff.mp hext13_r, hext24⟩
  have hcore : M ∈ (C₁ : Set Plane) ∧ M ∈ (C₂ : Set Plane) ∧ M ∈ (C₃ : Set Plane) ∧
      M ∈ (C₄ : Set Plane) ∧ AreExternallyTouching C₁ C₃ ∧ AreExternallyTouching C₂ C₄ := by
    rcases htriple with ⟨hM1, hM2, hM3⟩ | ⟨hM1, hM2, hM4⟩ | ⟨hM1, hM3, hM4⟩ | ⟨hM2, hM3, hM4⟩
    · obtain ⟨hM4, ht13, ht24⟩ := h123 hpi hnest hcw he12 he34 hM1 hM2 hM3
      exact ⟨hM1, hM2, hM3, hM4, ht13, ht24⟩
    · -- Reflection `(C₂, C₁, C₄, C₃)`: `reflPlane M ∈ rC₂ ∩ rC₁ ∩ rC₄`.
      have hF_r : ({reflCircle C₂, reflCircle C₁, reflCircle C₄, reflCircle C₃} : Finset Circle) =
          ({C₁, C₂, C₃, C₄} : Finset Circle).image reflCircle := by
        ext x; simp [or_comm, or_left_comm]
      obtain ⟨hM3_r, ht24_r, ht13_r⟩ := h123 (hF_r ▸ isPairwiseIntersecting_reflCircle hpi)
        (hF_r ▸ noNestedDiscs_reflCircle hnest) (reflPlane_clockwise_quad hcw)
        (hF_r ▸ he12.imp (fun hl ↦ isLensIn_reflCircle (IsLensIn.symm hl))
          (fun ht ↦ areExternallyTouching_reflCircle_iff.mpr (AreExternallyTouching.symm ht)))
        (hF_r ▸ he34.imp (fun hl ↦ isLensIn_reflCircle (IsLensIn.symm hl))
          (fun ht ↦ areExternallyTouching_reflCircle_iff.mpr (AreExternallyTouching.symm ht)))
        (mem_reflCircle_iff.mpr hM2) (mem_reflCircle_iff.mpr hM1) (mem_reflCircle_iff.mpr hM4)
      exact ⟨hM1, hM2, mem_reflCircle_iff.mp hM3_r, hM4,
        areExternallyTouching_reflCircle_iff.mp ht13_r,
        areExternallyTouching_reflCircle_iff.mp ht24_r⟩
    · -- Rotation `(C₃, C₄, C₁, C₂)`: `M ∈ C₃ ∩ C₄ ∩ C₁`.
      have hF_rot : ({C₃, C₄, C₁, C₂} : Finset Circle) = {C₁, C₂, C₃, C₄} := by
        ext x; simp [or_comm, or_left_comm]
      obtain ⟨hM2, ht31, ht42⟩ := h123 (hF_rot ▸ hpi) (hF_rot ▸ hnest)
        (rotate2_clockwise_quad hcw) (hF_rot ▸ he34) (hF_rot ▸ he12) hM3 hM4 hM1
      exact ⟨hM1, hM2, hM3, hM4, ht31.symm, ht42.symm⟩
    · -- Rotation + Reflection `(C₄, C₃, C₂, C₁)`: `reflPlane M ∈ rC₄ ∩ rC₃ ∩ rC₂`.
      have hF_rr : ({reflCircle C₄, reflCircle C₃, reflCircle C₂, reflCircle C₁} : Finset Circle) =
          ({C₁, C₂, C₃, C₄} : Finset Circle).image reflCircle := by
        ext x; simp [or_comm, or_left_comm]
      obtain ⟨hM1_r, ht42_r, ht31_r⟩ := h123 (hF_rr ▸ isPairwiseIntersecting_reflCircle hpi)
        (hF_rr ▸ noNestedDiscs_reflCircle hnest)
        (reflPlane_clockwise_quad (rotate2_clockwise_quad hcw))
        (hF_rr ▸ he34.imp (fun hl ↦ isLensIn_reflCircle (IsLensIn.symm hl))
          (fun ht ↦ areExternallyTouching_reflCircle_iff.mpr (AreExternallyTouching.symm ht)))
        (hF_rr ▸ he12.imp (fun hl ↦ isLensIn_reflCircle (IsLensIn.symm hl))
          (fun ht ↦ areExternallyTouching_reflCircle_iff.mpr (AreExternallyTouching.symm ht)))
        (mem_reflCircle_iff.mpr hM4) (mem_reflCircle_iff.mpr hM3) (mem_reflCircle_iff.mpr hM2)
      exact ⟨mem_reflCircle_iff.mp hM1_r, hM2, hM3, hM4,
        (areExternallyTouching_reflCircle_iff.mp ht31_r).symm,
        (areExternallyTouching_reflCircle_iff.mp ht42_r).symm⟩
  obtain ⟨hM1, hM2, hM3, hM4, ht13, ht24⟩ := hcore
  -- Neither `(C₁, C₂)` nor `(C₃, C₄)` can touch externally (`not_three_pairwise_touching`).
  obtain ⟨hω13, hω14, hω43, _, _, _, _⟩ := clockwise_quad_areaForms hcw
  have hC12 : C₁ ≠ C₂ := fun h ↦ by
    rw [congrArg Sphere.center h, vsub_self, map_zero, LinearMap.zero_apply] at hω13
    exact lt_irrefl 0 hω13
  have hC23 : C₂ ≠ C₃ := fun h ↦ by
    rw [congrArg Sphere.center h, vsub_self, map_zero] at hω13
    exact lt_irrefl 0 hω13
  have hC13 : C₁ ≠ C₃ := ht13.ne
  have hC34 : C₃ ≠ C₄ := fun h ↦ by
    rw [congrArg Sphere.center h, stdPlaneOrientation.areaForm_apply_self] at hω43
    exact lt_irrefl 0 hω43
  have hC14 : C₁ ≠ C₄ := fun h ↦ by
    rw [congrArg Sphere.center h, stdPlaneOrientation.areaForm_apply_self] at hω14
    exact lt_irrefl 0 hω14
  have hl12 : IsLensIn ({C₁, C₂, C₃, C₄} : Finset Circle) C₁ C₂ :=
    he12.resolve_right fun ht12 ↦
      not_three_pairwise_touching hpi hnest (by simp) (by simp) (by simp)
        hC13.symm hC12 hC23.symm hM3 hM1 hM2 (Or.inl ht13.symm) (Or.inl ht12)
  have hl34 : IsLensIn ({C₁, C₂, C₃, C₄} : Finset Circle) C₃ C₄ :=
    he34.resolve_right fun ht34 ↦
      not_three_pairwise_touching hpi hnest (by simp) (by simp) (by simp)
        hC13 hC34 hC14 hM1 hM3 hM4 (Or.inl ht13) (Or.inl ht34)
  exact ⟨hM1, hM2, hM3, hM4, ht13, ht24, hl12, hl34⟩


end Papers.arxiv_2403_05270

end
