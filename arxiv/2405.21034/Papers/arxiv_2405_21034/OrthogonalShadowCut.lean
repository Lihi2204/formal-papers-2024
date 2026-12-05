module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_21034.OrthogonalVisibility

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Geometry.Polygon.Simple
import TauCeti.Topology.FilledHull

/-!
# Shadow-Cut Disjointness and Half-Plane Routing (Section 3)

Given a `ReflexShadowRay P s X` produced from an unseen interior point `y`, this module shows
that the active orthogonal extension cut `C = cutSegment P iC bC` at the blocking reflex vertex
`vstar` is completely disjoint from `X`, and connects `s` inside `polygonRegion P \ cutFirstSegment
P iC bC`
to a point `z_p` near `vstar` on the exterior-quadrant side of `C`.

## Main results
* `shadow_cut_disjoint_and_join`: establishes `Disjoint X C` and a path from `s` to `z_p` in
  `polygonRegion P \ C0` for both the parallel (`C ⊆ V({y})`) and non-parallel (`C \ {vstar} ⊆
  Hneg`)
  regimes.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped ENNReal unitInterval

public section

private lemma unitDir_norm {z : ℂ} (hz : 0 < ‖z‖) : ‖z / (‖z‖ : ℂ)‖ = 1 := by
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    div_self hz.ne']

private lemma smul_unitDir {z : ℂ} (hz : 0 < ‖z‖) : ‖z‖ • (z / (‖z‖ : ℂ)) = z := by
  have hne0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  simpa [Complex.real_smul] using mul_div_cancel₀ z hne0

private lemma perpUnit_norm {sg : ℝ} {d : ℂ} (hsg : sg = 1 ∨ sg = -1) (hd : ‖d‖ = 1) :
    ‖(⟨-(sg * d.im), sg * d.re⟩ : ℂ)‖ = 1 := by
  have hsg2 : sg * sg = 1 := by rcases hsg with h | h <;> simp [h]
  have hd2 : d.re ^ 2 + d.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hd
    rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
  have hsq : ‖(⟨-(sg * d.im), sg * d.re⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have : -(sg * d.im) * -(sg * d.im) + sg * d.re * (sg * d.re) =
        (sg * sg) * (d.re ^ 2 + d.im ^ 2) := by ring
    rw [this, hsg2, hd2, mul_one]
  nlinarith [norm_nonneg (⟨-(sg * d.im), sg * d.re⟩ : ℂ)]


/-- Helper for the parallel regime (`cross2D (w - y) (cutDir P iC bC) = 0`): shows `C ⊆ V({y})`,
hence `Disjoint X C` and `JoinedIn (polygonRegion P \ C0) s z_p`. -/
private lemma shadow_cut_parallel_disjoint_and_join {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s y w z_p : ℂ} {X : Set ℂ} {sg t_v sx sy : ℝ}
    (hy_int : y ∈ polygonInterior P) (hwy_ne : w ≠ y)
    (hseg_yw : segment ℝ y w ⊆ polygonRegion P)
    (hX_disj_Vy : Disjoint X (visibilityRegion (polygonRegion P) {y}))
    (htv_pos : 0 < t_v) (htv_lt1 : t_v < 1)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1)
    (iC : Fin P.numVertices) (bC c_axis : Bool)
    (hvC : cutStart P iC bC = (1 - t_v) • w + t_v • y)
    (hdC : cutDir P iC bC = (if c_axis then ⟨-sx, 0⟩ else ⟨0, -sy⟩))
    (henterC : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (0 : ℝ) ε,
      cutStart P iC bC + t • cutDir P iC bC ∈ polygonInterior P)
    (hC_nonpos : ∀ z ∈ cutSegment P iC bC, sg * cross2D (w - y) (z - y) ≤ 0)
    (hwy_signs : if c_axis then 0 ≤ sy * (w - y).im ∧ sx * (w - y).re ≤ 0
      else 0 ≤ sx * (w - y).re ∧ sy * (w - y).im ≤ 0)
    (hjoin_zp : JoinedIn (polygonRegion P \ visibilityRegion (polygonRegion P) {y} ∪
      polygonInterior P ∩ { z : ℂ | 0 < sg * cross2D (w - y) (z - y) }) s z_p)
    (hpar : cross2D (w - y) (cutDir P iC bC) = 0) :
    Disjoint X (cutSegment P iC bC) ∧
      JoinedIn (polygonRegion P \ cutFirstSegment P iC bC) s z_p := by
  have hyP : y ∈ polygonRegion P := polygonInterior_subset_polygonRegion P hy_int
  have hsx_sq : sx * sx = 1 := by rcases hsx with h | h <;> simp [h]
  have hsy_sq : sy * sy = 1 := by rcases hsy with h | h <;> simp [h]
  have hwy_pos : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwy_ne)
  let d_w : ℂ := (w - y) / (‖w - y‖ : ℂ)
  have hwy_eq : w - y = ‖w - y‖ • d_w := (smul_unitDir hwy_pos).symm
  let vstar : ℂ := (1 - t_v) • w + t_v • y
  obtain ⟨hfC_pos, hfC_le, _, _, _, hfC_sub, hC_sub, _⟩ := cutSegment_properties hP s iC bC henterC
  have hmaxC_pos : 0 < cutMaxParam P iC bC := lt_of_lt_of_le hfC_pos hfC_le
  have hd_eq : cutDir P iC bC = d_w := by
    have hdw_axis : if c_axis then (w - y).im = 0 else (w - y).re = 0 := by
      cases c_axis <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdC ⊢
      · rw [hdC] at hpar; simp only [cross2D_eq, mul_zero, sub_zero] at hpar
        exact (mul_eq_zero.mp hpar).resolve_right
          (neg_ne_zero.mpr (by rcases hsy with h | h <;> norm_num [h]))
      · rw [hdC] at hpar; simp only [cross2D_eq, mul_zero, zero_sub, neg_eq_zero] at hpar
        exact (mul_eq_zero.mp hpar).resolve_right
          (neg_ne_zero.mpr (by rcases hsx with h | h <;> norm_num [h]))
    cases c_axis <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdC hdw_axis hwy_signs ⊢
    · have him_neg : sy * (w - y).im < 0 := lt_of_le_of_ne hwy_signs.2 fun h0 ↦
        hwy_ne (Complex.ext (sub_eq_zero.mp hdw_axis) (sub_eq_zero.mp
          ((mul_eq_zero.mp h0).resolve_left (by rcases hsy with h | h <;> norm_num [h]))))
      have hnorm_eq : ‖w - y‖ = -(sy * (w - y).im) := by
        have hsq : ‖w - y‖ ^ 2 = (-(sy * (w - y).im)) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hdw_axis, zero_mul, zero_add]
          have : (-(sy * (w - y).im)) ^ 2 = (sy * sy) * ((w - y).im * (w - y).im) := by ring
          rw [this, hsy_sq, one_mul]
        nlinarith [norm_nonneg (w - y)]
      rw [hdC]; apply Complex.ext
      · simp [d_w, Complex.div_ofReal_re, hdw_axis]
      · simp only [d_w, Complex.div_ofReal_im, hnorm_eq]
        exact (eq_div_iff (by linarith : -(sy * (w - y).im) ≠ 0)).mpr
          (by linear_combination (w - y).im * hsy_sq)
    · have hre_neg : sx * (w - y).re < 0 := lt_of_le_of_ne hwy_signs.2 fun h0 ↦
        hwy_ne (Complex.ext (sub_eq_zero.mp
          ((mul_eq_zero.mp h0).resolve_left (by rcases hsx with h | h <;> norm_num [h])))
          (sub_eq_zero.mp hdw_axis))
      have hnorm_eq : ‖w - y‖ = -(sx * (w - y).re) := by
        have hsq : ‖w - y‖ ^ 2 = (-(sx * (w - y).re)) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hdw_axis, zero_mul, add_zero]
          have : (-(sx * (w - y).re)) ^ 2 = (sx * sx) * ((w - y).re * (w - y).re) := by ring
          rw [this, hsx_sq, one_mul]
        nlinarith [norm_nonneg (w - y)]
      rw [hdC]; apply Complex.ext
      · simp only [d_w, Complex.div_ofReal_re, hnorm_eq]
        exact (eq_div_iff (by linarith : -(sx * (w - y).re) ≠ 0)).mpr
          (by linear_combination (w - y).re * hsx_sq)
      · simp [d_w, Complex.div_ofReal_im, hdw_axis]
  have hC_sub_Vy : cutSegment P iC bC ⊆ visibilityRegion (polygonRegion P) {y} := fun z hz ↦ by
    rw [mem_visibilityRegion_iff]
    refine ⟨y, mem_singleton y, sees_iff.mpr ⟨hyP, hC_sub hz, ?_⟩⟩
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    have ha_eq : a = 1 - b := by linarith
    subst ha_eq
    let τ := b * cutMaxParam P iC bC
    have hτ_nn : 0 ≤ τ := mul_nonneg hb hmaxC_pos.le
    have hzeq : (1 - b) • cutStart P iC bC + b • cutEnd P iC bC = vstar + τ • d_w := by
      change (1 - b) • cutStart P iC bC +
        b • (cutStart P iC bC + cutMaxParam P iC bC • cutDir P iC bC) = _
      rw [hvC, hd_eq]; dsimp only [vstar, τ]; simp only [Complex.real_smul]; push_cast; ring
    have hv_minus_y : vstar - y = ((1 - t_v) * ‖w - y‖) • d_w := by
      have h1 : vstar - y = (1 - t_v) • (w - y) := by
        dsimp only [vstar]; simp only [Complex.real_smul]; push_cast; ring
      rw [h1]; conv_lhs => rw [hwy_eq]
      rw [smul_smul]
    have hseg_yv : segment ℝ y vstar ⊆ polygonRegion P :=
      ((convex_segment y w).segment_subset (left_mem_segment ℝ y w)
        ⟨t_v, 1 - t_v, htv_pos.le, by linarith, by ring, by dsimp only [vstar]; abel⟩).trans hseg_yw
    have hseg_vz : segment ℝ vstar (vstar + τ • d_w) ⊆ polygonRegion P := by
      rw [← hzeq]
      exact ((convex_segment _ _).segment_subset (hvC ▸ left_mem_segment ℝ _ _)
        ⟨1 - b, b, ha, hb, by ring, rfl⟩).trans hC_sub
    rw [hzeq]
    rintro q ⟨u1, u2, hu1, hu2, hu12, rfl⟩
    have hu1_eq : u1 = 1 - u2 := by linarith
    subst hu1_eq
    let L0 := (1 - t_v) * ‖w - y‖
    have hL0_pos : 0 < L0 := mul_pos (by linarith) hwy_pos
    have hq_eq : (1 - u2) • y + u2 • (vstar + τ • d_w) = y + (u2 * (L0 + τ)) • d_w := by
      have hv_eq : vstar = y + L0 • d_w := eq_add_of_sub_eq' hv_minus_y
      rw [hv_eq]; simp only [Complex.real_smul]; push_cast; ring
    rcases le_or_gt (u2 * (L0 + τ)) L0 with hle | hgt
    · apply hseg_yv
      let α := u2 * (L0 + τ) / L0
      refine ⟨1 - α, α, sub_nonneg.mpr ((div_le_one hL0_pos).mpr hle),
        div_nonneg (mul_nonneg hu2 (by linarith)) hL0_pos.le, by ring, ?_⟩
      have hv_eq : vstar = y + L0 • d_w := eq_add_of_sub_eq' hv_minus_y
      rw [hq_eq, hv_eq]; simp only [α, Complex.real_smul]; push_cast; field_simp [hL0_pos.ne']; ring
    · apply hseg_vz
      have hτ_pos : 0 < τ := by nlinarith
      let β := (u2 * (L0 + τ) - L0) / τ
      refine ⟨1 - β, β, sub_nonneg.mpr ((div_le_one hτ_pos).mpr (by nlinarith)),
        div_nonneg (by linarith) hτ_pos.le, by ring, ?_⟩
      have hv_eq : vstar = y + L0 • d_w := eq_add_of_sub_eq' hv_minus_y
      rw [hq_eq, hv_eq]; simp only [β, Complex.real_smul]; push_cast; field_simp [hτ_pos.ne']; ring
  refine ⟨hX_disj_Vy.mono_right hC_sub_Vy, hjoin_zp.mono fun z hz ↦ ?_⟩
  rcases hz with ⟨hzP, hznotVy⟩ | ⟨hzInt, hzHpos⟩
  · exact ⟨hzP, fun hzC0 ↦ hznotVy (hC_sub_Vy (hfC_sub hzC0))⟩
  · exact ⟨polygonInterior_subset_polygonRegion P hzInt,
      fun hzC0 ↦ not_le.mpr hzHpos (hC_nonpos z (hfC_sub hzC0))⟩

/-- Helper for the non-parallel regime: constructs the first boundary hit `q_w = vstar + tw_first •
d_w`
along the ray `d_w = (w - y) / ‖w - y‖` from `vstar` and proves its crosscut properties. -/
private lemma shadow_ray_first_hit_crosscut {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    {y w : ℂ} {sg t_v sx sy rv δ_v ε' : ℝ}
    (hy_int : y ∈ polygonInterior P) (hwy_ne : w ≠ y)
    (hseg_yw : segment ℝ y w ⊆ polygonRegion P)
    (hsg : sg = 1 ∨ sg = -1) (htv_pos : 0 < t_v) (htv_lt1 : t_v < 1)
    (hvstar_bd : (1 - t_v) • w + t_v • y ∈ polygonBoundary P)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) (hrv : 0 < rv)
    (hreflex :
      Disjoint
        { z ∈ ball ((1 - t_v) • w + t_v • y) rv |
          0 < sx * (z.re - ((1 - t_v) • w + t_v • y).re) ∧
          0 < sy * (z.im - ((1 - t_v) • w + t_v • y).im) }
        (polygonRegion P) ∧
      { z ∈ ball ((1 - t_v) • w + t_v • y) rv |
        sx * (z.re - ((1 - t_v) • w + t_v • y).re) < 0 ∨
        sy * (z.im - ((1 - t_v) • w + t_v • y).im) < 0 } ⊆ polygonInterior P)
    (hQext_in_Hpos : ∀ a b : ℝ, 0 < a → 0 < b →
      0 < sg * cross2D (w - y) ⟨a * sx, b * sy⟩)
    (iC : Fin P.numVertices) (bC c_axis : Bool)
    (hdC : cutDir P iC bC = (if c_axis then ⟨-sx, 0⟩ else ⟨0, -sy⟩))
    (hwy_signs : if c_axis then 0 ≤ sy * (w - y).im ∧ sx * (w - y).re ≤ 0
      else 0 ≤ sx * (w - y).re ∧ sy * (w - y).im ≤ 0)
    (hδv_pos : 0 < δ_v) (hε'_pos : 0 < ε')
    (hzp_ball : ((1 - t_v) • w + t_v • y) + δ_v • ((w - y) / (‖w - y‖ : ℂ)) +
      ε' • (⟨-(sg * ((w - y) / (‖w - y‖ : ℂ)).im), sg * ((w - y) / (‖w - y‖ : ℂ)).re⟩ : ℂ) ∈
      ball ((1 - t_v) • w + t_v • y) (rv / 2))
    (hzp_P : ((1 - t_v) • w + t_v • y) + δ_v • ((w - y) / (‖w - y‖ : ℂ)) +
      ε' • (⟨-(sg * ((w - y) / (‖w - y‖ : ℂ)).im), sg * ((w - y) / (‖w - y‖ : ℂ)).re⟩ : ℂ) ∈
      polygonRegion P)
    (hpar : cross2D (w - y) (cutDir P iC bC) ≠ 0) :
    ∃ tw_first : ℝ, 0 < tw_first ∧
      let vstar := (1 - t_v) • w + t_v • y
      let d_w := (w - y) / (‖w - y‖ : ℂ)
      let q_w := vstar + tw_first • d_w
      vstar ≠ q_w ∧
      q_w ∈ polygonBoundary P ∧
      openSegment ℝ vstar q_w ⊆ polygonInterior P ∧
      segment ℝ vstar q_w ⊆ visibilityRegion (polygonRegion P) {y} ∧
      ∀ z ∈ segment ℝ vstar q_w, cross2D (w - y) (z - y) = 0 := by
  have hyP : y ∈ polygonRegion P := polygonInterior_subset_polygonRegion P hy_int
  have hsx_sq : sx * sx = 1 := by rcases hsx with h | h <;> simp [h]
  have hsy_sq : sy * sy = 1 := by rcases hsy with h | h <;> simp [h]
  have hprod_sign : sg * sx * sy = -1 ∨ sg * sx * sy = 1 := by
    rcases hsg with h1 | h1 <;> rcases hsx with h2 | h2 <;> rcases hsy with h3 | h3 <;>
      simp [h1, h2, h3]
  have hwy_pos : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwy_ne)
  let vstar : ℂ := (1 - t_v) • w + t_v • y
  have hvstar_P : vstar ∈ polygonRegion P := polygonBoundary_subset_polygonRegion P hvstar_bd
  let d_w : ℂ := (w - y) / (‖w - y‖ : ℂ)
  have hdw_norm : ‖d_w‖ = 1 := unitDir_norm hwy_pos
  have hwy_eq : w - y = ‖w - y‖ • d_w := (smul_unitDir hwy_pos).symm
  let nH : ℂ := ⟨-(sg * d_w.im), sg * d_w.re⟩
  let z_p : ℂ := vstar + δ_v • d_w + ε' • nH
  have hdw_enter : ∃ εw : ℝ, 0 < εw ∧
    ∀ τ ∈ Ioo (0 : ℝ) εw, vstar + τ • d_w ∈ polygonInterior P := by
    refine ⟨min (rv / 2) (t_v * ‖w - y‖ / 2), lt_min (half_pos hrv) (by positivity), fun τ hτ ↦ ?_⟩
    apply hreflex.2
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hτ.1, hdw_norm, mul_one]
      exact (lt_of_lt_of_le hτ.2 (min_le_left _ _)).trans (half_lt_self hrv)
    · cases c_axis <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdC hwy_signs hpar ⊢
      · rw [hdC] at hpar
        have hre_ne : (w - y).re ≠ 0 := fun h ↦ by simp only [cross2D_eq] at hpar; simp [h] at hpar
        have hre_pos : 0 < sx * (w - y).re := lt_of_le_of_ne hwy_signs.1
          (Ne.symm (mul_ne_zero (by rcases hsx with h | h <;> norm_num [h]) hre_ne))
        have him_neg : sy * (w - y).im < 0 := by
          refine lt_of_le_of_ne hwy_signs.2 fun him0 ↦ ?_
          have hwim : (w - y).im = 0 :=
            (mul_eq_zero.mp him0).resolve_left (by rcases hsy with h | h <;> norm_num [h])
          have hdw_eq : d_w = ⟨sx, 0⟩ := by
            have hnorm_eq : ‖w - y‖ = sx * (w - y).re := by
              have hsq : ‖w - y‖ ^ 2 = (sx * (w - y).re) ^ 2 := by
                rw [Complex.sq_norm, Complex.normSq_apply, hwim, zero_mul, add_zero]
                have : (sx * (w - y).re) ^ 2 = (sx * sx) * ((w - y).re * (w - y).re) := by ring
                rw [this, hsx_sq, one_mul]
              nlinarith [norm_nonneg (w - y)]
            apply Complex.ext
            · simp only [d_w, Complex.div_ofReal_re, hnorm_eq]
              exact (div_eq_iff hre_pos.ne').mpr (by linear_combination -(w - y).re * hsx_sq)
            · simp [d_w, Complex.div_ofReal_im, hwim]
          have hzp_in_Qext : 0 < sx * (z_p.re - vstar.re) ∧ 0 < sy * (z_p.im - vstar.im) := by
            have hsg_val : sg * sx * sy = 1 := by
              have h1 := hQext_in_Hpos 1 1 zero_lt_one zero_lt_one
              simp only [cross2D_eq] at h1; rw [hwy_eq, hdw_eq] at h1
              simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, one_mul] at h1
              have h1' : 0 < ‖w - y‖ * (sg * sx * sy) := by linarith
              rcases hprod_sign with hm | hp
              · rw [hm] at h1'; linarith
              · exact hp
            have hnH_eq : nH = ⟨0, sy⟩ := by
              apply Complex.ext
              · simp [nH, hdw_eq]
              · simp only [nH, hdw_eq]
                linear_combination sy * hsg_val - sg * sx * hsy_sq
            refine ⟨?_, ?_⟩
            · simp only [z_p, hdw_eq, hnH_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
              rw [show sx * (vstar.re + δ_v * sx - vstar.re) = δ_v * (sx * sx) by ring, hsx_sq]
              linarith
            · simp only [z_p, hdw_eq, hnH_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
                Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
              rw [show sy * (vstar.im + ε' * sy - vstar.im) = ε' * (sy * sy) by ring, hsy_sq]
              linarith
          exact Set.disjoint_left.mp hreflex.1
            ⟨Metric.ball_subset_ball (by linarith) hzp_ball, hzp_in_Qext⟩ hzp_P
        right
        change sy * ((vstar + τ • d_w).im - vstar.im) < 0
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, d_w, Complex.div_ofReal_im]
        rw [show sy * (vstar.im + τ * ((w - y).im / ‖w - y‖) - vstar.im) =
          τ * (sy * (w - y).im) / ‖w - y‖ by ring]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hτ.1 him_neg) hwy_pos
      · rw [hdC] at hpar
        have him_ne : (w - y).im ≠ 0 := fun h ↦ by simp only [cross2D_eq] at hpar; simp [h] at hpar
        have him_pos : 0 < sy * (w - y).im := lt_of_le_of_ne hwy_signs.1
          (Ne.symm (mul_ne_zero (by rcases hsy with h | h <;> norm_num [h]) him_ne))
        have hre_neg : sx * (w - y).re < 0 := by
          refine lt_of_le_of_ne hwy_signs.2 fun hre0 ↦ ?_
          have hwre : (w - y).re = 0 :=
            (mul_eq_zero.mp hre0).resolve_left (by rcases hsx with h | h <;> norm_num [h])
          have hdw_eq : d_w = ⟨0, sy⟩ := by
            have hnorm_eq : ‖w - y‖ = sy * (w - y).im := by
              have hsq : ‖w - y‖ ^ 2 = (sy * (w - y).im) ^ 2 := by
                rw [Complex.sq_norm, Complex.normSq_apply, hwre, zero_mul, zero_add]
                have : (sy * (w - y).im) ^ 2 = (sy * sy) * ((w - y).im * (w - y).im) := by ring
                rw [this, hsy_sq, one_mul]
              nlinarith [norm_nonneg (w - y)]
            apply Complex.ext
            · simp [d_w, Complex.div_ofReal_re, hwre]
            · simp only [d_w, Complex.div_ofReal_im, hnorm_eq]
              exact (div_eq_iff him_pos.ne').mpr (by linear_combination -(w - y).im * hsy_sq)
          have hzp_in_Qext : 0 < sx * (z_p.re - vstar.re) ∧ 0 < sy * (z_p.im - vstar.im) := by
            have hsg_val : sg * sx * sy = -1 := by
              have h1 := hQext_in_Hpos 1 1 zero_lt_one zero_lt_one
              simp only [cross2D_eq] at h1; rw [hwy_eq, hdw_eq] at h1
              simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, one_mul] at h1
              have h1' : 0 < -(‖w - y‖ * (sg * sx * sy)) := by linarith
              rcases hprod_sign with hm | hp
              · exact hm
              · rw [hp] at h1'; linarith
            have hnH_eq : nH = ⟨sx, 0⟩ := by
              apply Complex.ext
              · simp only [nH, hdw_eq]
                linear_combination -sx * hsg_val + sg * sy * hsx_sq
              · simp [nH, hdw_eq]
            refine ⟨?_, ?_⟩
            · simp only [z_p, hdw_eq, hnH_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
              rw [show sx * (vstar.re + ε' * sx - vstar.re) = ε' * (sx * sx) by ring, hsx_sq]
              linarith
            · simp only [z_p, hdw_eq, hnH_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
                Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
              rw [show sy * (vstar.im + δ_v * sy - vstar.im) = δ_v * (sy * sy) by ring, hsy_sq]
              linarith
          exact Set.disjoint_left.mp hreflex.1
            ⟨Metric.ball_subset_ball (by linarith) hzp_ball, hzp_in_Qext⟩ hzp_P
        left
        change sx * ((vstar + τ • d_w).re - vstar.re) < 0
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, d_w, Complex.div_ofReal_re]
        rw [show sx * (vstar.re + τ * ((w - y).re / ‖w - y‖) - vstar.re) =
          τ * (sx * (w - y).re) / ‖w - y‖ by ring]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hτ.1 hre_neg) hwy_pos
  obtain ⟨εw, hεw_pos, hεw_int⟩ := hdw_enter
  let SW_max : Set ℝ := { t : ℝ | 0 ≤ t ∧ ∀ τ ∈ Icc 0 t, vstar + τ • d_w ∈ polygonRegion P }
  have hSWm_ne : SW_max.Nonempty := ⟨0, le_rfl, fun τ hτ ↦ by
    have : τ = 0 := le_antisymm hτ.2 hτ.1; rw [this, zero_smul, add_zero]; exact hvstar_P⟩
  have hSWm_bdd : BddAbove SW_max := by
    obtain ⟨R, hR⟩ := (isBounded_polygonRegion P).subset_closedBall vstar
    refine ⟨max R 0, fun t ht ↦ ?_⟩
    have hm := Metric.mem_closedBall.mp (hR (ht.2 t ⟨ht.1, le_rfl⟩))
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
      hdw_norm, mul_one] at hm
    exact hm.trans (le_max_left R 0)
  let tw_max := sSup SW_max
  have htwm_pos : 0 < tw_max := lt_of_lt_of_le (half_pos hεw_pos) (le_csSup hSWm_bdd
    ⟨by linarith, fun τ hτ ↦ by
      rcases eq_or_lt_of_le hτ.1 with rfl | hpos
      · simpa using hvstar_P
      · exact polygonInterior_subset_polygonRegion P (hεw_int τ ⟨hpos, by linarith [hτ.2]⟩)⟩)
  have htwm_mem : ∀ τ ∈ Icc 0 tw_max, vstar + τ • d_w ∈ polygonRegion P := fun τ hτ ↦ by
    by_cases heq : τ = tw_max
    · subst heq
      have hcl : vstar + tw_max • d_w ∈ closure (polygonRegion P) := by
        rw [Metric.mem_closure_iff]; intro δ hδ
        obtain ⟨t, htS, htgt⟩ :=
          exists_lt_of_lt_csSup hSWm_ne (show tw_max - δ < tw_max by linarith)
        have htle : t ≤ tw_max := le_csSup hSWm_bdd htS
        refine ⟨vstar + t • d_w, htS.2 t ⟨htS.1, le_rfl⟩, ?_⟩
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), hdw_norm, mul_one]
        linarith
      rwa [(isClosed_polygonRegion P).closure_eq] at hcl
    · obtain ⟨t, htS, htgt⟩ := exists_lt_of_lt_csSup hSWm_ne (lt_of_le_of_ne hτ.2 heq)
      exact htS.2 τ ⟨hτ.1, htgt.le⟩
  have htwm_bd : vstar + tw_max • d_w ∈ polygonBoundary P := by
    by_contra hnot
    have hint : vstar + tw_max • d_w ∈ polygonInterior P := by
      rw [polygonInterior_eq_sdiff]; exact ⟨htwm_mem _ ⟨htwm_pos.le, le_rfl⟩, hnot⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_polygonInterior P).mem_nhds hint)
    have hmem : tw_max + δ / 2 ∈ SW_max := ⟨by linarith, fun τ hτ ↦ by
      rcases le_total τ tw_max with hle | hge
      · exact htwm_mem τ ⟨hτ.1, hle⟩
      · apply polygonInterior_subset_polygonRegion P; apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (by linarith), hdw_norm, mul_one]
        linarith [hτ.2]⟩
    linarith [le_csSup hSWm_bdd hmem]
  let SW_bd : Set ℝ := { t : ℝ | 0 < t ∧ vstar + t • d_w ∈ polygonBoundary P }
  have hSWb_ne : SW_bd.Nonempty := ⟨tw_max, htwm_pos, htwm_bd⟩
  have hSWb_bdd : BddBelow SW_bd := ⟨0, fun _ h ↦ h.1.le⟩
  let tw_first := sInf SW_bd
  have htwf_ge : εw ≤ tw_first := le_csInf hSWb_ne fun t ht ↦ by
    by_contra hlt; push Not at hlt
    exact (polygonInterior_eq_sdiff P ▸ hεw_int t ⟨ht.1, hlt⟩).2 ht.2
  have htwf_pos : 0 < tw_first := lt_of_lt_of_le hεw_pos htwf_ge
  have htwf_le : tw_first ≤ tw_max := csInf_le hSWb_bdd ⟨htwm_pos, htwm_bd⟩
  let q_w : ℂ := vstar + tw_first • d_w
  have hqw_bd : q_w ∈ polygonBoundary P := by
    have hcl : q_w ∈ closure (polygonBoundary P) := by
      rw [Metric.mem_closure_iff]; intro δ hδ
      obtain ⟨t, htS, htlt⟩ :=
        exists_lt_of_csInf_lt hSWb_ne (show tw_first < tw_first + δ by linarith)
      have htle : tw_first ≤ t := csInf_le hSWb_bdd htS
      refine ⟨vstar + t • d_w, htS.2, ?_⟩
      rw [dist_eq_norm]; change ‖vstar + tw_first • d_w - (vstar + t • d_w)‖ < δ
      rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (by linarith), hdw_norm, mul_one]
      linarith
    have hbd_cl : IsClosed (polygonBoundary P) :=
      polygonBoundary_eq_boundary P ▸ P.isSimple.isJordanCurve_boundary.isClosed
    rwa [hbd_cl.closure_eq] at hcl
  have hqw_open : openSegment ℝ vstar q_w ⊆ polygonInterior P := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have ha_eq : a = 1 - b := by linarith
    subst ha_eq
    have hzeq : (1 - b) • vstar + b • q_w = vstar + (b * tw_first) • d_w := by
      dsimp only [q_w]; simp only [Complex.real_smul]; push_cast; ring
    rw [hzeq, polygonInterior_eq_sdiff]
    have hpos : 0 < b * tw_first := mul_pos hb htwf_pos
    have hlt : b * tw_first < tw_first := by nlinarith
    refine ⟨htwm_mem _ ⟨hpos.le, hlt.le.trans htwf_le⟩, fun hbd ↦
      not_le.mpr hlt (csInf_le hSWb_bdd ⟨hpos, hbd⟩)⟩
  have hW_sub_Vy : segment ℝ vstar q_w ⊆ visibilityRegion (polygonRegion P) {y} := fun z hz ↦ by
    have hseg_yv : segment ℝ y vstar ⊆ polygonRegion P :=
      ((convex_segment y w).segment_subset (left_mem_segment ℝ y w)
        ⟨t_v, 1 - t_v, htv_pos.le, by linarith, by ring, by dsimp only [vstar]; abel⟩).trans hseg_yw
    have hseg_vq : segment ℝ vstar q_w ⊆ polygonRegion P := fun q' hq' ↦ by
      rcases hq' with ⟨a, b, ha, hb, hab, rfl⟩
      have ha_eq : a = 1 - b := by linarith
      subst ha_eq
      have hqeq : (1 - b) • vstar + b • q_w = vstar + (b * tw_first) • d_w := by
        dsimp only [q_w]; simp only [Complex.real_smul]; push_cast; ring
      rw [hqeq]
      exact htwm_mem _ ⟨mul_nonneg hb htwf_pos.le,
        (by nlinarith : b * tw_first ≤ tw_first).trans htwf_le⟩
    rw [mem_visibilityRegion_iff]
    refine ⟨y, mem_singleton y, sees_iff.mpr ⟨hyP, hseg_vq hz, ?_⟩⟩
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    have ha_eq : a = 1 - b := by linarith
    subst ha_eq
    let τ := b * tw_first
    have hτ_nn : 0 ≤ τ := mul_nonneg hb htwf_pos.le
    have hzeq : (1 - b) • vstar + b • q_w = vstar + τ • d_w := by
      dsimp only [q_w, τ]; simp only [Complex.real_smul]; push_cast; ring
    have hv_minus_y : vstar - y = ((1 - t_v) * ‖w - y‖) • d_w := by
      have h1 : vstar - y = (1 - t_v) • (w - y) := by
        dsimp only [vstar]; simp only [Complex.real_smul]; push_cast; ring
      rw [h1]; conv_lhs => rw [hwy_eq]
      rw [smul_smul]
    have hseg_vz : segment ℝ vstar (vstar + τ • d_w) ⊆ polygonRegion P := by
      rw [← hzeq]
      exact ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _)
        ⟨1 - b, b, ha, hb, by ring, rfl⟩).trans hseg_vq
    rw [hzeq]
    rintro q ⟨u1, u2, hu1, hu2, hu12, rfl⟩
    have hu1_eq : u1 = 1 - u2 := by linarith
    subst hu1_eq
    let L0 := (1 - t_v) * ‖w - y‖
    have hL0_pos : 0 < L0 := mul_pos (by linarith) hwy_pos
    have hq_eq : (1 - u2) • y + u2 • (vstar + τ • d_w) = y + (u2 * (L0 + τ)) • d_w := by
      have hv_eq : vstar = y + L0 • d_w := eq_add_of_sub_eq' hv_minus_y
      rw [hv_eq]; simp only [Complex.real_smul]; push_cast; ring
    rcases le_or_gt (u2 * (L0 + τ)) L0 with hle | hgt
    · apply hseg_yv
      let α := u2 * (L0 + τ) / L0
      refine ⟨1 - α, α, sub_nonneg.mpr ((div_le_one hL0_pos).mpr hle),
        div_nonneg (mul_nonneg hu2 (by linarith)) hL0_pos.le, by ring, ?_⟩
      have hv_eq : vstar = y + L0 • d_w := eq_add_of_sub_eq' hv_minus_y
      rw [hq_eq, hv_eq]; simp only [α, Complex.real_smul]; push_cast; field_simp [hL0_pos.ne']; ring
    · apply hseg_vz
      have hτ_pos : 0 < τ := by nlinarith
      let β := (u2 * (L0 + τ) - L0) / τ
      refine ⟨1 - β, β, sub_nonneg.mpr ((div_le_one hτ_pos).mpr (by nlinarith)),
        div_nonneg (by linarith) hτ_pos.le, by ring, ?_⟩
      have hv_eq : vstar = y + L0 • d_w := eq_add_of_sub_eq' hv_minus_y
      rw [hq_eq, hv_eq]; simp only [β, Complex.real_smul]; push_cast; field_simp [hτ_pos.ne']; ring
  have hW_cross0 : ∀ z ∈ segment ℝ vstar q_w, cross2D (w - y) (z - y) = 0 := by
    rintro z ⟨a, b, _, _, hab, rfl⟩
    have ha_eq : a = 1 - b := by linarith
    subst ha_eq
    have hzeq : (1 - b) • vstar + b • q_w = vstar + (b * tw_first) • d_w := by
      dsimp only [q_w]; simp only [Complex.real_smul]; push_cast; ring
    have hv_eq : vstar = y + ((1 - t_v) * ‖w - y‖) • d_w := by
      have h1 : vstar - y = (1 - t_v) • (w - y) := by
        dsimp only [vstar]; simp only [Complex.real_smul]; push_cast; ring
      have h2 : vstar - y = ((1 - t_v) * ‖w - y‖) • d_w := by
        rw [h1]; conv_lhs => rw [hwy_eq]; rw [smul_smul]
      exact eq_add_of_sub_eq' h2
    rw [hzeq, hv_eq]; conv_lhs => rw [hwy_eq]
    simp only [cross2D_eq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
  have hne_vq : vstar ≠ q_w := fun h ↦ by
    have : tw_first • d_w = 0 := by
      have : vstar + tw_first • d_w = vstar := h.symm; simpa using this
    rcases smul_eq_zero.mp this with h0 | h0
    · exact htwf_pos.ne' h0
    · rw [h0, norm_zero] at hdw_norm; norm_num at hdw_norm
  exact ⟨tw_first, htwf_pos, hne_vq, hqw_bd, hqw_open, hW_sub_Vy, hW_cross0⟩

/-- Helper connecting the negative-side ball point `midW - (rW / 2) • nH` directly to the cut
point `vstar + (rW / 2) • cutDir P iC bC` inside `polygonInterior P ∩ Hneg`. -/
private lemma shadow_nonparallel_neg_seg_to_cut {P : SimplePolygon ℝ ℂ}
    (hP : IsOrthogonalPolygon P) {y w : ℂ} {sg t_v sx sy rv δ_v tw_first rW : ℝ}
    (hwy_ne : w ≠ y) (hsg : sg = 1 ∨ sg = -1)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1)
    (hreflex :
      Disjoint
        { z ∈ ball ((1 - t_v) • w + t_v • y) rv |
          0 < sx * (z.re - ((1 - t_v) • w + t_v • y).re) ∧
          0 < sy * (z.im - ((1 - t_v) • w + t_v • y).im) }
        (polygonRegion P) ∧
      { z ∈ ball ((1 - t_v) • w + t_v • y) rv |
        sx * (z.re - ((1 - t_v) • w + t_v • y).re) < 0 ∨
        sy * (z.im - ((1 - t_v) • w + t_v • y).im) < 0 } ⊆ polygonInterior P)
    (hcr_x : 0 ≤ sg * cross2D (w - y) ⟨sx, 0⟩)
    (hcr_y : 0 ≤ sg * cross2D (w - y) ⟨0, sy⟩)
    (iC : Fin P.numVertices) (bC c_axis : Bool)
    (hdC : cutDir P iC bC = (if c_axis then ⟨-sx, 0⟩ else ⟨0, -sy⟩))
    (hwy_signs : if c_axis then 0 ≤ sy * (w - y).im ∧ sx * (w - y).re ≤ 0
      else 0 ≤ sx * (w - y).re ∧ sy * (w - y).im ≤ 0)
    (hδv_pos : 0 < δ_v) (hδv_rv : δ_v ≤ rv / 8)
    (htwf_pos : 0 < tw_first) (hrW_pos : 0 < rW) (hrW_rv : rW ≤ rv / 8)
    (hpar : cross2D (w - y) (cutDir P iC bC) ≠ 0)
    (hcr_neg : sg * cross2D (w - y) (cutDir P iC bC) < 0)
    (hBW_neg_H : sg * cross2D (w - y)
      ((((1 - t_v) • w + t_v • y) + min (δ_v / 2) (tw_first / 2) • ((w - y) / (‖w - y‖ : ℂ))) -
        (rW / 2) • (⟨-(sg * ((w - y) / (‖w - y‖ : ℂ)).im),
          sg * ((w - y) / (‖w - y‖ : ℂ)).re⟩ : ℂ) - y) < 0) :
    let vstar := (1 - t_v) • w + t_v • y
    let d_w := (w - y) / (‖w - y‖ : ℂ)
    let nH : ℂ := ⟨-(sg * d_w.im), sg * d_w.re⟩
    let midW := vstar + min (δ_v / 2) (tw_first / 2) • d_w
    segment ℝ (midW - (rW / 2) • nH) (vstar + (rW / 2) • cutDir P iC bC) ⊆
      polygonInterior P ∩ { z : ℂ | sg * cross2D (w - y) (z - y) < 0 } := by
  have hsx_sq : sx * sx = 1 := by rcases hsx with h | h <;> simp [h]
  have hsy_sq : sy * sy = 1 := by rcases hsy with h | h <;> simp [h]
  have hwy_pos : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwy_ne)
  let vstar : ℂ := (1 - t_v) • w + t_v • y
  let d_w : ℂ := (w - y) / (‖w - y‖ : ℂ)
  have hdw_norm : ‖d_w‖ = 1 := unitDir_norm hwy_pos
  let nH : ℂ := ⟨-(sg * d_w.im), sg * d_w.re⟩
  have hnH_norm : ‖nH‖ = 1 := perpUnit_norm hsg hdw_norm
  let midW : ℂ := vstar + min (δ_v / 2) (tw_first / 2) • d_w
  have h1_ball : midW - (rW / 2) • nH ∈ ball vstar rv := by
    rw [Metric.mem_ball, dist_eq_norm,
      show midW - (rW / 2) • nH - vstar =
        min (δ_v / 2) (tw_first / 2) • d_w - (rW / 2) • nH by simp only [midW]; ring]
    calc ‖min (δ_v / 2) (tw_first / 2) • d_w - (rW / 2) • nH‖
        ≤ ‖min (δ_v / 2) (tw_first / 2) • d_w‖ + ‖(rW / 2) • nH‖ := norm_sub_le _ _
      _ = min (δ_v / 2) (tw_first / 2) + rW / 2 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (lt_min (half_pos hδv_pos) (half_pos htwf_pos)),
            abs_of_pos (half_pos hrW_pos), hdw_norm, hnH_norm, mul_one, mul_one]
      _ < rv := by
          have ha1 : min (δ_v / 2) (tw_first / 2) ≤ δ_v / 2 := min_le_left _ _
          linarith
  have h2_ball : vstar + (rW / 2) • cutDir P iC bC ∈ ball vstar rv := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hrW_pos)]
    have hd_n : ‖cutDir P iC bC‖ = 1 := by
      rcases cutDir_axis_unit hP iC bC with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hsq : ‖cutDir P iC bC‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply, h1, zero_mul, zero_add, ← sq, ← sq_abs, h2]
          norm_num
        nlinarith [norm_nonneg (cutDir P iC bC)]
      · have hsq : ‖cutDir P iC bC‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply, h2, zero_mul, add_zero, ← sq, ← sq_abs, h1]
          norm_num
        nlinarith [norm_nonneg (cutDir P iC bC)]
    rw [hd_n, mul_one]; linarith
  have h2_Hneg : sg * cross2D (w - y) (vstar + (rW / 2) • cutDir P iC bC - y) < 0 := by
    have hrew : sg * cross2D (w - y) (vstar + (rW / 2) • cutDir P iC bC - y) =
        (rW / 2) * (sg * cross2D (w - y) (cutDir P iC bC)) := by
      simp only [cross2D_eq, vstar, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    rw [hrew]; exact mul_neg_of_pos_of_neg (half_pos hrW_pos) hcr_neg
  dsimp only
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  refine ⟨hreflex.2 ⟨(convex_ball vstar rv).segment_subset h1_ball h2_ball
    ⟨a, 1 - a, ha, hb, by ring, rfl⟩, ?_⟩, ?_⟩
  · cases c_axis <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdC hwy_signs hpar
    · right
      change sy * ((a • (midW - (rW / 2) • nH) +
        (1 - a) • (vstar + (rW / 2) • cutDir P iC bC)).im - vstar.im) < 0
      have hcr_y' : 0 ≤ sg * sy * d_w.re := by
        have : d_w.re = (w - y).re / ‖w - y‖ := by simp [d_w, Complex.div_ofReal_re]
        have hcry' : 0 ≤ sg * sy * (w - y).re := by
          simp only [cross2D_eq, mul_zero, sub_zero] at hcr_y; linarith
        rw [this, show sg * sy * ((w - y).re / ‖w - y‖) = (sg * sy * (w - y).re) / ‖w - y‖ by ring]
        exact div_nonneg hcry' hwy_pos.le
      have h1_neg : sy * ((midW - (rW / 2) • nH).im - vstar.im) < 0 := by
        have hrew : sy * ((midW - (rW / 2) • nH).im - vstar.im) =
            min (δ_v / 2) (tw_first / 2) * (sy * d_w.im) - (rW / 2) * (sg * sy * d_w.re) := by
          simp only [midW, nH, Complex.sub_im, Complex.add_im, Complex.real_smul,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
        rw [hrew]
        have hdre : d_w.re ≠ 0 := fun h ↦ by
          rw [hdC] at hpar; simp only [cross2D_eq] at hpar
          have : (w - y).re = 0 := by
            have h1 : d_w.re = (w - y).re / ‖w - y‖ := by simp [d_w, Complex.div_ofReal_re]
            rw [h1] at h; exact (div_eq_zero_iff.mp h).resolve_right hwy_pos.ne'
          simp [this] at hpar
        have h1p : 0 < sg * sy * d_w.re := lt_of_le_of_ne hcr_y'
          (Ne.symm (mul_ne_zero (mul_ne_zero (by rcases hsg with h | h <;> norm_num [h])
            (by rcases hsy with h | h <;> norm_num [h])) hdre))
        have h2le : sy * d_w.im ≤ 0 := by
          have : d_w.im = (w - y).im / ‖w - y‖ := by simp [d_w, Complex.div_ofReal_im]
          rw [this, ← mul_div_assoc]; exact div_nonpos_of_nonpos_of_nonneg hwy_signs.2 hwy_pos.le
        have hm_pos : 0 < min (δ_v / 2) (tw_first / 2) :=
          lt_min (half_pos hδv_pos) (half_pos htwf_pos)
        nlinarith
      have h2_neg : sy * ((vstar + (rW / 2) • cutDir P iC bC).im - vstar.im) < 0 := by
        rw [hdC]; simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        rw [show sy * (vstar.im + rW / 2 * -sy - vstar.im) = -(rW / 2) * (sy * sy) by ring, hsy_sq]
        linarith
      have hrew : sy * ((a • (midW - (rW / 2) • nH) +
            (1 - a) • (vstar + (rW / 2) • cutDir P iC bC)).im - vstar.im) =
          a * (sy * ((midW - (rW / 2) • nH).im - vstar.im)) +
          (1 - a) * (sy * ((vstar + (rW / 2) • cutDir P iC bC).im - vstar.im)) := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]; ring
      rw [hrew]; rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
    · left
      change sx * ((a • (midW - (rW / 2) • nH) +
        (1 - a) • (vstar + (rW / 2) • cutDir P iC bC)).re - vstar.re) < 0
      have hcr_x' : 0 ≤ -(sg * sx * d_w.im) := by
        have : d_w.im = (w - y).im / ‖w - y‖ := by simp [d_w, Complex.div_ofReal_im]
        have hcrx' : 0 ≤ -(sg * sx * (w - y).im) := by
          simp only [cross2D_eq, mul_zero, zero_sub, mul_neg] at hcr_x; linarith
        rw [this, show -(sg * sx * ((w - y).im / ‖w - y‖)) =
          -(sg * sx * (w - y).im) / ‖w - y‖ by ring]
        exact div_nonneg hcrx' hwy_pos.le
      have h1_neg : sx * ((midW - (rW / 2) • nH).re - vstar.re) < 0 := by
        have hrew : sx * ((midW - (rW / 2) • nH).re - vstar.re) =
            min (δ_v / 2) (tw_first / 2) * (sx * d_w.re) - (rW / 2) * (-(sg * sx * d_w.im)) := by
          simp only [midW, nH, Complex.sub_re, Complex.add_re, Complex.real_smul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
        rw [hrew]
        have hdim : d_w.im ≠ 0 := fun h ↦ by
          rw [hdC] at hpar; simp only [cross2D_eq] at hpar
          have : (w - y).im = 0 := by
            have h1 : d_w.im = (w - y).im / ‖w - y‖ := by simp [d_w, Complex.div_ofReal_im]
            rw [h1] at h; exact (div_eq_zero_iff.mp h).resolve_right hwy_pos.ne'
          simp [this] at hpar
        have h1p : 0 < -(sg * sx * d_w.im) := lt_of_le_of_ne hcr_x'
          (Ne.symm (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by rcases hsg with h | h <;>
            norm_num [h])
            (by rcases hsx with h | h <;> norm_num [h])) hdim)))
        have h2le : sx * d_w.re ≤ 0 := by
          have : d_w.re = (w - y).re / ‖w - y‖ := by simp [d_w, Complex.div_ofReal_re]
          rw [this, ← mul_div_assoc]; exact div_nonpos_of_nonpos_of_nonneg hwy_signs.2 hwy_pos.le
        have hm_pos : 0 < min (δ_v / 2) (tw_first / 2) :=
          lt_min (half_pos hδv_pos) (half_pos htwf_pos)
        nlinarith
      have h2_neg : sx * ((vstar + (rW / 2) • cutDir P iC bC).re - vstar.re) < 0 := by
        rw [hdC]; simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [show sx * (vstar.re + rW / 2 * -sx - vstar.re) = -(rW / 2) * (sx * sx) by ring, hsx_sq]
        linarith
      have hrew : sx * ((a • (midW - (rW / 2) • nH) +
            (1 - a) • (vstar + (rW / 2) • cutDir P iC bC)).re - vstar.re) =
          a * (sx * ((midW - (rW / 2) • nH).re - vstar.re)) +
          (1 - a) * (sx * ((vstar + (rW / 2) • cutDir P iC bC).re - vstar.re)) := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]; ring
      rw [hrew]; rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  · change sg * cross2D (w - y)
      (a • (midW - (rW / 2) • nH) + (1 - a) • (vstar + (rW / 2) • cutDir P iC bC) - y) < 0
    have hrew : sg * cross2D (w - y)
        (a • (midW - (rW / 2) • nH) + (1 - a) • (vstar + (rW / 2) • cutDir P iC bC) - y) =
        a * (sg * cross2D (w - y) (midW - (rW / 2) • nH - y)) +
        (1 - a) * (sg * cross2D (w - y) (vstar + (rW / 2) • cutDir P iC bC - y)) := by
      simp only [cross2D_eq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    rw [hrew]; rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith

/-- Helper connecting the positive-side ball point `midW + (rW / 2) • nH` to `z_p` inside
`polygonRegion P \ segment ℝ vstar q_w` using the shifted tube. -/
private lemma shadow_nonparallel_join_pos_to_zp {P : SimplePolygon ℝ ℂ}
    {s y w : ℂ} {sg t_v δ_v ε_v ε' tw_first δW rW : ℝ}
    (hwy_ne : w ≠ y) (hsg : sg = 1 ∨ sg = -1)
    (hshift_tube : ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < t_v → ∃ r_t > 0,
      ∀ t ∈ Icc 0 (t_v - δ₀), ∀ z ∈ ball ((1 - t) • w + t • y) r_t,
        0 < sg * cross2D (w - y) (z - y) → z ∈ polygonInterior P)
    (hδv_pos : 0 < δ_v) (hδv_lt : δ_v < t_v * ‖w - y‖)
    (hε'_pos : 0 < ε') (hε'_lt : ε' < ε_v)
    (hjoin_z : ∀ ε'' ∈ Ioo 0 ε_v,
      JoinedIn (polygonRegion P \ visibilityRegion (polygonRegion P) {y} ∪
        polygonInterior P ∩ { z : ℂ | 0 < sg * cross2D (w - y) (z - y) }) s
        (((1 - t_v) • w + t_v • y) + δ_v • ((w - y) / (‖w - y‖ : ℂ)) +
          ε'' • (⟨-(sg * ((w - y) / (‖w - y‖ : ℂ)).im),
            sg * ((w - y) / (‖w - y‖ : ℂ)).re⟩ : ℂ)))
    (htwf_pos : 0 < tw_first) (_hδW_pos : 0 < δW) (hrW_pos : 0 < rW) (hrW_le : rW ≤ δW / 2)
    (hballW_int : ball (((1 - t_v) • w + t_v • y) +
      min (δ_v / 2) (tw_first / 2) • ((w - y) / (‖w - y‖ : ℂ))) δW ⊆ polygonInterior P)
    (hmidW_seg : ((1 - t_v) • w + t_v • y) +
      min (δ_v / 2) (tw_first / 2) • ((w - y) / (‖w - y‖ : ℂ)) ∈
      segment ℝ ((1 - t_v) • w + t_v • y)
        (((1 - t_v) • w + t_v • y) + tw_first • ((w - y) / (‖w - y‖ : ℂ))))
    (hW_sub_Vy : segment ℝ ((1 - t_v) • w + t_v • y)
      (((1 - t_v) • w + t_v • y) + tw_first • ((w - y) / (‖w - y‖ : ℂ))) ⊆
      visibilityRegion (polygonRegion P) {y})
    (hW_cross0 : ∀ z ∈ segment ℝ ((1 - t_v) • w + t_v • y)
      (((1 - t_v) • w + t_v • y) + tw_first • ((w - y) / (‖w - y‖ : ℂ))),
      cross2D (w - y) (z - y) = 0) :
    let vstar := (1 - t_v) • w + t_v • y
    let d_w := (w - y) / (‖w - y‖ : ℂ)
    let nH : ℂ := ⟨-(sg * d_w.im), sg * d_w.re⟩
    let midW := vstar + min (δ_v / 2) (tw_first / 2) • d_w
    let q_w := vstar + tw_first • d_w
    JoinedIn (polygonRegion P \ segment ℝ vstar q_w)
      (midW + (rW / 2) • nH) (vstar + δ_v • d_w + ε' • nH) := by
  let Hpos : Set ℂ := { z : ℂ | 0 < sg * cross2D (w - y) (z - y) }
  let p : ℝ → ℂ := fun t ↦ (1 - t) • w + t • y
  let vstar : ℂ := p t_v
  have hwy_pos : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwy_ne)
  let d_w : ℂ := (w - y) / (‖w - y‖ : ℂ)
  have hdw_norm : ‖d_w‖ = 1 := unitDir_norm hwy_pos
  have hwy_eq : w - y = ‖w - y‖ • d_w := (smul_unitDir hwy_pos).symm
  let nH : ℂ := ⟨-(sg * d_w.im), sg * d_w.re⟩
  have hnH_norm : ‖nH‖ = 1 := perpUnit_norm hsg hdw_norm
  have hnH_cross : ∀ α : ℝ, sg * cross2D (w - y) (α • nH) = α * ‖w - y‖ := by
    intro α
    have hsg2 : sg * sg = 1 := by rcases hsg with h | h <;> simp [h]
    have hdw2 : d_w.re ^ 2 + d_w.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hdw_norm
      rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
    conv_lhs => rw [hwy_eq]
    simp only [cross2D_eq, nH, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination α * ‖w - y‖ * (d_w.re ^ 2 + d_w.im ^ 2) * hsg2 + α * ‖w - y‖ * hdw2
  let mW := min (δ_v / 2) (tw_first / 2)
  let midW : ℂ := vstar + mW • d_w
  let q_w : ℂ := vstar + tw_first • d_w
  let z_p : ℂ := vstar + δ_v • d_w + ε' • nH
  have hjoin_zp := hjoin_z ε' ⟨hε'_pos, hε'_lt⟩
  have hmW_pos : 0 < mW := lt_min (half_pos hδv_pos) (half_pos htwf_pos)
  have hmW_lt : mW < t_v * ‖w - y‖ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨r_t2, hrt2_pos, hrt2_int⟩ := hshift_tube (mW / ‖w - y‖) (div_pos hmW_pos hwy_pos)
    ((div_lt_iff₀ hwy_pos).mpr hmW_lt)
  let η2 := min (rW / 2) (min (r_t2 / 2) (ε' / 2))
  have hη2_pos : 0 < η2 := lt_min (half_pos hrW_pos) (lt_min (half_pos hrt2_pos) (half_pos hε'_pos))
  have hH_notW : ∀ z : ℂ, z ∈ Hpos → z ∉ segment ℝ vstar q_w := fun z hzH hzW ↦ by
    have h0 := hW_cross0 z hzW; have : 0 < sg * cross2D (w - y) (z - y) := hzH
    rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  have hmid_eta_pos : ∀ α : ℝ, 0 < α → midW + α • nH ∈ Hpos := fun α hα ↦ by
    change 0 < sg * cross2D (w - y) (midW + α • nH - y)
    have h0 := hW_cross0 midW hmidW_seg
    have hcr : cross2D (w - y) (midW + α • nH - y) = cross2D (w - y) (α • nH) := by
      simp only [cross2D_eq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at h0 ⊢
      linarith
    rw [hcr, hnH_cross]; exact mul_pos hα hwy_pos
  have hj1 : JoinedIn (polygonRegion P \ segment ℝ vstar q_w) (midW + (rW / 2) • nH) (midW +
    η2 • nH) := by
    refine ⟨{ toFun := fun u ↦ midW + ((1 - (u : ℝ)) * (rW / 2) + (u : ℝ) * η2) • nH
              continuous_toFun := by fun_prop
              source' := by simp
              target' := by simp }, fun u ↦ ?_⟩
    have hα_pos : 0 < (1 - (u : ℝ)) * (rW / 2) + (u : ℝ) * η2 := by
      rcases eq_or_lt_of_le u.2.1 with h0 | hpos <;> nlinarith [u.2.2]
    have hα_lt : (1 - (u : ℝ)) * (rW / 2) + (u : ℝ) * η2 < rW := by
      have : η2 ≤ rW / 2 := min_le_left _ _
      nlinarith [u.2.1, u.2.2]
    have hball : midW + ((1 - (u : ℝ)) * (rW / 2) + (u : ℝ) * η2) • nH ∈ ball midW δW := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hα_pos, hnH_norm, mul_one]
      linarith
    exact ⟨polygonInterior_subset_polygonRegion P (hballW_int hball),
      hH_notW _ (hmid_eta_pos _ hα_pos)⟩
  have hj2 : JoinedIn (polygonRegion P \ segment ℝ vstar q_w) (midW + η2 • nH) (vstar + δ_v • d_w +
    η2 • nH) := by
    refine ⟨{ toFun := fun u ↦ vstar + ((1 - (u : ℝ)) * mW + (u : ℝ) * δ_v) • d_w + η2 • nH
              continuous_toFun := by fun_prop
              source' := by simp [midW, mW]
              target' := by simp }, fun u ↦ ?_⟩
    let s_len := (1 - (u : ℝ)) * mW + (u : ℝ) * δ_v
    have hs_ge : mW ≤ s_len := by
      have : mW ≤ δ_v := (min_le_left _ _).trans (by linarith); nlinarith [u.2.1, u.2.2]
    have hs_le : s_len ≤ δ_v := by
      have : mW ≤ δ_v := (min_le_left _ _).trans (by linarith); nlinarith [u.2.1, u.2.2]
    let t_u := t_v - s_len / ‖w - y‖
    have htu_Icc : t_u ∈ Icc 0 (t_v - mW / ‖w - y‖) := by
      constructor
      · have : s_len / ‖w - y‖ ≤ t_v := (div_le_iff₀ hwy_pos).mpr (hs_le.trans hδv_lt.le)
        linarith
      · have : mW / ‖w - y‖ ≤ s_len / ‖w - y‖ := div_le_div_of_nonneg_right hs_ge hwy_pos.le
        linarith
    have hpt_eq : vstar + s_len • d_w = p t_u := by
      have hadd : p t_u - vstar = s_len • d_w := by
        dsimp only [p, vstar, t_u, d_w]
        simp only [Complex.real_smul]; push_cast
        have hne : (‖w - y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwy_pos.ne'
        field_simp [hne]; ring
      exact (eq_add_of_sub_eq' hadd).symm
    have hball : p t_u + η2 • nH ∈ ball (p t_u) r_t2 := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hη2_pos, hnH_norm, mul_one]
      linarith [(min_le_right (rW / 2) (min (r_t2 / 2) (ε' / 2))).trans
        (min_le_left (r_t2 / 2) (ε' / 2))]
    have hH : p t_u + η2 • nH ∈ Hpos := by
      change 0 < sg * cross2D (w - y) (p t_u + η2 • nH - y)
      have hcr : cross2D (w - y) (p t_u + η2 • nH - y) = cross2D (w - y) (η2 • nH) := by
        unfold p; simp only [cross2D_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hcr, hnH_cross]; exact mul_pos hη2_pos hwy_pos
    change vstar + s_len • d_w + η2 • nH ∈ polygonRegion P \ segment ℝ vstar q_w
    rw [hpt_eq]
    exact ⟨polygonInterior_subset_polygonRegion P (hrt2_int t_u htu_Icc _ hball hH), hH_notW _ hH⟩
  have hj3 : JoinedIn (polygonRegion P \ segment ℝ vstar q_w) (vstar + δ_v • d_w +
    η2 • nH) z_p := by
    have hη2_lt : η2 < ε_v :=
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
    exact ((hjoin_z η2 ⟨hη2_pos, hη2_lt⟩).symm.trans hjoin_zp).mono fun z hz ↦ by
      rcases hz with ⟨hzP, hznotVy⟩ | ⟨hzInt, hzHpos⟩
      · exact ⟨hzP, fun hzW ↦ hznotVy (hW_sub_Vy hzW)⟩
      · exact ⟨polygonInterior_subset_polygonRegion P hzInt, hH_notW z hzHpos⟩
  exact (hj1.trans hj2).trans hj3

/-- Helper for the non-parallel regime: splits `polygonRegion P = A ∪ B` along the visibility
crosscut `W = segment ℝ vstar q_w` and shows `X ∪ {z_p}` and `C \ {vstar}` lie on opposite sides. -/
private lemma shadow_cut_nonparallel_disjoint_and_join {P : SimplePolygon ℝ ℂ}
    [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s y w : ℂ} {X : Set ℂ} {sg t_v sx sy rv δ_v ε_v ε' tw_first : ℝ}
    (hXsub : X ⊆ polygonRegion P) (hXconn : IsPathConnected X) (hsX : s ∈ X)
    (hwy_ne : w ≠ y)
    (hX_disj_Vy : Disjoint X (visibilityRegion (polygonRegion P) {y}))
    (hsg : sg = 1 ∨ sg = -1)
    (hvstar_bd : (1 - t_v) • w + t_v • y ∈ polygonBoundary P)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) (_hrv : 0 < rv)
    (hreflex :
      Disjoint
        { z ∈ ball ((1 - t_v) • w + t_v • y) rv |
          0 < sx * (z.re - ((1 - t_v) • w + t_v • y).re) ∧
          0 < sy * (z.im - ((1 - t_v) • w + t_v • y).im) }
        (polygonRegion P) ∧
      { z ∈ ball ((1 - t_v) • w + t_v • y) rv |
        sx * (z.re - ((1 - t_v) • w + t_v • y).re) < 0 ∨
        sy * (z.im - ((1 - t_v) • w + t_v • y).im) < 0 } ⊆ polygonInterior P)
    (hcr_x : 0 ≤ sg * cross2D (w - y) ⟨sx, 0⟩)
    (hcr_y : 0 ≤ sg * cross2D (w - y) ⟨0, sy⟩)
    (hshift_tube : ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < t_v → ∃ r_t > 0,
      ∀ t ∈ Icc 0 (t_v - δ₀), ∀ z ∈ ball ((1 - t) • w + t • y) r_t,
        0 < sg * cross2D (w - y) (z - y) → z ∈ polygonInterior P)
    (iC : Fin P.numVertices) (bC c_axis : Bool)
    (hvC : cutStart P iC bC = (1 - t_v) • w + t_v • y)
    (hdC : cutDir P iC bC = (if c_axis then ⟨-sx, 0⟩ else ⟨0, -sy⟩))
    (henterC : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (0 : ℝ) ε,
      cutStart P iC bC + t • cutDir P iC bC ∈ polygonInterior P)
    (hC_nonpos : ∀ z ∈ cutSegment P iC bC, sg * cross2D (w - y) (z - y) ≤ 0)
    (hwy_signs : if c_axis then 0 ≤ sy * (w - y).im ∧ sx * (w - y).re ≤ 0
      else 0 ≤ sx * (w - y).re ∧ sy * (w - y).im ≤ 0)
    (hδv_pos : 0 < δ_v) (hδv_rv : δ_v ≤ rv / 8)
    (hδv_lt : δ_v < t_v * ‖w - y‖) (hδv_fC : δ_v ≤ cutFirstParam P iC bC / 4)
    (hε'_pos : 0 < ε') (hε'_lt : ε' < ε_v)
    (hjoin_z : ∀ ε'' ∈ Ioo 0 ε_v,
      JoinedIn (polygonRegion P \ visibilityRegion (polygonRegion P) {y} ∪
        polygonInterior P ∩ { z : ℂ | 0 < sg * cross2D (w - y) (z - y) }) s
        (((1 - t_v) • w + t_v • y) + δ_v • ((w - y) / (‖w - y‖ : ℂ)) +
          ε'' • (⟨-(sg * ((w - y) / (‖w - y‖ : ℂ)).im),
            sg * ((w - y) / (‖w - y‖ : ℂ)).re⟩ : ℂ)))
    (hpar : cross2D (w - y) (cutDir P iC bC) ≠ 0)
    (htwf_pos : 0 < tw_first)
    (hne_vq : ((1 - t_v) • w + t_v • y) ≠
      ((1 - t_v) • w + t_v • y) + tw_first • ((w - y) / (‖w - y‖ : ℂ)))
    (hqw_bd : ((1 - t_v) • w + t_v • y) + tw_first • ((w - y) / (‖w - y‖ : ℂ)) ∈ polygonBoundary P)
    (hqw_open : openSegment ℝ ((1 - t_v) • w + t_v • y)
      (((1 - t_v) • w + t_v • y) + tw_first • ((w - y) / (‖w - y‖ : ℂ))) ⊆ polygonInterior P)
    (hW_sub_Vy : segment ℝ ((1 - t_v) • w + t_v • y)
      (((1 - t_v) • w + t_v • y) + tw_first • ((w - y) / (‖w - y‖ : ℂ))) ⊆
      visibilityRegion (polygonRegion P) {y})
    (hW_cross0 : ∀ z ∈ segment ℝ ((1 - t_v) • w + t_v • y)
      (((1 - t_v) • w + t_v • y) + tw_first • ((w - y) / (‖w - y‖ : ℂ))),
      cross2D (w - y) (z - y) = 0) :
    Disjoint X (cutSegment P iC bC) ∧
    JoinedIn (polygonRegion P \ cutFirstSegment P iC bC) s
      (((1 - t_v) • w + t_v • y) + δ_v • ((w - y) / (‖w - y‖ : ℂ)) +
        ε' • (⟨-(sg * ((w - y) / (‖w - y‖ : ℂ)).im),
          sg * ((w - y) / (‖w - y‖ : ℂ)).re⟩ : ℂ)) := by
  let Hpos : Set ℂ := { z : ℂ | 0 < sg * cross2D (w - y) (z - y) }
  let p : ℝ → ℂ := fun t ↦ (1 - t) • w + t • y
  let vstar : ℂ := p t_v
  have hwy_pos : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwy_ne)
  let d_w : ℂ := (w - y) / (‖w - y‖ : ℂ)
  have hdw_norm : ‖d_w‖ = 1 := unitDir_norm hwy_pos
  have hwy_eq : w - y = ‖w - y‖ • d_w := (smul_unitDir hwy_pos).symm
  let nH : ℂ := ⟨-(sg * d_w.im), sg * d_w.re⟩
  have hnH_norm : ‖nH‖ = 1 := perpUnit_norm hsg hdw_norm
  have hnH_cross : ∀ α : ℝ, sg * cross2D (w - y) (α • nH) = α * ‖w - y‖ := by
    intro α
    have hsg2 : sg * sg = 1 := by rcases hsg with h | h <;> simp [h]
    have hdw2 : d_w.re ^ 2 + d_w.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hdw_norm
      rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
    conv_lhs => rw [hwy_eq]
    simp only [cross2D_eq, nH, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination α * ‖w - y‖ * (d_w.re ^ 2 + d_w.im ^ 2) * hsg2 + α * ‖w - y‖ * hdw2
  let C := cutSegment P iC bC
  let C0 := cutFirstSegment P iC bC
  obtain ⟨hfC_pos, hfC_le, _, _, _, hfC_sub, hC_sub, _⟩ := cutSegment_properties hP s iC bC henterC
  have hmaxC_pos : 0 < cutMaxParam P iC bC := lt_of_lt_of_le hfC_pos hfC_le
  let q_w : ℂ := vstar + tw_first • d_w
  let z_p : ℂ := vstar + δ_v • d_w + ε' • nH
  have hjoin_zp := hjoin_z ε' ⟨hε'_pos, hε'_lt⟩
  have hcr_neg : sg * cross2D (w - y) (cutDir P iC bC) < 0 := by
    have h1 := hC_nonpos (cutEnd P iC bC) (right_mem_segment ℝ _ _)
    have hrew : cross2D (w - y) (cutEnd P iC bC - y) =
        cutMaxParam P iC bC * cross2D (w - y) (cutDir P iC bC) := by
      have hce : cutEnd P iC bC = vstar + cutMaxParam P iC bC • cutDir P iC bC := by
        change cutStart P iC bC + cutMaxParam P iC bC • cutDir P iC bC = _
        rw [hvC]
      rw [hce]; simp only [cross2D_eq]; dsimp only [vstar, p]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    rw [hrew] at h1
    have hne0 : sg * cross2D (w - y) (cutDir P iC bC) ≠ 0 :=
      mul_ne_zero (by rcases hsg with h | h <;> norm_num [h]) hpar
    exact lt_of_le_of_ne (by nlinarith) hne0
  obtain ⟨A, B, hA, hB, hunAB, hinAB, hfrA, hfrB, JA, JB, hJA, hJB, hAeq, hBeq, hWA, hWB⟩ :=
    crosscut_split_polygonRegion hne_vq hvstar_bd hqw_bd hqw_open
  have hjoin_notW : JoinedIn (polygonRegion P \ segment ℝ vstar q_w) s z_p :=
    hjoin_zp.mono fun z hz ↦ by
      rcases hz with ⟨hzP, hznotVy⟩ | ⟨hzInt, hzHpos⟩
      · exact ⟨hzP, fun hzW ↦ hznotVy (hW_sub_Vy hzW)⟩
      · exact ⟨polygonInterior_subset_polygonRegion P hzInt, fun hzW ↦ by
          have hcr0 := hW_cross0 z hzW
          have : (0 : ℝ) < sg * cross2D (w - y) (z - y) := hzHpos
          rw [hcr0, mul_zero] at this; exact lt_irrefl 0 this⟩
  have hC_minus_disj_W : Disjoint (C \ {vstar}) (segment ℝ vstar q_w) :=
    Set.disjoint_left.mpr fun z ⟨hzC, hznev⟩ hzW ↦ by
      rcases hzC with ⟨a, b, ha, hb, hab, rfl⟩
      have hb_pos : 0 < b := lt_of_le_of_ne hb fun hb0 ↦ by
        have ha1 : a = 1 := by linarith
        exact hznev (by
          dsimp only [vstar, p]
          rw [← hb0, ha1, one_smul, zero_smul, add_zero, hvC]; rfl)
      have ha_eq : a = 1 - b := by linarith
      subst ha_eq
      have hzeq : (1 - b) • cutStart P iC bC + b • cutEnd P iC bC =
          vstar + (b * cutMaxParam P iC bC) • cutDir P iC bC := by
        change (1 - b) • cutStart P iC bC +
          b • (cutStart P iC bC + cutMaxParam P iC bC • cutDir P iC bC) = _
        rw [hvC]; dsimp only [vstar, p]; simp only [Complex.real_smul]; push_cast; ring
      have hcr0 := hW_cross0 _ hzW
      rw [hzeq] at hcr0
      have hcr_val : sg * cross2D (w - y) (vstar + (b * cutMaxParam P iC bC) • cutDir P iC bC - y) =
          (b * cutMaxParam P iC bC) * (sg * cross2D (w - y) (cutDir P iC bC)) := by
        simp only [cross2D_eq]; dsimp only [vstar, p]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hcr0, mul_zero] at hcr_val
      have hneg : (b * cutMaxParam P iC bC) * (sg * cross2D (w - y) (cutDir P iC bC)) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hb_pos hmaxC_pos) hcr_neg
      linarith
  let midW : ℂ := vstar + (min (δ_v / 2) (tw_first / 2)) • d_w
  let ρW : ℝ := min (δ_v / 4) (min (tw_first / 4) (rv / 8))
  have hρW_pos : 0 < ρW := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hmidW_open : midW ∈ openSegment ℝ vstar q_w := by
    let α := min (δ_v / 2) (tw_first / 2) / tw_first
    have hm_pos : 0 < min (δ_v / 2) (tw_first / 2) := lt_min (half_pos hδv_pos) (half_pos htwf_pos)
    have hm_lt : min (δ_v / 2) (tw_first / 2) < tw_first :=
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self htwf_pos)
    refine ⟨1 - α, α, sub_pos.mpr ((div_lt_one htwf_pos).mpr hm_lt), div_pos hm_pos htwf_pos,
      by ring, ?_⟩
    dsimp only [midW, q_w, α]; simp only [Complex.real_smul]; push_cast
    field_simp [htwf_pos.ne']; ring
  obtain ⟨δW, hδW_pos, hballW_int⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_polygonInterior P).mem_nhds (hqw_open hmidW_open))
  let rW := min (δW / 2) ρW
  have hrW_pos : 0 < rW := lt_min (half_pos hδW_pos) hρW_pos
  let BW_pos : Set ℂ := ball midW rW ∩ Hpos
  let BW_neg : Set ℂ := ball midW rW ∩ { z : ℂ | sg * cross2D (w - y) (z - y) < 0 }
  have hBW_pos_pt : midW + (rW / 2) • nH ∈ BW_pos := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hrW_pos), hnH_norm, mul_one]; exact half_lt_self hrW_pos
    · change 0 < sg * cross2D (w - y) (midW + (rW / 2) • nH - y)
      have hcr : cross2D (w - y) (midW + (rW / 2) • nH - y) = cross2D (w - y) ((rW / 2) • nH) := by
        have h0 := hW_cross0 midW (openSegment_subset_segment ℝ _ _ hmidW_open)
        simp only [cross2D_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im] at h0 ⊢
        linarith
      rw [hcr, hnH_cross]; exact mul_pos (half_pos hrW_pos) hwy_pos
  have hBW_neg_pt : midW - (rW / 2) • nH ∈ BW_neg := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hrW_pos), hnH_norm, mul_one]; exact half_lt_self hrW_pos
    · change sg * cross2D (w - y) (midW - (rW / 2) • nH - y) < 0
      have hcr : cross2D (w - y) (midW - (rW / 2) • nH - y) =
        cross2D (w - y) ((-(rW / 2)) • nH) := by
        have h0 := hW_cross0 midW (openSegment_subset_segment ℝ _ _ hmidW_open)
        simp only [cross2D_eq, Complex.sub_re, Complex.sub_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, add_zero] at h0 ⊢; linarith
      rw [hcr, hnH_cross]; nlinarith [half_pos hrW_pos, hwy_pos]
  have hBW_pos_conn : IsConnected BW_pos := Convex.isConnected ((convex_ball _ _).inter
    fun a ha b hb u1 u2 hu1 hu2 hu12 ↦ by
      have ha' : 0 < sg * cross2D (w - y) (a - y) := ha
      have hb' : 0 < sg * cross2D (w - y) (b - y) := hb
      change 0 < sg * cross2D (w - y) (u1 • a + u2 • b - y)
      have hu2_eq : u2 = 1 - u1 := by linarith
      subst hu2_eq
      have hcr : sg * cross2D (w - y) (u1 • a + (1 - u1) • b - y) =
          u1 * (sg * cross2D (w - y) (a - y)) + (1 - u1) * (sg * cross2D (w - y) (b - y)) := by
        simp only [cross2D_eq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hcr]; rcases eq_or_lt_of_le hu1 with rfl | hu1' <;> nlinarith) ⟨_, hBW_pos_pt⟩
  have hBW_neg_conn : IsConnected BW_neg := Convex.isConnected ((convex_ball _ _).inter
    fun a ha b hb u1 u2 hu1 hu2 hu12 ↦ by
      have ha' : sg * cross2D (w - y) (a - y) < 0 := ha
      have hb' : sg * cross2D (w - y) (b - y) < 0 := hb
      change sg * cross2D (w - y) (u1 • a + u2 • b - y) < 0
      have hu2_eq : u2 = 1 - u1 := by linarith
      subst hu2_eq
      have hcr : sg * cross2D (w - y) (u1 • a + (1 - u1) • b - y) =
          u1 * (sg * cross2D (w - y) (a - y)) + (1 - u1) * (sg * cross2D (w - y) (b - y)) := by
        simp only [cross2D_eq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hcr]; rcases eq_or_lt_of_le hu1 with rfl | hu1' <;> nlinarith) ⟨_, hBW_neg_pt⟩
  have hBW_pos_disj : Disjoint BW_pos (A ∩ B) := Set.disjoint_left.mpr fun z hz hI ↦ by
    have h0 := hW_cross0 z (hinAB ▸ hI)
    have h : 0 < sg * cross2D (w - y) (z - y) := hz.2
    rw [h0, mul_zero] at h; exact lt_irrefl 0 h
  have hBW_neg_disj : Disjoint BW_neg (A ∩ B) := Set.disjoint_left.mpr fun z hz hI ↦ by
    have h0 := hW_cross0 z (hinAB ▸ hI)
    have h : sg * cross2D (w - y) (z - y) < 0 := hz.2
    rw [h0, mul_zero] at h; exact lt_irrefl 0 h
  have hball_W_eq : ∀ z ∈ ball midW rW, cross2D (w - y) (z - y) = 0 → z ∈ segment ℝ vstar q_w := by
    intro z hz hcr0
    have hcr_m : cross2D d_w (z - midW) = 0 := by
      have h0 := hW_cross0 midW (openSegment_subset_segment ℝ _ _ hmidW_open)
      have h1 : cross2D (w - y) (z - midW) = 0 := by
        simp only [cross2D_eq, Complex.sub_re, Complex.sub_im] at hcr0 h0 ⊢; linarith
      rw [hwy_eq] at h1; simp only [cross2D_eq] at h1 ⊢
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h1
      have : ‖w - y‖ * (d_w.re * (z - midW).im - d_w.im * (z - midW).re) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hwy_pos.ne'
    let lam : ℝ := (z - midW).re * d_w.re + (z - midW).im * d_w.im
    have hz_eq : z - midW = lam • d_w := by
      have hdw2 : d_w.re ^ 2 + d_w.im ^ 2 = 1 := by
        have := congrArg (· ^ 2) hdw_norm; rw [Complex.sq_norm,
          Complex.normSq_apply] at this; linarith
      simp only [cross2D_eq] at hcr_m
      apply Complex.ext
      · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, lam]
        linear_combination -(z - midW).re * hdw2 - d_w.im * hcr_m
      · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, lam]
        linear_combination -(z - midW).im * hdw2 + d_w.re * hcr_m
    have hlam_abs : |lam| < rW := by
      have hd : ‖z - midW‖ < rW := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      rwa [hz_eq, norm_smul, Real.norm_eq_abs, hdw_norm, mul_one] at hd
    let τ := min (δ_v / 2) (tw_first / 2) + lam
    have hτ_pos : 0 < τ := by
      have h1 : rW ≤ δ_v / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : rW ≤ tw_first / 4 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h3 : min (δ_v / 2) (tw_first / 2) ≥ 2 * rW := le_min (by linarith) (by linarith)
      linarith [(abs_lt.mp hlam_abs).1]
    have hτ_lt : τ < tw_first := by
      have h1 : rW ≤ tw_first / 4 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : min (δ_v / 2) (tw_first / 2) ≤ tw_first / 2 := min_le_right _ _
      linarith [(abs_lt.mp hlam_abs).2]
    let α := τ / tw_first
    refine ⟨1 - α, α, sub_nonneg.mpr ((div_le_one htwf_pos).mpr hτ_lt.le),
      div_nonneg hτ_pos.le htwf_pos.le, by ring, ?_⟩
    have hz_v : z = vstar + τ • d_w := by
      have : z = midW + lam • d_w := eq_add_of_sub_eq' hz_eq
      rw [this]; dsimp only [midW, τ]; rw [add_assoc, ← add_smul]
    rw [hz_v]; dsimp only [q_w, α]; simp only [Complex.real_smul]; push_cast
    field_simp [htwf_pos.ne']; ring
  have hnot_both_A : ¬ (BW_pos ⊆ A ∧ BW_neg ⊆ A) := by
    rintro ⟨h1, h2⟩
    have hb : ball midW rW ⊆ A := fun z hz ↦ by
      rcases lt_trichotomy (sg * cross2D (w - y) (z - y)) 0 with hlt | heq | hgt
      · exact h2 ⟨hz, hlt⟩
      · have h0 : cross2D (w - y) (z - y) = 0 :=
          (mul_eq_zero.mp heq).resolve_left (by rcases hsg with h | h <;> norm_num [h])
        exact (hinAB ▸ hball_W_eq z hz h0).1
      · exact h1 ⟨hz, hgt⟩
    exact (hfrA (openSegment_subset_segment ℝ _ _ hmidW_open)).2
      (mem_interior.mpr ⟨ball midW rW, hb, isOpen_ball, Metric.mem_ball_self hrW_pos⟩)
  have hnot_both_B : ¬ (BW_pos ⊆ B ∧ BW_neg ⊆ B) := by
    rintro ⟨h1, h2⟩
    have hb : ball midW rW ⊆ B := fun z hz ↦ by
      rcases lt_trichotomy (sg * cross2D (w - y) (z - y)) 0 with hlt | heq | hgt
      · exact h2 ⟨hz, hlt⟩
      · have h0 : cross2D (w - y) (z - y) = 0 :=
          (mul_eq_zero.mp heq).resolve_left (by rcases hsg with h | h <;> norm_num [h])
        exact (hinAB ▸ hball_W_eq z hz h0).2
      · exact h1 ⟨hz, hgt⟩
    exact (hfrB (openSegment_subset_segment ℝ _ _ hmidW_open)).2
      (mem_interior.mpr ⟨ball midW rW, hb, isOpen_ball, Metric.mem_ball_self hrW_pos⟩)
  have hpos_sides := connected_subset_left_or_right_of_disjoint_inter hA hB hBW_pos_conn
    (fun z hz ↦ hunAB.symm ▸ polygonInterior_subset_polygonRegion P
      (hballW_int (Metric.ball_subset_ball ((min_le_left _ _).trans
        (half_le_self hδW_pos.le)) hz.1)))
    hBW_pos_disj
  have hneg_sides := connected_subset_left_or_right_of_disjoint_inter hA hB hBW_neg_conn
    (fun z hz ↦ hunAB.symm ▸ polygonInterior_subset_polygonRegion P
      (hballW_int (Metric.ball_subset_ball ((min_le_left _ _).trans
        (half_le_self hδW_pos.le)) hz.1)))
    hBW_neg_disj
  have hrW_rv : rW ≤ rv / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hseg_neg_C := shadow_nonparallel_neg_seg_to_cut hP hwy_ne hsg hsx hsy hreflex hcr_x hcr_y
    iC bC c_axis hdC hwy_signs hδv_pos hδv_rv htwf_pos hrW_pos hrW_rv hpar hcr_neg hBW_neg_pt.2
  have hjoin_BW_zp := shadow_nonparallel_join_pos_to_zp hwy_ne hsg hshift_tube hδv_pos hδv_lt
    hε'_pos hε'_lt hjoin_z htwf_pos hδW_pos hrW_pos (min_le_left _ _) hballW_int
    (openSegment_subset_segment ℝ _ _ hmidW_open) hW_sub_Vy hW_cross0
  have hC_conn : IsConnected (C \ {vstar}) := by
    have heq : C \ {vstar} =
      (fun τ : ℝ ↦ vstar + τ • cutDir P iC bC) '' Ioc 0 (cutMaxParam P iC bC) := by
      ext z
      simp only [C, cutSegment_eq_segment, Set.mem_sdiff, mem_singleton_iff, mem_image, mem_Ioc]
      constructor
      · rintro ⟨⟨a, b, ha, hb, hab, rfl⟩, hne⟩
        have hb_pos : 0 < b := lt_of_le_of_ne hb fun hb0 ↦ by
          have ha1 : a = 1 := by linarith
          exact hne (by dsimp only [vstar, p]; rw [← hb0, ha1, one_smul, zero_smul, add_zero, hvC])
        have ha_eq : a = 1 - b := by linarith
        subst ha_eq
        refine ⟨b * cutMaxParam P iC bC, ⟨mul_pos hb_pos hmaxC_pos, by nlinarith⟩, ?_⟩
        change vstar + (b * cutMaxParam P iC bC) • cutDir P iC bC =
          (1 - b) • cutStart P iC bC + b • (cutStart P iC bC + cutMaxParam P iC bC • cutDir P iC bC)
        rw [hvC]; dsimp only [vstar, p]; simp only [Complex.real_smul]; push_cast; ring
      · rintro ⟨τ, ⟨hτ_pos, hτ_le⟩, rfl⟩
        let b := τ / cutMaxParam P iC bC
        refine ⟨⟨1 - b, b, sub_nonneg.mpr ((div_le_one hmaxC_pos).mpr hτ_le),
          div_nonneg hτ_pos.le hmaxC_pos.le, by ring, ?_⟩, fun heq ↦ ?_⟩
        · change (1 - b) • cutStart P iC bC +
            b • (cutStart P iC bC + cutMaxParam P iC bC • cutDir P iC bC) = _
          rw [hvC]; dsimp only [vstar, p, b]; simp only [Complex.real_smul]; push_cast
          field_simp [hmaxC_pos.ne']; ring
        · have h0 : τ • cutDir P iC bC = 0 := by simpa using heq
          rcases smul_eq_zero.mp h0 with h1 | h1
          · exact hτ_pos.ne' h1
          · rcases cutDir_axis_unit hP iC bC with ⟨_, him⟩ | ⟨hre, _⟩
            · rw [h1] at him; simp at him
            · rw [h1] at hre; simp at hre
    rw [heq]
    exact (isConnected_Ioc hmaxC_pos).image _ (by fun_prop)
  have hC_pt_mem : vstar + (rW / 2) • cutDir P iC bC ∈ C \ {vstar} := by
    have hrW_le : rW / 2 ≤ cutMaxParam P iC bC := by
      have h1 : rW ≤ δ_v / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    let b := (rW / 2) / cutMaxParam P iC bC
    refine ⟨⟨1 - b, b, sub_nonneg.mpr ((div_le_one hmaxC_pos).mpr hrW_le),
      div_nonneg (half_pos hrW_pos).le hmaxC_pos.le, by ring, ?_⟩, fun heq ↦ ?_⟩
    · change (1 - b) • cutStart P iC bC +
        b • (cutStart P iC bC + cutMaxParam P iC bC • cutDir P iC bC) = _
      rw [hvC]; dsimp only [vstar, p, b]; simp only [Complex.real_smul]; push_cast
      field_simp [hmaxC_pos.ne']; ring
    · have h0 : (rW / 2) • cutDir P iC bC = 0 := by simpa using heq
      rcases smul_eq_zero.mp h0 with h1 | h1
      · linarith
      · rcases cutDir_axis_unit hP iC bC with ⟨_, him⟩ | ⟨hre, _⟩
        · rw [h1] at him; simp at him
        · rw [h1] at hre; simp at hre
  have hC_sides := connected_subset_left_or_right_of_disjoint_inter hA hB hC_conn
    (fun z hz ↦ hunAB.symm ▸ hC_sub hz.1) (hinAB.symm ▸ hC_minus_disj_W)
  have hneg_seg_sides := connected_subset_left_or_right_of_disjoint_inter hA hB
    ((convex_segment _ _).isConnected ⟨_, left_mem_segment ℝ _ _⟩)
    (fun z hz ↦ hunAB.symm ▸ polygonInterior_subset_polygonRegion P (hseg_neg_C hz).1)
    (Set.disjoint_left.mpr fun z hz hI ↦ by
      have h0 := hW_cross0 z (hinAB ▸ hI)
      have h : sg * cross2D (w - y) (z - y) < 0 := (hseg_neg_C hz).2
      rw [h0, mul_zero] at h; exact lt_irrefl 0 h)
  have hX_sides := connected_subset_left_or_right_of_disjoint_inter hA hB hXconn.isConnected
    (hunAB.symm ▸ hXsub) (hinAB.symm ▸ hX_disj_Vy.mono_right hW_sub_Vy)
  have hpath_same_side : ∀ {p₁ p₂ : ℂ}, JoinedIn (polygonRegion P \ segment ℝ vstar q_w) p₁ p₂ →
      (p₁ ∈ A → p₂ ∈ A) ∧ (p₁ ∈ B → p₂ ∈ B) := by
    intro p₁ p₂ ⟨α, hα⟩
    have hconn : IsConnected (range α) := isConnected_range α.continuous
    have hsub : range α ⊆ A ∪ B := by rintro _ ⟨u, rfl⟩; exact hunAB.symm ▸ (hα u).1
    have hdisj : Disjoint (range α) (A ∩ B) := Set.disjoint_left.mpr fun _ ⟨u, hu⟩ hI ↦
      (hα u).2 (hu ▸ (hinAB ▸ hI))
    have hsr := connected_subset_left_or_right_of_disjoint_inter hA hB hconn hsub hdisj
    refine ⟨fun hp1 ↦ ?_, fun hp1 ↦ ?_⟩
    · exact (hsr.resolve_right fun hBsub ↦
        (hα 0).2 (hinAB ▸ ⟨α.source.symm ▸ hp1, hBsub ⟨0, rfl⟩⟩)) ⟨1, α.target⟩
    · exact (hsr.resolve_left fun hAsub ↦
        (hα 0).2 (hinAB ▸ ⟨hAsub ⟨0, rfl⟩, α.source.symm ▸ hp1⟩)) ⟨1, α.target⟩
  have hBW_to_s := hjoin_BW_zp.trans hjoin_notW.symm
  rcases hpos_sides with hpA | hpB <;> rcases hneg_sides with hnA | hnB
  · exact False.elim (hnot_both_A ⟨hpA, hnA⟩)
  · have hsA : s ∈ A := (hpath_same_side hBW_to_s).1 (hpA hBW_pos_pt)
    have hXA : X ⊆ A := hX_sides.resolve_right fun hXB ↦
      Set.disjoint_left.mp hX_disj_Vy hsX (hW_sub_Vy (hinAB ▸ ⟨hsA, hXB hsX⟩))
    have hnegB : vstar + (rW / 2) • cutDir P iC bC ∈ B :=
      (hneg_seg_sides.resolve_left fun hA' ↦ Set.disjoint_left.mp hBW_neg_disj hBW_neg_pt
        ⟨hA' (left_mem_segment ℝ _ _), hnB hBW_neg_pt⟩) (right_mem_segment ℝ _ _)
    have hCB : C \ {vstar} ⊆ B := hC_sides.resolve_left fun hCA ↦
      Set.disjoint_left.mp hC_minus_disj_W hC_pt_mem (hinAB ▸ ⟨hCA hC_pt_mem, hnegB⟩)
    have hX_disj_C : Disjoint X C := Set.disjoint_left.mpr fun x hxX hxC ↦ by
      by_cases hxv : x = vstar
      · exact Set.disjoint_left.mp hX_disj_Vy hxX (hW_sub_Vy (hxv ▸ left_mem_segment ℝ vstar q_w))
      · exact Set.disjoint_left.mp hX_disj_Vy hxX (hW_sub_Vy (hinAB ▸ ⟨hXA hxX, hCB ⟨hxC, hxv⟩⟩))
    have hA_disj_C : Disjoint (A \ segment ℝ vstar q_w) C :=
      Set.disjoint_left.mpr fun z ⟨hzA, hznotW⟩ hzC ↦ by
      by_cases hzv : z = vstar
      · exact hznotW (hzv ▸ left_mem_segment ℝ vstar q_w)
      · exact hznotW (hinAB ▸ ⟨hzA, hCB ⟨hzC, hzv⟩⟩)
    have hA_conn := isPathConnected_crosscut_side hP s hA hB hunAB hinAB hJA hAeq hWA
    have hs_in_AW : s ∈ A \ segment ℝ vstar q_w :=
      ⟨hsA, fun hW ↦ Set.disjoint_left.mp hX_disj_Vy hsX (hW_sub_Vy hW)⟩
    have hzp_in_AW : z_p ∈ A \ segment ℝ vstar q_w :=
      ⟨(hpath_same_side hjoin_BW_zp).1 (hpA hBW_pos_pt), hjoin_notW.target_mem.2⟩
    refine ⟨hX_disj_C, (hA_conn.joinedIn s hs_in_AW z_p hzp_in_AW).mono fun z hz ↦
      ⟨hunAB ▸ Or.inl hz.1, fun hzC0 ↦ Set.disjoint_left.mp hA_disj_C hz (hfC_sub hzC0)⟩⟩
  · have hsB : s ∈ B := (hpath_same_side hBW_to_s).2 (hpB hBW_pos_pt)
    have hXB : X ⊆ B := hX_sides.resolve_left fun hXA ↦
      Set.disjoint_left.mp hX_disj_Vy hsX (hW_sub_Vy (hinAB ▸ ⟨hXA hsX, hsB⟩))
    have hnegA : vstar + (rW / 2) • cutDir P iC bC ∈ A :=
      (hneg_seg_sides.resolve_right fun hB' ↦ Set.disjoint_left.mp hBW_neg_disj hBW_neg_pt
        ⟨hnA hBW_neg_pt, hB' (left_mem_segment ℝ _ _)⟩) (right_mem_segment ℝ _ _)
    have hCA : C \ {vstar} ⊆ A := hC_sides.resolve_right fun hCB ↦
      Set.disjoint_left.mp hC_minus_disj_W hC_pt_mem (hinAB ▸ ⟨hnegA, hCB hC_pt_mem⟩)
    have hX_disj_C : Disjoint X C := Set.disjoint_left.mpr fun x hxX hxC ↦ by
      by_cases hxv : x = vstar
      · exact Set.disjoint_left.mp hX_disj_Vy hxX (hW_sub_Vy (hxv ▸ left_mem_segment ℝ vstar q_w))
      · exact Set.disjoint_left.mp hX_disj_Vy hxX (hW_sub_Vy (hinAB ▸ ⟨hCA ⟨hxC, hxv⟩, hXB hxX⟩))
    have hB_disj_C : Disjoint (B \ segment ℝ vstar q_w) C :=
      Set.disjoint_left.mpr fun z ⟨hzB, hznotW⟩ hzC ↦ by
      by_cases hzv : z = vstar
      · exact hznotW (hzv ▸ left_mem_segment ℝ vstar q_w)
      · exact hznotW (hinAB ▸ ⟨hCA ⟨hzC, hzv⟩, hzB⟩)
    have hB_conn := isPathConnected_crosscut_side hP s hB hA (union_comm A B ▸ hunAB)
      (inter_comm A B ▸ hinAB) hJB hBeq hWB
    have hs_in_BW : s ∈ B \ segment ℝ vstar q_w :=
      ⟨hsB, fun hW ↦ Set.disjoint_left.mp hX_disj_Vy hsX (hW_sub_Vy hW)⟩
    have hzp_in_BW : z_p ∈ B \ segment ℝ vstar q_w :=
      ⟨(hpath_same_side hjoin_BW_zp).2 (hpB hBW_pos_pt), hjoin_notW.target_mem.2⟩
    refine ⟨hX_disj_C, (hB_conn.joinedIn s hs_in_BW z_p hzp_in_BW).mono fun z hz ↦
      ⟨hunAB ▸ Or.inr hz.1, fun hzC0 ↦ Set.disjoint_left.mp hB_disj_C hz (hfC_sub hzC0)⟩⟩
  · exact False.elim (hnot_both_B ⟨hpB, hnB⟩)

/-- Given a `ReflexShadowRay P s X` and the active orthogonal cut `(iC, bC)` at `vstar`,
proves that `X` is disjoint from `C = cutSegment P iC bC` and constructs a point `z_p` inside
`ball vstar (R.rv / 2)` on the exterior-quadrant side of `C` that is joined to `s` inside
`polygonRegion P \ cutFirstSegment P iC bC`. -/
theorem shadow_cut_disjoint_and_join {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} {X : Set ℂ}
    (hXsub : X ⊆ polygonRegion P) (hXconn : IsPathConnected X) (hsX : s ∈ X)
    (R : ReflexShadowRay P s X)
    (iC : Fin P.numVertices) (bC : Bool) (c_axis : Bool)
    (hvC : cutStart P iC bC = (1 - R.t_v) • R.w + R.t_v • R.y)
    (hdC : cutDir P iC bC = (if c_axis then ⟨-R.sx, 0⟩ else ⟨0, -R.sy⟩))
    (henterC : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (0 : ℝ) ε,
      cutStart P iC bC + t • cutDir P iC bC ∈ polygonInterior P)
    (hC_nonpos : ∀ z ∈ cutSegment P iC bC, R.sideSign * cross2D (R.w - R.y) (z - R.y) ≤ 0)
    (hwy_signs : if c_axis then 0 ≤ R.sy * (R.w - R.y).im ∧ R.sx * (R.w - R.y).re ≤ 0
      else 0 ≤ R.sx * (R.w - R.y).re ∧ R.sy * (R.w - R.y).im ≤ 0) :
    Disjoint X (cutSegment P iC bC) ∧
    ∃ z_p : ℂ,
      z_p ∈ ball ((1 - R.t_v) • R.w + R.t_v • R.y) (R.rv / 2) ∧
      (if c_axis then 0 < R.sy * (z_p.im - ((1 - R.t_v) • R.w + R.t_v • R.y).im)
       else 0 < R.sx * (z_p.re - ((1 - R.t_v) • R.w + R.t_v • R.y).re)) ∧
      JoinedIn (polygonRegion P \ cutFirstSegment P iC bC) s z_p := by
  rcases R with ⟨y, w, sg, t_v, k, sx, sy, rv, iH, iV, bH, bV,
    hy_int, hw_int, hwy_ne, hseg_yw, hX_disj_Vy, hsg, htv_pos, htv_lt1,
    hvstar_k, hvstar_bd, hsx, hsy, hrv, hrays_bd, hreflex, hQext_in_Hpos,
    hcr_x, hcr_y, hvH, hdH, henter_H, hvV, hdV, henter_V, hshift_tube, hs_join_Hpos_near_vstar⟩
  dsimp only at hvC hdC hC_nonpos hwy_signs ⊢
  let vstar : ℂ := (1 - t_v) • w + t_v • y
  have hwy_pos : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwy_ne)
  let d_w : ℂ := (w - y) / (‖w - y‖ : ℂ)
  have hdw_norm : ‖d_w‖ = 1 := unitDir_norm hwy_pos
  let nH : ℂ := ⟨-(sg * d_w.im), sg * d_w.re⟩
  have hnH_norm : ‖nH‖ = 1 := perpUnit_norm hsg hdw_norm
  obtain ⟨hfC_pos, _, _, _, _, _, _, _⟩ := cutSegment_properties hP s iC bC henterC
  let δ_v : ℝ := min (rv / 8) (min (t_v * ‖w - y‖ / 2) (cutFirstParam P iC bC / 4))
  have hδv_pos : 0 < δ_v := lt_min (by linarith) (lt_min (by positivity) (by linarith))
  have hδv_lt : δ_v < t_v * ‖w - y‖ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
      (by linarith [mul_pos htv_pos hwy_pos])
  obtain ⟨ε_v, hεv_pos, hjoin_z⟩ := hs_join_Hpos_near_vstar δ_v hδv_pos hδv_lt
  let ε' : ℝ := min (ε_v / 2) (δ_v / 4)
  have hε'_pos : 0 < ε' := lt_min (half_pos hεv_pos) (by linarith)
  have hε'_lt : ε' < ε_v := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hεv_pos)
  let z_p : ℂ := vstar + δ_v • d_w + ε' • nH
  have hjoin_zp := hjoin_z ε' ⟨hε'_pos, hε'_lt⟩
  have hzp_ball : z_p ∈ ball vstar (rv / 2) := by
    rw [Metric.mem_ball, dist_eq_norm,
      show z_p - vstar = δ_v • d_w + ε' • nH by simp only [z_p]; ring]
    calc ‖δ_v • d_w + ε' • nH‖ ≤ ‖δ_v • d_w‖ + ‖ε' • nH‖ := norm_add_le _ _
      _ = δ_v + ε' := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hδv_pos, abs_of_pos hε'_pos, hdw_norm, hnH_norm, mul_one, mul_one]
      _ < rv / 2 := by
          have h1 : δ_v ≤ rv / 8 := min_le_left _ _
          have h2 : ε' ≤ δ_v / 4 := min_le_right _ _
          linarith
  have hzp_sign : if c_axis then 0 < sy * (z_p.im - vstar.im) else 0 < sx * (z_p.re -
    vstar.re) := by
    cases c_axis
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : 0 ≤ sx * d_w.re := by
        have : d_w.re = (w - y).re / ‖w - y‖ := by simp [d_w, Complex.div_ofReal_re]
        rw [this, ← mul_div_assoc]; exact div_nonneg hwy_signs.1 hwy_pos.le
      have h2 : 0 ≤ -(sg * sx * d_w.im) := by
        have : d_w.im = (w - y).im / ‖w - y‖ := by simp [d_w, Complex.div_ofReal_im]
        have hcrx' : 0 ≤ -(sg * sx * (w - y).im) := by
          simp only [cross2D_eq, mul_zero, zero_sub, mul_neg] at hcr_x; linarith
        rw [this, show -(sg * sx * ((w - y).im / ‖w - y‖)) =
          -(sg * sx * (w - y).im) / ‖w - y‖ by ring]
        exact div_nonneg hcrx' hwy_pos.le
      have hrew : sx * (z_p.re - vstar.re) = δ_v * (sx * d_w.re) + ε' * (-(sg * sx * d_w.im)) := by
        simp only [z_p, nH, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
      rw [hrew]
      by_cases hd0 : d_w.re = 0
      · have hdim : d_w.im ≠ 0 := fun h ↦ by
          have := hdw_norm; rw [show d_w = 0 from Complex.ext hd0 h, norm_zero] at this
          norm_num at this
        have h2pos : 0 < -(sg * sx * d_w.im) := lt_of_le_of_ne h2
          (Ne.symm (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by rcases hsg with h | h <;>
            norm_num [h])
            (by rcases hsx with h | h <;> norm_num [h])) hdim)))
        nlinarith
      · have h1pos : 0 < sx * d_w.re := lt_of_le_of_ne h1
          (Ne.symm (mul_ne_zero (by rcases hsx with h | h <;> norm_num [h]) hd0))
        nlinarith
    · simp only [↓reduceIte]
      have h1 : 0 ≤ sy * d_w.im := by
        have : d_w.im = (w - y).im / ‖w - y‖ := by simp [d_w, Complex.div_ofReal_im]
        rw [this, ← mul_div_assoc]; exact div_nonneg hwy_signs.1 hwy_pos.le
      have h2 : 0 ≤ sg * sy * d_w.re := by
        have : d_w.re = (w - y).re / ‖w - y‖ := by simp [d_w, Complex.div_ofReal_re]
        have hcry' : 0 ≤ sg * sy * (w - y).re := by
          simp only [cross2D_eq, mul_zero, sub_zero] at hcr_y; linarith
        rw [this, show sg * sy * ((w - y).re / ‖w - y‖) = (sg * sy * (w - y).re) / ‖w - y‖ by ring]
        exact div_nonneg hcry' hwy_pos.le
      have hrew : sy * (z_p.im - vstar.im) = δ_v * (sy * d_w.im) + ε' * (sg * sy * d_w.re) := by
        simp only [z_p, nH, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
      rw [hrew]
      by_cases hd0 : d_w.im = 0
      · have hdre : d_w.re ≠ 0 := fun h ↦ by
          have := hdw_norm; rw [show d_w = 0 from Complex.ext h hd0, norm_zero] at this
          norm_num at this
        have h2pos : 0 < sg * sy * d_w.re := lt_of_le_of_ne h2
          (Ne.symm (mul_ne_zero (mul_ne_zero (by rcases hsg with h | h <;> norm_num [h])
            (by rcases hsy with h | h <;> norm_num [h])) hdre))
        nlinarith
      · have h1pos : 0 < sy * d_w.im := lt_of_le_of_ne h1
          (Ne.symm (mul_ne_zero (by rcases hsy with h | h <;> norm_num [h]) hd0))
        nlinarith
  have hX_disj_and_join : Disjoint X (cutSegment P iC bC) ∧
      JoinedIn (polygonRegion P \ cutFirstSegment P iC bC) s z_p := by
    by_cases hpar : cross2D (w - y) (cutDir P iC bC) = 0
    · exact shadow_cut_parallel_disjoint_and_join hP hy_int hwy_ne hseg_yw hX_disj_Vy
        htv_pos htv_lt1 hsx hsy iC bC c_axis hvC hdC henterC hC_nonpos hwy_signs hjoin_zp hpar
    · have hzp_P : z_p ∈ polygonRegion P := by
        rcases hjoin_zp.target_mem with h1 | h2
        · exact h1.1
        · exact polygonInterior_subset_polygonRegion P h2.1
      obtain ⟨tw_first, htwf_pos, hne_vq, hqw_bd, hqw_open, hW_sub_Vy, hW_cross0⟩ :=
        shadow_ray_first_hit_crosscut (P := P) hy_int hwy_ne hseg_yw hsg htv_pos htv_lt1
          hvstar_bd hsx hsy hrv hreflex hQext_in_Hpos iC bC c_axis hdC hwy_signs
          hδv_pos hε'_pos hzp_ball hzp_P hpar
      exact shadow_cut_nonparallel_disjoint_and_join hP hXsub hXconn hsX hwy_ne hX_disj_Vy hsg
        hvstar_bd hsx hsy hrv hreflex hcr_x hcr_y hshift_tube iC bC c_axis hvC hdC henterC
        hC_nonpos hwy_signs hδv_pos (min_le_left _ _) hδv_lt
        ((min_le_right _ _).trans (min_le_right _ _)) hε'_pos hε'_lt hjoin_z hpar
        htwf_pos hne_vq hqw_bd hqw_open hW_sub_Vy hW_cross0
  exact ⟨hX_disj_and_join.1, z_p, hzp_ball, hzp_sign, hX_disj_and_join.2⟩

end

end Papers.arxiv_2405_21034
