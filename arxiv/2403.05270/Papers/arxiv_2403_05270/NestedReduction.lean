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

public import Papers.arxiv_2403_05270.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Nested-Disc Elimination and Triple-Tangency Impossibility

Formalizes the first without-loss-of-generality reduction in Section 1 of Rom Pinchasi,
*"A note on lenses in arrangements of pairwise intersecting circles in the plane"*
(`arXiv:2403.05270`, lines 210–236):

* **Nested-disc elimination (`nested_disc_no_lens`, `exists_noNestedDiscs_subfamily`)**:
  If `C₁, C₂ ∈ F` are distinct circles in a pairwise intersecting family `F` and the closed disc
  of `C₂` is contained in the closed disc of `C₁`, then `C₂` touches `C₁` internally and `C₁`
  cannot support any lens in `F`. Inductively removing outer discs yields a subfamily `F' ⊆ F`
  satisfying `NoNestedDiscs F'` with `lensCount F ≤ lensCount F'`.
* **No three pairwise touching circles at a common point (`not_three_pairwise_touching`)**:
  Under `IsPairwiseIntersecting F` and `NoNestedDiscs F`, any touching pair touches externally,
  and at most two circles in `F` may pairwise touch at a common point.

## Main declarations

* `Papers.arxiv_2403_05270.nested_disc_no_lens`
* `Papers.arxiv_2403_05270.exists_noNestedDiscs_subfamily`
* `Papers.arxiv_2403_05270.not_three_pairwise_touching`

## Source correspondence

* `lenses_int_circles.tex` (Section 1, lines 210–236,
  Figure `\ref{fig:not_contained}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_05270

open EuclideanGeometry Set
open scoped EuclideanGeometry

private lemma inner_eq_of_norm_sub_eq_abs_sub {u v : Plane} {r₁ r₂ : ℝ}
    (hu : ‖u‖ = r₁) (hv : ‖v‖ = r₂) (huv : ‖u - v‖ = |r₁ - r₂|) :
    @inner ℝ Plane _ u v = r₁ * r₂ := by
  have hsq : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * @inner ℝ Plane _ u v + ‖v‖ ^ 2 :=
    norm_sub_sq_real u v
  rw [huv, sq_abs, hu, hv] at hsq
  linarith

private lemma inner_eq_neg_of_norm_sub_eq_add {u v : Plane} {r₁ r₂ : ℝ}
    (hu : ‖u‖ = r₁) (hv : ‖v‖ = r₂) (huv : ‖u - v‖ = r₁ + r₂) :
    @inner ℝ Plane _ u v = -(r₁ * r₂) := by
  have hsq : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * @inner ℝ Plane _ u v + ‖v‖ ^ 2 :=
    norm_sub_sq_real u v
  rw [huv, hu, hv] at hsq
  linarith

private lemma smul_eq_smul_of_inner_eq_mul_norm {u v : Plane} {r₁ r₂ : ℝ}
    (hu : ‖u‖ = r₁) (hv : ‖v‖ = r₂) (hinner : @inner ℝ Plane _ u v = r₁ * r₂) :
    r₂ • u = r₁ • v := by
  have hdiff : ‖r₂ • u - r₁ • v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      hu, hv, hinner]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))

private lemma smul_eq_neg_smul_of_inner_eq_neg_mul_norm {u v : Plane} {r₁ r₂ : ℝ}
    (hu : ‖u‖ = r₁) (hv : ‖v‖ = r₂) (hinner : @inner ℝ Plane _ u v = -(r₁ * r₂)) :
    r₂ • u = -(r₁ • v) := by
  have hdiff : ‖r₂ • u + r₁ • v‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      hu, hv, hinner]
    ring
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))

/-- If `C₂` is internally tangent to `C₁` (`C₂.radius < C₁.radius` and
`dist C₁.center C₂.center = C₁.radius - C₂.radius`), then every point of `C₂` other than their
unique intersection point lies strictly in the open ball `Metric.ball C₁.center C₁.radius`. -/
private lemma mem_ball_of_mem_sphere_of_internal_tangency {C₁ C₂ : Circle}
    (hr₁ : 0 < C₁.radius) (hr₂ : 0 < C₂.radius)
    (hlt : C₂.radius < C₁.radius) (hdist : dist C₁.center C₂.center = C₁.radius - C₂.radius)
    {x z : Plane} (hx1 : x ∈ (C₁ : Set Plane)) (hx2 : x ∈ (C₂ : Set Plane))
    (hz2 : z ∈ (C₂ : Set Plane)) (hzx : z ≠ x) :
    z ∈ Metric.ball C₁.center C₁.radius := by
  have hsub : Metric.closedBall C₂.center C₂.radius ⊆ Metric.closedBall C₁.center C₁.radius :=
    (closedBall_subset_iff_of_inter_nonempty hr₁ hr₂
      (fun h ↦ by subst h; exact lt_irrefl _ hlt) ⟨x, hx1, hx2⟩).mpr ⟨hlt, hdist⟩
  have hz_cl : z ∈ Metric.closedBall C₁.center C₁.radius :=
    hsub (Metric.sphere_subset_closedBall hz2)
  refine lt_of_le_of_ne (Metric.mem_closedBall.mp hz_cl) fun hz1 ↦ hzx ?_
  set u₁ : Plane := x -ᵥ C₁.center
  set u₂ : Plane := x -ᵥ C₂.center
  set w₁ : Plane := z -ᵥ C₁.center
  set w₂ : Plane := z -ᵥ C₂.center
  have hu₁ : ‖u₁‖ = C₁.radius := by rw [← dist_eq_norm_vsub]; exact Metric.mem_sphere.mp hx1
  have hu₂ : ‖u₂‖ = C₂.radius := by rw [← dist_eq_norm_vsub]; exact Metric.mem_sphere.mp hx2
  have hw₁ : ‖w₁‖ = C₁.radius := by rw [← dist_eq_norm_vsub]; exact hz1
  have hw₂ : ‖w₂‖ = C₂.radius := by rw [← dist_eq_norm_vsub]; exact Metric.mem_sphere.mp hz2
  have hu₁₂ : ‖u₁ - u₂‖ = |C₁.radius - C₂.radius| := by
    have hsub_v : u₁ - u₂ = C₂.center -ᵥ C₁.center := by
      simp only [u₁, u₂, vsub_sub_vsub_cancel_left]
    rw [hsub_v, ← dist_eq_norm_vsub, dist_comm, hdist, abs_of_pos (sub_pos.mpr hlt)]
  have hw₁₂ : ‖w₁ - w₂‖ = |C₁.radius - C₂.radius| := by
    have hsub_v : w₁ - w₂ = C₂.center -ᵥ C₁.center := by
      simp only [w₁, w₂, vsub_sub_vsub_cancel_left]
    rw [hsub_v, ← dist_eq_norm_vsub, dist_comm, hdist, abs_of_pos (sub_pos.mpr hlt)]
  have hsu : C₂.radius • u₁ = C₁.radius • u₂ :=
    smul_eq_smul_of_inner_eq_mul_norm hu₁ hu₂
      (inner_eq_of_norm_sub_eq_abs_sub hu₁ hu₂ hu₁₂)
  have hsw : C₂.radius • w₁ = C₁.radius • w₂ :=
    smul_eq_smul_of_inner_eq_mul_norm hw₁ hw₂
      (inner_eq_of_norm_sub_eq_abs_sub hw₁ hw₂ hw₁₂)
  have hd_diff : C₂.center -ᵥ C₁.center = u₁ - u₂ := by
    simp only [u₁, u₂, vsub_sub_vsub_cancel_left]
  have hd_diff' : C₂.center -ᵥ C₁.center = w₁ - w₂ := by
    simp only [w₁, w₂, vsub_sub_vsub_cancel_left]
  have hr_ne : C₁.radius - C₂.radius ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
  have hu₂_eq_w₂ : u₂ = w₂ := by
    apply smul_right_injective Plane hr_ne
    calc (C₁.radius - C₂.radius) • u₂ = C₁.radius • u₂ - C₂.radius • u₂ := sub_smul _ _ _
      _ = C₂.radius • u₁ - C₂.radius • u₂ := by rw [← hsu]
      _ = C₂.radius • (u₁ - u₂) := (smul_sub _ _ _).symm
      _ = C₂.radius • (w₁ - w₂) := by rw [← hd_diff, hd_diff']
      _ = C₂.radius • w₁ - C₂.radius • w₂ := smul_sub _ _ _
      _ = C₁.radius • w₂ - C₂.radius • w₂ := by rw [hsw]
      _ = (C₁.radius - C₂.radius) • w₂ := (sub_smul _ _ _).symm
  have h_vsub : z -ᵥ C₂.center = x -ᵥ C₂.center := hu₂_eq_w₂.symm
  calc z = (z -ᵥ C₂.center) +ᵥ C₂.center := (vsub_vadd _ _).symm
    _ = (x -ᵥ C₂.center) +ᵥ C₂.center := by rw [h_vsub]
    _ = x := vsub_vadd _ _

/-- If `F` is a pairwise intersecting family of circles and the closed disc of `C₂ ∈ F` is
contained in the closed disc of a distinct circle `C₁ ∈ F`, then `C₁` cannot support any lens
in `F`. -/
theorem nested_disc_no_lens {F : Finset Circle} (hF : IsPairwiseIntersecting F)
    {C₁ C₂ : Circle} (h1 : C₁ ∈ F) (h2 : C₂ ∈ F) (hne : C₁ ≠ C₂)
    (hsub : Metric.closedBall C₂.center C₂.radius ⊆ Metric.closedBall C₁.center C₁.radius)
    (C₃ : Circle) : ¬ IsLensIn F C₁ C₃ := by
  intro hlens
  obtain ⟨hFrad, hFinter⟩ := isPairwiseIntersecting_iff.mp hF
  obtain ⟨_, h3_mem, hcross13, hlens_avoid⟩ := isLensIn_iff.mp hlens
  obtain ⟨hr1_13, hr3_13, hlt_abs13, hsum13⟩ := areCrossingCircles_iff.mp hcross13
  have hr₁ : 0 < C₁.radius := hFrad C₁ h1
  have hr₂ : 0 < C₂.radius := hFrad C₂ h2
  have hr₃ : 0 < C₃.radius := hFrad C₃ h3_mem
  obtain ⟨hlt12, hdist12⟩ :=
    (closedBall_subset_iff_of_inter_nonempty hr₁ hr₂ hne (hFinter C₁ h1 C₂ h2)).mp hsub
  have hne21 : C₂ ≠ C₁ := hne.symm
  have hne23 : C₂ ≠ C₃ := by
    rintro rfl
    rw [hdist12, abs_of_pos (sub_pos.mpr hlt12)] at hlt_abs13
    exact lt_irrefl _ hlt_abs13
  obtain ⟨x, hx2, hx3⟩ := hFinter C₂ h2 C₃ h3_mem
  have hx_cl1 : x ∈ Metric.closedBall C₁.center C₁.radius :=
    hsub (Metric.sphere_subset_closedBall hx2)
  have hx_cl3 : x ∈ Metric.closedBall C₃.center C₃.radius :=
    Metric.sphere_subset_closedBall hx3
  have hx1 : x ∈ (C₁ : Set Plane) :=
    (hlens_avoid C₂ h2 hne21 hne23 x ⟨hx_cl1, hx_cl3⟩ hx2).1
  by_cases hex_other : ∃ z ∈ (C₂ : Set Plane) ∩ C₃, z ≠ x
  · obtain ⟨z, ⟨hz2, hz3⟩, hzx⟩ := hex_other
    have hz_ball1 : z ∈ Metric.ball C₁.center C₁.radius :=
      mem_ball_of_mem_sphere_of_internal_tangency hr₁ hr₂ hlt12 hdist12 hx1 hx2 hz2 hzx
    have hz_mem := hlens_avoid C₂ h2 hne21 hne23 z
      ⟨Metric.ball_subset_closedBall hz_ball1, Metric.sphere_subset_closedBall hz3⟩ hz2
    have hz1' : dist z C₁.center = C₁.radius := Metric.mem_sphere.mp hz_mem.1
    have hz1_lt : dist z C₁.center < C₁.radius := Metric.mem_ball.mp hz_ball1
    linarith
  · push Not at hex_other
    have htouch23 : AreExternallyTouching C₂ C₃ ∨ AreInternallyTouching C₂ C₃ := by
      rcases trichotomy_of_inter_nonempty hr₂ hr₃ hne23 ⟨x, hx2, hx3⟩ with hext | hint_t | hcross
      · exact Or.inl hext
      · exact Or.inr hint_t
      · exfalso
        have hc23 : C₂.center ≠ C₃.center := hcross.center_ne
        set v : Plane := C₃.center -ᵥ C₂.center
        have hv_ne : v ≠ 0 := vsub_ne_zero.mpr hc23.symm
        set u : Plane := x -ᵥ C₂.center
        set t : ℝ := @inner ℝ Plane _ u v / ‖v‖ ^ 2
        set z : Plane := (2 • (t • v - u)) +ᵥ x
        have hz_vsub : z -ᵥ C₂.center = (2 * t) • v - u := by
          simp only [z, u, vadd_vsub_assoc]
          ext i
          simp only [vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have hinner_uv : @inner ℝ Plane _ u v = t * ‖v‖ ^ 2 := by
          dsimp [t]
          exact (div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne))).symm
        have hinner_vu : @inner ℝ Plane _ v u = t * ‖v‖ ^ 2 := by
          rw [real_inner_comm]; exact hinner_uv
        have hz2 : z ∈ (C₂ : Set Plane) := by
          change dist z C₂.center = C₂.radius
          rw [dist_eq_norm_vsub, hz_vsub]
          have hnorm_sq : ‖(2 * t) • v - u‖ ^ 2 = C₂.radius ^ 2 := by
            rw [norm_sub_sq_real, real_inner_smul_left, hinner_vu,
              norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
            have hu_sq : ‖u‖ ^ 2 = C₂.radius ^ 2 := by
              rw [← dist_eq_norm_vsub]; exact congrArg (· ^ 2) (Metric.mem_sphere.mp hx2)
            rw [hu_sq]; ring
          nlinarith [norm_nonneg ((2 * t) • v - u)]
        have hz3 : z ∈ (C₃ : Set Plane) := by
          change dist z C₃.center = C₃.radius
          have hz3_vsub : z -ᵥ C₃.center = (2 * t - 1) • v - u := by
            have hsub : z -ᵥ C₃.center = (z -ᵥ C₂.center) - v := by
              simp only [v, vsub_sub_vsub_cancel_right]
            rw [hsub, hz_vsub, sub_smul, one_smul]; abel
          rw [dist_eq_norm_vsub, hz3_vsub]
          have hxv_sq : ‖u - v‖ ^ 2 = C₃.radius ^ 2 := by
            have hsub : u - v = x -ᵥ C₃.center := by
              simp only [u, v, vsub_sub_vsub_cancel_right]
            rw [hsub, ← dist_eq_norm_vsub]; exact congrArg (· ^ 2) (Metric.mem_sphere.mp hx3)
          have hu_sq : ‖u‖ ^ 2 = C₂.radius ^ 2 := by
            rw [← dist_eq_norm_vsub]; exact congrArg (· ^ 2) (Metric.mem_sphere.mp hx2)
          rw [norm_sub_sq_real, hinner_uv] at hxv_sq
          have hnorm_sq : ‖(2 * t - 1) • v - u‖ ^ 2 = C₃.radius ^ 2 := by
            rw [norm_sub_sq_real, real_inner_smul_left, hinner_vu,
              norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
            linarith [hxv_sq]
          nlinarith [norm_nonneg ((2 * t - 1) • v - u)]
        have hzx : z = x := hex_other z ⟨hz2, hz3⟩
        have htu : t • v = u := by
          have hz0 : (2 : ℝ) • (t • v - u) = 0 := by
            simpa [z, two_smul, vadd_eq_add] using hzx
          exact sub_eq_zero.mp ((smul_eq_zero.mp hz0).resolve_left (by norm_num))
        have hu_norm : C₂.radius = |t| * ‖v‖ := by
          have hnt := congrArg norm htu
          rw [norm_smul, Real.norm_eq_abs] at hnt
          rw [hnt, ← dist_eq_norm_vsub]; exact (Metric.mem_sphere.mp hx2).symm
        have huv_norm : C₃.radius = |t - 1| * ‖v‖ := by
          have hsub : x -ᵥ C₃.center = (t - 1) • v := by
            have h1' : x -ᵥ C₃.center = u - v := by simp only [u, v, vsub_sub_vsub_cancel_right]
            rw [h1', ← htu, sub_smul, one_smul]
          have hnt := congrArg norm hsub
          rw [norm_smul, Real.norm_eq_abs] at hnt
          rw [← hnt, ← dist_eq_norm_vsub]; exact (Metric.mem_sphere.mp hx3).symm
        have hv_norm : dist C₂.center C₃.center = ‖v‖ := by
          rw [dist_comm, dist_eq_norm_vsub]
        obtain ⟨_, _, hlt_abs23, hlt_sum23⟩ := areCrossingCircles_iff.mp hcross
        have hlt_diff1 : C₃.radius - C₂.radius < dist C₂.center C₃.center := by
          linarith [(abs_lt.mp hlt_abs23).1]
        have hlt_diff2 : C₂.radius - C₃.radius < dist C₂.center C₃.center :=
          (abs_lt.mp hlt_abs23).2
        rw [hv_norm, hu_norm, huv_norm] at hlt_sum23 hlt_diff1 hlt_diff2
        rcases le_total t 0 with ht0 | ht0
        · rw [abs_of_nonpos ht0, abs_of_nonpos (by linarith)] at hlt_diff1
          nlinarith [norm_nonneg v]
        · rcases le_total t 1 with ht1 | ht1
          · rw [abs_of_nonneg ht0, abs_of_nonpos (by linarith)] at hlt_sum23
            nlinarith [norm_nonneg v]
          · rw [abs_of_nonneg ht0, abs_of_nonneg (by linarith)] at hlt_diff2
            nlinarith [norm_nonneg v]
    set u₁ : Plane := x -ᵥ C₁.center
    set u₂ : Plane := x -ᵥ C₂.center
    set u₃ : Plane := x -ᵥ C₃.center
    have hu₁ : ‖u₁‖ = C₁.radius := by rw [← dist_eq_norm_vsub]; exact Metric.mem_sphere.mp hx1
    have hu₂ : ‖u₂‖ = C₂.radius := by rw [← dist_eq_norm_vsub]; exact Metric.mem_sphere.mp hx2
    have hu₃ : ‖u₃‖ = C₃.radius := by rw [← dist_eq_norm_vsub]; exact Metric.mem_sphere.mp hx3
    have hu₁₂ : ‖u₁ - u₂‖ = |C₁.radius - C₂.radius| := by
      have hsub_v : u₁ - u₂ = C₂.center -ᵥ C₁.center := by
        simp only [u₁, u₂, vsub_sub_vsub_cancel_left]
      rw [hsub_v, ← dist_eq_norm_vsub, dist_comm, hdist12, abs_of_pos (sub_pos.mpr hlt12)]
    have hsu12 : C₂.radius • u₁ = C₁.radius • u₂ :=
      smul_eq_smul_of_inner_eq_mul_norm hu₁ hu₂
        (inner_eq_of_norm_sub_eq_abs_sub hu₁ hu₂ hu₁₂)
    have hlt_cross1 := (abs_lt.mp hlt_abs13).1
    have hlt_cross2 := (abs_lt.mp hlt_abs13).2
    have hd13 : dist C₁.center C₃.center = ‖u₁ - u₃‖ := by
      have hsub_v : u₁ - u₃ = C₃.center -ᵥ C₁.center := by
        simp only [u₁, u₃, vsub_sub_vsub_cancel_left]
      rw [hsub_v, ← dist_eq_norm_vsub, dist_comm]
    rcases htouch23 with hext23 | hint23
    · obtain ⟨_, _, hdist23⟩ := areExternallyTouching_iff.mp hext23
      have hu₂₃ : ‖u₂ - u₃‖ = C₂.radius + C₃.radius := by
        have hsub_v : u₂ - u₃ = C₃.center -ᵥ C₂.center := by
          simp only [u₂, u₃, vsub_sub_vsub_cancel_left]
        rw [hsub_v, ← dist_eq_norm_vsub, dist_comm]; exact hdist23
      have hsu23 : C₃.radius • u₂ = -(C₂.radius • u₃) :=
        smul_eq_neg_smul_of_inner_eq_neg_mul_norm hu₂ hu₃
          (inner_eq_neg_of_norm_sub_eq_add hu₂ hu₃ hu₂₃)
      have hsu13 : C₃.radius • u₁ = -(C₁.radius • u₃) := by
        apply smul_right_injective Plane (ne_of_gt hr₂)
        calc C₂.radius • (C₃.radius • u₁) = C₃.radius • (C₂.radius • u₁) := smul_comm _ _ _
          _ = C₃.radius • (C₁.radius • u₂) := by rw [hsu12]
          _ = C₁.radius • (C₃.radius • u₂) := smul_comm _ _ _
          _ = C₁.radius • (-(C₂.radius • u₃)) := by rw [hsu23]
          _ = -(C₁.radius • (C₂.radius • u₃)) := smul_neg _ _
          _ = -(C₂.radius • (C₁.radius • u₃)) := by rw [smul_comm]
          _ = C₂.radius • (-(C₁.radius • u₃)) := (smul_neg _ _).symm
      have hrel : C₃.radius • (u₁ - u₃) = -(C₁.radius + C₃.radius) • u₃ := by
        rw [smul_sub, hsu13, neg_smul, add_smul]; abel
      have hnorm_rel := congrArg norm hrel
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr₃), norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by linarith), hu₃] at hnorm_rel
      have hd_eq : dist C₁.center C₃.center = C₁.radius + C₃.radius := by
        rw [hd13]; nlinarith
      linarith
    · obtain ⟨_, _, _, hdist23⟩ := areInternallyTouching_iff.mp hint23
      have hu₂₃ : ‖u₂ - u₃‖ = |C₂.radius - C₃.radius| := by
        have hsub_v : u₂ - u₃ = C₃.center -ᵥ C₂.center := by
          simp only [u₂, u₃, vsub_sub_vsub_cancel_left]
        rw [hsub_v, ← dist_eq_norm_vsub, dist_comm]; exact hdist23
      have hsu23 : C₃.radius • u₂ = C₂.radius • u₃ :=
        smul_eq_smul_of_inner_eq_mul_norm hu₂ hu₃
          (inner_eq_of_norm_sub_eq_abs_sub hu₂ hu₃ hu₂₃)
      have hsu13 : C₃.radius • u₁ = C₁.radius • u₃ := by
        apply smul_right_injective Plane (ne_of_gt hr₂)
        calc C₂.radius • (C₃.radius • u₁) = C₃.radius • (C₂.radius • u₁) := smul_comm _ _ _
          _ = C₃.radius • (C₁.radius • u₂) := by rw [hsu12]
          _ = C₁.radius • (C₃.radius • u₂) := smul_comm _ _ _
          _ = C₁.radius • (C₂.radius • u₃) := by rw [hsu23]
          _ = C₂.radius • (C₁.radius • u₃) := smul_comm _ _ _
      have hrel : C₃.radius • (u₁ - u₃) = (C₁.radius - C₃.radius) • u₃ := by
        rw [smul_sub, hsu13, sub_smul]
      have hnorm_rel := congrArg norm hrel
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr₃), norm_smul, Real.norm_eq_abs, hu₃]
        at hnorm_rel
      have hd_eq : dist C₁.center C₃.center = |C₁.radius - C₃.radius| := by
        rw [hd13]; nlinarith
      rw [hd_eq] at hlt_abs13
      exact lt_irrefl _ hlt_abs13

/-- Inductively removing circles whose closed disc contains another circle's closed disc
produces a pairwise intersecting subfamily `F' ⊆ F` with `NoNestedDiscs F'` and
`lensCount F ≤ lensCount F'`. -/
theorem exists_noNestedDiscs_subfamily (F : Finset Circle) (hF : IsPairwiseIntersecting F) :
    ∃ F' : Finset Circle, F' ⊆ F ∧ IsPairwiseIntersecting F' ∧ NoNestedDiscs F' ∧
      lensCount F ≤ lensCount F' := by
  classical
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | ind k ih =>
    by_cases hnest : NoNestedDiscs F
    · exact ⟨F, Finset.Subset.refl F, hF, hnest, le_rfl⟩
    · rw [noNestedDiscs_iff] at hnest
      push Not at hnest
      obtain ⟨C₁, h1, C₂, h2, hne, hsub⟩ := hnest
      set F₁ : Finset Circle := F.erase C₁
      have hF₁_sub : F₁ ⊆ F := Finset.erase_subset C₁ F
      obtain ⟨hFrad, hFinter⟩ := isPairwiseIntersecting_iff.mp hF
      have hF₁_pi : IsPairwiseIntersecting F₁ :=
        isPairwiseIntersecting_iff.mpr
          ⟨fun C hC ↦ hFrad C (hF₁_sub hC),
            fun A hA B hB ↦ hFinter A (hF₁_sub hA) B (hF₁_sub hB)⟩
      have hF₁_card : F₁.card < k := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem h1
      have hlens_le : lensCount F ≤ lensCount F₁ := by
        rw [lensCount_def, lensCount_def]
        refine Finset.card_le_card fun e he ↦ ?_
        induction e using Sym2.ind with | _ A B =>
        rw [mem_lensPairs_iff] at he ⊢
        obtain ⟨hA_mem, hB_mem, _⟩ := isLensIn_iff.mp he
        have hA_ne : A ≠ C₁ := fun hA ↦ by
          subst hA; exact nested_disc_no_lens hF h1 h2 hne hsub B he
        have hB_ne : B ≠ C₁ := fun hB ↦ by
          subst hB; exact nested_disc_no_lens hF h1 h2 hne hsub A he.symm
        exact he.mono hF₁_sub
          (Finset.mem_erase.mpr ⟨hA_ne, hA_mem⟩) (Finset.mem_erase.mpr ⟨hB_ne, hB_mem⟩)
      obtain ⟨F', hF'_sub, hF'_pi, hF'_nest, hF'_lens⟩ := ih F₁.card hF₁_card F₁ hF₁_pi rfl
      exact ⟨F', hF'_sub.trans hF₁_sub, hF'_pi, hF'_nest, hlens_le.trans hF'_lens⟩

/-- Under `IsPairwiseIntersecting F` and `NoNestedDiscs F`, two distinct touching circles touch
externally, and if `C₁` touches `C₂` at `M` and `C₂` touches `C₃` at `M`, then `C₁` and `C₃`
cannot touch at `M`. -/
theorem not_three_pairwise_touching {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) (hnest : NoNestedDiscs F)
    {C₁ C₂ C₃ : Circle} (h1 : C₁ ∈ F) (h2 : C₂ ∈ F) (h3 : C₃ ∈ F)
    (_h12 : C₁ ≠ C₂) (_h23 : C₂ ≠ C₃) (h13 : C₁ ≠ C₃)
    {M : Plane} (hM1 : M ∈ (C₁ : Set Plane)) (hM2 : M ∈ (C₂ : Set Plane))
    (hM3 : M ∈ (C₃ : Set Plane))
    (ht12 : AreExternallyTouching C₁ C₂ ∨ AreInternallyTouching C₁ C₂) :
    ¬ (AreExternallyTouching C₂ C₃ ∨ AreInternallyTouching C₂ C₃) := by
  intro ht23
  obtain ⟨hFrad, _⟩ := isPairwiseIntersecting_iff.mp hF
  have hext12 : AreExternallyTouching C₁ C₂ :=
    ht12.resolve_right (hnest.not_areInternallyTouching hF h1 h2)
  have hext23 : AreExternallyTouching C₂ C₃ :=
    ht23.resolve_right (hnest.not_areInternallyTouching hF h2 h3)
  obtain ⟨_, _, hdist12⟩ := areExternallyTouching_iff.mp hext12
  obtain ⟨_, _, hdist23⟩ := areExternallyTouching_iff.mp hext23
  have hr₁ : 0 < C₁.radius := hFrad C₁ h1
  have hr₂ : 0 < C₂.radius := hFrad C₂ h2
  have hr₃ : 0 < C₃.radius := hFrad C₃ h3
  set u₁ : Plane := M -ᵥ C₁.center
  set u₂ : Plane := M -ᵥ C₂.center
  set u₃ : Plane := M -ᵥ C₃.center
  have hu₁ : ‖u₁‖ = C₁.radius := by rw [← dist_eq_norm_vsub]; exact Metric.mem_sphere.mp hM1
  have hu₂ : ‖u₂‖ = C₂.radius := by rw [← dist_eq_norm_vsub]; exact Metric.mem_sphere.mp hM2
  have hu₃ : ‖u₃‖ = C₃.radius := by rw [← dist_eq_norm_vsub]; exact Metric.mem_sphere.mp hM3
  have hu₁₂ : ‖u₁ - u₂‖ = C₁.radius + C₂.radius := by
    have hsub_v : u₁ - u₂ = C₂.center -ᵥ C₁.center := by
      simp only [u₁, u₂, vsub_sub_vsub_cancel_left]
    rw [hsub_v, ← dist_eq_norm_vsub, dist_comm]; exact hdist12
  have hu₂₃ : ‖u₂ - u₃‖ = C₂.radius + C₃.radius := by
    have hsub_v : u₂ - u₃ = C₃.center -ᵥ C₂.center := by
      simp only [u₂, u₃, vsub_sub_vsub_cancel_left]
    rw [hsub_v, ← dist_eq_norm_vsub, dist_comm]; exact hdist23
  have hsu12 : C₂.radius • u₁ = -(C₁.radius • u₂) :=
    smul_eq_neg_smul_of_inner_eq_neg_mul_norm hu₁ hu₂
      (inner_eq_neg_of_norm_sub_eq_add hu₁ hu₂ hu₁₂)
  have hsu23 : C₃.radius • u₂ = -(C₂.radius • u₃) :=
    smul_eq_neg_smul_of_inner_eq_neg_mul_norm hu₂ hu₃
      (inner_eq_neg_of_norm_sub_eq_add hu₂ hu₃ hu₂₃)
  have hsu13 : C₃.radius • u₁ = C₁.radius • u₃ := by
    apply smul_right_injective Plane (ne_of_gt hr₂)
    calc C₂.radius • (C₃.radius • u₁) = C₃.radius • (C₂.radius • u₁) := smul_comm _ _ _
      _ = C₃.radius • (-(C₁.radius • u₂)) := by rw [hsu12]
      _ = -(C₁.radius • (C₃.radius • u₂)) := by rw [smul_neg, smul_comm]
      _ = -(C₁.radius • (-(C₂.radius • u₃))) := by rw [hsu23]
      _ = C₂.radius • (C₁.radius • u₃) := by rw [smul_neg, neg_neg, smul_comm]
  have hd13 : dist C₁.center C₃.center = |C₁.radius - C₃.radius| := by
    have hsub_v : u₁ - u₃ = C₃.center -ᵥ C₁.center := by
      simp only [u₁, u₃, vsub_sub_vsub_cancel_left]
    have hrel : C₃.radius • (u₁ - u₃) = (C₁.radius - C₃.radius) • u₃ := by
      rw [smul_sub, hsu13, sub_smul]
    have hnorm_rel := congrArg norm hrel
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr₃), norm_smul, Real.norm_eq_abs, hu₃]
      at hnorm_rel
    rw [dist_comm, dist_eq_norm_vsub, ← hsub_v]; nlinarith
  exact hnest.not_areInternallyTouching hF h1 h3
    (areInternallyTouching_iff.mpr ⟨hr₁, hr₃, h13, hd13⟩)

end Papers.arxiv_2403_05270

end
