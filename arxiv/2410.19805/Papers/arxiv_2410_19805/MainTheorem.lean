/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichang Liu, "The Distance Between the
   Perturbation of a Convex Function and its $\Gamma$-regularization", arXiv:2410.19805 (v1),
   https://arxiv.org/abs/2410.19805v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2410_19805.PerturbationConstruction
public import Papers.arxiv_2410_19805.RadialConvexFunction
public import Papers.arxiv_2410_19805.SmoothModulus

/-!
# Sharpness of the $o(\epsilon)$ Estimate for $\Gamma$-Regularization of Perturbed Convex Functions

Formalizes the main theorem (Theorem 2.1) of Zichang Liu, *The Distance Between the Perturbation of
a Convex Function and its $\Gamma$-regularization* (`arXiv:2410.19805v1`):

For $\Omega = B_0(1) \subset \R^2$ and any modulus $\phi : [0, \delta] \to \R$ ($\delta > 0$)
satisfying $\phi(0) = 0$, $\phi(t) > 0$ on $(0, \delta]$, and $\phi(t) \to 0$ as $t \searrow 0$
(without assuming monotonicity of $\phi$), there exist a $C^\infty$ strictly convex function
$u : \bar{\Omega} \to \R$ and a compactly supported Lipschitz function $h : \Omega \to \R$
satisfying $|\Omega \setminus \Omega_c| = 0$ (where $\Omega_c$ is the union of all open subsets
of $\Omega$ on which $h$ is convex) such that
$$\liminf_{t \searrow 0} \frac{u_t(0) - (u_t)^{**}(0)}{t \phi(t)} > 0,$$
where $u_t = u + t h$.

## Main declarations

* `Papers.arxiv_2410_19805.exists_smooth_strictConvex_perturbation_eventually_ge`: quantitative
  form showing the constructed $(u, h)$ satisfies
  $\frac{u_t(0) - (u_t)^{**}(0)}{t \phi(t)} \ge \frac{1}{2}$ for all sufficiently small $t > 0$,
  requiring no monotonicity hypothesis on $\phi$.
* `Papers.arxiv_2410_19805.exists_smooth_strictConvex_perturbation_gap`: full formalization of
  Theorem 2.1 in `EReal`-valued `Filter.liminf` form without monotonicity assumptions on $\phi$.
* `Papers.arxiv_2410_19805.exists_smooth_strictConvex_perturbation_gap_sq`: concrete instantiation
  with $\delta = 1$ and $\phi(t) = t^2$, verifying non-vacuity of the main theorem's hypotheses.
* `Papers.arxiv_2410_19805.volume_unitBall_pos`: positivity of the volume of the unit ball
  `Metric.ball (0 : Vec2) 1`, confirming non-degeneracy of the null-measure convexity locus
  condition.

## Source correspondence

* `main.tex` (lines 202–230, Theorem 2.1):
  `exists_smooth_strictConvex_perturbation_eventually_ge`,
  `exists_smooth_strictConvex_perturbation_gap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_19805

open Set Filter MeasureTheory
open scoped NNReal Topology

section MainResult

private lemma monotoneOn_Icc_of_Ioc {φ : ℝ → ℝ} {δ : ℝ} (hφ0 : φ 0 = 0)
    (hφpos : ∀ t ∈ Ioc 0 δ, 0 < φ t) (hφmono : MonotoneOn φ (Ioc 0 δ)) :
    MonotoneOn φ (Icc 0 δ) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha.1 with rfl | hapos
  · rcases eq_or_lt_of_le hb.1 with rfl | hbpos
    · exact le_rfl
    · rw [hφ0]
      exact (hφpos b ⟨hbpos, hb.2⟩).le
  · exact hφmono ⟨hapos, ha.2⟩ ⟨hapos.trans_le hab, hb.2⟩ hab

private theorem exists_smooth_strictConvex_perturbation_eventually_ge_of_monotone {δ : ℝ}
    (hδ : 0 < δ) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφpos : ∀ t ∈ Ioc 0 δ, 0 < φ t)
    (hφmono : MonotoneOn φ (Ioc 0 δ)) (hφlim : Tendsto φ (𝓝[>] 0) (𝓝 0)) :
    ∃ (u h : Vec2 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) u ∧
      StrictConvexOn ℝ (Metric.closedBall (0 : Vec2) 1) u ∧
      (∃ C : ℝ≥0, LipschitzWith C h) ∧
      HasCompactSupport h ∧
      tsupport h ⊆ Metric.ball (0 : Vec2) 1 ∧
      volume (Metric.ball (0 : Vec2) 1 \ convexLocus (Metric.ball (0 : Vec2) 1) h) = 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (1 / 2 : ℝ) ≤
          ((fun x ↦ u x + t * h x) 0 -
            gammaRegularization (Metric.ball (0 : Vec2) 1) (fun x ↦ u x + t * h x) 0) /
          (t * φ t) := by
  have hφmono_cc : MonotoneOn φ (Icc 0 δ) := monotoneOn_Icc_of_Ioc hφ0 hφpos hφmono
  let φtilde : ℝ → ℝ := smoothModulus φ δ
  let φtildeInv : ℝ → ℝ := modulusInv φtilde
  have hφtilde0 : φtilde 0 = 0 := smoothModulus_zero φ δ
  have hφ_le : ∀ t ∈ Ioc 0 δ, φ t ≤ φtilde t := fun _ ht ↦
    le_smoothModulus hδ hφpos hφmono_cc ht
  have hid_le : ∀ t ≥ 0, t ≤ φtilde t := fun t ht ↦ id_le_smoothModulus hδ hφpos hφmono_cc ht
  have hφtilde_pos : ∀ {t : ℝ}, 0 < t → 0 < φtilde t := smoothModulus_pos hδ hφpos hφmono_cc
  have hφtilde_smono : StrictMonoOn φtilde (Ici 0) :=
    strictMonoOn_smoothModulus hδ hφpos hφmono_cc
  have hφtilde_cont : ContinuousOn φtilde (Ici 0) :=
    continuousOn_smoothModulus hδ hφpos hφmono_cc hφlim
  have hφtilde_lim : Tendsto φtilde (𝓝[>] 0) (𝓝 0) :=
    tendsto_smoothModulus_zero hδ hφpos hφmono_cc hφlim
  have hinv_self : ∀ {t : ℝ}, 0 ≤ t → φtildeInv (φtilde t) = t :=
    modulusInv_apply_self hφtilde0 hφtilde_smono
  have hinv_mono : MonotoneOn φtildeInv (Ici 0) := monotoneOn_modulusInv hφtilde0 hid_le
  have hinv_nn : ∀ r ≥ 0, 0 ≤ φtildeInv r := fun r _ ↦ modulusInv_nonneg φtilde r
  let ψ : ℝ → ℝ := smoothEvenWeight φtilde
  let v : ℝ → ℝ := doubleAntideriv ψ
  let u : Vec2 → ℝ := fun x ↦ v ‖x‖
  let h : Vec2 → ℝ := tentFun2D
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_smoothEvenWeight φtilde
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  have hψ_even : ∀ r, ψ (-r) = ψ r := smoothEvenWeight_neg φtilde
  have hψ_zero : ψ 0 = 0 := smoothEvenWeight_zero φtilde
  have hψ_nn : ∀ r, 0 ≤ ψ r := smoothEvenWeight_nonneg φtilde
  have hψ_pos : ∀ r, r ≠ 0 → 0 < ψ r := fun r hr ↦
    smoothEvenWeight_pos_of_ne_zero hφtilde0 hφtilde_cont hid_le hr
  have hψ_flat : ∀ k : ℕ, iteratedDeriv k ψ 0 = 0 := iteratedDeriv_smoothEvenWeight_zero φtilde
  have hψ_bound : ∀ r ∈ Ioc (0 : ℝ) 1, ψ r ≤ 3 * (r * φtildeInv r) := fun r hr ↦
    smoothEvenWeight_le_three_mul hφtilde0 hid_le hr.1 hr.2
  have hv_smooth : ContDiff ℝ (⊤ : ℕ∞) v := contDiff_doubleAntideriv hψ_smooth
  have hv_cont : Continuous v := hv_smooth.continuous
  have hv_zero : v 0 = 0 := doubleAntideriv_zero ψ
  have hv_even : ∀ r, v (-r) = v r := doubleAntideriv_neg hψ_even
  have hv_sconv : StrictConvexOn ℝ Set.univ v :=
    strictConvexOn_doubleAntideriv hψ_cont hψ_nn hψ_pos
  have hv_smono : StrictMonoOn v (Ici 0) :=
    strictMonoOn_doubleAntideriv_nonneg hψ_cont hψ_nn hψ_pos
  have hv_flat : ∀ k : ℕ, iteratedDeriv k v 0 = 0 :=
    iteratedDeriv_doubleAntideriv_zero hψ_cont hψ_flat
  have hv_bound : ∀ {x : ℝ}, x ∈ Ioc (0 : ℝ) 1 → v x ≤ 3 * (x ^ 3 * φtildeInv x) :=
    doubleAntideriv_le_of_le_three_mul hψ_cont hψ_zero hψ_bound hinv_nn hinv_mono
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u := contDiff_comp_norm_of_flat hv_smooth hv_flat
  have hu_sconv : StrictConvexOn ℝ (Metric.closedBall (0 : Vec2) 1) u :=
    (strictConvexOn_comp_norm hv_sconv hv_smono).subset (subset_univ _) (convex_closedBall 0 1)
  refine ⟨u, h, hu_smooth, hu_sconv, ⟨1, lipschitzWith_tentFun2D⟩, hasCompactSupport_tentFun2D,
    tsupport_tentFun2D_subset_ball, volume_ball_diff_convexLocus_tentFun2D, ?_⟩
  have hev_t : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t ∧ t ≤ δ ∧ φtilde t ≤ 1 / 2 ∧ 3 * (φtilde t) ^ 2 ≤ 1 / 2 := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun _ ht ↦ ht.2
    have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), φtilde t ≤ 1 / 2 :=
      hφtilde_lim (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hsq_lim : Tendsto (fun t : ℝ ↦ 3 * (φtilde t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hφtilde_lim.pow 2).const_mul (3 : ℝ))
    have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 3 * (φtilde t) ^ 2 ≤ 1 / 2 :=
      hsq_lim (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h1, h2, h3, h4] with t ht1 ht2 ht3 ht4
    exact ⟨ht1, ht2.le, ht3, ht4⟩
  filter_upwards [hev_t] with t ⟨htpos, htδ, hs_half, h3s2⟩
  let ut : Vec2 → ℝ := fun x ↦ u x + t * h x
  have hslice : ∀ y : ℝ, ut (axisEmbedding0 y) = perturb1D v t y := by
    intro y
    have hvy : v |y| = v y := by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]
      · rw [abs_of_nonpos hy, hv_even y]
    simp [ut, u, h, perturb1D_def, hvy]
  have hut_cont : Continuous ut := hu_smooth.continuous.add
    (continuous_const.mul continuous_tentFun2D)
  have hbdd_ut : BddBelow (ut '' Metric.ball (0 : Vec2) 1) :=
    ((isCompact_closedBall (0 : Vec2) 1).bddBelow_image hut_cont.continuousOn).mono
      (image_mono Metric.ball_subset_closedBall)
  have hreg_le : gammaRegularization (Metric.ball (0 : Vec2) 1) ut 0 ≤
      gammaRegularization (Metric.ball (0 : ℝ) 1) (perturb1D v t) 0 := by
    have h0 := gammaRegularization_comp_linearMap_le axisEmbedding0
      axisEmbedding0_mapsTo_ball.image_subset hbdd_ut (fun y _ ↦ (hslice y).symm)
      (subset_convexHull ℝ (Metric.ball (0 : ℝ) 1) (Metric.mem_ball_self zero_lt_one))
    simpa using h0
  have hut0 : ut 0 = perturb1D v t 0 := by
    simpa using hslice 0
  let s : ℝ := φtilde t
  have hs0 : 0 < s := hφtilde_pos htpos
  have hs1 : s ≤ 1 := hs_half.trans (by norm_num)
  have h1d := perturb1D_sub_gammaRegularization_div_ge hv_cont hv_even hv_zero htpos hs0 hs_half
  have hvs : v s ≤ 3 * (s ^ 3 * t) := by
    have hinv_eq : φtildeInv s = t := hinv_self htpos.le
    simpa [hinv_eq] using hv_bound ⟨hs0, hs1⟩
  have hts_pos : 0 < t * s := mul_pos htpos hs0
  have hvs_div : v s / (t * s) ≤ 1 / 2 := by
    have hle1 : v s / (t * s) ≤ (3 * (s ^ 3 * t)) / (t * s) :=
      div_le_div_of_nonneg_right hvs hts_pos.le
    have heq1 : (3 * (s ^ 3 * t)) / (t * s) = 3 * s ^ 2 := by
      field_simp [htpos.ne', hs0.ne']
    exact hle1.trans (heq1.le.trans h3s2)
  have hhalf_tilde : (1 / 2 : ℝ) ≤
      (ut 0 - gammaRegularization (Metric.ball (0 : Vec2) 1) ut 0) / (t * φtilde t) := by
    have hgap_ge : perturb1D v t 0 - gammaRegularization (Metric.ball (0 : ℝ) 1) (perturb1D v t) 0 ≤
        ut 0 - gammaRegularization (Metric.ball (0 : Vec2) 1) ut 0 := by
      linarith
    have hdiv_ge := div_le_div_of_nonneg_right hgap_ge hts_pos.le
    have h1d_half : (1 / 2 : ℝ) ≤ 1 - v s / (t * s) := by linarith
    exact h1d_half.trans (h1d.trans hdiv_ge)
  have hgap_nn : 0 ≤ ut 0 - gammaRegularization (Metric.ball (0 : Vec2) 1) ut 0 := by
    have := mul_le_mul_of_nonneg_right hhalf_tilde hts_pos.le
    rw [div_mul_cancel₀ _ hts_pos.ne'] at this
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hts_pos]
  have hφt_pos : 0 < φ t := hφpos t ⟨htpos, htδ⟩
  have hden_pos : 0 < t * φ t := mul_pos htpos hφt_pos
  have hden_le : t * φ t ≤ t * φtilde t :=
    mul_le_mul_of_nonneg_left (hφ_le t ⟨htpos, htδ⟩) htpos.le
  exact hhalf_tilde.trans (div_le_div_of_nonneg_left hgap_nn hden_pos hden_le)

private lemma exists_monotone_modulus_above {δ : ℝ} (hδ : 0 < δ)
    {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφpos : ∀ t ∈ Ioc 0 δ, 0 < φ t)
    (hφlim : Tendsto φ (𝓝[>] 0) (𝓝 0)) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ ∧ ∃ φhat : ℝ → ℝ,
      φhat 0 = 0 ∧
      (∀ t ∈ Ioc 0 δ₁, φ t ≤ φhat t) ∧
      (∀ t ∈ Ioc 0 δ₁, 0 < φhat t) ∧
      MonotoneOn φhat (Ioc 0 δ₁) ∧
      Tendsto φhat (𝓝[>] 0) (𝓝 0) := by
  have hbound_of_pos : ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x ∈ Icc (0 : ℝ) r, φ x ≤ ε := by
    intro ε hε
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hφlim (Iio_mem_nhds hε))
    refine ⟨ρ / 2, half_pos hρ, fun x hx ↦ ?_⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · rw [hφ0]
      exact hε.le
    · have hxmem : x ∈ Metric.ball (0 : ℝ) ρ ∩ Ioi (0 : ℝ) :=
        ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos hxpos]; linarith [hx.2]),
          hxpos⟩
      exact (hball hxmem).le
  obtain ⟨r, hr, hle1⟩ := hbound_of_pos 1 zero_lt_one
  let δ₁ : ℝ := min (δ / 2) (r / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ) (half_pos hr)
  have hδ₁_le_δ : δ₁ ≤ δ := (min_le_left _ _).trans (half_le_self hδ.le)
  have hδ₁_le_r : δ₁ ≤ r := (min_le_right _ _).trans (half_le_self hr.le)
  let φhat : ℝ → ℝ := fun t ↦ sSup (φ '' Icc 0 t)
  have hne : ∀ t ≥ 0, (φ '' Icc 0 t).Nonempty := fun t ht ↦ ⟨φ 0, 0, ⟨le_rfl, ht⟩, rfl⟩
  have hbdd : ∀ t ≤ δ₁, BddAbove (φ '' Icc 0 t) := fun t ht ↦
    ⟨1, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hle1 x ⟨hx.1, hx.2.trans (ht.trans hδ₁_le_r)⟩⟩
  have hφhat0 : φhat 0 = 0 := by
    simp [φhat, hφ0]
  have hφ_le : ∀ t ∈ Ioc 0 δ₁, φ t ≤ φhat t := fun t ht ↦
    le_csSup (hbdd t ht.2) ⟨t, ⟨ht.1.le, le_rfl⟩, rfl⟩
  have hφhat_pos : ∀ t ∈ Ioc 0 δ₁, 0 < φhat t := fun t ht ↦
    lt_of_lt_of_le (hφpos t ⟨ht.1, ht.2.trans hδ₁_le_δ⟩) (hφ_le t ht)
  have hφhat_mono : MonotoneOn φhat (Ioc 0 δ₁) := fun a ha b hb hab ↦
    csSup_le_csSup (hbdd b hb.2) (hne a ha.1.le) (image_mono (Icc_subset_Icc_right hab))
  have hφhat_lim : Tendsto φhat (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with t ht
      exact ha.trans (hφhat_pos t ⟨ht.1, ht.2.le⟩)
    · obtain ⟨ρ, hρ, hle_b⟩ := hbound_of_pos (b / 2) (half_pos hb)
      filter_upwards [Ioo_mem_nhdsGT hρ] with t ht
      have hsup_le : φhat t ≤ b / 2 := csSup_le (hne t ht.1.le) fun _ ⟨x, hx, hy⟩ ↦
        hy ▸ hle_b x ⟨hx.1, hx.2.trans ht.2.le⟩
      exact hsup_le.trans_lt (half_lt_self hb)
  exact ⟨δ₁, hδ₁_pos, hδ₁_le_δ, φhat, hφhat0, hφ_le, hφhat_pos, hφhat_mono, hφhat_lim⟩

/-- Given any modulus `φ : ℝ → ℝ` on `[0, δ]` (`δ > 0`) with `φ 0 = 0`, `φ t > 0` on `(0, δ]`,
and `φ t → 0` as `t ↘ 0` (without requiring monotonicity of `φ`), there exist a `C^∞` function
`u : Vec2 → ℝ` strictly convex on `Metric.closedBall 0 1` and a Lipschitz function `h : Vec2 → ℝ`
compactly supported in `Metric.ball 0 1` with
`volume (Metric.ball 0 1 \ convexLocus (Metric.ball 0 1) h) = 0` such that
`(u_t 0 - u_t^{**} 0) / (t * φ t) ≥ 1 / 2` eventually as `t ↘ 0`. -/
theorem exists_smooth_strictConvex_perturbation_eventually_ge {δ : ℝ} (hδ : 0 < δ)
    {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφpos : ∀ t ∈ Ioc 0 δ, 0 < φ t)
    (hφlim : Tendsto φ (𝓝[>] 0) (𝓝 0)) :
    ∃ (u h : Vec2 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) u ∧
      StrictConvexOn ℝ (Metric.closedBall (0 : Vec2) 1) u ∧
      (∃ C : ℝ≥0, LipschitzWith C h) ∧
      HasCompactSupport h ∧
      tsupport h ⊆ Metric.ball (0 : Vec2) 1 ∧
      volume (Metric.ball (0 : Vec2) 1 \ convexLocus (Metric.ball (0 : Vec2) 1) h) = 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (1 / 2 : ℝ) ≤
          ((fun x ↦ u x + t * h x) 0 -
            gammaRegularization (Metric.ball (0 : Vec2) 1) (fun x ↦ u x + t * h x) 0) /
          (t * φ t) := by
  obtain ⟨δ₁, hδ₁, hδ₁_le, φhat, hφhat0, hφ_le, hφhat_pos, hφhat_mono, hφhat_lim⟩ :=
    exists_monotone_modulus_above hδ hφ0 hφpos hφlim
  obtain ⟨u, h, hu_smooth, hu_sconv, hh_lip, hh_supp, hh_ball, hh_vol, hev⟩ :=
    exists_smooth_strictConvex_perturbation_eventually_ge_of_monotone
      hδ₁ hφhat0 hφhat_pos hφhat_mono hφhat_lim
  refine ⟨u, h, hu_smooth, hu_sconv, hh_lip, hh_supp, hh_ball, hh_vol, ?_⟩
  filter_upwards [hev, Ioo_mem_nhdsGT hδ₁] with t ht htIoo
  have htpos : 0 < t := htIoo.1
  have htδ₁ : t ∈ Ioc 0 δ₁ := ⟨htIoo.1, htIoo.2.le⟩
  have htδ : t ∈ Ioc 0 δ := ⟨htIoo.1, htIoo.2.le.trans hδ₁_le⟩
  have hden_pos : 0 < t * φ t := mul_pos htpos (hφpos t htδ)
  have hden_hat_pos : 0 < t * φhat t := mul_pos htpos (hφhat_pos t htδ₁)
  have hden_le : t * φ t ≤ t * φhat t := mul_le_mul_of_nonneg_left (hφ_le t htδ₁) htpos.le
  have hgap_nn : 0 ≤ (fun x ↦ u x + t * h x) 0 -
      gammaRegularization (Metric.ball (0 : Vec2) 1) (fun x ↦ u x + t * h x) 0 := by
    have hmul := mul_le_mul_of_nonneg_right ht hden_hat_pos.le
    rw [div_mul_cancel₀ _ hden_hat_pos.ne'] at hmul
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hden_hat_pos]
  exact ht.trans (div_le_div_of_nonneg_left hgap_nn hden_pos hden_le)

/-- Given $\delta > 0$ and any modulus $\phi : \R \to \R$ satisfying $\phi(0) = 0$, $\phi(t) > 0$
for $0 < t \le \delta$, and $\phi(t) \to 0$ as $t \searrow 0$ (without assuming monotonicity of
$\phi$), there exist a $C^\infty$ function $u : \R^2 \to \R$ strictly convex on $\overline{B_0(1)}$
and a Lipschitz function $h : \R^2 \to \R$ compactly supported in $\Omega = B_0(1)$ satisfying
$|\Omega \setminus \Omega_c| = 0$ (where $\Omega_c$ is the union of all open subsets of $\Omega$
on which $h$ is convex) such that
$$\liminf_{t \searrow 0} \frac{u_t(0) - (u_t)^{**}(0)}{t \phi(t)} > 0,$$
for $u_t = u + t h$, stated in `EReal` so a ratio diverging to $+\infty$ is captured without
truncation. -/
theorem exists_smooth_strictConvex_perturbation_gap {δ : ℝ} (hδ : 0 < δ)
    {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφpos : ∀ t ∈ Ioc 0 δ, 0 < φ t)
    (hφlim : Tendsto φ (𝓝[>] 0) (𝓝 0)) :
    ∃ (u h : Vec2 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) u ∧
      StrictConvexOn ℝ (Metric.closedBall (0 : Vec2) 1) u ∧
      (∃ C : ℝ≥0, LipschitzWith C h) ∧
      HasCompactSupport h ∧
      tsupport h ⊆ Metric.ball (0 : Vec2) 1 ∧
      volume (Metric.ball (0 : Vec2) 1 \ convexLocus (Metric.ball (0 : Vec2) 1) h) = 0 ∧
      (0 : EReal) <
        Filter.liminf (fun t : ℝ ↦
          ((((fun x ↦ u x + t * h x) 0 -
            gammaRegularization (Metric.ball (0 : Vec2) 1) (fun x ↦ u x + t * h x) 0) /
            (t * φ t) : ℝ) : EReal)) (𝓝[>] 0) := by
  obtain ⟨u, h, hu_smooth, hu_sconv, hh_lip, hh_supp, hh_ball, hh_vol, hev⟩ :=
    exists_smooth_strictConvex_perturbation_eventually_ge hδ hφ0 hφpos hφlim
  refine ⟨u, h, hu_smooth, hu_sconv, hh_lip, hh_supp, hh_ball, hh_vol, ?_⟩
  have hlim_ge : ((1 / 2 : ℝ) : EReal) ≤
      Filter.liminf (fun t : ℝ ↦
        ((((fun x ↦ u x + t * h x) 0 -
          gammaRegularization (Metric.ball (0 : Vec2) 1) (fun x ↦ u x + t * h x) 0) /
          (t * φ t) : ℝ) : EReal)) (𝓝[>] 0) := by
    refine Filter.le_liminf_of_le (h := ?_)
    filter_upwards [hev] with t ht
    exact EReal.coe_le_coe_iff.mpr ht
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hlim_ge

/-- Perturbation lower-bound witness instantiated on `δ = 1` and `φ(t) = t^2`. -/
theorem exists_smooth_strictConvex_perturbation_gap_sq :
    ∃ (u h : Vec2 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) u ∧
      StrictConvexOn ℝ (Metric.closedBall (0 : Vec2) 1) u ∧
      (∃ C : ℝ≥0, LipschitzWith C h) ∧
      HasCompactSupport h ∧
      tsupport h ⊆ Metric.ball (0 : Vec2) 1 ∧
      volume (Metric.ball (0 : Vec2) 1 \ convexLocus (Metric.ball (0 : Vec2) 1) h) = 0 ∧
      (0 : EReal) <
        Filter.liminf (fun t : ℝ ↦
          ((((fun x ↦ u x + t * h x) 0 -
            gammaRegularization (Metric.ball (0 : Vec2) 1) (fun x ↦ u x + t * h x) 0) /
            (t * (t ^ 2)) : ℝ) : EReal)) (𝓝[>] 0) :=
  exists_smooth_strictConvex_perturbation_gap (δ := 1) zero_lt_one (φ := fun t ↦ t ^ 2)
    (by norm_num) (fun t ht ↦ sq_pos_of_pos ht.1)
    (by
      have h0 : ContinuousAt (fun t : ℝ ↦ t ^ 2) 0 := (continuous_pow 2).continuousAt
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds)

/-- Non-degeneracy witness: the unit ball `Metric.ball (0 : Vec2) 1` has strictly positive volume,
confirming that the null-measure condition on the non-convexity locus is non-vacuous. -/
theorem volume_unitBall_pos : 0 < volume (Metric.ball (0 : Vec2) 1) :=
  Measure.measure_pos_of_nonempty_interior (μ := volume)
    ((Metric.isOpen_ball (x := (0 : Vec2)) (ε := 1)).interior_eq.symm ▸
      ⟨0, Metric.mem_ball_self zero_lt_one⟩)

end MainResult

end Papers.arxiv_2410_19805
