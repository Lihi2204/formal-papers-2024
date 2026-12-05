module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnord Maypaokha, Nabil Bedjaoui, Joaquim M.
   C. Correia, Michael Grinfeld, "Travelling waves in a dispersion-saturating diffusion
   equation", arXiv:2408.14631, https://arxiv.org/abs/2408.14631. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14631.SmallAlpha
public import Papers.arxiv_2408_14631.ZeroDispersion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Large-`\alpha` Threshold Limit, Minimum Attainment, and Non-Monotonicity (`\alpha > 1/2`)

Formalization of the remaining results of Section `\ref{more}` (`MBCG.tex:1164-1463`):

- Small-`\delta` non-existence below `\epsilon_{\min}(\alpha)`:
  `no_monotoneTW_small_delta_of_lt_epsMinZeroDisp`;
- Convergence `\lim_{\delta \to 0^+} \epsilon_{\min}(\alpha, \delta) = \epsilon_{\min}(\alpha)`:
  `tendsto_epsMin_epsMinZeroDisp_at_zero`;
- Attainment of the global positive minimum `\tilde{\epsilon}(\alpha) > 0` (`MBCG.tex:1164-1168`):
  `exists_minimizer_epsMin_of_half_lt`;
- Small-`\delta` nonlinear determinacy for all `\alpha \ge 1/2`:
  `nonlinearlyDetermined_small_delta_of_half_le`;
- Non-monotonicity of `\delta \mapsto \epsilon_{\min}(\alpha, \delta)` on `(0, \infty)` for
  `\alpha > 1/2`: `not_antitoneOn_epsMin_of_half_lt`,
  `not_monotoneOn_epsMin_of_half_lt`.

## Main declarations

- `no_monotoneTW_small_delta_of_lt_epsMinZeroDisp`
- `tendsto_epsMin_epsMinZeroDisp_at_zero`
- `exists_minimizer_epsMin_of_half_lt`
- `nonlinearlyDetermined_small_delta_of_half_le`
- `not_antitoneOn_epsMin_of_half_lt`, `not_monotoneOn_epsMin_of_half_lt`

## Source correspondence

- `MBCG.tex`, `\label{more}` (`arXiv:2408.14631`):
  - Remark (`MBCG.tex:1164-1168`): `exists_minimizer_epsMin_of_half_lt`.
  - Theorem `\ref{thint}` (`MBCG.tex:1190-1393`):
    `no_monotoneTW_small_delta_of_lt_epsMinZeroDisp`.
  - Theorem `\ref{limit0}` (`MBCG.tex:1400-1429`): `tendsto_epsMin_epsMinZeroDisp_at_zero`.
  - Corollary `\ref{nld2}` (`MBCG.tex:1435-1438`):
    `nonlinearlyDetermined_small_delta_of_half_le`.
  - Lemmas `\ref{md}` and `\ref{mi}` (`MBCG.tex:1443-1463`):
    `not_antitoneOn_epsMin_of_half_lt`, `not_monotoneOn_epsMin_of_half_lt`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2408_14631

section SmallDeltaNonexistence

private lemma rosenauFlux_le_rpow_one_sub {α x : ℝ} (hα : 0 ≤ α) (hx : 0 < x) :
    rosenauFlux α x ≤ x ^ (1 - 2 * α) := by
  rw [rosenauFlux_apply]
  have h1 : x ^ 2 ≤ 1 + x ^ 2 := by linarith
  have h2 : (x ^ 2) ^ α ≤ (1 + x ^ 2) ^ α := Real.rpow_le_rpow (sq_nonneg x) h1 hα
  have h2' : (x ^ 2) ^ α = x ^ (2 * α) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
    ring_nf
  have hx2a_pos : 0 < x ^ (2 * α) := Real.rpow_pos_of_pos hx _
  have hdiv : x / (1 + x ^ 2) ^ α ≤ x / x ^ (2 * α) :=
    div_le_div_of_nonneg_left hx.le hx2a_pos (h2'.symm ▸ h2)
  have heq : x / x ^ (2 * α) = x ^ (1 - 2 * α) := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  linarith

private lemma rosenauFlux_mul_rpow_le_one_of_nonneg {α x : ℝ} (hα : 0 ≤ α) (hx : 0 < x) :
    rosenauFlux α x * x ^ (2 * α - 1) ≤ 1 := by
  have hmul := mul_le_mul_of_nonneg_right (rosenauFlux_le_rpow_one_sub hα hx)
    (Real.rpow_pos_of_pos hx (2 * α - 1)).le
  have heq : x ^ (1 - 2 * α) * x ^ (2 * α - 1) = 1 := by
    rw [← Real.rpow_add hx, show 1 - 2 * α + (2 * α - 1) = 0 by ring, Real.rpow_zero]
  linarith

private lemma linear_lower_bound_reactionG_to_uBar {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus uBar : ℝ} (hu : uPlus < uMinus)
    (huBar : uBar ∈ Ioo uPlus uMinus)
    (hg'_neg : ∀ v ∈ Ico uPlus uBar, deriv (reactionG f uPlus uMinus) v < 0) :
    ∃ c > 0, ∀ v ∈ Icc uPlus uBar, c * (v - uPlus) ≤ -reactionG f uPlus uMinus v := by
  obtain ⟨uBar_lb, huBar_lb, c_lb, hc_lb, hlb⟩ := linear_lower_bound_reactionG_left hf hf_pos hu
  have hg_cont : ContinuousOn (reactionG f uPlus uMinus) (Icc uPlus uBar) :=
    (contDiff_reactionG hf uPlus uMinus).continuous.continuousOn
  have hg_diff : DifferentiableOn ℝ (reactionG f uPlus uMinus) (interior (Icc uPlus uBar)) :=
    ((contDiff_reactionG hf uPlus uMinus).differentiable (by norm_num)).differentiableOn
  have hg_anti : AntitoneOn (reactionG f uPlus uMinus) (Icc uPlus uBar) :=
    antitoneOn_of_deriv_nonpos (convex_Icc uPlus uBar) hg_cont hg_diff fun v hv ↦ by
      rw [interior_Icc] at hv
      exact (hg'_neg v ⟨hv.1.le, hv.2⟩).le
  set c : ℝ := min c_lb (c_lb * (uBar_lb - uPlus) / (uBar - uPlus))
  have hc_pos : 0 < c :=
    lt_min hc_lb (div_pos (mul_pos hc_lb (sub_pos.mpr huBar_lb.1)) (sub_pos.mpr huBar.1))
  refine ⟨c, hc_pos, fun v hv ↦ ?_⟩
  rcases le_or_gt v uBar_lb with hv_le | hv_gt
  · have h1 := hlb v ⟨hv.1, hv_le⟩
    have h2 : c * (v - uPlus) ≤ c_lb * (v - uPlus) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hv.1)
    exact h2.trans h1
  · have h1 : c_lb * (uBar_lb - uPlus) ≤ -reactionG f uPlus uMinus uBar_lb :=
      hlb uBar_lb ⟨huBar_lb.1.le, le_rfl⟩
    have h2 : -reactionG f uPlus uMinus uBar_lb ≤ -reactionG f uPlus uMinus v :=
      neg_le_neg (hg_anti ⟨huBar_lb.1.le, (hv_gt.le.trans hv.2)⟩ hv hv_gt.le)
    have h3 : (v - uPlus) / (uBar - uPlus) ≤ 1 :=
      (div_le_one (sub_pos.mpr huBar.1)).mpr (sub_le_sub_right hv.2 uPlus)
    have h4 : c * (v - uPlus) ≤ (c_lb * (uBar_lb - uPlus) / (uBar - uPlus)) * (v - uPlus) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hv.1)
    have h5 : (c_lb * (uBar_lb - uPlus) / (uBar - uPlus)) * (v - uPlus) =
        c_lb * (uBar_lb - uPlus) * ((v - uPlus) / (uBar - uPlus)) := by ring
    have h6 : c_lb * (uBar_lb - uPlus) * ((v - uPlus) / (uBar - uPlus)) ≤
        c_lb * (uBar_lb - uPlus) :=
      mul_le_of_le_one_right (mul_pos hc_lb (sub_pos.mpr huBar_lb.1)).le h3
    linarith

private lemma negPhaseSlope_sq_ge_of_sub_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε x₀ x₁ η : ℝ}
    (hu : uPlus < uMinus) (hα : 1 / 2 < α) (hδ : 0 < δ) (hε : 0 < ε) (hx₀₁ : x₀ ≤ x₁)
    (hsub : Icc x₀ x₁ ⊆ Ioo uPlus uMinus)
    (hbound : ∀ s ∈ Icc x₀ x₁, ε * ampMaxA α + reactionG f uPlus uMinus s ≤ -η)
    {v : ℝ → ℝ} (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    2 * η * (x₁ - x₀) / δ ≤ negPhaseSlope v x₀ ^ 2 := by
  set F := negPhaseSlope v
  have hg_cont : Continuous (reactionG f uPlus uMinus) :=
    (contDiff_reactionG hf uPlus uMinus).continuous
  have hderiv : ∀ s ∈ uIcc x₀ x₁, HasDerivAt (fun t ↦ F t ^ 2 / 2)
      ((ε * rosenauFlux α (F s) + reactionG f uPlus uMinus s) / δ) s := fun s hs ↦ by
    rw [uIcc_of_le hx₀₁] at hs
    exact hasDerivAt_half_sq_negPhaseSlope hf hf_pos hu hδ hv (hsub hs)
  have hcont : ContinuousOn
      (fun s ↦ (ε * rosenauFlux α (F s) + reactionG f uPlus uMinus s) / δ) (Icc x₀ x₁) := by
    refine ContinuousOn.div_const (ContinuousOn.add ?_ hg_cont.continuousOn) δ
    refine ContinuousOn.mul continuousOn_const ?_
    refine (differentiable_rosenauFlux α).continuous.continuousOn.comp ?_ (mapsTo_univ _ _)
    exact fun s hs ↦
      (hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv (hsub hs)).continuousAt.continuousWithinAt
  have hint := hcont.intervalIntegrable_of_Icc (μ := volume) hx₀₁
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hmono : ∫ s in x₀..x₁,
      (ε * rosenauFlux α (F s) + reactionG f uPlus uMinus s) / δ ≤
      ∫ _ in x₀..x₁, (-η / δ) := by
    refine intervalIntegral.integral_mono_on hx₀₁ hint
      (continuous_const.intervalIntegrable x₀ x₁) fun s hs ↦ ?_
    have hFs_pos : 0 < F s := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv (hsub hs)
    have hflux : rosenauFlux α (F s) ≤ ampMaxA α := rosenauFlux_le_ampMaxA hα hFs_pos.le
    have h1 : ε * rosenauFlux α (F s) ≤ ε * ampMaxA α := mul_le_mul_of_nonneg_left hflux hε.le
    have h2 : ε * rosenauFlux α (F s) + reactionG f uPlus uMinus s ≤ -η := by
      linarith [hbound s hs]
    exact div_le_div_of_nonneg_right h2 hδ.le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hFx₁_nn : 0 ≤ F x₁ ^ 2 / 2 := by positivity
  have hhalf : η * (x₁ - x₀) / δ ≤ F x₀ ^ 2 / 2 := by
    have heq : (x₁ - x₀) * (-η / δ) = -(η * (x₁ - x₀) / δ) := by ring
    linarith
  rw [show 2 * η * (x₁ - x₀) / δ = 2 * (η * (x₁ - x₀) / δ) by ring]
  linarith

private lemma negPhaseSlope_rpow_le_of_left_integral {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε V : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 < ε) (hV : V ∈ Ioo uPlus uMinus)
    {v : ℝ → ℝ} (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    negPhaseSlope v V ^ (2 * α + 1) ≤ ((2 * α + 1) * ε / δ) * (V - uPlus) := by
  set F := negPhaseSlope v
  have h2a1 : 0 < 2 * α + 1 := by linarith
  have hg_cont : Continuous (reactionG f uPlus uMinus) :=
    (contDiff_reactionG hf uPlus uMinus).continuous
  have h_pt : ∀ a ∈ Ioo uPlus V,
      F V ^ (2 * α + 1) - F a ^ (2 * α + 1) ≤ ((2 * α + 1) * ε / δ) * (V - a) := by
    intro a ha
    have hsub : Icc a V ⊆ Ioo uPlus uMinus := fun s hs ↦
      ⟨ha.1.trans_le hs.1, hs.2.trans_lt hV.2⟩
    let D : ℝ → ℝ := fun s ↦
      ((2 * α + 1) / δ) * (ε * rosenauFlux α (F s) + reactionG f uPlus uMinus s) *
        F s ^ (2 * α - 1)
    have hderiv : ∀ s ∈ uIcc a V, HasDerivAt (fun t ↦ F t ^ (2 * α + 1)) (D s) s := by
      intro s hs
      rw [uIcc_of_le ha.2.le] at hs
      have hFs_pos : 0 < F s := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv (hsub hs)
      have hFd := hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv (hsub hs)
      have hrp := hFd.rpow_const (p := 2 * α + 1) (Or.inl hFs_pos.ne')
      refine hrp.congr_deriv ?_
      dsimp only [D]
      have hexp : (2 * α + 1) - 1 = 2 * α := by ring
      rw [hexp, Real.rpow_sub hFs_pos, Real.rpow_one,
        show negPhaseSlope v s = F s from rfl]
      field_simp [hδ.ne', hFs_pos.ne']
    have hD_cont : ContinuousOn D (Icc a V) := by
      have hF_c : ContinuousOn F (Icc a V) := fun s hs ↦
        (hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv (hsub hs)).continuousAt.continuousWithinAt
      have hFr_c : ContinuousOn (fun s ↦ F s ^ (2 * α - 1)) (Icc a V) := fun s hs ↦ by
        have hFs_pos := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv (hsub hs)
        have hFs_c := (hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv (hsub hs)).continuousAt
        exact (hFs_c.rpow_const (Or.inl hFs_pos.ne')).continuousWithinAt
      have hflux_c : ContinuousOn (fun s ↦ rosenauFlux α (F s)) (Icc a V) :=
        (differentiable_rosenauFlux α).continuous.continuousOn.comp hF_c (mapsTo_univ _ _)
      exact (((continuousOn_const.mul ((continuousOn_const.mul hflux_c).add
        hg_cont.continuousOn)).mul hFr_c))
    have hint := hD_cont.intervalIntegrable_of_Icc (μ := volume) ha.2.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hmono : ∫ s in a..V, D s ≤ ∫ _ in a..V, (2 * α + 1) * ε / δ := by
      refine intervalIntegral.integral_mono_on ha.2.le hint
        (continuous_const.intervalIntegrable a V) fun s hs ↦ ?_
      have hs_oo := hsub hs
      have hFs_pos := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv hs_oo
      have hFr_pos : 0 < F s ^ (2 * α - 1) := Real.rpow_pos_of_pos hFs_pos _
      have hg_neg := reactionG_neg_on_Ioo hf hf_pos hu hs_oo
      have h1 : ε * rosenauFlux α (F s) * F s ^ (2 * α - 1) ≤ ε := by
        have hm := mul_le_mul_of_nonneg_left
          (rosenauFlux_mul_rpow_le_one_of_nonneg hα hFs_pos) hε.le
        linarith
      have h2 : reactionG f uPlus uMinus s * F s ^ (2 * α - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hg_neg.le hFr_pos.le
      have h3 :
          (ε * rosenauFlux α (F s) + reactionG f uPlus uMinus s) * F s ^ (2 * α - 1) ≤ ε := by
        linarith
      have heq : D s = ((2 * α + 1) / δ) *
          ((ε * rosenauFlux α (F s) + reactionG f uPlus uMinus s) * F s ^ (2 * α - 1)) := by
        dsimp only [D]; ring
      rw [heq]
      calc ((2 * α + 1) / δ) *
            ((ε * rosenauFlux α (F s) + reactionG f uPlus uMinus s) * F s ^ (2 * α - 1))
          ≤ ((2 * α + 1) / δ) * ε := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (2 * α + 1) * ε / δ := by ring
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (V - a)] at hmono
    linarith
  have hev : ∀ᶠ a in 𝓝[>] uPlus,
      F V ^ (2 * α + 1) - F a ^ (2 * α + 1) ≤ ((2 * α + 1) * ε / δ) * (V - a) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨V, mem_Ioi.mpr hV.1, h_pt⟩
  have hF_lim : Tendsto (fun a ↦ F a ^ (2 * α + 1)) (𝓝[>] uPlus) (𝓝 0) := by
    have hF0 := tendsto_negPhaseSlope_uPlus hf hf_pos hu hα hδ hε.le hv
    have hrp : ContinuousAt (fun x : ℝ ↦ x ^ (2 * α + 1)) 0 :=
      (continuousAt_id (x := (0 : ℝ))).rpow_const (Or.inr h2a1.le)
    have hcomp := hrp.tendsto.comp hF0
    rwa [Function.comp_def, Real.zero_rpow h2a1.ne'] at hcomp
  have hlhs_lim : Tendsto (fun a ↦ F V ^ (2 * α + 1) - F a ^ (2 * α + 1)) (𝓝[>] uPlus)
      (𝓝 (F V ^ (2 * α + 1))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hF_lim
  have hrhs_lim : Tendsto (fun a ↦ ((2 * α + 1) * ε / δ) * (V - a)) (𝓝[>] uPlus)
      (𝓝 (((2 * α + 1) * ε / δ) * (V - uPlus))) :=
    (((continuous_const.sub continuous_id).const_mul ((2 * α + 1) * ε / δ)).continuousAt.tendsto
      ).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev

/-- Theorem `\ref{thint}` (`MBCG.tex:1190-1393`): for `\alpha > 1/2` and any fixed
`0 \le \epsilon < \epsilon_{\min}(\alpha)`, there exists `\delta_{\max} > 0` such that no
monotone travelling wave exists for `\delta \in (0, \delta_{\max})`. -/
theorem no_monotoneTW_small_delta_of_lt_epsMinZeroDisp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α ε : ℝ} (hu : uPlus < uMinus)
    (hα : 1 / 2 < α) (hε0 : 0 ≤ ε) (hε_lt : ε < epsMinZeroDisp f uPlus uMinus α) :
    ∃ δ_max > 0, ∀ δ ∈ Ioo 0 δ_max, ¬ IsMonotoneTravellingWave f uPlus uMinus α δ ε := by
  have hα_nn : 0 ≤ α := by linarith
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · refine ⟨1, one_pos, fun δ hδ ↦ ?_⟩
    exact no_monotoneTW_below_linearThreshold hf hf_pos hu hα_nn hδ.1 le_rfl
      (linearThreshold_pos hf hf_pos hu hδ.1)
  · set S : ℝ := maxNegG f uPlus uMinus
    have hS_pos : 0 < S := maxNegG_pos hf hf_pos hu
    rw [epsMinZeroDisp_eq_hadelerRotheH hf hf_pos hu hα] at hε_lt
    have hεA_lt_S : ε * ampMaxA α < S := by
      calc ε * ampMaxA α < hadelerRotheH S α * ampMaxA α :=
            mul_lt_mul_of_pos_right hε_lt (ampMaxA_pos hα)
        _ = ampMaxA α * hadelerRotheH S α := mul_comm _ _
        _ = S := ampMaxA_mul_hadelerRotheH hα
    obtain ⟨uBar, ⟨huBar_mem, -, hg'_neg, -, -, hS_eq⟩, -⟩ :=
      exists_unique_minimizer_reactionG hf hf_pos hu
    obtain ⟨c, hc_pos, hc_lb⟩ :=
      linear_lower_bound_reactionG_to_uBar hf hf_pos hu huBar_mem hg'_neg
    set η : ℝ := (S - ε * ampMaxA α) / 2
    have hη_pos : 0 < η := by dsimp only [η]; linarith
    obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.continuousAt_iff.mp
      ((contDiff_reactionG hf uPlus uMinus).continuous.continuousAt (x := uBar)) η hη_pos
    set r₀ : ℝ := min (r₁ / 2) (min (uBar - uPlus) (uMinus - uBar) / 2)
    have hr₀_pos : 0 < r₀ := lt_min (half_pos hr₁)
      (half_pos (lt_min (sub_pos.mpr huBar_mem.1) (sub_pos.mpr huBar_mem.2)))
    have hr₀_r₁ : r₀ ≤ r₁ / 2 := min_le_left _ _
    have hr₀_up : r₀ ≤ (uBar - uPlus) / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le)
    have hr₀_um : r₀ ≤ (uMinus - uBar) / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le)
    set x₀ : ℝ := uBar - r₀
    set x₁ : ℝ := uBar + r₀
    have hx₀_gt : uPlus < x₀ := by dsimp only [x₀]; linarith
    have hx₀_lt_uBar : x₀ < uBar := by dsimp only [x₀]; linarith
    have hx₁_lt : x₁ < uMinus := by dsimp only [x₁]; linarith
    have hx₀₁ : x₀ ≤ x₁ := by dsimp only [x₀, x₁]; linarith
    have hsub_oo : Icc x₀ x₁ ⊆ Ioo uPlus uMinus := fun s hs ↦
      ⟨hx₀_gt.trans_le hs.1, hs.2.trans_lt hx₁_lt⟩
    have hband : ∀ s ∈ Icc x₀ x₁, ε * ampMaxA α + reactionG f uPlus uMinus s ≤ -η := by
      intro s hs
      have hdist : dist s uBar < r₁ := by
        have h_abs : |s - uBar| ≤ r₀ :=
          abs_le.mpr ⟨by dsimp only [x₀] at hs; linarith [hs.1],
            by dsimp only [x₁] at hs; linarith [hs.2]⟩
        rw [Real.dist_eq]
        linarith
      have hb := hr₁_ball hdist
      rw [Real.dist_eq, abs_lt] at hb
      have hg_uBar : reactionG f uPlus uMinus uBar = -S := by linarith [hS_eq]
      dsimp only [η] at hb ⊢
      linarith
    set C₁ : ℝ := 4 * r₀ * η
    have hC₁_pos : 0 < C₁ := by positivity
    set C₃ : ℝ := ε * C₁ ^ (1 / 2 - α) / c
    have hC₃_pos : 0 < C₃ := div_pos (mul_pos hε_pos (Real.rpow_pos_of_pos hC₁_pos _)) hc_pos
    set C₄ : ℝ := (2 * α + 1) * ε * C₃
    have hC₄_pos : 0 < C₄ := by positivity
    set C₅ : ℝ := C₁ ^ (α + 1 / 2)
    have hC₅_pos : 0 < C₅ := Real.rpow_pos_of_pos hC₁_pos _
    have h2am1_pos : 0 < 2 * α - 1 := by linarith
    set δ_max : ℝ := (C₅ / (2 * C₄)) ^ (1 / (2 * α - 1))
    have hδ_max_pos : 0 < δ_max := Real.rpow_pos_of_pos (by positivity) _
    refine ⟨δ_max, hδ_max_pos, fun δ hδ hex ↦ ?_⟩
    obtain ⟨v, hv⟩ := isMonotoneTravellingWave_iff.mp hex
    set F := negPhaseSlope v
    have hFx₀_sq : C₁ / δ ≤ F x₀ ^ 2 := by
      have h := negPhaseSlope_sq_ge_of_sub_bound hf hf_pos hu hα hδ.1 hε_pos hx₀₁ hsub_oo
        hband hv
      have heq : 2 * η * (x₁ - x₀) / δ = C₁ / δ := by
        dsimp only [C₁, x₀, x₁]; ring
      rwa [heq] at h
    have hF_cont : ContinuousOn F (Icc uPlus x₀) := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · exact (continuousWithinAt_negPhaseSlope_uPlus hf hf_pos hu hα_nn hδ.1 hε_pos.le
          hv).mono fun _ h ↦ h.1
      · exact (hasDerivAt_negPhaseSlope hf hf_pos hu hδ.1 hv
          ⟨hgt, hs.2.trans_lt (hx₀_lt_uBar.trans huBar_mem.2)⟩).continuousAt.continuousWithinAt
    obtain ⟨V_δ, hV_mem, hV_max⟩ := isCompact_Icc.exists_isMaxOn ⟨uPlus, le_rfl, hx₀_gt.le⟩
      hF_cont
    have hFx₀_pos : 0 < F x₀ :=
      negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ.1 hv ⟨hx₀_gt, hx₀_lt_uBar.trans huBar_mem.2⟩
    have hFV_ge_Fx₀ : F x₀ ≤ F V_δ := hV_max ⟨hx₀_gt.le, le_rfl⟩
    have hV_gt_uPlus : uPlus < V_δ := by
      refine lt_of_le_of_ne hV_mem.1 fun heq ↦ ?_
      have hFu : F uPlus = 0 := by
        dsimp only [F]; rw [negPhaseSlope_apply, wavePhaseProfile_uPlus hf hf_pos hu hδ.1 hv,
          neg_zero]
      rw [← heq, hFu] at hFV_ge_Fx₀
      linarith
    have hV_lt_x₀ : V_δ < x₀ := by
      refine lt_of_le_of_ne hV_mem.2 fun heq ↦ ?_
      have hx₀_oo : x₀ ∈ Ioo uPlus uMinus := ⟨hx₀_gt, hx₀_lt_uBar.trans huBar_mem.2⟩
      have hx₀_d := hasDerivAt_negPhaseSlope hf hf_pos hu hδ.1 hv hx₀_oo
      have hd_neg :
          (ε * rosenauFlux α (F x₀) + reactionG f uPlus uMinus x₀) / (δ * F x₀) < 0 := by
        have hflux := rosenauFlux_le_ampMaxA hα hFx₀_pos.le
        have hnum : ε * rosenauFlux α (F x₀) + reactionG f uPlus uMinus x₀ ≤ -η := by
          linarith [hband x₀ ⟨le_rfl, hx₀₁⟩, mul_le_mul_of_nonneg_left hflux hε_pos.le]
        exact div_neg_of_neg_of_pos (by linarith) (mul_pos hδ.1 hFx₀_pos)
      have hslope : Tendsto (slope F x₀) (𝓝[<] x₀)
          (𝓝 ((ε * rosenauFlux α (F x₀) + reactionG f uPlus uMinus x₀) / (δ * F x₀))) :=
        (hasDerivAt_iff_tendsto_slope.mp hx₀_d).mono_left
          (nhdsWithin_mono x₀ fun t ht ↦ ne_of_lt ht)
      obtain ⟨t, hts, ht_mem⟩ := ((hslope.eventually (Iio_mem_nhds hd_neg)).and
        (Ioo_mem_nhdsLT hx₀_gt)).exists
      rw [slope_def_field] at hts
      have hsub : t - x₀ < 0 := sub_neg.mpr ht_mem.2
      have hFt_gt : F x₀ < F t := by
        have : 0 < F t - F x₀ :=
          (div_neg_iff.mp hts).elim (fun h ↦ h.1) (fun h ↦ by linarith [h.2])
        linarith
      have hle : F t ≤ F V_δ := hV_max ⟨ht_mem.1.le, ht_mem.2.le⟩
      rw [heq] at hle
      linarith
    have hV_Ioo : V_δ ∈ Ioo uPlus x₀ := ⟨hV_gt_uPlus, hV_lt_x₀⟩
    have hV_oo : V_δ ∈ Ioo uPlus uMinus :=
      ⟨hV_Ioo.1, (hV_Ioo.2.trans hx₀_lt_uBar).trans huBar_mem.2⟩
    have hFV_pos : 0 < F V_δ := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ.1 hv hV_oo
    have hderiv_V : deriv F V_δ = 0 :=
      (hV_max.isLocalMax (mem_of_superset (Ioo_mem_nhds hV_Ioo.1 hV_Ioo.2)
        Ioo_subset_Icc_self)).deriv_eq_zero
    have hgV_eq : -reactionG f uPlus uMinus V_δ = ε * rosenauFlux α (F V_δ) := by
      have hd := (hasDerivAt_negPhaseSlope hf hf_pos hu hδ.1 hv hV_oo).deriv
      rw [hderiv_V] at hd
      have hnum : ε * rosenauFlux α (F V_δ) + reactionG f uPlus uMinus V_δ = 0 := by
        by_contra hne
        exact ((div_ne_zero hne (mul_ne_zero hδ.1.ne' hFV_pos.ne')).symm) hd
      linarith
    have hFV_sq_ge : C₁ / δ ≤ F V_δ ^ 2 := by
      have hsq : F x₀ ^ 2 ≤ F V_δ ^ 2 := pow_le_pow_left₀ hFx₀_pos.le hFV_ge_Fx₀ 2
      exact hFx₀_sq.trans hsq
    have hgV_bd : -reactionG f uPlus uMinus V_δ ≤ ε * C₁ ^ (1 / 2 - α) * δ ^ (α - 1 / 2) := by
      have hflux := rosenauFlux_le_rpow_one_sub hα_nn hFV_pos
      have hrp_eq : F V_δ ^ (1 - 2 * α) = (F V_δ ^ 2) ^ (1 / 2 - α) := by
        rw [← Real.rpow_natCast (F V_δ) 2, ← Real.rpow_mul hFV_pos.le]
        congr 1; ring
      have hrp_le : (F V_δ ^ 2) ^ (1 / 2 - α) ≤ (C₁ / δ) ^ (1 / 2 - α) :=
        Real.rpow_le_rpow_of_nonpos (div_pos hC₁_pos hδ.1) hFV_sq_ge (by linarith)
      have hcd_eq : (C₁ / δ) ^ (1 / 2 - α) = C₁ ^ (1 / 2 - α) * δ ^ (α - 1 / 2) := by
        rw [Real.div_rpow hC₁_pos.le hδ.1.le, div_eq_mul_inv, ← Real.rpow_neg hδ.1.le,
          show -(1 / 2 - α) = α - 1 / 2 by ring]
      rw [hgV_eq]
      calc ε * rosenauFlux α (F V_δ)
          ≤ ε * F V_δ ^ (1 - 2 * α) := mul_le_mul_of_nonneg_left hflux hε_pos.le
        _ ≤ ε * (C₁ ^ (1 / 2 - α) * δ ^ (α - 1 / 2)) :=
            mul_le_mul_of_nonneg_left (hrp_eq ▸ hrp_le.trans_eq hcd_eq) hε_pos.le
        _ = ε * C₁ ^ (1 / 2 - α) * δ ^ (α - 1 / 2) := by ring
    have hV_sub_bd : V_δ - uPlus ≤ C₃ * δ ^ (α - 1 / 2) := by
      have h1 := hc_lb V_δ ⟨hV_Ioo.1.le, (hV_Ioo.2.trans hx₀_lt_uBar).le⟩
      have h2 : c * (V_δ - uPlus) ≤ ε * C₁ ^ (1 / 2 - α) * δ ^ (α - 1 / 2) := h1.trans hgV_bd
      have h3 := div_le_div_of_nonneg_right h2 hc_pos.le
      rw [mul_div_cancel_left₀ _ hc_pos.ne'] at h3
      rwa [show ε * C₁ ^ (1 / 2 - α) * δ ^ (α - 1 / 2) / c = C₃ * δ ^ (α - 1 / 2) by
        dsimp only [C₃]; ring] at h3
    have hFV_ub : F V_δ ^ (2 * α + 1) ≤ C₄ * δ ^ (α - 3 / 2) := by
      have hint := negPhaseSlope_rpow_le_of_left_integral hf hf_pos hu hα_nn hδ.1 hε_pos hV_oo hv
      have hm := mul_le_mul_of_nonneg_left hV_sub_bd
        (div_nonneg (mul_nonneg (by linarith) hε_pos.le) hδ.1.le : 0 ≤ (2 * α + 1) * ε / δ)
      have heq : ((2 * α + 1) * ε / δ) * (C₃ * δ ^ (α - 1 / 2)) = C₄ * δ ^ (α - 3 / 2) := by
        have hdiv : δ ^ (α - 1 / 2) / δ = δ ^ (α - 3 / 2) := by
          have h1 : δ ^ (α - 1 / 2) = δ ^ (α - 3 / 2) * δ := by
            rw [← Real.rpow_add_one hδ.1.ne']; congr 1; ring
          rw [h1, mul_div_cancel_right₀ _ hδ.1.ne']
        rw [show ((2 * α + 1) * ε / δ) * (C₃ * δ ^ (α - 1 / 2)) =
          C₄ * (δ ^ (α - 1 / 2) / δ) by dsimp only [C₄]; ring, hdiv]
      exact hint.trans (hm.trans_eq heq)
    have hFV_lb : C₅ * δ ^ (-(α + 1 / 2)) ≤ F V_δ ^ (2 * α + 1) := by
      have hrp : (C₁ / δ) ^ (α + 1 / 2) ≤ (F V_δ ^ 2) ^ (α + 1 / 2) :=
        Real.rpow_le_rpow (div_nonneg hC₁_pos.le hδ.1.le) hFV_sq_ge (by linarith)
      have heq1 : (F V_δ ^ 2) ^ (α + 1 / 2) = F V_δ ^ (2 * α + 1) := by
        rw [← Real.rpow_natCast (F V_δ) 2, ← Real.rpow_mul hFV_pos.le]
        congr 1; ring
      have heq2 : (C₁ / δ) ^ (α + 1 / 2) = C₅ * δ ^ (-(α + 1 / 2)) := by
        rw [Real.div_rpow hC₁_pos.le hδ.1.le, div_eq_mul_inv, ← Real.rpow_neg hδ.1.le]
      linarith
    have hcomb : C₅ ≤ C₄ * δ ^ (2 * α - 1) := by
      have hpow_pos : 0 < δ ^ (α + 1 / 2) := Real.rpow_pos_of_pos hδ.1 _
      have hm := mul_le_mul_of_nonneg_right (hFV_lb.trans hFV_ub) hpow_pos.le
      have hl : C₅ * δ ^ (-(α + 1 / 2)) * δ ^ (α + 1 / 2) = C₅ := by
        rw [mul_assoc, ← Real.rpow_add hδ.1, neg_add_cancel, Real.rpow_zero, mul_one]
      have hr : C₄ * δ ^ (α - 3 / 2) * δ ^ (α + 1 / 2) = C₄ * δ ^ (2 * α - 1) := by
        rw [mul_assoc, ← Real.rpow_add hδ.1]
        congr 2; ring
      linarith
    have hpow_lt : δ ^ (2 * α - 1) < C₅ / (2 * C₄) := by
      have h1 : δ ^ (2 * α - 1) < δ_max ^ (2 * α - 1) :=
        Real.rpow_lt_rpow hδ.1.le hδ.2 h2am1_pos
      have h2 : δ_max ^ (2 * α - 1) = C₅ / (2 * C₄) := by
        dsimp only [δ_max]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2am1_pos.ne', Real.rpow_one]
      exact h1.trans_eq h2
    have hcontra : C₄ * δ ^ (2 * α - 1) < C₅ / 2 := by
      have hm := mul_lt_mul_of_pos_left hpow_lt hC₄_pos
      have heq : C₄ * (C₅ / (2 * C₄)) = C₅ / 2 := by field_simp [hC₄_pos.ne']
      linarith
    linarith

end SmallDeltaNonexistence

section ZeroDispersionLimitAndMinimum

/-- Theorem `\ref{limit0}` (`MBCG.tex:1400-1429`): for `\alpha > 1/2`,
`\lim_{\delta \to 0^+} \epsilon_{\min}(\alpha, \delta) = \epsilon_{\min}(\alpha)`. -/
theorem tendsto_epsMin_epsMinZeroDisp_at_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α : ℝ} (hu : uPlus < uMinus)
    (hα : 1 / 2 < α) :
    Tendsto (fun δ ↦ epsMin f uPlus uMinus α δ) (𝓝[>] 0)
      (𝓝 (epsMinZeroDisp f uPlus uMinus α)) := by
  have hα_nn : 0 ≤ α := by linarith
  set E₀ : ℝ := epsMinZeroDisp f uPlus uMinus α
  have hE₀_eq : E₀ = hadelerRotheH (maxNegG f uPlus uMinus) α :=
    epsMinZeroDisp_eq_hadelerRotheH hf hf_pos hu hα
  have hE₀_pos : 0 < E₀ := hE₀_eq ▸ hadelerRotheH_pos (maxNegG_pos hf hf_pos hu) hα
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro r hr
  set ε₁ : ℝ := max (E₀ / 2) (E₀ - r / 2)
  have hε₁_pos : 0 < ε₁ := lt_max_of_lt_left (half_pos hE₀_pos)
  have hε₁_lt : ε₁ < E₀ := max_lt (half_lt_self hE₀_pos) (by linarith)
  have hε₁_gt : E₀ - r < ε₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  set ε₂ : ℝ := E₀ + r / 2
  have hH_lt_ε₂ : hadelerRotheH (maxNegG f uPlus uMinus) α < ε₂ := by
    dsimp only [ε₂]; linarith [hE₀_eq]
  obtain ⟨δ₁, hδ₁_pos, hno⟩ :=
    no_monotoneTW_small_delta_of_lt_epsMinZeroDisp hf hf_pos hu hα hε₁_pos.le hε₁_lt
  obtain ⟨δ₂, hδ₂_pos, hsm⟩ :=
    smdelta_case1 hf hf_pos hu hα_nn (Or.inr (Or.inr ⟨hα, hH_lt_ε₂⟩))
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun δ hδ_pos hδ_dist ↦ ?_⟩
  have hδ_gt : 0 < δ := mem_Ioi.mp hδ_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ_gt] at hδ_dist
  have hδ_1 : δ ∈ Ioo 0 δ₁ := ⟨hδ_gt, hδ_dist.trans_le (min_le_left _ _)⟩
  have hδ_2 : δ ∈ Ioo 0 δ₂ := ⟨hδ_gt, hδ_dist.trans_le (min_le_right _ _)⟩
  have hgt_ε₁ : ε₁ < epsMin f uPlus uMinus α δ := by
    by_contra hle
    exact hno δ hδ_1 ((isMonotoneTravellingWave_iff_epsMin_le hf hf_pos hu hα_nn hδ_gt
      hε₁_pos.le).mpr (not_lt.mp hle))
  have hle_ε₂ : epsMin f uPlus uMinus α δ ≤ ε₂ :=
    (isMonotoneTravellingWave_iff_epsMin_le hf hf_pos hu hα_nn hδ_gt
      (by dsimp only [ε₂]; linarith)).mp (hsm δ hδ_2).1
  rw [Real.dist_eq, abs_lt]
  dsimp only [ε₂] at hle_ε₂
  exact ⟨by linarith, by linarith⟩

/-- Remark (`MBCG.tex:1164-1168`): for `\alpha > 1/2`, `\delta \mapsto \epsilon_{\min}(\alpha,
\delta)` attains its global minimum `\tilde{\epsilon}(\alpha) > 0` at some `\delta^* > 0`. -/
theorem exists_minimizer_epsMin_of_half_lt {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α : ℝ} (hu : uPlus < uMinus)
    (hα : 1 / 2 < α) :
    (∃ δStar > 0, (∀ δ > 0, epsMin f uPlus uMinus α δStar ≤ epsMin f uPlus uMinus α δ) ∧
      epsMin f uPlus uMinus α δStar = epsTilde f uPlus uMinus α) ∧
      0 < epsTilde f uPlus uMinus α := by
  have hα_nn : 0 ≤ α := by linarith
  set H : ℝ := epsMinZeroDisp f uPlus uMinus α
  have htilde_lt : epsTilde f uPlus uMinus α < H := epsTilde_lt_epsMinZeroDisp hf hf_pos hu hα
  have hS_ne : ((fun δ ↦ epsMin f uPlus uMinus α δ) '' Ioi 0).Nonempty :=
    ⟨epsMin f uPlus uMinus α 1, 1, one_pos, rfl⟩
  have htilde_eq : epsTilde f uPlus uMinus α =
      sInf ((fun δ ↦ epsMin f uPlus uMinus α δ) '' Ioi 0) := epsTilde_def f uPlus uMinus α
  obtain ⟨y₀, ⟨δ₀, hδ₀_pos, rfl⟩, hy₀_lt⟩ := exists_lt_of_csInf_lt hS_ne (htilde_eq ▸ htilde_lt)
  set E₀ : ℝ := epsMin f uPlus uMinus α δ₀
  have hE₀_pos : 0 < E₀ := epsMin_pos hf hf_pos hu hα_nn hδ₀_pos
  have hlim := tendsto_epsMin_epsMinZeroDisp_at_zero hf hf_pos hu hα
  obtain ⟨a_raw, ha_raw_pos, ha_raw_sub⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (hlim.eventually (Ioi_mem_nhds hy₀_lt))
  set a : ℝ := min (a_raw / 2) (δ₀ / 2)
  have ha_pos : 0 < a := lt_min (half_pos ha_raw_pos) (half_pos hδ₀_pos)
  have ha_le_δ₀ : a ≤ δ₀ := (min_le_right _ _).trans (half_lt_self hδ₀_pos).le
  have ha_lt_raw : a < a_raw := (min_le_left _ _).trans_lt (half_lt_self ha_raw_pos)
  set s_lin : ℝ := -deriv (reactionG f uPlus uMinus) uPlus
  have hs_lin_pos : 0 < s_lin := neg_pos.mpr (deriv_reactionG_uPlus_neg hf hf_pos hu)
  set b : ℝ := max (δ₀ + 1) ((E₀ + 1) ^ 2 / (4 * s_lin) + 1)
  have hδ₀_le_b : δ₀ ≤ b := le_trans (by linarith) (le_max_left _ _)
  have ha_le_b : a ≤ b := ha_le_δ₀.trans hδ₀_le_b
  have hcont : ContinuousOn (fun δ ↦ epsMin f uPlus uMinus α δ) (Icc a b) :=
    (continuousOn_epsMin_delta hf hf_pos hu hα_nn).mono fun x hx ↦ ha_pos.trans_le hx.1
  obtain ⟨δStar, hδStar_mem, hδStar_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨δ₀, ha_le_δ₀, hδ₀_le_b⟩ hcont
  have hδStar_pos : 0 < δStar := ha_pos.trans_le hδStar_mem.1
  have hδStar_le_E₀ : epsMin f uPlus uMinus α δStar ≤ E₀ :=
    hδStar_min ⟨ha_le_δ₀, hδ₀_le_b⟩
  have hglobal : ∀ δ > 0, epsMin f uPlus uMinus α δStar ≤ epsMin f uPlus uMinus α δ := by
    intro δ hδ_pos
    rcases lt_or_ge δ a with hda | had
    · exact hδStar_le_E₀.trans (ha_raw_sub ⟨hδ_pos, hda.trans ha_lt_raw⟩).le
    · rcases le_or_gt δ b with hdb | hbd
      · exact hδStar_min ⟨had, hdb⟩
      · have hb_ge : (E₀ + 1) ^ 2 / (4 * s_lin) < δ :=
          lt_of_le_of_lt (lt_of_lt_of_le (by linarith) (le_max_right _ _)).le hbd
        have hsq : (E₀ + 1) ^ 2 < linearThreshold f uPlus uMinus δ ^ 2 := by
          have h1 : linearThreshold f uPlus uMinus δ ^ 2 = 4 * δ * s_lin := by
            rw [linearThreshold_def]
            calc (2 * Real.sqrt δ * Real.sqrt s_lin) ^ 2
                = 4 * Real.sqrt δ ^ 2 * Real.sqrt s_lin ^ 2 := by ring
              _ = 4 * δ * s_lin := by rw [Real.sq_sqrt hδ_pos.le, Real.sq_sqrt hs_lin_pos.le]
          have h2 : (E₀ + 1) ^ 2 < 4 * δ * s_lin := by
            have := mul_lt_mul_of_pos_right hb_ge (by positivity : 0 < 4 * s_lin)
            have heq : ((E₀ + 1) ^ 2 / (4 * s_lin)) * (4 * s_lin) = (E₀ + 1) ^ 2 := by
              field_simp [hs_lin_pos.ne']
            linarith
          linarith
        have hlin_gt : E₀ < linearThreshold f uPlus uMinus δ := by
          have h1 : E₀ + 1 < linearThreshold f uPlus uMinus δ := by
            nlinarith [linearThreshold_pos hf hf_pos hu hδ_pos]
          linarith
        exact hδStar_le_E₀.trans (hlin_gt.le.trans (epsMin_ge_linearThreshold hf hf_pos hu hα_nn
          hδ_pos))
  have hmin_eq : epsMin f uPlus uMinus α δStar = epsTilde f uPlus uMinus α := by
    rw [epsTilde_def]
    refine le_antisymm ?_ ?_
    · refine le_csInf hS_ne ?_
      rintro y ⟨δ, hδ_pos, rfl⟩
      exact hglobal δ hδ_pos
    · refine csInf_le ⟨0, ?_⟩ ⟨δStar, hδStar_pos, rfl⟩
      rintro y ⟨δ, hδ_pos, rfl⟩
      exact (epsMin_pos hf hf_pos hu hα_nn hδ_pos).le
  refine ⟨⟨δStar, hδStar_pos, hglobal, hmin_eq⟩, ?_⟩
  rw [← hmin_eq]
  exact epsMin_pos hf hf_pos hu hα_nn hδStar_pos

end ZeroDispersionLimitAndMinimum

section NonlinearDeterminacyAndNonMonotonicity

/-- Corollary `\ref{nld2}` (`MBCG.tex:1435-1438`): for all `\alpha \ge 1/2`, the system is
nonlinearly determined for sufficiently small `\delta > 0`, and `\delta_\alpha > 0`. -/
theorem nonlinearlyDetermined_small_delta_of_half_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α : ℝ} (hu : uPlus < uMinus)
    (hα : 1 / 2 ≤ α) :
    (∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, IsNonlinearlyDetermined f uPlus uMinus α δ) ∧
      0 < deltaAlpha f uPlus uMinus α := by
  rcases eq_or_lt_of_le hα with rfl | hα_gt
  · exact nonlinearlyDetermined_small_delta_of_Ioc hf hf_pos hu (by norm_num) le_rfl
  · have hα_nn : 0 ≤ α := by linarith
    set H : ℝ := epsMinZeroDisp f uPlus uMinus α
    have hH_pos : 0 < H := by
      dsimp only [H]
      rw [epsMinZeroDisp_eq_hadelerRotheH hf hf_pos hu hα_gt]
      exact hadelerRotheH_pos (maxNegG_pos hf hf_pos hu) hα_gt
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((tendsto_epsMin_epsMinZeroDisp_at_zero hf hf_pos hu hα_gt).eventually
        (Ioi_mem_nhds (half_lt_self hH_pos)))
    set s_lin : ℝ := -deriv (reactionG f uPlus uMinus) uPlus
    have hs_lin_pos : 0 < s_lin := neg_pos.mpr (deriv_reactionG_uPlus_neg hf hf_pos hu)
    set δ₂ : ℝ := (H / 2) ^ 2 / (4 * s_lin)
    have hδ₂_pos : 0 < δ₂ := by positivity
    set δ₀ : ℝ := min δ₁ δ₂
    have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos hδ₂_pos
    have hnlin : ∀ δ ∈ Ioo 0 δ₀, IsNonlinearlyDetermined f uPlus uMinus α δ := by
      intro δ hδ
      rw [isNonlinearlyDetermined_iff]
      have hδ₁_mem : δ ∈ Ioo 0 δ₁ := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
      have hlt_δ₂ : δ < δ₂ := hδ.2.trans_le (min_le_right _ _)
      have hlt_lin : linearThreshold f uPlus uMinus δ < H / 2 := by
        have hsq : linearThreshold f uPlus uMinus δ ^ 2 < (H / 2) ^ 2 := by
          have h1 : linearThreshold f uPlus uMinus δ ^ 2 = 4 * δ * s_lin := by
            rw [linearThreshold_def]
            calc (2 * Real.sqrt δ * Real.sqrt s_lin) ^ 2
                = 4 * Real.sqrt δ ^ 2 * Real.sqrt s_lin ^ 2 := by ring
              _ = 4 * δ * s_lin := by rw [Real.sq_sqrt hδ.1.le, Real.sq_sqrt hs_lin_pos.le]
          have h2 : 4 * δ * s_lin < (H / 2) ^ 2 := by
            have hm := mul_lt_mul_of_pos_right hlt_δ₂ (by positivity : 0 < 4 * s_lin)
            have heq : δ₂ * (4 * s_lin) = (H / 2) ^ 2 := by
              dsimp only [δ₂]; field_simp [hs_lin_pos.ne']
            linarith
          linarith
        nlinarith [linearThreshold_pos hf hf_pos hu hδ.1, half_pos hH_pos]
      exact hlt_lin.trans (hδ₁_sub hδ₁_mem)
    refine ⟨⟨δ₀, hδ₀_pos, hnlin⟩, ?_⟩
    obtain ⟨d_hi, hd_hi_pos, hd_hi⟩ := exists_linearlyDetermined_large_delta hf hf_pos hu hα_nn
    have hS_ne : {d : ℝ | 0 < d ∧
        ∀ δ ≥ d, epsMin f uPlus uMinus α δ = linearThreshold f uPlus uMinus δ}.Nonempty :=
      ⟨d_hi, hd_hi_pos, fun δ hδ ↦ isLinearlyDetermined_iff.mp (hd_hi δ hδ)⟩
    have hδ₀_le : δ₀ ≤ deltaAlpha f uPlus uMinus α := by
      rw [deltaAlpha_def]
      refine le_csInf hS_ne fun d hd ↦ ?_
      by_contra hlt
      have hlt' : d < δ₀ := not_le.mp hlt
      have hδm_mem : (d + δ₀) / 2 ∈ Ioo 0 δ₀ := ⟨by linarith [hd.1], by linarith⟩
      have hlt_m := isNonlinearlyDetermined_iff.mp (hnlin ((d + δ₀) / 2) hδm_mem)
      have heq_m := hd.2 ((d + δ₀) / 2) (by linarith [hlt'])
      linarith
    exact hδ₀_pos.trans_le hδ₀_le

/-- Lemma `\ref{md}` (`MBCG.tex:1443-1454`): for `\alpha > 1/2`, `\delta \mapsto
\epsilon_{\min}(\alpha, \delta)` cannot be antitone on `(0, \infty)`. -/
theorem not_antitoneOn_epsMin_of_half_lt {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α : ℝ} (hu : uPlus < uMinus)
    (hα : 1 / 2 < α) :
    ¬ AntitoneOn (fun δ ↦ epsMin f uPlus uMinus α δ) (Ioi 0) := by
  intro hanti
  obtain ⟨d, hd_pos, hd⟩ := exists_linearlyDetermined_large_delta hf hf_pos hu (by linarith)
  have h1 : epsMin f uPlus uMinus α d = linearThreshold f uPlus uMinus d :=
    isLinearlyDetermined_iff.mp (hd d le_rfl)
  have h2 : epsMin f uPlus uMinus α (d + 1) = linearThreshold f uPlus uMinus (d + 1) :=
    isLinearlyDetermined_iff.mp (hd (d + 1) (by linarith))
  have hle : epsMin f uPlus uMinus α (d + 1) ≤ epsMin f uPlus uMinus α d :=
    hanti (mem_Ioi.mpr hd_pos) (mem_Ioi.mpr (by linarith)) (by linarith)
  have hlt := linearThreshold_strictMono hf hf_pos hu (mem_Ioi.mpr hd_pos)
    (mem_Ioi.mpr (by linarith : 0 < d + 1)) (by linarith : d < d + 1)
  linarith

/-- Lemma `\ref{mi}` (`MBCG.tex:1456-1463`): for `\alpha > 1/2`, `\delta \mapsto
\epsilon_{\min}(\alpha, \delta)` cannot be monotone on `(0, \infty)`. -/
theorem not_monotoneOn_epsMin_of_half_lt {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α : ℝ} (hu : uPlus < uMinus)
    (hα : 1 / 2 < α) :
    ¬ MonotoneOn (fun δ ↦ epsMin f uPlus uMinus α δ) (Ioi 0) := by
  intro hmono
  have hS_ne : ((fun δ ↦ epsMin f uPlus uMinus α δ) '' Ioi 0).Nonempty :=
    ⟨epsMin f uPlus uMinus α 1, 1, one_pos, rfl⟩
  have htilde_lt := epsTilde_lt_epsMinZeroDisp hf hf_pos hu hα
  rw [epsTilde_def] at htilde_lt
  obtain ⟨_, ⟨δ₂, hδ₂_pos, rfl⟩, hδ₂_lt⟩ := exists_lt_of_csInf_lt hS_ne htilde_lt
  obtain ⟨r, hr_pos, hr_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((tendsto_epsMin_epsMinZeroDisp_at_zero hf hf_pos hu hα).eventually (Ioi_mem_nhds hδ₂_lt))
  set δ₁ : ℝ := min (r / 2) (δ₂ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hr_pos) (half_pos hδ₂_pos)
  have hδ₁_r : δ₁ ∈ Ioo 0 r := ⟨hδ₁_pos, (min_le_left _ _).trans_lt (half_lt_self hr_pos)⟩
  have hδ₁_lt : δ₁ < δ₂ := (min_le_right _ _).trans_lt (half_lt_self hδ₂_pos)
  have hgt : epsMin f uPlus uMinus α δ₂ < epsMin f uPlus uMinus α δ₁ := hr_sub hδ₁_r
  have hle : epsMin f uPlus uMinus α δ₁ ≤ epsMin f uPlus uMinus α δ₂ :=
    hmono (mem_Ioi.mpr hδ₁_pos) (mem_Ioi.mpr hδ₂_pos) hδ₁_lt.le
  linarith

end NonlinearDeterminacyAndNonMonotonicity

end Papers.arxiv_2408_14631

end
