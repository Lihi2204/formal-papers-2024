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

public import Papers.arxiv_2408_14631.SmallDelta

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Small-`\alpha` Theory (`0 \le \alpha \le 1/2`)

Section `\ref{less}` of `MBCG.tex` (`\label{c0}`, Remark `\alpha = 1/2`, and `\label{del00}`):

- Polynomial lower bound `\epsilon_{\min}(\alpha, \delta) \ge \delta^{1/2 - \alpha} C_\alpha`
  for `0 \le \alpha \le 1/2` (`epsMin_ge_pow_delta_of_le_half`,
  `exists_pos_pow_delta_le_epsMin_of_le_half`);
- Well-posedness and positivity of `sideApproxMaxIntegral`, the uniform lower bound
  `\epsilon_{\min}(1/2, \delta) \ge \max_{v \in (u_+, u_-]} (v - u_+)^{-1} \int_{u_+}^v |g|`,
  and the exact quadratic flux evaluation `3 / 8` (`sideApproxMaxIntegral_bddAbove`,
  `sideApproxMaxIntegral_pos`, `epsMin_half_ge_sideApproxMaxIntegral`,
  `sideApproxMaxIntegral_quadratic`);
- Erratum 1 counterexample at `\alpha = 0` (`nlinLess_counterexample_at_zero`,
  `nlinLess_counterexample_at_zero_quadratic`) and repaired small-`\delta` nonlinear determinacy
  for `0 < \alpha \le 1/2` (`nonlinearlyDetermined_small_delta_of_Ioc`);
- Strict monotonicity of `\delta \mapsto \epsilon_{\min}(\alpha, \delta)` on `(0, \infty)` for
  `0 \le \alpha \le 1/2` (`epsMin_strictMono_delta_of_le_half`);
- Zero limit `\lim_{\delta \to 0^+} \epsilon_{\min}(\alpha, \delta) = 0` for `0 \le \alpha < 1/2`
  (`tendsto_epsMin_zero_of_lt_half`).

## Main declarations

- `epsMin_ge_pow_delta_of_le_half`, `exists_pos_pow_delta_le_epsMin_of_le_half`
- `sideApproxMaxIntegral_bddAbove`, `sideApproxMaxIntegral_pos`,
  `epsMin_half_ge_sideApproxMaxIntegral`, `sideApproxMaxIntegral_quadratic`
- `nlinLess_counterexample_at_zero`, `nlinLess_counterexample_at_zero_quadratic`,
  `nonlinearlyDetermined_small_delta_of_Ioc`
- `epsMin_strictMono_delta_of_le_half`, `tendsto_epsMin_zero_of_lt_half`

## Source correspondence

- `MBCG.tex`, Section `\ref{less}` (`arXiv:2408.14631`):
  - Lemma `\ref{c0}`: `epsMin_ge_pow_delta_of_le_half`,
    `exists_pos_pow_delta_le_epsMin_of_le_half`.
  - Remark (`\alpha = 1/2`): `epsMin_half_ge_sideApproxMaxIntegral`,
    `sideApproxMaxIntegral_quadratic`.
  - Lemma `\ref{nlinLess}` (repaired): `nlinLess_counterexample_at_zero`,
    `nonlinearlyDetermined_small_delta_of_Ioc`.
  - Theorem `\ref{theoMondelta}`: `epsMin_strictMono_delta_of_le_half`.
  - Lemma `\ref{del00}`: `tendsto_epsMin_zero_of_lt_half`.

## Formalization Notes

- Lemma `\ref{nlinLess}` (`MBCG.tex:998-1003`) claims nonlinear determinacy for small `\delta > 0`
  for all `\alpha \le 1/2`, overlooking `\alpha = 0` where `\epsilon_{\min}(0, \delta) =
  \epsilon_0(\delta)` for every `\delta > 0`. Disproved in `nlinLess_counterexample_at_zero` and
  `nlinLess_counterexample_at_zero_quadratic`, and repaired on `0 < \alpha \le 1/2` in
  `nonlinearlyDetermined_small_delta_of_Ioc`.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2408_14631

section PowerLowerBound

private lemma rosenauFlux_mul_rpow_le_one {α x : ℝ} (hα : 0 ≤ α) (hx : 0 < x) :
    rosenauFlux α x * x ^ (2 * α - 1) ≤ 1 := by
  rw [rosenauFlux_apply]
  have h1 : x ^ 2 ≤ 1 + x ^ 2 := by linarith
  have h2 : (x ^ 2) ^ α ≤ (1 + x ^ 2) ^ α := Real.rpow_le_rpow (sq_nonneg x) h1 hα
  have h2' : (x ^ 2) ^ α = x ^ (2 * α) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
    ring_nf
  have hx2a_pos : 0 < x ^ (2 * α) := Real.rpow_pos_of_pos hx _
  have hdiv : x / (1 + x ^ 2) ^ α ≤ x / x ^ (2 * α) :=
    div_le_div_of_nonneg_left hx.le hx2a_pos (h2'.symm ▸ h2)
  have hmul : (x / (1 + x ^ 2) ^ α) * x ^ (2 * α - 1) ≤ (x / x ^ (2 * α)) * x ^ (2 * α - 1) :=
    mul_le_mul_of_nonneg_right hdiv (Real.rpow_pos_of_pos hx _).le
  have heq : (x / x ^ (2 * α)) * x ^ (2 * α - 1) = 1 := by
    rw [Real.rpow_sub hx, Real.rpow_one]
    field_simp [hx.ne', hx2a_pos.ne']
  linarith

/-- Lemma `\ref{c0}` (`MBCG.tex:897-946`, explicit constant formula): for `0 \le \alpha \le 1/2`
and `\delta > 0`, `\epsilon_{\min}(\alpha, \delta) \ge \delta^{1/2 - \alpha} C_\alpha` with
`C_\alpha = (2^{\alpha - 1/2} / (u_- - u_+)) (\int_{u_+}^{u_-} |g(s)| \, ds)^{\alpha + 1/2}`. -/
theorem epsMin_ge_pow_delta_of_le_half {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ : ℝ} (hu : uPlus < uMinus)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hδ : 0 < δ) :
    δ ^ (1 / 2 - α) * ((2 ^ (α - 1 / 2) / (uMinus - uPlus)) *
      (∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|) ^ (α + 1 / 2)) ≤
      epsMin f uPlus uMinus α δ := by
  set ε : ℝ := epsMin f uPlus uMinus α δ
  have hε_pos : 0 < ε := epsMin_pos hf hf_pos hu hα0 hδ
  obtain ⟨v, hv⟩ := isMonotoneTravellingWave_iff.mp
    (exists_monotoneTW_at_epsMin hf hf_pos hu hα0 hδ)
  set F : ℝ → ℝ := negPhaseSlope v
  set K : ℝ := ∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|
  have hK_pos : 0 < K := integral_abs_reactionG_pos hf hf_pos hu
  set M : ℝ := Real.sqrt (2 * K / δ)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hF_bd : ∀ x : ℝ, F x ≤ M := negPhaseSlope_le_sqrt hf hf_pos hu hα0 hδ hε_pos.le hv
  have h2α1_pos : 0 < 2 * α + 1 := by linarith
  have hg_cont : Continuous (reactionG f uPlus uMinus) :=
    (contDiff_reactionG hf uPlus uMinus).continuous
  have h_pt_int : ∀ a b : ℝ, uPlus < a → a ≤ b → b < uMinus →
      M ^ (2 * α - 1) * ∫ s in a..b, |reactionG f uPlus uMinus s| ≤
        ε * (b - a) + (δ / (2 * α + 1)) * F a ^ (2 * α + 1) := by
    intro a b ha hab hb
    have hsub : Icc a b ⊆ Ioo uPlus uMinus := fun s hs ↦ ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
    let D : ℝ → ℝ := fun s ↦
      (ε * rosenauFlux α (F s) + reactionG f uPlus uMinus s) * F s ^ (2 * α - 1)
    have hderiv : ∀ s ∈ uIcc a b,
        HasDerivAt (fun t ↦ (δ / (2 * α + 1)) * F t ^ (2 * α + 1)) (D s) s := by
      intro s hs
      rw [uIcc_of_le hab] at hs
      have hs_oo : s ∈ Ioo uPlus uMinus := hsub hs
      have hFs_pos : 0 < F s := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv hs_oo
      have hFd := hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv hs_oo
      have hrp : HasDerivAt (fun t ↦ (δ / (2 * α + 1)) * F t ^ (2 * α + 1))
          ((δ / (2 * α + 1)) * ((ε * rosenauFlux α (F s) + reactionG f uPlus uMinus s) /
            (δ * F s) * (2 * α + 1) * F s ^ (2 * α + 1 - 1))) s :=
        (hFd.rpow_const (p := 2 * α + 1) (Or.inl hFs_pos.ne')).const_mul (δ / (2 * α + 1))
      refine hrp.congr_deriv ?_
      dsimp only [D]
      have hexp : (2 * α + 1) - 1 = 2 * α := by ring
      rw [hexp, Real.rpow_sub hFs_pos, Real.rpow_one]
      field_simp [hδ.ne', hFs_pos.ne', h2α1_pos.ne']
    have hD_cont : ContinuousOn D (Icc a b) := by
      have hF_c : ContinuousOn F (Icc a b) := fun s hs ↦
        (hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv (hsub hs)).continuousAt.continuousWithinAt
      have hFr_c : ContinuousOn (fun s ↦ F s ^ (2 * α - 1)) (Icc a b) := fun s hs ↦ by
        have hFs_pos := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv (hsub hs)
        have hFs_c := (hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv (hsub hs)).continuousAt
        exact (hFs_c.rpow_const (Or.inl hFs_pos.ne')).continuousWithinAt
      have hflux_c : ContinuousOn (fun s ↦ rosenauFlux α (F s)) (Icc a b) :=
        (differentiable_rosenauFlux α).continuous.continuousOn.comp hF_c (mapsTo_univ _ _)
      exact (((continuousOn_const.mul hflux_c).add hg_cont.continuousOn).mul hFr_c)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hD_cont.intervalIntegrable_of_Icc hab)
    have hD_le : ∀ s ∈ Icc a b, D s ≤ ε - |reactionG f uPlus uMinus s| * M ^ (2 * α - 1) := by
      intro s hs
      have hs_oo : s ∈ Ioo uPlus uMinus := hsub hs
      have hFs_pos : 0 < F s := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv hs_oo
      have h1 : ε * rosenauFlux α (F s) * F s ^ (2 * α - 1) ≤ ε := by
        have hm := mul_le_mul_of_nonneg_left (rosenauFlux_mul_rpow_le_one hα0 hFs_pos) hε_pos.le
        linarith
      have hg_neg := reactionG_neg_on_Ioo hf hf_pos hu hs_oo
      have h2 : M ^ (2 * α - 1) ≤ F s ^ (2 * α - 1) :=
        Real.rpow_le_rpow_of_nonpos hFs_pos (hF_bd s) (by linarith)
      have h3 : |reactionG f uPlus uMinus s| * M ^ (2 * α - 1) ≤
          |reactionG f uPlus uMinus s| * F s ^ (2 * α - 1) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      rw [abs_of_neg hg_neg] at h3
      have heq : D s = ε * rosenauFlux α (F s) * F s ^ (2 * α - 1) -
          (-reactionG f uPlus uMinus s) * F s ^ (2 * α - 1) := by
        dsimp only [D]; ring
      rw [abs_of_neg hg_neg]
      linarith
    have hmono : (∫ s in a..b, D s) ≤
        ∫ s in a..b, (ε - |reactionG f uPlus uMinus s| * M ^ (2 * α - 1)) :=
      intervalIntegral.integral_mono_on hab (hD_cont.intervalIntegrable_of_Icc hab)
        ((continuous_const.sub (hg_cont.abs.mul_const _)).intervalIntegrable a b) hD_le
    have h_rhs_eq : (∫ s in a..b, (ε - |reactionG f uPlus uMinus s| * M ^ (2 * α - 1))) =
        ε * (b - a) - M ^ (2 * α - 1) * ∫ s in a..b, |reactionG f uPlus uMinus s| := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable a b)
        ((hg_cont.abs.mul_const _).intervalIntegrable a b),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_mul_const]
      ring
    have hFb_nn : 0 ≤ (δ / (2 * α + 1)) * F b ^ (2 * α + 1) := by
      have hF_nn : 0 ≤ F b :=
        (negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv ⟨ha.trans_le hab, hb⟩).le
      exact mul_nonneg (div_nonneg hδ.le h2α1_pos.le) (Real.rpow_nonneg hF_nn _)
    linarith [hftc, hmono, h_rhs_eq]
  have h_right : ∀ a ∈ Ioo uPlus uMinus,
      M ^ (2 * α - 1) * ∫ s in a..uMinus, |reactionG f uPlus uMinus s| ≤
        ε * (uMinus - a) + (δ / (2 * α + 1)) * F a ^ (2 * α + 1) := by
    intro a ha
    have hev : ∀ᶠ b in 𝓝[<] uMinus,
        M ^ (2 * α - 1) * ∫ s in a..b, |reactionG f uPlus uMinus s| ≤
          ε * (b - a) + (δ / (2 * α + 1)) * F a ^ (2 * α + 1) :=
      eventually_nhdsWithin_iff.mpr <| eventually_of_mem (Ioi_mem_nhds ha.2) fun b hb hlt ↦
        h_pt_int a b ha.1 hb.le hlt
    have hlhs_lim : Tendsto (fun b ↦ M ^ (2 * α - 1) * ∫ s in a..b, |reactionG f uPlus uMinus s|)
        (𝓝[<] uMinus) (𝓝 (M ^ (2 * α - 1) * ∫ s in a..uMinus, |reactionG f uPlus uMinus s|)) :=
      tendsto_const_nhds.mul <|
        (intervalIntegral.continuous_primitive (fun x y ↦ hg_cont.abs.intervalIntegrable x y)
          a).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hrhs_lim : Tendsto (fun b ↦ ε * (b - a) + (δ / (2 * α + 1)) * F a ^ (2 * α + 1))
        (𝓝[<] uMinus) (𝓝 (ε * (uMinus - a) + (δ / (2 * α + 1)) * F a ^ (2 * α + 1))) :=
      (((continuous_id.sub continuous_const).const_mul ε).add
        continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev
  have h_left : M ^ (2 * α - 1) * K ≤ ε * (uMinus - uPlus) := by
    have hev : ∀ᶠ a in 𝓝[>] uPlus,
        M ^ (2 * α - 1) * ∫ s in a..uMinus, |reactionG f uPlus uMinus s| ≤
          ε * (uMinus - a) + (δ / (2 * α + 1)) * F a ^ (2 * α + 1) :=
      mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨uMinus, mem_Ioi.mpr hu, h_right⟩
    have hint_lim : Tendsto (fun a ↦ ∫ s in a..uMinus, |reactionG f uPlus uMinus s|)
        (𝓝[>] uPlus) (𝓝 K) := by
      have hsymm : (fun a ↦ ∫ s in a..uMinus, |reactionG f uPlus uMinus s|) =
          fun a ↦ -(∫ s in uMinus..a, |reactionG f uPlus uMinus s|) := by
        ext a; exact intervalIntegral.integral_symm uMinus a
      have hK_eq : K = -(∫ s in uMinus..uPlus, |reactionG f uPlus uMinus s|) := by
        dsimp only [K]; rw [intervalIntegral.integral_symm uPlus uMinus, neg_neg]
      rw [hK_eq, hsymm]
      exact (intervalIntegral.continuous_primitive (fun x y ↦ hg_cont.abs.intervalIntegrable x y)
        uMinus).neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlhs_lim :
        Tendsto (fun a ↦ M ^ (2 * α - 1) * ∫ s in a..uMinus, |reactionG f uPlus uMinus s|)
          (𝓝[>] uPlus) (𝓝 (M ^ (2 * α - 1) * K)) := tendsto_const_nhds.mul hint_lim
    have hF_lim : Tendsto (fun a ↦ F a ^ (2 * α + 1)) (𝓝[>] uPlus) (𝓝 0) := by
      have hF0 := tendsto_negPhaseSlope_uPlus hf hf_pos hu hα0 hδ hε_pos.le hv
      have hrp : ContinuousAt (fun x : ℝ ↦ x ^ (2 * α + 1)) 0 :=
        (continuousAt_id (x := (0 : ℝ))).rpow_const (Or.inr h2α1_pos.le)
      have hcomp := hrp.tendsto.comp hF0
      rwa [Function.comp_def, Real.zero_rpow h2α1_pos.ne'] at hcomp
    have hrhs_lim : Tendsto (fun a ↦ ε * (uMinus - a) + (δ / (2 * α + 1)) * F a ^ (2 * α + 1))
        (𝓝[>] uPlus) (𝓝 (ε * (uMinus - uPlus) + 0)) :=
      (((continuous_const.sub continuous_id).const_mul ε).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).add (by
          have hm := (tendsto_const_nhds (x := δ / (2 * α + 1))).mul hF_lim
          rwa [mul_zero] at hm)
    rw [add_zero] at hrhs_lim
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev
  have hM_eq : M ^ (2 * α - 1) * K =
      δ ^ (1 / 2 - α) * (2 ^ (α - 1 / 2) * K ^ (α + 1 / 2)) := by
    have hM_rpow : M ^ (2 * α - 1) = (2 * K / δ) ^ (α - 1 / 2) := by
      rw [show M = (2 * K / δ) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
        ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hM_rpow, Real.div_rpow (by positivity) hδ.le, Real.mul_rpow (by positivity) hK_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hδ.le]
    have hexp1 : -(α - 1 / 2) = 1 / 2 - α := by ring
    have hexp2 : α - 1 / 2 + 1 = α + 1 / 2 := by ring
    rw [hexp1]
    calc (2 ^ (α - 1 / 2) * K ^ (α - 1 / 2)) * δ ^ (1 / 2 - α) * K
        = δ ^ (1 / 2 - α) * (2 ^ (α - 1 / 2) * (K ^ (α - 1 / 2) * K ^ (1 : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = δ ^ (1 / 2 - α) * (2 ^ (α - 1 / 2) * K ^ (α + 1 / 2)) := by
          rw [← Real.rpow_add hK_pos, hexp2]
  rw [hM_eq] at h_left
  have hden : 0 < uMinus - uPlus := sub_pos.mpr hu
  have hdiv : (δ ^ (1 / 2 - α) * (2 ^ (α - 1 / 2) * K ^ (α + 1 / 2))) / (uMinus - uPlus) ≤ ε :=
    (div_le_iff₀ hden).mpr h_left
  calc δ ^ (1 / 2 - α) * ((2 ^ (α - 1 / 2) / (uMinus - uPlus)) * K ^ (α + 1 / 2))
      = δ ^ (1 / 2 - α) * (2 ^ (α - 1 / 2) * K ^ (α + 1 / 2)) / (uMinus - uPlus) := by ring
    _ ≤ ε := hdiv

/-- Lemma `\ref{c0}` (`MBCG.tex:897-946`, existential constant form): for `0 \le \alpha \le 1/2`,
there exists `C > 0` such that `\delta^{1/2 - \alpha} C \le \epsilon_{\min}(\alpha, \delta)` for
all `\delta > 0`. -/
theorem exists_pos_pow_delta_le_epsMin_of_le_half {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α : ℝ} (hu : uPlus < uMinus)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    ∃ C > 0, ∀ δ > 0, δ ^ (1 / 2 - α) * C ≤ epsMin f uPlus uMinus α δ := by
  set K : ℝ := ∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|
  have hK_pos : 0 < K := integral_abs_reactionG_pos hf hf_pos hu
  refine ⟨(2 ^ (α - 1 / 2) / (uMinus - uPlus)) * K ^ (α + 1 / 2), ?_, fun δ hδ ↦ ?_⟩
  · have h2_pos : (0 : ℝ) < 2 ^ (α - 1 / 2) := Real.rpow_pos_of_pos zero_lt_two _
    have hK_rp : 0 < K ^ (α + 1 / 2) := Real.rpow_pos_of_pos hK_pos _
    have hden : 0 < uMinus - uPlus := sub_pos.mpr hu
    positivity
  · exact epsMin_ge_pow_delta_of_le_half hf hf_pos hu hα0 hα1 hδ

end PowerLowerBound

section HalfAlphaRemark

theorem sideApproxMaxIntegral_bddAbove {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {uPlus uMinus : ℝ} (_hu : uPlus < uMinus) :
    BddAbove ((fun v ↦ (1 / (v - uPlus)) * ∫ s in uPlus..v, |reactionG f uPlus uMinus s|) ''
      Ioc uPlus uMinus) := by
  have hg_cont : Continuous (fun s ↦ |reactionG f uPlus uMinus s|) :=
    (contDiff_reactionG hf uPlus uMinus).continuous.abs
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hg_cont.continuousOn
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hdv : 0 < v - uPlus := sub_pos.mpr hv.1
  have hle : ∫ s in uPlus..v, |reactionG f uPlus uMinus s| ≤ ∫ _ in uPlus..v, max M 0 := by
    refine intervalIntegral.integral_mono_on hv.1.le (hg_cont.intervalIntegrable uPlus v)
      (continuous_const.intervalIntegrable uPlus v) fun s hs ↦ ?_
    exact (hM ⟨s, ⟨hs.1, hs.2.trans hv.2⟩, rfl⟩).trans (le_max_left _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hdv.le)
  have heq : (1 / (v - uPlus)) * ((v - uPlus) * max M 0) = max M 0 := by
    field_simp [hdv.ne']
  linarith

theorem sideApproxMaxIntegral_pos {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus : ℝ} (hu : uPlus < uMinus) :
    0 < sideApproxMaxIntegral f uPlus uMinus := by
  rw [sideApproxMaxIntegral_def]
  have hK_pos : 0 < ∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s| :=
    integral_abs_reactionG_pos hf hf_pos hu
  have hden : 0 < uMinus - uPlus := sub_pos.mpr hu
  have hmem : (1 / (uMinus - uPlus)) * ∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s| ∈
      (fun v ↦ (1 / (v - uPlus)) * ∫ s in uPlus..v, |reactionG f uPlus uMinus s|) ''
        Ioc uPlus uMinus :=
    ⟨uMinus, ⟨hu, le_rfl⟩, rfl⟩
  exact lt_of_lt_of_le (by positivity) (le_csSup (sideApproxMaxIntegral_bddAbove hf hu) hmem)

/-- Remark (`MBCG.tex:948-964`): at `\alpha = 1/2`, for every `\delta > 0`,
`\epsilon_{\min}(1/2, \delta) \ge \sup_{v \in (u_+, u_-]} (v - u_+)^{-1} \int_{u_+}^v |g|`. -/
theorem epsMin_half_ge_sideApproxMaxIntegral {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) :
    sideApproxMaxIntegral f uPlus uMinus ≤ epsMin f uPlus uMinus (1 / 2) δ := by
  set ε : ℝ := epsMin f uPlus uMinus (1 / 2) δ
  have hα0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hε_pos : 0 < ε := epsMin_pos hf hf_pos hu hα0 hδ
  obtain ⟨v, hv⟩ := isMonotoneTravellingWave_iff.mp
    (exists_monotoneTW_at_epsMin hf hf_pos hu hα0 hδ)
  set F : ℝ → ℝ := negPhaseSlope v
  have hg_cont : Continuous (reactionG f uPlus uMinus) :=
    (contDiff_reactionG hf uPlus uMinus).continuous
  have h_pt_int : ∀ a w : ℝ, uPlus < a → a ≤ w → w < uMinus →
      ∫ s in a..w, |reactionG f uPlus uMinus s| ≤ ε * (w - a) + δ * (F a ^ 2 / 2) := by
    intro a w ha haw hw
    have hsub : Icc a w ⊆ Ioo uPlus uMinus := fun s hs ↦ ⟨ha.trans_le hs.1, hs.2.trans_lt hw⟩
    let D : ℝ → ℝ := fun s ↦ ε * rosenauFlux (1 / 2) (F s) + reactionG f uPlus uMinus s
    have hderiv : ∀ s ∈ uIcc a w, HasDerivAt (fun t ↦ δ * (F t ^ 2 / 2)) (D s) s := by
      intro s hs
      rw [uIcc_of_le haw] at hs
      refine ((hasDerivAt_half_sq_negPhaseSlope hf hf_pos hu hδ hv (hsub hs)).const_mul
        δ).congr_deriv ?_
      dsimp only [D, ε, F]
      field_simp [hδ.ne']
    have hD_cont : ContinuousOn D (Icc a w) := by
      have hF_c : ContinuousOn F (Icc a w) := fun s hs ↦
        (hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv (hsub hs)).continuousAt.continuousWithinAt
      have hflux_c : ContinuousOn (fun s ↦ rosenauFlux (1 / 2) (F s)) (Icc a w) :=
        (differentiable_rosenauFlux (1 / 2)).continuous.continuousOn.comp hF_c (mapsTo_univ _ _)
      exact (continuousOn_const.mul hflux_c).add hg_cont.continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hD_cont.intervalIntegrable_of_Icc haw)
    have hD_le : ∀ s ∈ Icc a w, D s ≤ ε - |reactionG f uPlus uMinus s| := by
      intro s hs
      have hs_oo : s ∈ Ioo uPlus uMinus := hsub hs
      have hFs_pos : 0 < F s := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv hs_oo
      have hflux_le : rosenauFlux (1 / 2) (F s) ≤ 1 := by
        simpa [Real.rpow_zero] using rosenauFlux_mul_rpow_le_one hα0 hFs_pos
      have hg_neg := reactionG_neg_on_Ioo hf hf_pos hu hs_oo
      have h1 : ε * rosenauFlux (1 / 2) (F s) ≤ ε := by
        simpa using mul_le_mul_of_nonneg_left hflux_le hε_pos.le
      dsimp only [D]
      rw [abs_of_neg hg_neg]
      linarith
    have hmono : (∫ s in a..w, D s) ≤ ∫ s in a..w, (ε - |reactionG f uPlus uMinus s|) :=
      intervalIntegral.integral_mono_on haw (hD_cont.intervalIntegrable_of_Icc haw)
        ((continuous_const.sub hg_cont.abs).intervalIntegrable a w) hD_le
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable a w)
      (hg_cont.abs.intervalIntegrable a w),
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hFw_nn : 0 ≤ δ * (F w ^ 2 / 2) := by positivity
    linarith [hftc]
  have h_Ioo : ∀ w ∈ Ioo uPlus uMinus,
      ∫ s in uPlus..w, |reactionG f uPlus uMinus s| ≤ ε * (w - uPlus) := by
    intro w hw
    have hev : ∀ᶠ a in 𝓝[>] uPlus,
        ∫ s in a..w, |reactionG f uPlus uMinus s| ≤ ε * (w - a) + δ * (F a ^ 2 / 2) :=
      mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨w, mem_Ioi.mpr hw.1, fun a ha ↦
        h_pt_int a w ha.1 ha.2.le hw.2⟩
    have hint_lim : Tendsto (fun a ↦ ∫ s in a..w, |reactionG f uPlus uMinus s|)
        (𝓝[>] uPlus) (𝓝 (∫ s in uPlus..w, |reactionG f uPlus uMinus s|)) := by
      have hsymm : (fun a ↦ ∫ s in a..w, |reactionG f uPlus uMinus s|) =
          fun a ↦ -(∫ s in w..a, |reactionG f uPlus uMinus s|) := by
        ext a; exact intervalIntegral.integral_symm w a
      have hlim_eq : (∫ s in uPlus..w, |reactionG f uPlus uMinus s|) =
          -(∫ s in w..uPlus, |reactionG f uPlus uMinus s|) := by
        rw [intervalIntegral.integral_symm uPlus w, neg_neg]
      rw [hsymm, hlim_eq]
      exact (intervalIntegral.continuous_primitive (fun x y ↦ hg_cont.abs.intervalIntegrable x y)
        w).neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hF_lim := tendsto_negPhaseSlope_uPlus hf hf_pos hu hα0 hδ hε_pos.le hv
    have hrhs_lim : Tendsto (fun a ↦ ε * (w - a) + δ * (F a ^ 2 / 2))
        (𝓝[>] uPlus) (𝓝 (ε * (w - uPlus) + δ * (0 ^ 2 / 2))) :=
      (((continuous_const.sub continuous_id).const_mul ε).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).add (tendsto_const_nhds.mul ((hF_lim.pow 2).div_const 2))
    rw [show δ * ((0 : ℝ) ^ 2 / 2) = 0 by ring, add_zero] at hrhs_lim
    exact le_of_tendsto_of_tendsto hint_lim hrhs_lim hev
  have h_Ioc : ∀ w ∈ Ioc uPlus uMinus,
      ∫ s in uPlus..w, |reactionG f uPlus uMinus s| ≤ ε * (w - uPlus) := by
    intro w hw
    rcases eq_or_lt_of_le hw.2 with hw_eq | hlt
    · rw [hw_eq]
      have hlhs_lim : Tendsto (fun t ↦ ∫ s in uPlus..t, |reactionG f uPlus uMinus s|)
          (𝓝[<] uMinus) (𝓝 (∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|)) :=
        (intervalIntegral.continuous_primitive (fun x y ↦ hg_cont.abs.intervalIntegrable x y)
          uPlus).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hrhs_lim : Tendsto (fun t ↦ ε * (t - uPlus))
          (𝓝[<] uMinus) (𝓝 (ε * (uMinus - uPlus))) :=
        ((continuous_id.sub continuous_const).const_mul ε).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      have hev : ∀ᶠ t in 𝓝[<] uMinus,
          ∫ s in uPlus..t, |reactionG f uPlus uMinus s| ≤ ε * (t - uPlus) :=
        eventually_nhdsWithin_iff.mpr <| eventually_of_mem (Ioi_mem_nhds hu) fun t ht hlt ↦
          h_Ioo t ⟨ht, hlt⟩
      exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev
    · exact h_Ioo w ⟨hw.1, hlt⟩
  rw [sideApproxMaxIntegral_def]
  refine csSup_le ⟨_, ⟨uMinus, ⟨hu, le_rfl⟩, rfl⟩⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  have hdw : 0 < w - uPlus := sub_pos.mpr hw.1
  have hm := mul_le_mul_of_nonneg_left (h_Ioc w hw) (one_div_nonneg.mpr hdw.le)
  have heq : (1 / (w - uPlus)) * (ε * (w - uPlus)) = ε := by field_simp [hdw.ne']
  linarith

/-- Concrete quadratic flux evaluation (`MBCG.tex:961-962`): for `f(v) = v^2 / 2`, `u_+ = 0`,
`u_- = 2`, the remark supremum equals `3 / 8` and `\epsilon_{\min}(1/2, \delta) \ge 3 / 8` for
all `\delta > 0`. -/
theorem sideApproxMaxIntegral_quadratic :
    sideApproxMaxIntegral (fun v : ℝ ↦ v ^ 2 / 2) 0 2 = 3 / 8 ∧
      ∀ δ > 0, 3 / 8 ≤ epsMin (fun v : ℝ ↦ v ^ 2 / 2) 0 2 (1 / 2) δ := by
  let f : ℝ → ℝ := fun v ↦ v ^ 2 / 2
  have hwave : waveSpeed f 0 2 = 1 := by
    rw [waveSpeed_apply]
    norm_num [f]
  have hreq : ∀ s : ℝ, reactionG f 0 2 s = s * (s - 2) / 2 := fun s ↦ by
    rw [reactionG_apply, hwave]
    dsimp only [f]
    ring
  have hint_eval : ∀ v ∈ Ioc (0 : ℝ) 2,
      (1 / (v - 0)) * ∫ s in (0 : ℝ)..v, |reactionG f 0 2 s| = v / 2 - v ^ 2 / 6 := by
    intro v hv
    have hcongr : ∫ s in (0 : ℝ)..v, |reactionG f 0 2 s| =
        ∫ s in (0 : ℝ)..v, (s - s ^ 2 / 2) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hv.1.le] at hs
      have hneg : reactionG f 0 2 s ≤ 0 := by
        rw [hreq]
        nlinarith [hs.1, hs.2.trans hv.2]
      rw [abs_of_nonpos hneg, hreq]
      ring
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) v,
        HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - t ^ 3 / 6) (s - s ^ 2 / 2) s := fun s _ ↦ by
      refine (((hasDerivAt_pow 2 s).div_const 2).sub
        ((hasDerivAt_pow 3 s).div_const 6)).congr_deriv ?_
      ring
    have hint_f : IntervalIntegrable (fun s : ℝ ↦ s - s ^ 2 / 2) volume 0 v :=
      (continuous_id.sub ((continuous_id.pow 2).div_const 2)).intervalIntegrable 0 v
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_f
    rw [hcongr, hftc]
    have h0 : (0 : ℝ) ^ 2 / 2 - (0 : ℝ) ^ 3 / 6 = 0 := by norm_num
    rw [h0, sub_zero]
    have hv_ne : v ≠ 0 := hv.1.ne'
    field_simp [hv_ne]
    ring
  have hval : sideApproxMaxIntegral f 0 2 = 3 / 8 := by
    rw [sideApproxMaxIntegral_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, ⟨3 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      dsimp only
      rw [hint_eval v hv]
      linarith [sq_nonneg (2 * v - 3)]
    · refine le_csSup ⟨3 / 8, ?_⟩ ⟨3 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        dsimp only
        rw [hint_eval v hv]
        linarith [sq_nonneg (2 * v - 3)]
      · dsimp only
        rw [hint_eval (3 / 2) ⟨by norm_num, by norm_num⟩]
        norm_num
  have hf_cd : ContDiff ℝ 2 f := (contDiff_id.pow 2).div_const 2
  have hderiv1 : deriv f = id := by
    ext x
    have hd : HasDerivAt f x x := by
      convert ((hasDerivAt_pow 2 x).div_const (2 : ℝ)) using 1
      ring
    exact hd.deriv
  have hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u := fun u ↦ by
    rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one, hderiv1]
    simp
  refine ⟨hval, fun δ hδ ↦ ?_⟩
  rw [← hval]
  exact epsMin_half_ge_sideApproxMaxIntegral hf_cd hf_pos (by norm_num) hδ

end HalfAlphaRemark

section ErratumNlinLess

/-- Erratum 1 (`\label{nlinLess}`, `MBCG.tex:998-1003` disproof): at `\alpha = 0`, linear
determinacy holds for all `\delta > 0`, so `IsNonlinearlyDetermined f uPlus uMinus 0 \delta` fails
for every `\delta > 0`. -/
theorem nlinLess_counterexample_at_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus : ℝ} (hu : uPlus < uMinus) :
    ∀ δ > 0, ¬ IsNonlinearlyDetermined f uPlus uMinus 0 δ := by
  intro δ hδ hnlin
  rw [isNonlinearlyDetermined_iff, epsMin_eq_linearThreshold_at_zero hf hf_pos hu hδ] at hnlin
  exact lt_irrefl _ hnlin

/-- Concrete joint non-vacuity and Erratum 1 disproof witness for `f(v) = v^2 / 2`, `u_+ = 0`,
`u_- = 2` at `\alpha = 0`. -/
theorem nlinLess_counterexample_at_zero_quadratic :
    ContDiff ℝ 2 (fun v : ℝ ↦ v ^ 2 / 2) ∧
      (∀ u : ℝ, 0 < iteratedDeriv 2 (fun v : ℝ ↦ v ^ 2 / 2) u) ∧
      (0 : ℝ) < 2 ∧
      ∀ δ > 0, ¬ IsNonlinearlyDetermined (fun v : ℝ ↦ v ^ 2 / 2) 0 2 0 δ := by
  let f : ℝ → ℝ := fun v ↦ v ^ 2 / 2
  have hf_cd : ContDiff ℝ 2 f := (contDiff_id.pow 2).div_const 2
  have hderiv1 : deriv f = id := by
    ext x
    have hd : HasDerivAt f x x := by
      convert ((hasDerivAt_pow 2 x).div_const (2 : ℝ)) using 1
      ring
    exact hd.deriv
  have hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u := fun u ↦ by
    rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one, hderiv1]
    simp
  exact ⟨hf_cd, hf_pos, by norm_num, nlinLess_counterexample_at_zero hf_cd hf_pos (by norm_num)⟩

/-- Repaired Lemma `\ref{nlinLess}` (`MBCG.tex:998-1003`): for every `0 < \alpha \le 1/2`, the
system is nonlinearly determined for all sufficiently small `\delta > 0`, and
`\delta_\alpha > 0`. -/
theorem nonlinearlyDetermined_small_delta_of_Ioc {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α : ℝ} (hu : uPlus < uMinus)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    (∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, IsNonlinearlyDetermined f uPlus uMinus α δ) ∧
      0 < deltaAlpha f uPlus uMinus α := by
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_pos_pow_delta_le_epsMin_of_le_half hf hf_pos hu hα0.le hα1
  set a : ℝ := -deriv (reactionG f uPlus uMinus) uPlus
  have ha_pos : 0 < a := neg_pos.mpr (deriv_reactionG_uPlus_neg hf hf_pos hu)
  have hsqa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  set δ₀ : ℝ := (C / (4 * Real.sqrt a)) ^ (1 / α)
  have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos (by positivity) _
  have hnlin : ∀ δ ∈ Ioo 0 δ₀, IsNonlinearlyDetermined f uPlus uMinus α δ := by
    intro δ hδ
    rw [isNonlinearlyDetermined_iff]
    have hδ_pow : δ ^ α < δ₀ ^ α := Real.rpow_lt_rpow hδ.1.le hδ.2 hα0
    have hδ₀_pow : δ₀ ^ α = C / (4 * Real.sqrt a) := by
      dsimp only [δ₀]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
    have hδ_lt : 2 * Real.sqrt a * δ ^ α < C := by
      rw [hδ₀_pow] at hδ_pow
      have hm := mul_lt_mul_of_pos_left hδ_pow (by positivity : 0 < 2 * Real.sqrt a)
      have heq : 2 * Real.sqrt a * (C / (4 * Real.sqrt a)) = C / 2 := by
        field_simp [hsqa_pos.ne']; ring
      linarith
    have hlin_eq :
        linearThreshold f uPlus uMinus δ = 2 * Real.sqrt a * δ ^ α * δ ^ (1 / 2 - α) := by
      rw [linearThreshold_def, Real.sqrt_eq_rpow]
      have hadd : δ ^ α * δ ^ (1 / 2 - α) = δ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hδ.1]
        congr 1; ring
      rw [mul_assoc (2 * Real.sqrt a), hadd]
      dsimp only [a]; ring
    have hpow_pos : 0 < δ ^ (1 / 2 - α) := Real.rpow_pos_of_pos hδ.1 _
    have hlt_pow : linearThreshold f uPlus uMinus δ < δ ^ (1 / 2 - α) * C := by
      rw [hlin_eq]
      calc (2 * Real.sqrt a * δ ^ α) * δ ^ (1 / 2 - α)
          < C * δ ^ (1 / 2 - α) := mul_lt_mul_of_pos_right hδ_lt hpow_pos
        _ = δ ^ (1 / 2 - α) * C := mul_comm _ _
    exact hlt_pow.trans_le (hC_bd δ hδ.1)
  refine ⟨⟨δ₀, hδ₀_pos, hnlin⟩, ?_⟩
  obtain ⟨d_hi, hd_hi_pos, hd_hi⟩ := exists_linearlyDetermined_large_delta hf hf_pos hu hα0.le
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

end ErratumNlinLess

section MonotoneDeltaAndZeroLimit

private lemma tendsto_negPhaseSlope_div_sub_uPlus_of_tendsto {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u)
    {uPlus uMinus α δ ε c : ℝ} (hu : uPlus < uMinus) (hδ : 0 < δ) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v)
    (htend : Tendsto (fun ζ ↦ deriv v ζ / (v ζ - uPlus)) atTop (𝓝 c)) :
    Tendsto (fun x ↦ negPhaseSlope v x / (x - uPlus)) (𝓝[>] uPlus) (𝓝 (-c)) := by
  have hanti := wave_strictAnti hf hf_pos hu hδ hv
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (Metric.ball_mem_nhds _ hη))
  refine ⟨v M - uPlus, sub_pos.mpr (wave_mem_Ioo hf hf_pos hu hδ hv M).1, fun x hx hdist ↦ ?_⟩
  have hx_mem : x ∈ Ioo uPlus uMinus := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx)] at hdist
    exact ⟨hx, (wave_mem_Ioo hf hf_pos hu hδ hv M).2.trans' (by linarith)⟩
  obtain ⟨ζ, rfl⟩ := (wave_range_eq_Ioo hf hf_pos hu hδ hv).symm ▸ hx_mem
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx)] at hdist
  have hζ_ge : M ≤ ζ := (hanti.lt_iff_gt.mp (by linarith)).le
  rw [negPhaseSlope_apply, wavePhaseProfile_eq_deriv hf hf_pos hu hδ hv, neg_div]
  simpa [Real.dist_eq, abs_neg, show -(deriv v ζ / (v ζ - uPlus)) - -c =
    -(deriv v ζ / (v ζ - uPlus) - c) by ring] using hM ζ hζ_ge

/-- Theorem `\ref{theoMondelta}` (`MBCG.tex:1007-1054`): for fixed `0 \le \alpha \le 1/2`, the
function `\delta \mapsto \epsilon_{\min}(\alpha, \delta)` is strictly increasing on
`(0, \infty)`. -/
theorem epsMin_strictMono_delta_of_le_half {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α : ℝ} (hu : uPlus < uMinus)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    StrictMonoOn (fun δ ↦ epsMin f uPlus uMinus α δ) (Ioi 0) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hδ_lt
  change 0 < δ₁ at hδ₁
  change 0 < δ₂ at hδ₂
  set ε₁ : ℝ := epsMin f uPlus uMinus α δ₁
  set ε₂ : ℝ := epsMin f uPlus uMinus α δ₂
  have hε₁_pos : 0 < ε₁ := epsMin_pos hf hf_pos hu hα0 hδ₁
  have hε₂_pos : 0 < ε₂ := epsMin_pos hf hf_pos hu hα0 hδ₂
  by_contra hnot
  have hε₂_le : ε₂ ≤ ε₁ := not_lt.mp hnot
  obtain ⟨v₁, hv₁⟩ := isMonotoneTravellingWave_iff.mp
    (exists_monotoneTW_at_epsMin hf hf_pos hu hα0 hδ₁)
  obtain ⟨v₂, hv₂⟩ := isMonotoneTravellingWave_iff.mp
    ((isMonotoneTravellingWave_iff_epsMin_le hf hf_pos hu hα0 hδ₂ hε₁_pos.le).mpr hε₂_le)
  set F₁ : ℝ → ℝ := negPhaseSlope v₁
  set F₂ : ℝ → ℝ := negPhaseSlope v₂
  have hlin₂_le : linearThreshold f uPlus uMinus δ₂ ≤ ε₁ :=
    (epsMin_ge_linearThreshold hf hf_pos hu hα0 hδ₂).trans hε₂_le
  have hside₁ := approachesSide_at_epsMin hf hf_pos hu hα0 hδ₁ hv₁
  have hslope₁ : Tendsto (fun x ↦ F₁ x / (x - uPlus)) (𝓝[>] uPlus)
      (𝓝 (-chiMinus f uPlus uMinus δ₁ ε₁)) :=
    tendsto_negPhaseSlope_div_sub_uPlus_of_tendsto hf hf_pos hu hδ₁ hv₁
      (approachesSideDirection_iff.mp hside₁)
  have hslope₂ : ∃ L₂ < -chiMinus f uPlus uMinus δ₁ ε₁,
      Tendsto (fun x ↦ F₂ x / (x - uPlus)) (𝓝[>] uPlus) (𝓝 L₂) := by
    have hχ_mono := chiMinus_strictMono_delta hf hf_pos hu hδ₁ hδ_lt hlin₂_le
    rcases eq_or_lt_of_le hε₂_le with heq | hlt
    · have hv₂' : IsMonotoneTravellingWaveSol f uPlus uMinus α δ₂ ε₂ v₂ := by rwa [heq]
      have hside₂ := approachesSide_at_epsMin hf hf_pos hu hα0 hδ₂ hv₂'
      have hside₂' : ApproachesSideDirection f uPlus uMinus δ₂ ε₁ v₂ := by rwa [← heq]
      refine ⟨-chiMinus f uPlus uMinus δ₂ ε₁, by linarith,
        tendsto_negPhaseSlope_div_sub_uPlus_of_tendsto hf hf_pos hu hδ₂ hv₂
          (approachesSideDirection_iff.mp hside₂')⟩
    · have hmain₂ := approachesMain_of_gt_epsMin hf hf_pos hu hα0 hδ₂ hlt hv₂
      have hχ_le := chiMinus_le_chiPlus f uPlus uMinus δ₂ ε₁
      refine ⟨-chiPlus f uPlus uMinus δ₂ ε₁, by linarith,
        tendsto_negPhaseSlope_div_sub_uPlus_of_tendsto hf hf_pos hu hδ₂ hv₂
          (approachesMainDirection_iff.mp hmain₂)⟩
  obtain ⟨L₂, hL₂_lt, hslope₂_lim⟩ := hslope₂
  set L_mid : ℝ := (L₂ + (-chiMinus f uPlus uMinus δ₁ ε₁)) / 2
  have hev_lt : ∀ᶠ x in 𝓝[>] uPlus, F₂ x < F₁ x := by
    have hL₂_mid : L₂ < L_mid := by dsimp only [L_mid]; linarith
    have hL₁_mid : L_mid < -chiMinus f uPlus uMinus δ₁ ε₁ := by dsimp only [L_mid]; linarith
    have h1 := hslope₂_lim.eventually (Iio_mem_nhds hL₂_mid)
    have h2 := hslope₁.eventually (Ioi_mem_nhds hL₁_mid)
    filter_upwards [self_mem_nhdsWithin, h1, h2] with x hx h1x h2x
    have hdx : 0 < x - uPlus := sub_pos.mpr hx
    have hlt_q : F₂ x / (x - uPlus) < F₁ x / (x - uPlus) := h1x.trans h2x
    exact (div_lt_div_iff_of_pos_right hdx).mp hlt_q
  obtain ⟨x_cut, hx_cut_gt, hx_cut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev_lt
  let T : Set ℝ := {x ∈ Ioo uPlus uMinus | F₁ x ≤ F₂ x}
  have hT_bdd : BddBelow T := ⟨uPlus, fun _ hx ↦ hx.1.1.le⟩
  have hF₁_cont : ∀ x ∈ Ioo uPlus uMinus, ContinuousAt F₁ x := fun x hx ↦
    (hasDerivAt_negPhaseSlope hf hf_pos hu hδ₁ hv₁ hx).continuousAt
  have hF₂_cont : ∀ x ∈ Ioo uPlus uMinus, ContinuousAt F₂ x := fun x hx ↦
    (hasDerivAt_negPhaseSlope hf hf_pos hu hδ₂ hv₂ hx).continuousAt
  let E : ℝ → ℝ := fun x ↦ δ₂ * (F₂ x ^ 2 / 2) - δ₁ * (F₁ x ^ 2 / 2)
  have hutilde_ex : ∃ uTilde ∈ Ioc uPlus uMinus,
      (∀ x ∈ Ioo uPlus uTilde, F₂ x < F₁ x) ∧
      ∃ L_right ≥ 0, Tendsto E (𝓝[<] uTilde) (𝓝 L_right) := by
    by_cases hT : T.Nonempty
    · set uTilde : ℝ := sInf T
      have ⟨t₀, ht₀⟩ := hT
      have hx_cut_le : ∀ t ∈ T, min x_cut uMinus ≤ t := fun t ht ↦ by
        by_contra hlt
        exact (hx_cut ⟨ht.1.1, (not_le.mp hlt).trans_le (min_le_left _ _)⟩).not_ge ht.2
      have huT_ge : min x_cut uMinus ≤ uTilde := le_csInf hT hx_cut_le
      have huT_le : uTilde ≤ t₀ := csInf_le hT_bdd ht₀
      have huT_mem : uTilde ∈ Ioo uPlus uMinus :=
        ⟨(lt_min hx_cut_gt hu).trans_le huT_ge, huT_le.trans_lt ht₀.1.2⟩
      have hlt_on : ∀ x ∈ Ioo uPlus uTilde, F₂ x < F₁ x := fun x hx ↦ by
        by_contra hle
        exact hx.2.not_ge (csInf_le hT_bdd ⟨⟨hx.1, hx.2.trans huT_mem.2⟩, not_lt.mp hle⟩)
      have hF_le : F₂ uTilde ≤ F₁ uTilde := by
        have hdiff_lim :
            Tendsto (fun x ↦ F₁ x - F₂ x) (𝓝[<] uTilde) (𝓝 (F₁ uTilde - F₂ uTilde)) :=
          ((hF₁_cont uTilde huT_mem).sub (hF₂_cont uTilde huT_mem)).tendsto.mono_left
            nhdsWithin_le_nhds
        have hpos_ev : ∀ᶠ x in 𝓝[<] uTilde, 0 ≤ F₁ x - F₂ x :=
          eventually_nhdsWithin_iff.mpr <|
            eventually_of_mem (Ioi_mem_nhds huT_mem.1) fun x hx hlt ↦
              sub_nonneg.mpr (hlt_on x ⟨hx, hlt⟩).le
        exact sub_nonneg.mp (ge_of_tendsto hdiff_lim hpos_ev)
      have hF_ge : F₁ uTilde ≤ F₂ uTilde := by
        by_contra hgt
        have hgt' : 0 < F₁ uTilde - F₂ uTilde := sub_pos.mpr (not_le.mp hgt)
        have hnhds := ((hF₁_cont uTilde huT_mem).sub (hF₂_cont uTilde huT_mem)).tendsto.eventually
          (Ioi_mem_nhds hgt')
        obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
        have hur : uTilde + r ≤ uTilde := by
          refine le_csInf hT fun t ht ↦ ?_
          by_contra hlt_r
          have h1 : uTilde ≤ t := csInf_le hT_bdd ht
          have h2 : t < uTilde + r := not_le.mp hlt_r
          have hd : dist t uTilde < r := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
          have hpos_t : 0 < F₁ t - F₂ t := hball hd
          linarith [ht.2]
        linarith
      have hF_eq : F₁ uTilde = F₂ uTilde := le_antisymm hF_ge hF_le
      have hE_cont : ContinuousAt E uTilde :=
        (continuousAt_const.mul (((hF₂_cont uTilde huT_mem).pow 2).div_const 2)).sub
          (continuousAt_const.mul (((hF₁_cont uTilde huT_mem).pow 2).div_const 2))
      have hE_val : E uTilde = ((δ₂ - δ₁) / 2) * F₂ uTilde ^ 2 := by
        dsimp only [E]; rw [hF_eq]; ring
      refine ⟨uTilde, ⟨huT_mem.1, huT_mem.2.le⟩, hlt_on, E uTilde, ?_,
        hE_cont.tendsto.mono_left nhdsWithin_le_nhds⟩
      rw [hE_val]
      exact mul_nonneg (by linarith) (sq_nonneg _)
    · have hlt_on : ∀ x ∈ Ioo uPlus uMinus, F₂ x < F₁ x := fun x hx ↦ by
        by_contra hle
        exact hT ⟨x, hx, not_lt.mp hle⟩
      have hF₁_lim := tendsto_negPhaseSlope_uMinus hf hf_pos hu hα0 hδ₁ hε₁_pos.le hv₁
      have hF₂_lim := tendsto_negPhaseSlope_uMinus hf hf_pos hu hα0 hδ₂ hε₁_pos.le hv₂
      have hE_lim : Tendsto E (𝓝[<] uMinus) (𝓝 0) := by
        have h1 := (tendsto_const_nhds (x := δ₂)).mul ((hF₂_lim.pow 2).div_const 2)
        have h2 := (tendsto_const_nhds (x := δ₁)).mul ((hF₁_lim.pow 2).div_const 2)
        simpa only [zero_pow two_ne_zero, zero_div, mul_zero, sub_zero] using h1.sub h2
      exact ⟨uMinus, ⟨hu, le_rfl⟩, hlt_on, 0, le_rfl, hE_lim⟩
  obtain ⟨uTilde, huT_ioc, hF_lt, L_right, hL_right_nn, hE_right⟩ := hutilde_ex
  let D : ℝ → ℝ := fun x ↦ ε₁ * (rosenauFlux α (F₂ x) - rosenauFlux α (F₁ x))
  have hE_deriv : ∀ x ∈ Ioo uPlus uTilde, HasDerivAt E (D x) x := fun x hx ↦ by
    have hx_oo : x ∈ Ioo uPlus uMinus := ⟨hx.1, hx.2.trans_le huT_ioc.2⟩
    have hd₁ : HasDerivAt (fun t ↦ δ₁ * (F₁ t ^ 2 / 2))
        (ε₁ * rosenauFlux α (F₁ x) + reactionG f uPlus uMinus x) x := by
      refine ((hasDerivAt_half_sq_negPhaseSlope hf hf_pos hu hδ₁ hv₁ hx_oo).const_mul
        δ₁).congr_deriv ?_
      dsimp only [F₁, ε₁]; field_simp [hδ₁.ne']
    have hd₂ : HasDerivAt (fun t ↦ δ₂ * (F₂ t ^ 2 / 2))
        (ε₁ * rosenauFlux α (F₂ x) + reactionG f uPlus uMinus x) x := by
      refine ((hasDerivAt_half_sq_negPhaseSlope hf hf_pos hu hδ₂ hv₂ hx_oo).const_mul
        δ₂).congr_deriv ?_
      dsimp only [F₂, ε₁]; field_simp [hδ₂.ne']
    refine (hd₂.sub hd₁).congr_deriv ?_
    dsimp only [D]; ring
  have hD_neg : ∀ x ∈ Ioo uPlus uTilde, D x < 0 := fun x hx ↦ by
    have hflux_lt : rosenauFlux α (F₂ x) < rosenauFlux α (F₁ x) :=
      strictMono_rosenauFlux hα1 (hF_lt x hx)
    exact mul_neg_of_pos_of_neg hε₁_pos (sub_neg.mpr hflux_lt)
  have hE_anti : AntitoneOn E (Ioo uPlus uTilde) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo uPlus uTilde) ?_ ?_ ?_
    · exact fun x hx ↦ (hE_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hE_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hE_deriv x hx).deriv]
      exact (hD_neg x hx).le
  set c₁ : ℝ := (2 * uPlus + uTilde) / 3
  set c₂ : ℝ := (uPlus + 2 * uTilde) / 3
  have hc₁_gt : uPlus < c₁ := by dsimp only [c₁]; linarith [huT_ioc.1]
  have hc₁₂ : c₁ < c₂ := by dsimp only [c₁, c₂]; linarith [huT_ioc.1]
  have hc₂_lt : c₂ < uTilde := by dsimp only [c₂]; linarith [huT_ioc.1]
  have hc₁_mem : c₁ ∈ Ioo uPlus uTilde := ⟨hc₁_gt, hc₁₂.trans hc₂_lt⟩
  have hc₂_mem : c₂ ∈ Ioo uPlus uTilde := ⟨hc₁_gt.trans hc₁₂, hc₂_lt⟩
  have hEc₁_le : E c₁ ≤ 0 := by
    have hE_left : Tendsto E (𝓝[>] uPlus) (𝓝 0) := by
      have hF₁_lim := tendsto_negPhaseSlope_uPlus hf hf_pos hu hα0 hδ₁ hε₁_pos.le hv₁
      have hF₂_lim := tendsto_negPhaseSlope_uPlus hf hf_pos hu hα0 hδ₂ hε₁_pos.le hv₂
      have h1 := (tendsto_const_nhds (x := δ₂)).mul ((hF₂_lim.pow 2).div_const 2)
      have h2 := (tendsto_const_nhds (x := δ₁)).mul ((hF₁_lim.pow 2).div_const 2)
      simpa only [zero_pow two_ne_zero, zero_div, mul_zero, sub_zero] using h1.sub h2
    have hev : ∀ᶠ a in 𝓝[>] uPlus, E c₁ ≤ E a :=
      eventually_nhdsWithin_iff.mpr <| eventually_of_mem (Iio_mem_nhds hc₁_gt) fun a ha hgt ↦
        hE_anti ⟨hgt, ha.trans (hc₁₂.trans hc₂_lt)⟩ hc₁_mem ha.le
    exact ge_of_tendsto hE_left hev
  have hEc₂_ge : L_right ≤ E c₂ := by
    have hev : ∀ᶠ b in 𝓝[<] uTilde, E b ≤ E c₂ :=
      eventually_nhdsWithin_iff.mpr <| eventually_of_mem (Ioi_mem_nhds hc₂_lt) fun b hb hlt ↦
        hE_anti hc₂_mem ⟨hc₁_gt.trans (hc₁₂.trans hb), hlt⟩ hb.le
    exact le_of_tendsto hE_right hev
  have hsub_c : Icc c₁ c₂ ⊆ Ioo uPlus uTilde := fun x hx ↦
    ⟨hc₁_gt.trans_le hx.1, hx.2.trans_lt hc₂_lt⟩
  have hE_cont_c : ContinuousOn E (Icc c₁ c₂) := fun x hx ↦
    (hE_deriv x (hsub_c hx)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope E D hc₁₂ hE_cont_c fun x hx ↦
    hE_deriv x (hsub_c ⟨hx.1.le, hx.2.le⟩)
  have hD_ξ : D ξ < 0 := hD_neg ξ (hsub_c ⟨hξ.1.le, hξ.2.le⟩)
  have hEc_lt : E c₂ < E c₁ := by
    have hmul := congrArg (fun t ↦ t * (c₂ - c₁)) hξ_eq.symm
    rw [div_mul_cancel₀ _ (sub_pos.mpr hc₁₂).ne'] at hmul
    nlinarith [sub_pos.mpr hc₁₂]
  linarith

/-- Lemma `\ref{del00}` (`MBCG.tex:1059-1066`): for `0 \le \alpha < 1/2`,
`\lim_{\delta \to 0^+} \epsilon_{\min}(\alpha, \delta) = 0`. -/
theorem tendsto_epsMin_zero_of_lt_half {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α : ℝ} (hu : uPlus < uMinus)
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    Tendsto (fun δ ↦ epsMin f uPlus uMinus α δ) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro r hr
  obtain ⟨δ₀, hδ₀_pos, hsm⟩ := smdelta_case1 hf hf_pos hu hα0 (Or.inl ⟨hα1, half_pos hr⟩)
  refine ⟨δ₀, hδ₀_pos, fun δ hδ_pos hδ_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (mem_Ioi.mp hδ_pos)] at hδ_dist
  have hδ_mem : δ ∈ Ioo 0 δ₀ := ⟨mem_Ioi.mp hδ_pos, hδ_dist⟩
  have hle : epsMin f uPlus uMinus α δ ≤ r / 2 :=
    (isMonotoneTravellingWave_iff_epsMin_le hf hf_pos hu hα0 hδ_mem.1 (half_pos hr).le).mp
      (hsm δ hδ_mem).1
  have hpos := epsMin_pos hf hf_pos hu hα0 hδ_mem.1
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  linarith

end MonotoneDeltaAndZeroLimit

end Papers.arxiv_2408_14631

end
