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

public import Papers.arxiv_2408_14631.HalfAlphaLimit
public import Papers.arxiv_2408_14631.LargeAlpha

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Flux Regimes, Conjecture Scaling, Appendix A (Hadeler-Rothe), and Appendix C (`\tilde{\epsilon}`)

Completes the remaining results of `MBCG.tex`:

- Flux saturation regimes (`MBCG.tex:166-173`): `rosenauFlux_tendsto_atTop_of_lt_half`,
  `rosenauFlux_tendsto_half`, `rosenauFlux_tendsto_zero_of_half_lt`.
- Scaling necessity and `\alpha = 1/2` boundary discontinuity (`MBCG.tex:1474-1493, 1600-1613`):
  `delta_le_of_monotoneTW_of_lt_half`, `inf_epsMin_ge_sideApproxMaxIntegral_of_half_le`,
  `boundary_discontinuity_quadratic`.
- Appendix `\ref{HR}` (`MBCG.tex:1540-1592`): `phaseProfile_hadelerRothe_lower_bound`,
  `hadelerRothe_approx_exact_general`, `hadelerRothe_approx_quadratic`.
- Appendix `\ref{epst}` (`MBCG.tex:1711-1755`) & Erratum 3: `ampMaxA_strictAnti`,
  `muBound_strictMono`, `muBound_le_epsTilde`, `muBound_quadratic_one`, `deltaAlpha_ge_repaired`,
  `deltaAlpha_lower_bound_counterexample`.
- Joint non-vacuity witness (`quadratic_flux_joint_nonvacuity`).

## Main declarations

- `rosenauFlux_tendsto_atTop_of_lt_half`, `rosenauFlux_tendsto_half`,
  `rosenauFlux_tendsto_zero_of_half_lt`
- `delta_le_of_monotoneTW_of_lt_half`, `inf_epsMin_ge_sideApproxMaxIntegral_of_half_le`,
  `boundary_discontinuity_quadratic`
- `phaseProfile_hadelerRothe_lower_bound`, `hadelerRothe_approx_exact_general`,
  `hadelerRothe_approx_quadratic`
- `ampMaxA_strictAnti`, `muBound_strictMono`, `muBound_le_epsTilde`, `muBound_quadratic_one`,
  `deltaAlpha_ge_repaired`, `deltaAlpha_lower_bound_counterexample`
- `quadratic_flux_joint_nonvacuity`

## Source correspondence

- `MBCG.tex`:
  - Introduction (`MBCG.tex:166-173`): `rosenauFlux_tendsto_*`.
  - Remarks & Conjecture (`MBCG.tex:1474-1493`): `delta_le_of_monotoneTW_of_lt_half`,
    `inf_epsMin_ge_sideApproxMaxIntegral_of_half_le`, `boundary_discontinuity_quadratic`.
  - Appendix `\ref{HR}` (`MBCG.tex:1540-1592`): `phaseProfile_hadelerRothe_lower_bound`,
    `hadelerRothe_approx_exact_general`, `hadelerRothe_approx_quadratic`.
  - Appendix `\ref{epst}` (`MBCG.tex:1711-1755`): `ampMaxA_strictAnti`, `muBound_strictMono`,
    `muBound_le_epsTilde`, `muBound_quadratic_one`, `deltaAlpha_ge_repaired`,
    `deltaAlpha_lower_bound_counterexample`.

## Formalization Notes

- Erratum 3 (`MBCG.tex:1754`): Appendix `\ref{epst}` states `\delta_\alpha \ge \mu(\alpha)^2 / 4`,
  omitting the factor `-g'(u_+)` from `\epsilon_0(\delta) = 2\sqrt{\delta}\sqrt{-g'(u_+)}`.
  The repaired bound `\delta_\alpha \ge \mu(\alpha)^2 / (4(-g'(u_+)))` is proved in
  `deltaAlpha_ge_repaired`, and the unscaled claim is disproved for `f(v) = 12 v^2`, `u_+ = 0`,
  `u_- = 2`, `\alpha = 1` in `deltaAlpha_lower_bound_counterexample`.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2408_14631

/-! ### 1. Flux Saturation Regimes -/

section FluxRegimes

/-- Introduction (`MBCG.tex:166-171`): for `0 \le \alpha < 1/2`, `s / (1 + s^2)^\alpha \to +\infty`
as `s \to +\infty`. -/
theorem rosenauFlux_tendsto_atTop_of_lt_half {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    Tendsto (rosenauFlux α) atTop atTop := by
  have hexp : 0 < 1 - 2 * α := by linarith
  have hpow : Tendsto (fun s : ℝ ↦ (2 : ℝ) ^ (-α) * s ^ (1 - 2 * α)) atTop atTop :=
    (tendsto_rpow_atTop hexp).const_mul_atTop (Real.rpow_pos_of_pos zero_lt_two (-α))
  refine tendsto_atTop_mono' atTop ?_ hpow
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have hs_pos : 0 < s := by linarith
  have h1 : 1 + s ^ 2 ≤ 2 * s ^ 2 := by nlinarith
  have h2 : (1 + s ^ 2) ^ α ≤ (2 * s ^ 2) ^ α := Real.rpow_le_rpow (by positivity) h1 hα0
  have h2' : (2 * s ^ 2) ^ α = (2 : ℝ) ^ α * s ^ (2 * α) := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg s), ← Real.rpow_natCast s 2,
      ← Real.rpow_mul hs_pos.le]
    ring_nf
  have hden_pos : 0 < (2 : ℝ) ^ α * s ^ (2 * α) := by positivity
  rw [rosenauFlux_apply]
  have hdiv : s / ((2 : ℝ) ^ α * s ^ (2 * α)) ≤ s / (1 + s ^ 2) ^ α :=
    div_le_div_of_nonneg_left hs_pos.le (Real.rpow_pos_of_pos (by positivity) α) (h2'.symm ▸ h2)
  have heq : s / ((2 : ℝ) ^ α * s ^ (2 * α)) = (2 : ℝ) ^ (-α) * s ^ (1 - 2 * α) := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_sub hs_pos, Real.rpow_one]
    ring
  linarith

/-- Introduction (`MBCG.tex:172-173`): at `\alpha = 1/2`, `s / \sqrt{1 + s^2} \to 1` as
`s \to +\infty`. -/
theorem rosenauFlux_tendsto_half : Tendsto (rosenauFlux (1 / 2)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun s : ℝ ↦ 1 / s ^ 2 + 1) atTop (𝓝 1) := by
    have h0 : Tendsto (fun s : ℝ ↦ 1 / s ^ 2) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_pow_atTop (n := 2) two_ne_zero))
    simpa using h0.add tendsto_const_nhds
  have hlim : Tendsto (fun s : ℝ ↦ 1 / Real.sqrt (1 / s ^ 2 + 1)) atTop (𝓝 1) := by
    have hrt := (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))).tendsto.comp hinv
    simpa [Function.comp_def] using hrt.inv₀ (by norm_num : Real.sqrt 1 ≠ 0)
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun s hs ↦ ?_⟩)
  have hs_pos : 0 < s := by linarith
  have hpos : 0 < 1 / s ^ 2 + 1 := by positivity
  have hfac : 1 + s ^ 2 = s ^ 2 * (1 / s ^ 2 + 1) := by field_simp [hs_pos.ne']
  rw [rosenauFlux_apply, ← Real.sqrt_eq_rpow, hfac, Real.sqrt_mul (sq_nonneg s),
    Real.sqrt_sq hs_pos.le]
  field_simp [hs_pos.ne', (Real.sqrt_pos.mpr hpos).ne']

/-- Introduction (`MBCG.tex:171-172`): for `\alpha > 1/2`, `s / (1 + s^2)^\alpha \to 0` as
`s \to +\infty`. -/
theorem rosenauFlux_tendsto_zero_of_half_lt {α : ℝ} (hα : 1 / 2 < α) :
    Tendsto (rosenauFlux α) atTop (𝓝 0) := by
  have hexp : 0 < 2 * α - 1 := by linarith
  have hup : Tendsto (fun s : ℝ ↦ s ^ (-(2 * α - 1))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact (rosenauFlux_pos (by linarith : 0 < s)).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs_pos : 0 < s := by linarith
    have h1 : s ^ 2 ≤ 1 + s ^ 2 := by linarith
    have h2 : (s ^ 2) ^ α ≤ (1 + s ^ 2) ^ α := Real.rpow_le_rpow (sq_nonneg s) h1 (by linarith)
    have h2' : (s ^ 2) ^ α = s ^ (2 * α) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]; ring_nf
    rw [rosenauFlux_apply]
    have hdiv : s / (1 + s ^ 2) ^ α ≤ s / s ^ (2 * α) :=
      div_le_div_of_nonneg_left hs_pos.le (Real.rpow_pos_of_pos hs_pos _) (h2'.symm ▸ h2)
    have heq : s / s ^ (2 * α) = s ^ (-(2 * α - 1)) := by
      have heq1 : -(2 * α - 1) = 1 - 2 * α := by ring
      rw [heq1, Real.rpow_sub hs_pos, Real.rpow_one]
    linarith

end FluxRegimes

/-! ### 2. Scaling Threshold and `\alpha = 1/2` Boundary Discontinuity -/

section ScalingAndBoundary

/-- Section 6 (`MBCG.tex:1483-1493`): whenever `0 \le \alpha < 1/2` and a monotone travelling
wave exists for `(\alpha, \delta, \epsilon)`, Lemma `\ref{c0}` enforces the dispersion bound
`\delta \le (\epsilon / C_\alpha)^{1 / (1/2 - \alpha)}`, matching the scaling exponent in
`rosenauKdVCauchyEntropyConjecture`. -/
theorem delta_le_of_monotoneTW_of_lt_half {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hδ : 0 < δ) (hε : 0 < ε)
    (htw : IsMonotoneTravellingWave f uPlus uMinus α δ ε) :
    let Cα : ℝ := (2 ^ (α - 1 / 2) / (uMinus - uPlus)) *
      (∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|) ^ (α + 1 / 2)
    0 < Cα ∧ δ ≤ (ε / Cα) ^ (1 / (1 / 2 - α)) := by
  dsimp only
  set K : ℝ := ∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|
  have hK_pos : 0 < K := integral_abs_reactionG_pos hf hf_pos hu
  set Cα : ℝ := (2 ^ (α - 1 / 2) / (uMinus - uPlus)) * K ^ (α + 1 / 2)
  have h2_pos : (0 : ℝ) < 2 ^ (α - 1 / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have hK_rp : 0 < K ^ (α + 1 / 2) := Real.rpow_pos_of_pos hK_pos _
  have hden : 0 < uMinus - uPlus := sub_pos.mpr hu
  have hC_pos : 0 < Cα := by positivity
  refine ⟨hC_pos, ?_⟩
  have hle_eps := (isMonotoneTravellingWave_iff_epsMin_le hf hf_pos hu hα0 hδ hε.le).mp htw
  have hc0 := epsMin_ge_pow_delta_of_le_half hf hf_pos hu hα0 hα1.le hδ
  have hpow_le : δ ^ (1 / 2 - α) ≤ ε / Cα :=
    (le_div_iff₀ hC_pos).mpr (by linarith)
  have hexp_pos : 0 < 1 / (1 / 2 - α) := div_pos one_pos (by linarith)
  have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hδ.le _) hpow_le hexp_pos.le
  rw [← Real.rpow_mul hδ.le, mul_one_div_cancel (by linarith : 1 / 2 - α ≠ 0),
    Real.rpow_one] at hrp
  exact hrp

/-- Uniform positive lower bound `\epsilon_{\min}(\alpha, \delta) \ge S_* > 0` for all
`\alpha \ge 1/2` and `\delta > 0` (`MBCG.tex:1491-1493`). -/
theorem inf_epsMin_ge_sideApproxMaxIntegral_of_half_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ : ℝ} (hu : uPlus < uMinus)
    (hα : 1 / 2 ≤ α) (hδ : 0 < δ) :
    sideApproxMaxIntegral f uPlus uMinus ≤ epsMin f uPlus uMinus α δ :=
  (epsMin_half_ge_sideApproxMaxIntegral hf hf_pos hu hδ).trans
    (epsMin_mono_alpha hf hf_pos hu (by norm_num) hα hδ)

private lemma quadratic_flux_props :
    let f : ℝ → ℝ := fun v ↦ v ^ 2 / 2
    ContDiff ℝ 2 f ∧ deriv f = id ∧ ∀ u : ℝ, 0 < iteratedDeriv 2 f u := by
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
  exact ⟨hf_cd, hderiv1, hf_pos⟩

/-- Boundary discontinuity at `\alpha = 1/2` (`MBCG.tex:1478-1480, 1600-1613`): for
`f(v) = v^2 / 2`, `u_+ = 0`, `u_- = 2`, the `\delta \to 0^+` limit of `\epsilon_{\min}(1/2, \delta)`
is `3/8`, whereas the `\alpha \to (1/2)^+` limit of `\epsilon_{\min}(\alpha)` is `1/2`. -/
theorem boundary_discontinuity_quadratic :
    Tendsto (fun δ ↦ epsMin (fun v : ℝ ↦ v ^ 2 / 2) 0 2 (1 / 2) δ) (𝓝[>] 0) (𝓝 (3 / 8)) ∧
      Tendsto (fun α ↦ epsMinZeroDisp (fun v : ℝ ↦ v ^ 2 / 2) 0 2 α) (𝓝[>] (1 / 2)) (𝓝 (1 / 2)) ∧
      (3 / 8 : ℝ) ≠ 1 / 2 := by
  let f : ℝ → ℝ := fun v ↦ v ^ 2 / 2
  obtain ⟨hf_cd, -, hf_pos⟩ := quadratic_flux_props
  have hlim_zero : Tendsto (fun α ↦ epsMinZeroDisp f 0 2 α) (𝓝[>] (1 / 2)) (𝓝 (1 / 2)) := by
    have hH := tendsto_hadelerRotheH_half_right (1 / 2)
    refine hH.congr' (eventually_of_mem self_mem_nhdsWithin fun α (hα : 1 / 2 < α) ↦ ?_)
    dsimp only
    rw [epsMinZeroDisp_eq_hadelerRotheH hf_cd hf_pos (by norm_num) hα, maxNegG_burgers_zero_two]
  exact ⟨tendsto_epsMin_half_quadratic, hlim_zero, by norm_num⟩

end ScalingAndBoundary

/-! ### 3. Appendix A: Hadeler-Rothe Approximation -/

section HadelerRotheAppendix

/-- Appendix `\ref{HR}` (`MBCG.tex:1545-1551`): along any monotone travelling wave `v`, every
interior point `x \in (u_+, u_-)` satisfies the Hadeler-Rothe functional identity
`(\delta F'(x) - g(x) / F(x)) (1 + F(x)^2)^\alpha = \epsilon`. -/
theorem phaseProfile_hadelerRothe_lower_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) {v : ℝ → ℝ} (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v)
    {x : ℝ} (hx : x ∈ Ioo uPlus uMinus) :
    (δ * deriv (negPhaseSlope v) x - reactionG f uPlus uMinus x / negPhaseSlope v x) *
      (1 + negPhaseSlope v x ^ 2) ^ α = ε := by
  have hF_pos : 0 < negPhaseSlope v x := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv hx
  have hd := (hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv hx).deriv
  have hpow_pos : 0 < (1 + negPhaseSlope v x ^ 2) ^ α := Real.rpow_pos_of_pos (by positivity) α
  rw [hd, rosenauFlux_apply]
  field_simp [hδ.ne', hF_pos.ne', hpow_pos.ne']
  ring

private lemma sSup_hadelerRothe_image_eq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α A : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hA : 0 < A) :
    sSup ((fun v ↦ (1 / A) * (1 + A ^ 2 * reactionG f uPlus uMinus v ^ 2) ^ α) ''
        Icc uPlus uMinus) =
      (1 / A) * (1 + (A * maxNegG f uPlus uMinus) ^ 2) ^ α := by
  set S : ℝ := maxNegG f uPlus uMinus
  obtain ⟨uBar, ⟨huBar_mem, -, -, -, hmin, hS_eq⟩, -⟩ :=
    exists_unique_minimizer_reactionG hf hf_pos hu
  have hmem : (1 / A) * (1 + (A * S) ^ 2) ^ α ∈
      (fun v ↦ (1 / A) * (1 + A ^ 2 * reactionG f uPlus uMinus v ^ 2) ^ α) ''
        Icc uPlus uMinus := by
    refine ⟨uBar, ⟨huBar_mem.1.le, huBar_mem.2.le⟩, ?_⟩
    dsimp only
    rw [show reactionG f uPlus uMinus uBar = -S by linarith [hS_eq]]
    ring_nf
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, hmem⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    have hg_le_zero : reactionG f uPlus uMinus v ≤ 0 := by
      rcases eq_or_lt_of_le hv.1 with rfl | hv1
      · rw [reactionG_uPlus hu.ne]
      · rcases eq_or_lt_of_le hv.2 with rfl | hv2
        · rw [reactionG_uMinus]
        · exact (reactionG_neg_on_Ioo hf hf_pos hu ⟨hv1, hv2⟩).le
    have hg_ge_S : -S ≤ reactionG f uPlus uMinus v := by linarith [hmin v hv, hS_eq]
    have hsq : reactionG f uPlus uMinus v ^ 2 ≤ S ^ 2 := by
      have h1 : 0 ≤ -reactionG f uPlus uMinus v := by linarith
      have h2 : -reactionG f uPlus uMinus v ≤ S := by linarith
      calc reactionG f uPlus uMinus v ^ 2
          = (-reactionG f uPlus uMinus v) ^ 2 := by ring
        _ ≤ S ^ 2 := pow_le_pow_left₀ h1 h2 2
    have hbase : 1 + A ^ 2 * reactionG f uPlus uMinus v ^ 2 ≤ 1 + (A * S) ^ 2 := by
      nlinarith [sq_nonneg A]
    have hrpow : (1 + A ^ 2 * reactionG f uPlus uMinus v ^ 2) ^ α ≤ (1 + (A * S) ^ 2) ^ α :=
      Real.rpow_le_rpow (by positivity) hbase hα
    exact mul_le_mul_of_nonneg_left hrpow (one_div_nonneg.mpr hA.le)
  · refine le_csSup ⟨(1 / A) * (1 + (A * S) ^ 2) ^ α, ?_⟩ hmem
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    have hg_le_zero : reactionG f uPlus uMinus v ≤ 0 := by
      rcases eq_or_lt_of_le hv.1 with rfl | hv1
      · rw [reactionG_uPlus hu.ne]
      · rcases eq_or_lt_of_le hv.2 with rfl | hv2
        · rw [reactionG_uMinus]
        · exact (reactionG_neg_on_Ioo hf hf_pos hu ⟨hv1, hv2⟩).le
    have hg_ge_S : -S ≤ reactionG f uPlus uMinus v := by linarith [hmin v hv, hS_eq]
    have hsq : reactionG f uPlus uMinus v ^ 2 ≤ S ^ 2 := by
      have h1 : 0 ≤ -reactionG f uPlus uMinus v := by linarith
      have h2 : -reactionG f uPlus uMinus v ≤ S := by linarith
      calc reactionG f uPlus uMinus v ^ 2
          = (-reactionG f uPlus uMinus v) ^ 2 := by ring
        _ ≤ S ^ 2 := pow_le_pow_left₀ h1 h2 2
    have hbase : 1 + A ^ 2 * reactionG f uPlus uMinus v ^ 2 ≤ 1 + (A * S) ^ 2 := by
      nlinarith [sq_nonneg A]
    have hrpow : (1 + A ^ 2 * reactionG f uPlus uMinus v ^ 2) ^ α ≤ (1 + (A * S) ^ 2) ^ α :=
      Real.rpow_le_rpow (by positivity) hbase hα
    exact mul_le_mul_of_nonneg_left hrpow (one_div_nonneg.mpr hA.le)

/-- Appendix `\ref{HR}` (`MBCG.tex:1566-1592`, general `f`): for `\alpha > 1/2`, the
Hadeler-Rothe inf-sup functional equals `hadelerRotheH (maxNegG f uPlus uMinus) \alpha` and
`epsMinZeroDisp f uPlus uMinus \alpha`. -/
theorem hadelerRothe_approx_exact_general {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α : ℝ} (hu : uPlus < uMinus)
    (hα : 1 / 2 < α) :
    sInf ((fun A : ℝ ↦ sSup ((fun v ↦
        (1 / A) * (1 + A ^ 2 * reactionG f uPlus uMinus v ^ 2) ^ α) '' Icc uPlus uMinus)) ''
      Ioi 0) = hadelerRotheH (maxNegG f uPlus uMinus) α ∧
    hadelerRotheH (maxNegG f uPlus uMinus) α = epsMinZeroDisp f uPlus uMinus α := by
  set S : ℝ := maxNegG f uPlus uMinus
  have hS_pos : 0 < S := maxNegG_pos hf hf_pos hu
  have h2am1_pos : 0 < 2 * α - 1 := by linarith
  set A₀ : ℝ := 1 / (S * Real.sqrt (2 * α - 1))
  have hA₀_pos : 0 < A₀ := div_pos one_pos (mul_pos hS_pos (Real.sqrt_pos.mpr h2am1_pos))
  have h_eval : ∀ A > 0, (1 / A) * (1 + (A * S) ^ 2) ^ α = S / rosenauFlux α (A * S) := by
    intro A hA
    rw [rosenauFlux_apply]
    field_simp [hA.ne', hS_pos.ne']
  have h_lb : ∀ A > 0, hadelerRotheH S α ≤ (1 / A) * (1 + (A * S) ^ 2) ^ α := by
    intro A hA
    rw [h_eval A hA]
    have hflux_pos : 0 < rosenauFlux α (A * S) := rosenauFlux_pos (mul_pos hA hS_pos)
    have hflux_le : rosenauFlux α (A * S) ≤ ampMaxA α :=
      rosenauFlux_le_ampMaxA hα (mul_pos hA hS_pos).le
    have hdiv_eq : hadelerRotheH S α = S / ampMaxA α := by
      have hm := ampMaxA_mul_hadelerRotheH (S := S) hα
      exact (eq_div_iff (ampMaxA_pos hα).ne').mpr (by linarith)
    rw [hdiv_eq]
    exact div_le_div_of_nonneg_left hS_pos.le hflux_pos hflux_le
  have h_att : (1 / A₀) * (1 + (A₀ * S) ^ 2) ^ α = hadelerRotheH S α := by
    rw [h_eval A₀ hA₀_pos]
    have hAS : A₀ * S = 1 / Real.sqrt (2 * α - 1) := by
      dsimp only [A₀]; field_simp [hS_pos.ne']
    have hm := ampMaxA_mul_hadelerRotheH (S := S) hα
    rw [hAS, rosenauFlux_at_peak hα]
    exact (div_eq_iff (ampMaxA_pos hα).ne').mpr (by linarith)
  have hmem : hadelerRotheH S α ∈
      (fun A : ℝ ↦ sSup ((fun v ↦
          (1 / A) * (1 + A ^ 2 * reactionG f uPlus uMinus v ^ 2) ^ α) '' Icc uPlus uMinus)) ''
        Ioi 0 := by
    refine ⟨A₀, hA₀_pos, ?_⟩
    dsimp only
    rw [sSup_hadelerRothe_image_eq hf hf_pos hu (by linarith) hA₀_pos, h_att]
  refine ⟨le_antisymm (csInf_le ⟨hadelerRotheH S α, ?_⟩ hmem) (le_csInf ⟨_, hmem⟩ ?_),
    (epsMinZeroDisp_eq_hadelerRotheH hf hf_pos hu hα).symm⟩
  · rintro _ ⟨A, hA, rfl⟩
    dsimp only
    rw [sSup_hadelerRothe_image_eq hf hf_pos hu (by linarith) hA]
    exact h_lb A hA
  · rintro _ ⟨A, hA, rfl⟩
    dsimp only
    rw [sSup_hadelerRothe_image_eq hf hf_pos hu (by linarith) hA]
    exact h_lb A hA

/-- Appendix `\ref{HR}` (`MBCG.tex:1573-1592`, quadratic specialization): for `\alpha > 1/2`,
`\inf_{A > 0} (1 + A^2 / 4)^\alpha / A = 2^{-1+\alpha} (\alpha / (2\alpha - 1))^\alpha
\sqrt{2\alpha - 1} = H(\alpha) = \epsilon_{\min}(\alpha)`. -/
theorem hadelerRothe_approx_quadratic {α : ℝ} (hα : 1 / 2 < α) :
    sInf ((fun A : ℝ ↦ (1 + A ^ 2 / 4) ^ α / A) '' Ioi 0) =
      2 ^ (-1 + α) * (α / (2 * α - 1)) ^ α * Real.sqrt (2 * α - 1) ∧
    2 ^ (-1 + α) * (α / (2 * α - 1)) ^ α * Real.sqrt (2 * α - 1) =
      hadelerRotheH (1 / 2) α ∧
    hadelerRotheH (1 / 2) α = epsMinZeroDisp (fun v : ℝ ↦ v ^ 2 / 2) 0 2 α := by
  let f : ℝ → ℝ := fun v ↦ v ^ 2 / 2
  obtain ⟨hf_cd, -, hf_pos⟩ := quadratic_flux_props
  have hgen := hadelerRothe_approx_exact_general hf_cd hf_pos (by norm_num : (0 : ℝ) < 2) hα
  rw [maxNegG_burgers_zero_two] at hgen
  have hcongr : ∀ A ∈ Ioi (0 : ℝ),
      sSup ((fun v ↦ (1 / A) * (1 + A ^ 2 * reactionG f 0 2 v ^ 2) ^ α) '' Icc 0 2) =
        (1 + A ^ 2 / 4) ^ α / A := fun A hA ↦ by
    rw [sSup_hadelerRothe_image_eq hf_cd hf_pos (by norm_num : (0 : ℝ) < 2) (by linarith) hA,
      maxNegG_burgers_zero_two]
    ring_nf
  have himg : ((fun A : ℝ ↦ sSup ((fun v ↦
      (1 / A) * (1 + A ^ 2 * reactionG f 0 2 v ^ 2) ^ α) '' Icc 0 2)) '' Ioi 0) =
      ((fun A : ℝ ↦ (1 + A ^ 2 / 4) ^ α / A) '' Ioi 0) :=
    Set.image_congr hcongr
  have hpow2 : (2 : ℝ) ^ (-1 + α) = 2 ^ α * (1 / 2) := by
    rw [Real.rpow_add zero_lt_two, show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num, mul_comm]
  have hformula : 2 ^ (-1 + α) * (α / (2 * α - 1)) ^ α * Real.sqrt (2 * α - 1) =
      hadelerRotheH (1 / 2) α := by
    rw [hadelerRotheH_def, hpow2]
  exact ⟨by rw [← himg, hgen.1, hformula], hformula, hgen.2⟩

end HadelerRotheAppendix

/-! ### 4. Appendix C: Lower Bounds on `\tilde{\epsilon}` and `\delta_\alpha` -/

section MuBoundAndDeltaAlphaErratum

/-- Appendix `\ref{epst}` (`MBCG.tex:1744`): `A(\alpha)` is strictly decreasing on
`(1/2, \infty)`. -/
theorem ampMaxA_strictAnti : StrictAntiOn ampMaxA (Ioi (1 / 2)) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  change 1 / 2 < α₁ at hα₁
  change 1 / 2 < α₂ at hα₂
  set z₂ : ℝ := 1 / Real.sqrt (2 * α₂ - 1)
  have hz₂_pos : 0 < z₂ := div_pos one_pos (Real.sqrt_pos.mpr (by linarith))
  have hbase_gt1 : 1 < 1 + z₂ ^ 2 := by nlinarith [sq_pos_of_pos hz₂_pos]
  have hpow_lt : (1 + z₂ ^ 2) ^ α₁ < (1 + z₂ ^ 2) ^ α₂ :=
    Real.rpow_lt_rpow_of_exponent_lt hbase_gt1 hlt
  have hflux_lt : rosenauFlux α₂ z₂ < rosenauFlux α₁ z₂ := by
    simp only [rosenauFlux_apply]
    exact div_lt_div_of_pos_left hz₂_pos (Real.rpow_pos_of_pos (by positivity) α₁) hpow_lt
  calc ampMaxA α₂ = rosenauFlux α₂ z₂ := (rosenauFlux_at_peak hα₂).symm
    _ < rosenauFlux α₁ z₂ := hflux_lt
    _ ≤ ampMaxA α₁ := rosenauFlux_le_ampMaxA hα₁ hz₂_pos.le

/-- Appendix `\ref{epst}` (`MBCG.tex:1744-1745`): `\mu(\alpha)` is strictly increasing on
`(1/2, \infty)`. -/
theorem muBound_strictMono {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus : ℝ} (hu : uPlus < uMinus) :
    StrictMonoOn (muBound f uPlus uMinus) (Ioi (1 / 2)) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  rw [muBound_def, muBound_def]
  exact div_lt_div_of_pos_left (sideApproxMaxIntegral_pos hf hf_pos hu)
    (ampMaxA_pos hα₂) (ampMaxA_strictAnti hα₁ hα₂ hlt)

/-- Appendix `\ref{epst}` (`MBCG.tex:1738-1742`): `\mu(\alpha) \le \tilde{\epsilon}(\alpha)` for
every `\alpha > 1/2`. -/
theorem muBound_le_epsTilde {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α : ℝ} (hu : uPlus < uMinus)
    (hα : 1 / 2 < α) :
    muBound f uPlus uMinus α ≤ epsTilde f uPlus uMinus α := by
  have hα_nn : 0 ≤ α := by linarith
  have hA_pos : 0 < ampMaxA α := ampMaxA_pos hα
  have hpt : ∀ δ > 0, muBound f uPlus uMinus α ≤ epsMin f uPlus uMinus α δ := by
    intro δ hδ
    set ε : ℝ := epsMin f uPlus uMinus α δ
    have hε_pos : 0 < ε := epsMin_pos hf hf_pos hu hα_nn hδ
    obtain ⟨v, hv⟩ := isMonotoneTravellingWave_iff.mp
      (exists_monotoneTW_at_epsMin hf hf_pos hu hα_nn hδ)
    set F : ℝ → ℝ := negPhaseSlope v
    have hg_cont : Continuous (reactionG f uPlus uMinus) :=
      (contDiff_reactionG hf uPlus uMinus).continuous
    have h_pt_int : ∀ a w : ℝ, uPlus < a → a ≤ w → w < uMinus →
        ∫ s in a..w, |reactionG f uPlus uMinus s| ≤
          ε * ampMaxA α * (w - a) + δ * (F a ^ 2 / 2) := by
      intro a w ha haw hw
      have hsub : Icc a w ⊆ Ioo uPlus uMinus := fun s hs ↦ ⟨ha.trans_le hs.1, hs.2.trans_lt hw⟩
      let D : ℝ → ℝ := fun s ↦ ε * rosenauFlux α (F s) + reactionG f uPlus uMinus s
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
        have hflux_c : ContinuousOn (fun s ↦ rosenauFlux α (F s)) (Icc a w) :=
          (differentiable_rosenauFlux α).continuous.continuousOn.comp hF_c (mapsTo_univ _ _)
        exact (continuousOn_const.mul hflux_c).add hg_cont.continuousOn
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hD_cont.intervalIntegrable_of_Icc haw)
      have hD_le : ∀ s ∈ Icc a w, D s ≤ ε * ampMaxA α - |reactionG f uPlus uMinus s| := by
        intro s hs
        have hs_oo : s ∈ Ioo uPlus uMinus := hsub hs
        have hFs_pos : 0 < F s := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv hs_oo
        have hflux_le : rosenauFlux α (F s) ≤ ampMaxA α := rosenauFlux_le_ampMaxA hα hFs_pos.le
        have hg_neg := reactionG_neg_on_Ioo hf hf_pos hu hs_oo
        have h1 : ε * rosenauFlux α (F s) ≤ ε * ampMaxA α :=
          mul_le_mul_of_nonneg_left hflux_le hε_pos.le
        dsimp only [D]
        rw [abs_of_neg hg_neg]
        linarith
      have hmono : (∫ s in a..w, D s) ≤
          ∫ s in a..w, (ε * ampMaxA α - |reactionG f uPlus uMinus s|) :=
        intervalIntegral.integral_mono_on haw (hD_cont.intervalIntegrable_of_Icc haw)
          ((continuous_const.sub hg_cont.abs).intervalIntegrable a w) hD_le
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable a w)
        (hg_cont.abs.intervalIntegrable a w),
        intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hFw_nn : 0 ≤ δ * (F w ^ 2 / 2) := by positivity
      linarith [hftc]
    have h_Ioo : ∀ w ∈ Ioo uPlus uMinus,
        ∫ s in uPlus..w, |reactionG f uPlus uMinus s| ≤ ε * ampMaxA α * (w - uPlus) := by
      intro w hw
      have hev : ∀ᶠ a in 𝓝[>] uPlus,
          ∫ s in a..w, |reactionG f uPlus uMinus s| ≤
            ε * ampMaxA α * (w - a) + δ * (F a ^ 2 / 2) :=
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
      have hF_lim := tendsto_negPhaseSlope_uPlus hf hf_pos hu hα_nn hδ hε_pos.le hv
      have hrhs_lim : Tendsto (fun a ↦ ε * ampMaxA α * (w - a) + δ * (F a ^ 2 / 2))
          (𝓝[>] uPlus) (𝓝 (ε * ampMaxA α * (w - uPlus) + δ * (0 ^ 2 / 2))) :=
        ((((continuous_const.sub continuous_id).const_mul
            (ε * ampMaxA α)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)).add (tendsto_const_nhds.mul ((hF_lim.pow 2).div_const 2))
      rw [show δ * ((0 : ℝ) ^ 2 / 2) = 0 by ring, add_zero] at hrhs_lim
      exact le_of_tendsto_of_tendsto hint_lim hrhs_lim hev
    have h_Ioc : ∀ w ∈ Ioc uPlus uMinus,
        ∫ s in uPlus..w, |reactionG f uPlus uMinus s| ≤ ε * ampMaxA α * (w - uPlus) := by
      intro w hw
      rcases eq_or_lt_of_le hw.2 with hw_eq | hlt
      · rw [hw_eq]
        have hlhs_lim : Tendsto (fun t ↦ ∫ s in uPlus..t, |reactionG f uPlus uMinus s|)
            (𝓝[<] uMinus) (𝓝 (∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|)) :=
          (intervalIntegral.continuous_primitive (fun x y ↦ hg_cont.abs.intervalIntegrable x y)
            uPlus).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hrhs_lim : Tendsto (fun t ↦ ε * ampMaxA α * (t - uPlus))
            (𝓝[<] uMinus) (𝓝 (ε * ampMaxA α * (uMinus - uPlus))) :=
          ((continuous_id.sub continuous_const).const_mul
            (ε * ampMaxA α)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ t in 𝓝[<] uMinus,
            ∫ s in uPlus..t, |reactionG f uPlus uMinus s| ≤ ε * ampMaxA α * (t - uPlus) :=
          eventually_nhdsWithin_iff.mpr <| eventually_of_mem (Ioi_mem_nhds hu) fun t ht hlt ↦
            h_Ioo t ⟨ht, hlt⟩
        exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev
      · exact h_Ioo w ⟨hw.1, hlt⟩
    have hS_le : sideApproxMaxIntegral f uPlus uMinus ≤ ε * ampMaxA α := by
      rw [sideApproxMaxIntegral_def]
      refine csSup_le ⟨_, ⟨uMinus, ⟨hu, le_rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      have hdw : 0 < w - uPlus := sub_pos.mpr hw.1
      have hm := mul_le_mul_of_nonneg_left (h_Ioc w hw) (one_div_nonneg.mpr hdw.le)
      have heq : (1 / (w - uPlus)) * (ε * ampMaxA α * (w - uPlus)) = ε * ampMaxA α := by
        field_simp [hdw.ne']
      linarith
    rw [muBound_def]
    exact (div_le_iff₀ hA_pos).mpr hS_le
  rw [epsTilde_def]
  refine le_csInf ⟨epsMin f uPlus uMinus α 1, 1, one_pos, rfl⟩ ?_
  rintro _ ⟨δ, hδ, rfl⟩
  exact hpt δ hδ

/-- Appendix `\ref{epst}` (`MBCG.tex:1747`): for `f(v) = v^2 / 2`, `u_+ = 0`, `u_- = 2`, and
`\alpha = 1`, `\mu(1) = 3/4`. -/
theorem muBound_quadratic_one : muBound (fun v : ℝ ↦ v ^ 2 / 2) 0 2 1 = 3 / 4 := by
  have hA : ampMaxA 1 = 1 / 2 := by
    rw [ampMaxA_def]
    norm_num
  rw [muBound_def, sideApproxMaxIntegral_quadratic.1, hA]
  norm_num

/-- Erratum 3 (repaired `\label{epst}`, `MBCG.tex:1750-1755`): for every `\alpha > 1/2`,
`\delta_\alpha \ge \mu(\alpha)^2 / (4 (-g'(u_+)))`. -/
theorem deltaAlpha_ge_repaired {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α : ℝ} (hu : uPlus < uMinus)
    (hα : 1 / 2 < α) :
    muBound f uPlus uMinus α ^ 2 / (4 * (-deriv (reactionG f uPlus uMinus) uPlus)) ≤
      deltaAlpha f uPlus uMinus α := by
  set a : ℝ := -deriv (reactionG f uPlus uMinus) uPlus
  have ha : 0 < a := neg_pos.mpr (deriv_reactionG_uPlus_neg hf hf_pos hu)
  have hμ_pos : 0 < muBound f uPlus uMinus α := by
    rw [muBound_def]
    exact div_pos (sideApproxMaxIntegral_pos hf hf_pos hu) (ampMaxA_pos hα)
  obtain ⟨d₀, hd₀_pos, hd₀⟩ :=
    exists_linearlyDetermined_large_delta (α := α) hf hf_pos hu (by linarith)
  have hS_ne : {d : ℝ | 0 < d ∧
      ∀ δ ≥ d, epsMin f uPlus uMinus α δ = linearThreshold f uPlus uMinus δ}.Nonempty :=
    ⟨d₀, hd₀_pos, fun δ hδ ↦ isLinearlyDetermined_iff.mp (hd₀ δ hδ)⟩
  rw [deltaAlpha_def]
  refine le_csInf hS_ne fun d hd ↦ ?_
  have htilde_le : epsTilde f uPlus uMinus α ≤ epsMin f uPlus uMinus α d := by
    rw [epsTilde_def]
    refine csInf_le ⟨0, ?_⟩ ⟨d, hd.1, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (epsMin_pos hf hf_pos hu (by linarith) ht).le
  have hμ_le : muBound f uPlus uMinus α ≤ linearThreshold f uPlus uMinus d :=
    (muBound_le_epsTilde hf hf_pos hu hα).trans (htilde_le.trans (hd.2 d le_rfl).le)
  have hsq : muBound f uPlus uMinus α ^ 2 ≤ linearThreshold f uPlus uMinus d ^ 2 :=
    pow_le_pow_left₀ hμ_pos.le hμ_le 2
  have hlin_sq : linearThreshold f uPlus uMinus d ^ 2 = 4 * d * a := by
    rw [linearThreshold_def]
    calc (2 * Real.sqrt d * Real.sqrt a) ^ 2 = 4 * Real.sqrt d ^ 2 * Real.sqrt a ^ 2 := by ring
      _ = 4 * d * a := by rw [Real.sq_sqrt hd.1.le, Real.sq_sqrt ha.le]
  rw [hlin_sq] at hsq
  exact (div_le_iff₀ (by positivity : 0 < 4 * a)).mpr (by linarith)

/-- Erratum 3 (counterexample to unscaled `\delta_\alpha \ge \mu(\alpha)^2 / 4` at
`MBCG.tex:1754`): for `f(v) = 12 v^2`, `u_+ = 0`, `u_- = 2`, and `\alpha = 1`, we have
`\mu(1) = 18` (`\mu(1)^2 / 4 = 81`) while `\delta_1 \le 81/8 < 81`. -/
theorem deltaAlpha_lower_bound_counterexample :
    let f : ℝ → ℝ := fun v ↦ 12 * v ^ 2
    ContDiff ℝ 2 f ∧ (∀ u : ℝ, 0 < iteratedDeriv 2 f u) ∧ (0 : ℝ) < 2 ∧ (1 / 2 : ℝ) < 1 ∧
      muBound f 0 2 1 = 18 ∧
      deltaAlpha f 0 2 1 ≤ 81 / 8 ∧
      muBound f 0 2 1 ^ 2 / 4 = 81 ∧
      deltaAlpha f 0 2 1 < muBound f 0 2 1 ^ 2 / 4 := by
  let f : ℝ → ℝ := fun v ↦ 12 * v ^ 2
  have hf_cd : ContDiff ℝ 2 f := contDiff_const.mul (contDiff_id.pow 2)
  have hderiv1 : deriv f = fun x : ℝ ↦ 24 * x := by
    ext x
    have hd : HasDerivAt f (24 * x) x := by
      convert ((hasDerivAt_pow 2 x).const_mul (12 : ℝ)) using 1
      ring
    exact hd.deriv
  have hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u := fun u ↦ by
    rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one, hderiv1]
    have hd2 : HasDerivAt (fun x : ℝ ↦ (24 : ℝ) * x) 24 u := by
      simpa using (hasDerivAt_id u).const_mul (24 : ℝ)
    rw [hd2.deriv]
    norm_num
  have hwave : waveSpeed f 0 2 = 24 := by rw [waveSpeed_apply]; norm_num [f]
  have hg_eq : ∀ s : ℝ, reactionG f 0 2 s = 12 * s * (s - 2) := fun s ↦ by
    rw [reactionG_apply, hwave]; dsimp only [f]; ring
  have hg'_eq : ∀ s : ℝ, deriv (reactionG f 0 2) s = 24 * (s - 1) := fun s ↦ by
    have hf1 : Differentiable ℝ f := hf_cd.differentiable (by norm_num)
    rw [deriv_reactionG hf1, hderiv1, hwave]
    ring
  have ha_eq : -deriv (reactionG f 0 2) 0 = 24 := by rw [hg'_eq 0]; norm_num
  have hS_eq : sideApproxMaxIntegral f 0 2 = 9 := by
    have hint_eval : ∀ v ∈ Ioc (0 : ℝ) 2,
        (1 / (v - 0)) * ∫ s in (0 : ℝ)..v, |reactionG f 0 2 s| = 12 * v - 4 * v ^ 2 := by
      intro v hv
      have hcongr : ∫ s in (0 : ℝ)..v, |reactionG f 0 2 s| =
          ∫ s in (0 : ℝ)..v, (24 * s - 12 * s ^ 2) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hv.1.le] at hs
        have hneg : reactionG f 0 2 s ≤ 0 := by rw [hg_eq]; nlinarith [hs.1, hs.2.trans hv.2]
        rw [abs_of_nonpos hneg, hg_eq]
        ring
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) v,
          HasDerivAt (fun t : ℝ ↦ 12 * t ^ 2 - 4 * t ^ 3) (24 * s - 12 * s ^ 2) s := fun s _ ↦ by
        refine (((hasDerivAt_pow 2 s).const_mul 12).sub
          ((hasDerivAt_pow 3 s).const_mul 4)).congr_deriv ?_
        ring
      have hint_f : IntervalIntegrable (fun s : ℝ ↦ 24 * s - 12 * s ^ 2) volume 0 v :=
        ((continuous_const.mul continuous_id).sub
          (continuous_const.mul (continuous_id.pow 2))).intervalIntegrable 0 v
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_f
      rw [hcongr, hftc]
      have h0 : (12 : ℝ) * 0 ^ 2 - 4 * 0 ^ 3 = 0 := by norm_num
      rw [h0, sub_zero]
      have hv_ne : v ≠ 0 := hv.1.ne'
      field_simp [hv_ne]
      ring
    rw [sideApproxMaxIntegral_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, ⟨3 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      dsimp only
      rw [hint_eval v hv]
      linarith [sq_nonneg (2 * v - 3)]
    · refine le_csSup ⟨9, ?_⟩ ⟨3 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        dsimp only
        rw [hint_eval v hv]
        linarith [sq_nonneg (2 * v - 3)]
      · dsimp only
        rw [hint_eval (3 / 2) ⟨by norm_num, by norm_num⟩]
        norm_num
  have hμ_eq : muBound f 0 2 1 = 18 := by
    have hA : ampMaxA 1 = 1 / 2 := by rw [ampMaxA_def]; norm_num
    rw [muBound_def, hS_eq, hA]
    norm_num
  have hlin_all : ∀ δ ≥ (81 / 8 : ℝ),
      epsMin f 0 2 1 δ = linearThreshold f 0 2 δ := by
    intro δ hδ_ge
    have hδ_pos : 0 < δ := by linarith
    refine le_antisymm ?_ (epsMin_ge_linearThreshold hf_cd hf_pos (by norm_num) zero_le_one hδ_pos)
    refine (isMonotoneTravellingWave_iff_epsMin_le hf_cd hf_pos (by norm_num) zero_le_one hδ_pos
      (linearThreshold_pos hf_cd hf_pos (by norm_num) hδ_pos).le).mp ?_
    refine reactionG_barrier_of_bound hf_cd hf_pos (by norm_num) zero_le_one hδ_pos le_rfl
      fun x hx ↦ ?_
    rw [ha_eq, hg'_eq x, hg_eq x, Real.rpow_one]
    have hrt_pos : 0 < Real.sqrt 24 := Real.sqrt_pos.mpr (by norm_num)
    have hrt_sq : Real.sqrt 24 ^ 2 = 24 := Real.sq_sqrt (by norm_num)
    have hfac1 : -(24 * (x - 1)) / Real.sqrt 24 + Real.sqrt 24 = (2 - x) * Real.sqrt 24 := by
      field_simp [hrt_pos.ne']; rw [hrt_sq]; ring
    have hfac2 : 1 + (12 * x * (x - 2)) ^ 2 / (δ * 24) =
        1 + 6 * x ^ 2 * (2 - x) ^ 2 / δ := by
      field_simp [hδ_pos.ne']; ring
    rw [hfac1, hfac2]
    have hpoly : 27 - 16 * x * (2 - x) ^ 3 = (2 * x - 1) ^ 2 * ((2 * x - 5) ^ 2 + 2) := by
      ring
    have hnonneg : 0 ≤ (2 * x - 1) ^ 2 * ((2 * x - 5) ^ 2 + 2) := by positivity
    have h16 : 16 * x * (2 - x) ^ 3 ≤ 27 := by linarith
    have h6 : 6 * x * (2 - x) ^ 3 ≤ δ := by linarith
    have hx_le : x * (6 * x * (2 - x) ^ 3) ≤ δ * x := by
      nlinarith [mul_le_mul_of_nonneg_right h6 hx.1.le]
    have hscale : (2 - x) * (1 + 6 * x ^ 2 * (2 - x) ^ 2 / δ) ≤ 2 := by
      have heq : 2 - (2 - x) * (1 + 6 * x ^ 2 * (2 - x) ^ 2 / δ) =
          (δ * x - x * (6 * x * (2 - x) ^ 3)) / δ := by
        field_simp [hδ_pos.ne']; ring
      have hdiff_nn : 0 ≤ (δ * x - x * (6 * x * (2 - x) ^ 3)) / δ :=
        div_nonneg (by linarith) hδ_pos.le
      linarith
    calc (2 - x) * Real.sqrt 24 * (1 + 6 * x ^ 2 * (2 - x) ^ 2 / δ)
        = (2 - x) * (1 + 6 * x ^ 2 * (2 - x) ^ 2 / δ) * Real.sqrt 24 := by ring
      _ ≤ 2 * Real.sqrt 24 := mul_le_mul_of_nonneg_right hscale hrt_pos.le
  have hδ1_le : deltaAlpha f 0 2 1 ≤ 81 / 8 := by
    rw [deltaAlpha_def]
    refine csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨by norm_num, hlin_all⟩
  have hμ_sq : muBound f 0 2 1 ^ 2 / 4 = 81 := by rw [hμ_eq]; norm_num
  exact ⟨hf_cd, hf_pos, by norm_num, by norm_num, hμ_eq, hδ1_le, hμ_sq, by linarith⟩

end MuBoundAndDeltaAlphaErratum

/-! ### 5. Joint Non-Vacuity Witness -/

section NonVacuity

/-- Joint inhabitation witness showing all standing hypotheses (`ContDiff ℝ 2 f`, `0 < f''`,
`u_+ < u_-`), explicit parameter evaluations (`maxNegG`, `sideApproxMaxIntegral`, `muBound`,
`epsMinZeroDisp`, `linearThreshold`), and existence of a monotone travelling wave are jointly
satisfied on the canonical quadratic Burgers flux `f(v) = v^2 / 2`, `u_+ = 0`, `u_- = 2`. -/
theorem quadratic_flux_joint_nonvacuity :
    let f : ℝ → ℝ := fun v ↦ v ^ 2 / 2
    ContDiff ℝ 2 f ∧ (∀ u : ℝ, 0 < iteratedDeriv 2 f u) ∧ (0 : ℝ) < 2 ∧
      maxNegG f 0 2 = 1 / 2 ∧
      sideApproxMaxIntegral f 0 2 = 3 / 8 ∧
      muBound f 0 2 1 = 3 / 4 ∧
      epsMinZeroDisp f 0 2 1 = 1 ∧
      linearThreshold f 0 2 1 = 2 ∧
      IsMonotoneTravellingWave f 0 2 1 1 (epsMin f 0 2 1 1) := by
  let f : ℝ → ℝ := fun v ↦ v ^ 2 / 2
  obtain ⟨hf_cd, hderiv1, hf_pos⟩ := quadratic_flux_props
  have hwave : waveSpeed f 0 2 = 1 := by rw [waveSpeed_apply]; norm_num [f]
  have hdg0 : deriv (reactionG f 0 2) 0 = -1 := by
    rw [deriv_reactionG (hf_cd.differentiable (by norm_num)), hderiv1, hwave]
    norm_num
  have hlin : linearThreshold f 0 2 1 = 2 := by
    rw [linearThreshold_def, hdg0]
    norm_num
  have hzero : epsMinZeroDisp f 0 2 1 = 1 := by
    rw [epsMinZeroDisp_eq_hadelerRotheH hf_cd hf_pos (by norm_num) (by norm_num),
      maxNegG_burgers_zero_two, hadelerRotheH_def]
    norm_num
  exact ⟨hf_cd, hf_pos, by norm_num, maxNegG_burgers_zero_two, sideApproxMaxIntegral_quadratic.1,
    muBound_quadratic_one, hzero, hlin,
    exists_monotoneTW_at_epsMin hf_cd hf_pos (by norm_num) zero_le_one one_pos⟩

end NonVacuity

end Papers.arxiv_2408_14631

end
