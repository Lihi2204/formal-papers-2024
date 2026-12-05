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
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Zero-Dispersion Threshold, Hadeler-Rothe Asymptotics, and `\tilde{\epsilon}(\alpha) < H(\alpha)`

Formalization of the opening results of Section `\ref{more}` (`MBCG.tex:1072-1163`) for
`\alpha > 1/2`: Lemma `\ref{epsmin}` (`\epsilon_{\min}(\alpha) = H(\alpha)`), the
`\alpha \to (1/2)^+` limit and repaired large-`\alpha` asymptotics of `H(\alpha)`, and
Corollary `\ref{epsineq}` (`\tilde{\epsilon}(\alpha) < \epsilon_{\min}(\alpha)`).

## Main declarations

- `hadelerRotheH_le_of_isZeroDispersionMonotoneTW`,
  `exists_zeroDispersionMonotoneTW_of_gt_hadelerRotheH`, `epsMinZeroDisp_eq_hadelerRotheH`
- `tendsto_hadelerRotheH_half_right`, `hadelerRotheH_asymptotics_repaired`,
  `hadelerRotheH_ratio_tendsto_one`, `hadelerRotheH_asymptotics_counterexample`,
  `maxNegG_burgers_zero_two`, `hadelerRotheH_asymptotics_counterexample_burgers`
- `epsTilde_lt_epsMinZeroDisp`

## Source correspondence

- `MBCG.tex`, `\label{more}` (`arXiv:2408.14631`):
  - Lemma `\ref{epsmin}` (`MBCG.tex:1080-1131`): `epsMinZeroDisp_eq_hadelerRotheH`.
  - Asymptotics (`MBCG.tex:1133-1139`): `tendsto_hadelerRotheH_half_right`,
    `hadelerRotheH_asymptotics_repaired`, `hadelerRotheH_ratio_tendsto_one`,
    `hadelerRotheH_asymptotics_counterexample`.
  - Corollary `\ref{epsineq}` (`MBCG.tex:1154-1158`): `epsTilde_lt_epsMinZeroDisp`.

## Formalization Notes

- `MBCG.tex:1136-1139` omits the factor `S = \max_{v \in [u_+, u_-]} (-g(v))` in
  `H(\alpha) \sim \sqrt{2e}\sqrt{\alpha} + O(1/\sqrt{\alpha})`; the true asymptotic is
  `S \sqrt{2e}\sqrt{\alpha} + O(1/\sqrt{\alpha})`, failing without `S` for `S \ne 1`
  (e.g., `f(v) = v^2 / 2`, `u_+ = 0`, `u_- = 2`, where `S = 1/2`).
-/

public section

open Asymptotics Filter Metric Set Topology

namespace Papers.arxiv_2408_14631

/-! ### 1. Zero-Dispersion Minimal Viscosity (`\ref{epsmin}`) -/

section ZeroDispersionThreshold

/-- Any zero-dispersion monotone travelling wave for `\alpha > 1/2` forces `\epsilon \ge H`
by evaluating the ODE at the interior minimizer `\bar{u}` of `g`. -/
theorem hadelerRotheH_le_of_isZeroDispersionMonotoneTW {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α ε : ℝ} (hu : uPlus < uMinus)
    (hα : 1 / 2 < α) (hex : IsZeroDispersionMonotoneTW f uPlus uMinus α ε) :
    hadelerRotheH (maxNegG f uPlus uMinus) α ≤ ε := by
  obtain ⟨v, hv⟩ := isZeroDispersionMonotoneTW_iff.mp hex
  obtain ⟨hc1, hanti, hbot, htop, hode⟩ := isZeroDispersionMonotoneTWSol_iff.mp hv
  obtain ⟨uBar, ⟨huBar_mem, -, -, -, -, hS⟩, -⟩ :=
    exists_unique_minimizer_reactionG hf hf_pos hu
  have hS_pos : 0 < maxNegG f uPlus uMinus := maxNegG_pos hf hf_pos hu
  obtain ⟨ζ₁, hζ₁⟩ := (hbot.eventually (Ioi_mem_nhds huBar_mem.2)).exists
  obtain ⟨ζ₂, hζ₂⟩ := ((htop.eventually (Iio_mem_nhds huBar_mem.1)).and
    (eventually_ge_atTop ζ₁)).exists
  obtain ⟨ζ₀, -, hζ₀⟩ := intermediate_value_Icc' hζ₂.2
    (hc1.differentiable (by norm_num)).continuous.continuousOn ⟨hζ₂.1.le, hζ₁.le⟩
  have hode₀ := hode ζ₀
  rw [hζ₀, show -reactionG f uPlus uMinus uBar = maxNegG f uPlus uMinus from hS.symm] at hode₀
  have hpow_pos : 0 < (1 + deriv v ζ₀ ^ 2) ^ α := Real.rpow_pos_of_pos (by positivity) α
  have hprod_pos : 0 < ε * (-deriv v ζ₀) := by nlinarith [mul_pos hS_pos hpow_pos]
  have hd_nonneg : 0 ≤ -deriv v ζ₀ := neg_nonneg.mpr hanti.deriv_nonpos
  have hε_pos : 0 < ε := by
    by_contra hle
    exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hd_nonneg).not_gt hprod_pos
  have hflux_eq : ε * rosenauFlux α (-deriv v ζ₀) = maxNegG f uPlus uMinus := by
    rw [rosenauFlux_apply, neg_sq]; field_simp [hpow_pos.ne']; linarith
  have hS_le : maxNegG f uPlus uMinus ≤ ε * ampMaxA α := by
    nlinarith [rosenauFlux_le_ampMaxA hα hd_nonneg]
  rw [← ampMaxA_mul_hadelerRotheH (S := maxNegG f uPlus uMinus) hα] at hS_le
  nlinarith [ampMaxA_pos hα]

private lemma deriv_rosenauFlux_pos_of_mem_Ioo {α s : ℝ} (hα : 1 / 2 < α)
    (hs : s ∈ Ioo (-(1 / Real.sqrt (2 * α - 1))) (1 / Real.sqrt (2 * α - 1))) :
    0 < deriv (rosenauFlux α) s := by
  have h2am1_pos : 0 < 2 * α - 1 := by linarith
  have hsq : s ^ 2 < 1 / (2 * α - 1) := by
    have hlt := pow_lt_pow_left₀ (abs_lt.mpr hs) (abs_nonneg s) two_ne_zero
    rwa [sq_abs, div_pow, one_pow, Real.sq_sqrt h2am1_pos.le] at hlt
  have hnum : 0 < 1 + (1 - 2 * α) * s ^ 2 := by
    have hm := mul_lt_mul_of_pos_left hsq h2am1_pos
    rw [mul_one_div_cancel h2am1_pos.ne'] at hm
    linarith
  rw [deriv_rosenauFlux]
  exact div_pos hnum (Real.rpow_pos_of_pos (by positivity) (α + 1))

private noncomputable def rosenauLocalInv (α y : ℝ) : ℝ := by
  classical
  exact if h : ∃ s ∈ Ioo (-(1 / Real.sqrt (2 * α - 1))) (1 / Real.sqrt (2 * α - 1)),
      rosenauFlux α s = y
    then h.choose else 0

private lemma rosenauLocalInv_props {α : ℝ} (hα : 1 / 2 < α) :
    let zPeak := 1 / Real.sqrt (2 * α - 1)
    (∀ y ∈ Ioo (-ampMaxA α) (ampMaxA α),
      rosenauLocalInv α y ∈ Ioo (-zPeak) zPeak ∧ rosenauFlux α (rosenauLocalInv α y) = y) ∧
    rosenauLocalInv α 0 = 0 ∧
    (∀ y ∈ Ioo (-ampMaxA α) (ampMaxA α), 0 < y → 0 < rosenauLocalInv α y) ∧
    ContDiffOn ℝ 1 (rosenauLocalInv α) (Ioo (-ampMaxA α) (ampMaxA α)) := by
  intro zPeak
  have hzPeak_pos : 0 < zPeak := div_pos one_pos (Real.sqrt_pos.mpr (by linarith))
  have hmono : StrictMonoOn (rosenauFlux α) (Icc (-zPeak) zPeak) :=
    strictMonoOn_of_deriv_pos (convex_Icc (-zPeak) zPeak)
      (differentiable_rosenauFlux α).continuous.continuousOn fun s hs ↦
        deriv_rosenauFlux_pos_of_mem_Ioo hα (interior_Icc (a := -zPeak) (b := zPeak) ▸ hs)
  have hpeak : rosenauFlux α zPeak = ampMaxA α := rosenauFlux_at_peak hα
  have hpeak_neg : rosenauFlux α (-zPeak) = -ampMaxA α := by rw [rosenauFlux_neg_arg, hpeak]
  have hmem_eq : ∀ y ∈ Ioo (-ampMaxA α) (ampMaxA α),
      rosenauLocalInv α y ∈ Ioo (-zPeak) zPeak ∧ rosenauFlux α (rosenauLocalInv α y) = y :=
    fun y hy ↦ by
      have h1 : ∃ s ∈ Ioo (-zPeak) zPeak, rosenauFlux α s = y :=
        intermediate_value_Ioo (by linarith)
          (differentiable_rosenauFlux α).continuous.continuousOn
          (by rw [hpeak_neg, hpeak]; exact hy)
      rw [rosenauLocalInv, dite_eq_left h1]
      exact h1.choose_spec
  have hzero : rosenauLocalInv α 0 = 0 := by
    obtain ⟨hs_mem, hs_eq⟩ := hmem_eq 0 ⟨neg_lt_zero.mpr (ampMaxA_pos hα), ampMaxA_pos hα⟩
    exact hmono.injOn (Ioo_subset_Icc_self hs_mem)
      (Ioo_subset_Icc_self ⟨by linarith, hzPeak_pos⟩) (by simpa [rosenauFlux_apply] using hs_eq)
  have hpos_of_pos : ∀ y ∈ Ioo (-ampMaxA α) (ampMaxA α), 0 < y → 0 < rosenauLocalInv α y :=
    fun y hy hy_pos ↦ by
      obtain ⟨hs_mem, hs_eq⟩ := hmem_eq y hy
      have hlt : rosenauFlux α 0 < rosenauFlux α (rosenauLocalInv α y) := by
        rw [rosenauFlux_apply, zero_div, hs_eq]; exact hy_pos
      exact (hmono.lt_iff_lt (Ioo_subset_Icc_self ⟨by linarith, hzPeak_pos⟩)
        (Ioo_subset_Icc_self hs_mem)).mp hlt
  have hcont : ∀ y ∈ Ioo (-ampMaxA α) (ampMaxA α), ContinuousAt (rosenauLocalInv α) y :=
    fun y hy ↦ by
      obtain ⟨hs_mem, hs_eq⟩ := hmem_eq y hy
      set s := rosenauLocalInv α y
      rw [Metric.continuousAt_iff]
      intro η hη
      set δ := min (η / 2) (min (s + zPeak) (zPeak - s) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hη)
        (half_pos (lt_min (by linarith [hs_mem.1]) (by linarith [hs_mem.2])))
      have hδ2 : δ ≤ (s + zPeak) / 2 :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le)
      have hδ3 : δ ≤ (zPeak - s) / 2 :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le)
      have hlo_mem : s - δ ∈ Icc (-zPeak) zPeak :=
        ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
      have hhi_mem : s + δ ∈ Icc (-zPeak) zPeak :=
        ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
      have hy_lo : rosenauFlux α (s - δ) < y :=
        hs_eq ▸ hmono hlo_mem (Ioo_subset_Icc_self hs_mem) (by linarith)
      have hy_hi : y < rosenauFlux α (s + δ) :=
        hs_eq ▸ hmono (Ioo_subset_Icc_self hs_mem) hhi_mem (by linarith)
      refine ⟨min (y - rosenauFlux α (s - δ)) (rosenauFlux α (s + δ) - y),
        lt_min (sub_pos.mpr hy_lo) (sub_pos.mpr hy_hi), fun y' hy' ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hy'
      have hmin1 : min (y - rosenauFlux α (s - δ)) (rosenauFlux α (s + δ) - y) ≤
          y - rosenauFlux α (s - δ) := min_le_left _ _
      have hmin2 : min (y - rosenauFlux α (s - δ)) (rosenauFlux α (s + δ) - y) ≤
          rosenauFlux α (s + δ) - y := min_le_right _ _
      have hy'1 : rosenauFlux α (s - δ) < y' := by linarith
      have hy'2 : y' < rosenauFlux α (s + δ) := by linarith
      have hy_lo_bd : -ampMaxA α < rosenauFlux α (s - δ) :=
        hpeak_neg ▸ hmono ⟨le_rfl, by linarith⟩ hlo_mem (by linarith)
      have hy_hi_bd : rosenauFlux α (s + δ) < ampMaxA α :=
        hpeak ▸ hmono hhi_mem ⟨by linarith, le_rfl⟩ (by linarith)
      obtain ⟨hs'_mem, hs'_eq⟩ := hmem_eq y' ⟨hy_lo_bd.trans hy'1, hy'2.trans hy_hi_bd⟩
      have hlt1 := (hmono.lt_iff_lt hlo_mem (Ioo_subset_Icc_self hs'_mem)).mp (by rwa [hs'_eq])
      have hlt2 := (hmono.lt_iff_lt (Ioo_subset_Icc_self hs'_mem) hhi_mem).mp (by rwa [hs'_eq])
      change |rosenauLocalInv α y' - s| < η
      rw [abs_lt]; have hδ1 : δ ≤ η / 2 := min_le_left _ _; exact ⟨by linarith, by linarith⟩
  have hderiv : ∀ y ∈ Ioo (-ampMaxA α) (ampMaxA α),
      HasDerivAt (rosenauLocalInv α) ((deriv (rosenauFlux α) (rosenauLocalInv α y))⁻¹) y :=
    fun y hy ↦ HasDerivAt.of_local_left_inverse (hcont y hy)
      ((differentiable_rosenauFlux α _).hasDerivAt)
      (deriv_rosenauFlux_pos_of_mem_Ioo hα (hmem_eq y hy).1).ne'
      (eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun y' hy' ↦ (hmem_eq y' hy').2)
  have hc1 : ContDiffOn ℝ 1 (rosenauLocalInv α) (Ioo (-ampMaxA α) (ampMaxA α)) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun y hy ↦ (hderiv y hy).differentiableAt.differentiableWithinAt, ?_⟩
    have heq : EqOn (derivWithin (rosenauLocalInv α) (Ioo (-ampMaxA α) (ampMaxA α)))
        (fun y ↦ (deriv (rosenauFlux α) (rosenauLocalInv α y))⁻¹)
        (Ioo (-ampMaxA α) (ampMaxA α)) := fun y hy ↦ by
      rw [derivWithin_of_isOpen isOpen_Ioo hy, (hderiv y hy).deriv]
    exact ((contDiff_rosenauFlux α).continuous_deriv (by norm_num) |>.continuousOn.comp
      (fun y hy ↦ (hcont y hy).continuousWithinAt) (mapsTo_univ _ _)).inv₀ (fun y hy ↦
        (deriv_rosenauFlux_pos_of_mem_Ioo hα (hmem_eq y hy).1).ne') |>.congr heq
  exact ⟨hmem_eq, hzero, hpos_of_pos, hc1⟩

private lemma forward_ode_avoids_equilibrium {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F U) {xEq : ℝ} (hxEqU : xEq ∈ U) (hFEq : F xEq = 0)
    {T : ℝ} (hT : 0 < T) {γ : ℝ → ℝ} (hγ0 : γ 0 ≠ xEq)
    (hγ : ∀ t ∈ Ico 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (F (γ t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, γ t ≠ xEq := by
  intro t₁ ht₁ heq
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1 fun h ↦ hγ0 (h ▸ heq)
  obtain ⟨_J, _γ_max, -, -, -, -, -, huniq_open, -, -⟩ :=
    ODE.exists_maximalSolutionOn_open hU hF.neg hxEqU
  have hconst_sol : ∀ s ∈ (univ : Set ℝ), xEq ∈ U ∧ HasDerivAt (fun _ : ℝ ↦ xEq) (-F xEq) s :=
    fun s _ ↦ ⟨hxEqU, by simpa [hFEq] using hasDerivAt_const s xEq⟩
  have hmax_const := (huniq_open univ (fun _ ↦ xEq) isOpen_univ ordConnected_univ (mem_univ 0)
    rfl hconst_sol).2
  let I : Set ℝ := Ioo (t₁ - T) t₁
  have hδ_sol : ∀ s ∈ I, γ (t₁ - s) ∈ U ∧ HasDerivAt (fun r ↦ γ (t₁ - r)) (-F (γ (t₁ - s))) s :=
    fun s hs ↦ by
      have hmem_Ico : t₁ - s ∈ Ico 0 T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hd := (hγ (t₁ - s) hmem_Ico).2.hasDerivAt (Ici_mem_nhds (by linarith [hs.2]))
      have hsub : HasDerivAt (fun r : ℝ ↦ t₁ - r) (-1) s :=
        ((hasDerivAt_id s).const_sub t₁).congr_deriv (by ring)
      exact ⟨(hγ (t₁ - s) hmem_Ico).1, (hd.comp s hsub).congr_deriv (by ring)⟩
  have heq_I := (huniq_open I (fun r ↦ γ (t₁ - r)) isOpen_Ioo ordConnected_Ioo
    ⟨by linarith [ht₁.2], ht₁_pos⟩ (by simp [heq]) hδ_sol).2
  have hγ_eq : ∀ t ∈ Ioo 0 t₁, γ t = xEq := fun t ht ↦ by
    have hs_mem : t₁ - t ∈ I := ⟨by linarith [ht₁.2, ht.2], by linarith [ht.1]⟩
    simpa [sub_sub_cancel] using (heq_I hs_mem).trans (hmax_const (mem_univ (t₁ - t))).symm
  have hten : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) :=
    (hγ 0 ⟨le_rfl, hT⟩).2.continuousWithinAt.tendsto.mono_left
      (nhdsWithin_mono 0 fun _ h ↦ le_of_lt h)
  exact hγ0 (tendsto_nhds_unique hten (tendsto_const_nhds.congr'
    (eventually_of_mem (Ioo_mem_nhdsGT ht₁_pos) fun t ht ↦ (hγ_eq t ht).symm)))

/-- For `\alpha > 1/2` and `\epsilon > H(\alpha)`, there exists a `C^1` monotone decreasing
zero-dispersion travelling wave connecting `u_-` to `u_+`. -/
theorem exists_zeroDispersionMonotoneTW_of_gt_hadelerRotheH {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α ε : ℝ} (hu : uPlus < uMinus)
    (hα : 1 / 2 < α) (hε : hadelerRotheH (maxNegG f uPlus uMinus) α < ε) :
    IsZeroDispersionMonotoneTW f uPlus uMinus α ε := by
  set S := maxNegG f uPlus uMinus
  have hε_pos : 0 < ε := (hadelerRotheH_pos (maxNegG_pos hf hf_pos hu) hα).trans hε
  obtain ⟨uBar, ⟨huBar_mem, -, -, -, hmin, hS_eq⟩, -⟩ :=
    exists_unique_minimizer_reactionG hf hf_pos hu
  have hA_pos : 0 < ampMaxA α := ampMaxA_pos hα
  have hg_cont : Continuous (fun x ↦ |-reactionG f uPlus uMinus x / ε|) :=
    ((contDiff_reactionG hf uPlus uMinus).continuous.neg.div_const ε).abs
  have hval_up : |-reactionG f uPlus uMinus uPlus / ε| = 0 := by
    rw [reactionG_uPlus hu.ne, neg_zero, zero_div, abs_zero]
  have hval_um : |-reactionG f uPlus uMinus uMinus / ε| = 0 := by
    rw [reactionG_uMinus, neg_zero, zero_div, abs_zero]
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := uPlus))
    (ampMaxA α) hA_pos
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := uMinus))
    (ampMaxA α) hA_pos
  set r := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁ hr₂
  have hr_le₁ : r ≤ r₁ := min_le_left r₁ r₂
  have hr_le₂ : r ≤ r₂ := min_le_right r₁ r₂
  set U : Set ℝ := Ioo (uPlus - r) (uMinus + r)
  have hU_open : IsOpen U := isOpen_Ioo
  have hS_lt_epsA : S < ε * ampMaxA α := by
    calc S = ampMaxA α * hadelerRotheH S α := (ampMaxA_mul_hadelerRotheH hα).symm
      _ = hadelerRotheH S α * ampMaxA α := mul_comm _ _
      _ < ε * ampMaxA α := mul_lt_mul_of_pos_right hε hA_pos
  have hmap : ∀ x ∈ U, -reactionG f uPlus uMinus x / ε ∈ Ioo (-ampMaxA α) (ampMaxA α) := by
    intro x hx
    suffices habs : |-reactionG f uPlus uMinus x / ε| < ampMaxA α from abs_lt.mp habs
    rcases lt_or_ge x uPlus with hx1 | hx1
    · have hb := hball₁ (show dist x uPlus < r₁ by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx1)]; linarith [hx.1, hr_le₁])
      rwa [Real.dist_eq, hval_up, sub_zero, abs_abs] at hb
    · rcases le_or_gt x uMinus with hx2 | hx2
      · have hneg_le : -reactionG f uPlus uMinus x ≤ S := by linarith [hmin x ⟨hx1, hx2⟩, hS_eq]
        have hnn : 0 ≤ -reactionG f uPlus uMinus x / ε := by
          rcases eq_or_lt_of_le hx1 with rfl | h1
          · rw [reactionG_uPlus hu.ne, neg_zero, zero_div]
          · rcases eq_or_lt_of_le hx2 with rfl | h2
            · rw [reactionG_uMinus, neg_zero, zero_div]
            · exact div_nonneg (neg_nonneg.mpr (reactionG_neg_on_Ioo hf hf_pos hu ⟨h1, h2⟩).le)
                hε_pos.le
        rw [abs_of_nonneg hnn]
        exact (div_lt_iff₀ hε_pos).mpr (by linarith [hneg_le, hS_lt_epsA])
      · have hb := hball₂ (show dist x uMinus < r₂ by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx2)]; linarith [hx.2, hr_le₂])
        rwa [Real.dist_eq, hval_um, sub_zero, abs_abs] at hb
  obtain ⟨hinv_mem, hinv_zero, hinv_pos, hinv_cd⟩ := rosenauLocalInv_props hα
  let P : ℝ → ℝ := fun x ↦ rosenauLocalInv α (-reactionG f uPlus uMinus x / ε)
  have hP_cd : ContDiffOn ℝ 1 P U := hinv_cd.comp
    (((contDiff_reactionG hf uPlus uMinus).of_le (by norm_num)).neg.div_const ε).contDiffOn hmap
  have hP_up : P uPlus = 0 := by
    dsimp only [P]; rw [reactionG_uPlus hu.ne, neg_zero, zero_div, hinv_zero]
  have hP_um : P uMinus = 0 := by
    dsimp only [P]; rw [reactionG_uMinus, neg_zero, zero_div, hinv_zero]
  have hP_pos_Ioo : ∀ x ∈ Ioo uPlus uMinus, 0 < P x := fun x hx ↦
    hinv_pos _ (hmap x ⟨by linarith [hx.1, hr_pos], by linarith [hx.2, hr_pos]⟩)
      (div_pos (neg_pos.mpr (reactionG_neg_on_Ioo hf hf_pos hu hx)) hε_pos)
  set K : Set ℝ := Icc uPlus uMinus
  have hKU : K ⊆ U := fun x hx ↦ ⟨by linarith [hx.1, hr_pos], by linarith [hx.2, hr_pos]⟩
  have htrap_field : ∀ {F : ℝ → ℝ}, ContDiffOn ℝ 1 F U → F uPlus = 0 → F uMinus = 0 →
      ∀ (T : ℝ) (γ : ℝ → ℝ), 0 < T → γ 0 = uBar →
        (∀ t ∈ Ico 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (F (γ t)) (Ici 0) t) →
        ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro F hF hF_up hF_um T γ hT hγ0 hγ t ht
    have hno_up := forward_ode_avoids_equilibrium hU_open hF (hKU ⟨le_rfl, hu.le⟩) hF_up hT
      (by linarith [huBar_mem.1]) hγ
    have hno_um := forward_ode_avoids_equilibrium hU_open hF (hKU ⟨hu.le, le_rfl⟩) hF_um hT
      (by linarith [huBar_mem.2]) hγ
    have hγ_cont : ContinuousOn γ (Ico 0 T) := fun s hs ↦
      ((hγ s hs).2.continuousWithinAt).mono fun q hq ↦ hq.1
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt
      obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc' ht.1 (hγ_cont.mono hsub)
        ⟨(not_le.mp hlt).le, hγ0.symm ▸ huBar_mem.1.le⟩
      exact hno_up s (hsub hs) hseq
    · by_contra hlt
      obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc ht.1 (hγ_cont.mono hsub)
        ⟨hγ0.symm ▸ huBar_mem.2.le, (not_le.mp hlt).le⟩
      exact hno_um s (hsub hs) hseq
  obtain ⟨γ_fwd, hfwd0, hfwd, -⟩ := ODE.existsUnique_globalForward_of_compactTrapping hU_open
    hP_cd.neg (hKU ⟨huBar_mem.1.le, huBar_mem.2.le⟩) isCompact_Icc hKU
    (htrap_field hP_cd.neg (by simp [hP_up]) (by simp [hP_um]))
  obtain ⟨γ_bwd, hbwd0, hbwd, -⟩ := ODE.existsUnique_globalForward_of_compactTrapping hU_open
    hP_cd (hKU ⟨huBar_mem.1.le, huBar_mem.2.le⟩) isCompact_Icc hKU (htrap_field hP_cd hP_up hP_um)
  let v : ℝ → ℝ := fun ζ ↦ if 0 ≤ ζ then γ_fwd ζ else γ_bwd (-ζ)
  have hv_ode : ∀ ζ : ℝ, HasDerivAt v (-P (v ζ)) ζ := fun ζ ↦ by
    rcases lt_trichotomy ζ 0 with hneg | rfl | hpos
    · have hcomp : HasDerivAt (fun s ↦ γ_bwd (-s)) (-P (γ_bwd (-ζ))) ζ :=
        ((hbwd (-ζ) (mem_Ici.mpr (by linarith))).2.2.comp ζ
          (hasDerivAt_id ζ).neg).congr_deriv (by ring)
      have hv_eq : v ζ = γ_bwd (-ζ) := by simp [v, not_le.mpr hneg]
      rw [hv_eq]
      exact hcomp.congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hneg) fun s hs ↦ by simp [v, not_le.mpr hs])
    · have hd_fwd : HasDerivWithinAt v (-P (v 0)) (Ici 0) 0 := by
        have hv0 : v 0 = γ_fwd 0 := by simp [v]
        rw [hv0]
        exact ((hfwd 0 le_rfl).2.2.hasDerivWithinAt).congr
          (fun s hs ↦ by simp [v, mem_Ici.mp hs]) hv0
      have hd_bwd : HasDerivWithinAt v (-P (v 0)) (Iic 0) 0 := by
        have h1 : HasDerivAt γ_bwd (P (γ_bwd (-0))) (-0) := by
          simpa only [neg_zero] using (hbwd 0 le_rfl).2.2
        have hcomp : HasDerivWithinAt (fun s ↦ γ_bwd (-s)) (-P (γ_bwd (-0))) (Iic 0) 0 :=
          ((h1.comp 0 (hasDerivAt_id 0).neg).congr_deriv (by ring)).hasDerivWithinAt
        have hv0 : v 0 = γ_bwd (-0) := by simp [v, hfwd0, hbwd0]
        rw [hv0]
        refine hcomp.congr (fun s hs ↦ ?_) hv0
        rcases eq_or_lt_of_le (mem_Iic.mp hs) with rfl | hlt
        · simp [v, hfwd0, hbwd0]
        · simp [v, not_le.mpr hlt]
      have hun := hd_bwd.union hd_fwd
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hun
    · have hv_eq : v ζ = γ_fwd ζ := by simp [v, hpos.le]
      rw [hv_eq]
      exact (hfwd ζ hpos.le).2.2.congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hpos) fun s hs ↦ by simp [v, le_of_lt hs])
  have hv_mem_Ioo : ∀ ζ : ℝ, v ζ ∈ Ioo uPlus uMinus := fun ζ ↦ by
    rcases le_or_gt 0 ζ with hnn | hneg
    · have hno_up := forward_ode_avoids_equilibrium hU_open hP_cd.neg (hKU ⟨le_rfl, hu.le⟩)
        (by simp [hP_up]) (by linarith : 0 < ζ + 1) (by linarith [hfwd0, huBar_mem.1])
        (fun t ht ↦ ⟨(hfwd t ht.1).1, (hfwd t ht.1).2.2.hasDerivWithinAt⟩) ζ ⟨hnn, by linarith⟩
      have hno_um := forward_ode_avoids_equilibrium hU_open hP_cd.neg (hKU ⟨hu.le, le_rfl⟩)
        (by simp [hP_um]) (by linarith : 0 < ζ + 1) (by linarith [hfwd0, huBar_mem.2])
        (fun t ht ↦ ⟨(hfwd t ht.1).1, (hfwd t ht.1).2.2.hasDerivWithinAt⟩) ζ ⟨hnn, by linarith⟩
      have hK := (hfwd ζ hnn).2.1
      simpa [v, hnn] using ⟨lt_of_le_of_ne hK.1 hno_up.symm, lt_of_le_of_ne hK.2 hno_um⟩
    · have hno_up := forward_ode_avoids_equilibrium hU_open hP_cd (hKU ⟨le_rfl, hu.le⟩)
        hP_up (by linarith : 0 < -ζ + 1) (by linarith [hbwd0, huBar_mem.1])
        (fun t ht ↦ ⟨(hbwd t ht.1).1, (hbwd t ht.1).2.2.hasDerivWithinAt⟩) (-ζ)
        ⟨by linarith, by linarith⟩
      have hno_um := forward_ode_avoids_equilibrium hU_open hP_cd (hKU ⟨hu.le, le_rfl⟩)
        hP_um (by linarith : 0 < -ζ + 1) (by linarith [hbwd0, huBar_mem.2])
        (fun t ht ↦ ⟨(hbwd t ht.1).1, (hbwd t ht.1).2.2.hasDerivWithinAt⟩) (-ζ)
        ⟨by linarith, by linarith⟩
      have hK := (hbwd (-ζ) (mem_Ici.mpr (by linarith))).2.1
      simpa [v, not_le.mpr hneg] using
        ⟨lt_of_le_of_ne hK.1 hno_up.symm, lt_of_le_of_ne hK.2 hno_um⟩
  have hv_diff : Differentiable ℝ v := fun ζ ↦ (hv_ode ζ).differentiableAt
  have hv_deriv_eq : ∀ ζ : ℝ, deriv v ζ = -P (v ζ) := fun ζ ↦ (hv_ode ζ).deriv
  have hP_cont_Ioo : ∀ L ∈ Ioo uPlus uMinus, ContinuousAt (fun x ↦ -P x) L := fun L hL ↦
    hP_cd.neg.continuousOn.continuousAt (hU_open.mem_nhds (hKU ⟨hL.1.le, hL.2.le⟩))
  have hv_c1 : ContDiff ℝ 1 v := by
    rw [contDiff_one_iff_deriv]
    refine ⟨hv_diff, continuous_iff_continuousAt.mpr fun ζ ↦ ?_⟩
    rw [show deriv v = fun s ↦ -P (v s) from funext hv_deriv_eq]
    exact (hP_cont_Ioo (v ζ) (hv_mem_Ioo ζ)).comp hv_diff.continuous.continuousAt
  have hv_anti : Antitone v := antitone_of_deriv_nonpos hv_diff fun ζ ↦ by
    rw [hv_deriv_eq ζ]; exact neg_nonpos.mpr (hP_pos_Ioo (v ζ) (hv_mem_Ioo ζ)).le
  have hv_top : Tendsto v atTop (𝓝 uPlus) := by
    have hconv := tendsto_atTop_ciInf hv_anti
      ⟨uPlus, forall_mem_range.mpr fun ζ ↦ (hv_mem_Ioo ζ).1.le⟩
    set L := ⨅ ζ : ℝ, v ζ
    have hL_ge : uPlus ≤ L := le_ciInf fun ζ ↦ (hv_mem_Ioo ζ).1.le
    have hL_lt : L < uMinus := (ciInf_le ⟨uPlus, forall_mem_range.mpr fun ζ ↦
      (hv_mem_Ioo ζ).1.le⟩ 0).trans_lt (hv_mem_Ioo 0).2
    by_cases hEq : uPlus = L
    · rwa [hEq]
    · exfalso
      have hL_mem : L ∈ Ioo uPlus uMinus := ⟨lt_of_le_of_ne hL_ge hEq, hL_lt⟩
      have hPL : 0 < P L := hP_pos_Ioo L hL_mem
      obtain ⟨Z, hZ⟩ := eventually_atTop.mp
        (((hP_cont_Ioo L hL_mem).tendsto.comp hconv).eventually
          (Iic_mem_nhds (by linarith : -P L < -P L / 2)))
      set ζ := Z + 2 * (v Z - uPlus) / P L + 1
      have hZ_lt : Z < ζ := by
        dsimp only [ζ]; linarith [div_pos (mul_pos two_pos (sub_pos.mpr (hv_mem_Ioo Z).1)) hPL]
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope v (fun s ↦ -P (v s)) hZ_lt
        hv_diff.continuous.continuousOn fun s _ ↦ hv_ode s
      have hslope : v ζ - v Z = -P (v ξ) * (ζ - Z) := by
        have h := congrArg (fun q ↦ q * (ζ - Z)) hξ_eq.symm
        rwa [div_mul_cancel₀ _ (sub_pos.mpr hZ_lt).ne'] at h
      have hmul : -P (v ξ) * (ζ - Z) ≤ (-P L / 2) * (ζ - Z) :=
        mul_le_mul_of_nonneg_right (hZ ξ hξ.1.le) (sub_pos.mpr hZ_lt).le
      have hval_lt : (-P L / 2) * (ζ - Z) < uPlus - v Z := by
        have hm := mul_lt_mul_of_neg_left (show 2 * (v Z - uPlus) / P L < ζ - Z by
          dsimp only [ζ]; linarith) (by linarith : -P L / 2 < 0)
        have heq : (-P L / 2) * (2 * (v Z - uPlus) / P L) = uPlus - v Z := by
          field_simp [hPL.ne']; ring
        linarith
      linarith [(hv_mem_Ioo ζ).1]
  have hv_bot : Tendsto v atBot (𝓝 uMinus) := by
    have hconv := tendsto_atBot_ciSup hv_anti
      ⟨uMinus, forall_mem_range.mpr fun ζ ↦ (hv_mem_Ioo ζ).2.le⟩
    set L := ⨆ ζ : ℝ, v ζ
    have hL_le : L ≤ uMinus := ciSup_le fun ζ ↦ (hv_mem_Ioo ζ).2.le
    have hL_gt : uPlus < L := (hv_mem_Ioo 0).1.trans_le
      (le_ciSup ⟨uMinus, forall_mem_range.mpr fun ζ ↦ (hv_mem_Ioo ζ).2.le⟩ 0)
    by_cases hEq : L = uMinus
    · rwa [← hEq]
    · exfalso
      have hL_mem : L ∈ Ioo uPlus uMinus := ⟨hL_gt, lt_of_le_of_ne hL_le hEq⟩
      have hPL : 0 < P L := hP_pos_Ioo L hL_mem
      obtain ⟨Z, hZ⟩ := eventually_atBot.mp
        (((hP_cont_Ioo L hL_mem).tendsto.comp hconv).eventually
          (Iic_mem_nhds (by linarith : -P L < -P L / 2)))
      set ζ := Z - 2 * (uMinus - v Z) / P L - 1
      have hζ_lt : ζ < Z := by
        dsimp only [ζ]; linarith [div_pos (mul_pos two_pos (sub_pos.mpr (hv_mem_Ioo Z).2)) hPL]
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope v (fun s ↦ -P (v s)) hζ_lt
        hv_diff.continuous.continuousOn fun s _ ↦ hv_ode s
      have hslope : v Z - v ζ = -P (v ξ) * (Z - ζ) := by
        have h := congrArg (fun q ↦ q * (Z - ζ)) hξ_eq.symm
        rwa [div_mul_cancel₀ _ (sub_pos.mpr hζ_lt).ne'] at h
      have hmul : -P (v ξ) * (Z - ζ) ≤ (-P L / 2) * (Z - ζ) :=
        mul_le_mul_of_nonneg_right (hZ ξ hξ.2.le) (sub_pos.mpr hζ_lt).le
      have hval_lt : (-P L / 2) * (Z - ζ) < v Z - uMinus := by
        have hm := mul_lt_mul_of_neg_left (show 2 * (uMinus - v Z) / P L < Z - ζ by
          dsimp only [ζ]; linarith) (by linarith : -P L / 2 < 0)
        have heq : (-P L / 2) * (2 * (uMinus - v Z) / P L) = v Z - uMinus := by
          field_simp [hPL.ne']; ring
        linarith
      linarith [(hv_mem_Ioo ζ).2]
  refine isZeroDispersionMonotoneTW_iff.mpr ⟨v, isZeroDispersionMonotoneTWSol_iff.mpr
    ⟨hv_c1, hv_anti, hv_bot, hv_top, fun ζ ↦ ?_⟩⟩
  have hflux_eq : rosenauFlux α (P (v ζ)) = -reactionG f uPlus uMinus (v ζ) / ε :=
    (hinv_mem _ (hmap (v ζ) (hKU ⟨(hv_mem_Ioo ζ).1.le, (hv_mem_Ioo ζ).2.le⟩))).2
  rw [rosenauFlux_apply, show P (v ζ) ^ 2 = deriv v ζ ^ 2 by rw [hv_deriv_eq ζ]; ring] at hflux_eq
  have hpow_pos : 0 < (1 + deriv v ζ ^ 2) ^ α := Real.rpow_pos_of_pos (by positivity) α
  have heq1 : ε * P (v ζ) = -reactionG f uPlus uMinus (v ζ) * (1 + deriv v ζ ^ 2) ^ α := by
    field_simp [hε_pos.ne', hpow_pos.ne'] at hflux_eq ⊢; linarith
  linarith [show -ε * deriv v ζ = ε * P (v ζ) by rw [hv_deriv_eq ζ]; ring]

/-- Lemma `\ref{epsmin}` (`MBCG.tex:1080-1131`): for all `\alpha > 1/2`, the zero-dispersion
minimal viscosity `\epsilon_{\min}(\alpha)` equals `H(\alpha)`. -/
theorem epsMinZeroDisp_eq_hadelerRotheH {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α : ℝ} (hu : uPlus < uMinus)
    (hα : 1 / 2 < α) :
    epsMinZeroDisp f uPlus uMinus α = hadelerRotheH (maxNegG f uPlus uMinus) α := by
  rw [epsMinZeroDisp_def]
  set H := hadelerRotheH (maxNegG f uPlus uMinus) α
  have hH_pos : 0 < H := hadelerRotheH_pos (maxNegG_pos hf hf_pos hu) hα
  have hne : {ε : ℝ | 0 < ε ∧ IsZeroDispersionMonotoneTW f uPlus uMinus α ε}.Nonempty :=
    ⟨H + 1, by linarith, exists_zeroDispersionMonotoneTW_of_gt_hadelerRotheH hf hf_pos hu hα
      (by linarith)⟩
  refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (le_csInf hne fun ε hε ↦ ?_)
  · exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨by linarith,
      exists_zeroDispersionMonotoneTW_of_gt_hadelerRotheH hf hf_pos hu hα (by linarith)⟩
  · exact hadelerRotheH_le_of_isZeroDispersionMonotoneTW hf hf_pos hu hα hε.2

end ZeroDispersionThreshold

/-! ### 2. Limit as `\alpha \to 1/2^+` and Repaired Large-`\alpha` Asymptotics -/

section HadelerRotheAsymptotics

/-- As `\alpha \to (1/2)^+`, `H(\alpha) \to S`. -/
theorem tendsto_hadelerRotheH_half_right (S : ℝ) :
    Tendsto (hadelerRotheH S) (𝓝[>] (1 / 2)) (𝓝 S) := by
  have heq : hadelerRotheH S =ᶠ[𝓝[>] (1 / 2)]
      fun α ↦ S * (2 * α) ^ α * Real.exp ((1 / 2 - α) * Real.log (2 * α - 1)) := by
    refine eventually_of_mem self_mem_nhdsWithin fun α (hα : 1 / 2 < α) ↦ ?_
    have hα_pos : 0 < α := by linarith
    have h2am1_pos : 0 < 2 * α - 1 := by linarith
    rw [hadelerRotheH_def, Real.sqrt_eq_rpow, Real.div_rpow hα_pos.le h2am1_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg h2am1_pos.le]
    have hpow2 : 2 ^ α * S * (α ^ α * (2 * α - 1) ^ (-α)) * (2 * α - 1) ^ (1 / 2 : ℝ) =
        S * (2 ^ α * α ^ α) * ((2 * α - 1) ^ (-α) * (2 * α - 1) ^ (1 / 2 : ℝ)) := by ring
    rw [hpow2, ← Real.mul_rpow (by norm_num) hα_pos.le, ← Real.rpow_add h2am1_pos,
      Real.rpow_def_of_pos h2am1_pos]
    congr 2; ring
  have h1 : Tendsto (fun α : ℝ ↦ (2 * α) ^ α) (𝓝[>] (1 / 2)) (𝓝 1) := by
    have hcont : ContinuousAt (fun α : ℝ ↦ (2 * α) ^ α) (1 / 2) :=
      (continuousAt_const.mul continuousAt_id).rpow continuousAt_id (Or.inl (by norm_num))
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun α : ℝ ↦ Real.exp ((1 / 2 - α) * Real.log (2 * α - 1)))
      (𝓝[>] (1 / 2)) (𝓝 1) := by
    have hsub : Tendsto (fun α : ℝ ↦ 2 * α - 1) (𝓝[>] (1 / 2)) (𝓝 0) := by
      have h : ContinuousAt (fun α : ℝ ↦ 2 * α - 1) (1 / 2) :=
        (continuous_const.mul continuous_id).sub continuous_const |>.continuousAt
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have hlog_lim : Tendsto (fun α : ℝ ↦ (2 * α - 1) * Real.log (2 * α - 1))
        (𝓝[>] (1 / 2)) (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_mul_log.continuousAt.tendsto.comp hsub
    have hexp_arg : Tendsto (fun α : ℝ ↦ (1 / 2 - α) * Real.log (2 * α - 1))
        (𝓝[>] (1 / 2)) (𝓝 0) := by
      rw [show (fun α : ℝ ↦ (1 / 2 - α) * Real.log (2 * α - 1)) =
          fun α ↦ (-1 / 2) * ((2 * α - 1) * Real.log (2 * α - 1)) from funext fun α ↦ by ring]
      simpa using (tendsto_const_nhds (x := (-1 / 2 : ℝ))).mul hlog_lim
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hexp_arg
  have hprod : Tendsto (fun α : ℝ ↦ S * (2 * α) ^ α *
      Real.exp ((1 / 2 - α) * Real.log (2 * α - 1))) (𝓝[>] (1 / 2)) (𝓝 S) := by
    simpa only [mul_one] using (h1.const_mul S).mul h2
  exact hprod.congr' (by filter_upwards [heq] with α hα; exact hα.symm)

private lemma log_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    0 ≤ -Real.log (1 - u) - u ∧ -Real.log (1 - u) - u ≤ u ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - t
  let ψ : ℝ → ℝ := fun t ↦ t ^ 2 - φ t
  have hφ_d : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt φ (t / (1 - t)) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_id t).const_sub 1).congr_deriv (by ring)
    refine (((hd1.log h1t.ne').neg).sub (hasDerivAt_id t)).congr_deriv ?_
    field_simp [h1t.ne']; ring
  have hφ_mono : MonotoneOn φ (Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hφ_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hφ_d t ht').deriv]
        exact div_nonneg ht'.1 (by linarith [ht'.2]))
  have hψ_d : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt ψ (2 * t - t / (1 - t)) t := fun t ht ↦
    ((hasDerivAt_pow 2 t).fun_sub (hφ_d t ht)).congr_deriv (by simp)
  have hψ_mono : MonotoneOn ψ (Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hψ_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hψ_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Ioo (0 : ℝ) (1 / 2) := interior_Icc (a := (0 : ℝ)) (b := 1 / 2) ▸ ht
        have h1t : 0 < 1 - t := by linarith [ht'.2]
        rw [(hψ_d t ⟨ht'.1.le, ht'.2.le⟩).deriv,
          show 2 * t - t / (1 - t) = t * (1 - 2 * t) / (1 - t) by field_simp [h1t.ne']; ring]
        exact div_nonneg (mul_nonneg ht'.1.le (by linarith [ht'.2])) h1t.le)
  have h1 := hφ_mono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  have h2 := hψ_mono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  simp only [φ, ψ, sub_zero, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h1 h2
  exact ⟨h1, by linarith⟩

private lemma hadelerRotheH_eq_asymp_mul_exp (S : ℝ) {α : ℝ} (hα : 1 ≤ α) :
    let w := -(1 / (4 * α)) + (α - 1 / 2) * (-Real.log (1 - 1 / (2 * α)) - 1 / (2 * α))
    hadelerRotheH S α = S * Real.sqrt (2 * Real.exp 1) * Real.sqrt α * Real.exp w ∧
      -(1 / (4 * α)) ≤ w ∧ w ≤ 0 := by
  intro w
  have hα_pos : 0 < α := by linarith
  have h2am1_pos : 0 < 2 * α - 1 := by linarith
  have hu_pos : 0 < 1 - 1 / (2 * α) := by
    have : 1 / (2 * α) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one two_pos (by linarith)
    linarith
  have h1u_eq : 1 - 1 / (2 * α) = (2 * α - 1) / (2 * α) := by field_simp [hα_pos.ne']
  have hsqrt_eq : Real.sqrt (2 * α - 1) =
      Real.sqrt 2 * Real.sqrt α * (1 - 1 / (2 * α)) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul zero_le_two, ← Real.sqrt_mul (by positivity), h1u_eq]
    congr 1; field_simp [hα_pos.ne']
  have hpow_eq : 2 ^ α * (α / (2 * α - 1)) ^ α = (1 - 1 / (2 * α)) ^ (-α) := by
    rw [Real.div_rpow hα_pos.le h2am1_pos.le, ← mul_div_assoc,
      ← Real.mul_rpow (by norm_num) hα_pos.le, ← Real.div_rpow (by positivity) h2am1_pos.le,
      ← inv_div (2 * α - 1) (2 * α), ← h1u_eq, Real.inv_rpow hu_pos.le,
      ← Real.rpow_neg hu_pos.le]
  have hexp_half : Real.exp (1 / 2 : ℝ) = Real.sqrt (Real.exp 1) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos 1).le (Real.exp_pos _).le,
      ← Real.exp_add]
    norm_num
  have hw_eq : -(α - 1 / 2) * Real.log (1 - 1 / (2 * α)) = 1 / 2 + w := by
    dsimp only [w]; field_simp [hα_pos.ne']; ring
  have hH_eq : hadelerRotheH S α = S * Real.sqrt (2 * Real.exp 1) * Real.sqrt α * Real.exp w := by
    rw [hadelerRotheH_def, hsqrt_eq]
    calc 2 ^ α * S * (α / (2 * α - 1)) ^ α *
          (Real.sqrt 2 * Real.sqrt α * (1 - 1 / (2 * α)) ^ (1 / 2 : ℝ))
        = S * (2 ^ α * (α / (2 * α - 1)) ^ α) * (1 - 1 / (2 * α)) ^ (1 / 2 : ℝ) *
            (Real.sqrt 2 * Real.sqrt α) := by ring
      _ = S * ((1 - 1 / (2 * α)) ^ (-α) * (1 - 1 / (2 * α)) ^ (1 / 2 : ℝ)) *
            (Real.sqrt 2 * Real.sqrt α) := by rw [hpow_eq, mul_assoc S]
      _ = S * Real.exp (-(α - 1 / 2) * Real.log (1 - 1 / (2 * α))) *
            (Real.sqrt 2 * Real.sqrt α) := by
          rw [← Real.rpow_add hu_pos, show -α + 1 / 2 = -(α - 1 / 2) by ring,
            Real.rpow_def_of_pos hu_pos, mul_comm (Real.log _)]
      _ = S * (Real.sqrt 2 * Real.exp (1 / 2)) * Real.sqrt α * Real.exp w := by
          rw [hw_eq, Real.exp_add]; ring
      _ = S * Real.sqrt (2 * Real.exp 1) * Real.sqrt α * Real.exp w := by
          rw [Real.sqrt_mul zero_le_two, hexp_half]
  obtain ⟨hlog_lo, hlog_hi⟩ := log_one_sub_bounds (u := 1 / (2 * α)) (by positivity)
    (div_le_div_of_nonneg_left zero_le_one two_pos (by linarith))
  have hw_lo : -(1 / (4 * α)) ≤ w := by
    have h1 : 0 ≤ (α - 1 / 2) * (-Real.log (1 - 1 / (2 * α)) - 1 / (2 * α)) :=
      mul_nonneg (by linarith) hlog_lo
    dsimp only [w]; linarith
  have hw_hi : w ≤ 0 := by
    have hm1 := mul_le_mul_of_nonneg_left hlog_hi (by linarith : 0 ≤ α - 1 / 2)
    have hm2 := mul_le_mul_of_nonneg_right (by linarith : α - 1 / 2 ≤ α) (sq_nonneg (1 / (2 * α)))
    have h2 : α * (1 / (2 * α)) ^ 2 = 1 / (4 * α) := by field_simp [hα_pos.ne']; ring
    dsimp only [w]; linarith
  exact ⟨hH_eq, hw_lo, hw_hi⟩

/-- Repaired asymptotics (`MBCG.tex:1136-1139`):
`H(\alpha) - S\sqrt{2e}\sqrt{\alpha} = O(1/\sqrt{\alpha})` as `\alpha \to \infty`. -/
theorem hadelerRotheH_asymptotics_repaired (S : ℝ) :
    IsBigO atTop (fun α ↦ hadelerRotheH S α - S * Real.sqrt (2 * Real.exp 1) * Real.sqrt α)
      (fun α ↦ 1 / Real.sqrt α) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|S| * Real.sqrt (2 * Real.exp 1) / 4, eventually_atTop.mpr ⟨1, fun α hα ↦ ?_⟩⟩
  obtain ⟨hH_eq, hw_lo, hw_hi⟩ := hadelerRotheH_eq_asymp_mul_exp S hα
  set w := -(1 / (4 * α)) + (α - 1 / 2) * (-Real.log (1 - 1 / (2 * α)) - 1 / (2 * α))
  have hexp_le : Real.exp w ≤ 1 := Real.exp_le_one_iff.mpr hw_hi
  have hexp_ge : 1 + w ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
  have habs_exp : |Real.exp w - 1| ≤ 1 / (4 * α) := by rw [abs_of_nonpos (by linarith)]; linarith
  have hα_pos : 0 < α := by linarith
  have hsq_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  have hdiv_eq : Real.sqrt α * (1 / (4 * α)) = (1 / 4) * (1 / Real.sqrt α) := by
    have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα_pos.le
    field_simp [hα_pos.ne', hsq_pos.ne']
    rw [hsq]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hH_eq,
    show S * Real.sqrt (2 * Real.exp 1) * Real.sqrt α * Real.exp w -
        S * Real.sqrt (2 * Real.exp 1) * Real.sqrt α =
      S * Real.sqrt (2 * Real.exp 1) * Real.sqrt α * (Real.exp w - 1) by ring]
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt α)]
  calc |S| * Real.sqrt (2 * Real.exp 1) * Real.sqrt α * |Real.exp w - 1|
      ≤ |S| * Real.sqrt (2 * Real.exp 1) * Real.sqrt α * (1 / (4 * α)) := by gcongr
    _ = (|S| * Real.sqrt (2 * Real.exp 1) / 4) * (1 / Real.sqrt α) := by
        rw [mul_assoc (|S| * Real.sqrt (2 * Real.exp 1)), hdiv_eq]; ring

/-- For `S \ne 0`, `H(\alpha) / (S \sqrt{2e}\sqrt{\alpha}) \to 1` as `\alpha \to \infty`. -/
theorem hadelerRotheH_ratio_tendsto_one {S : ℝ} (hS : S ≠ 0) :
    Tendsto (fun α ↦ hadelerRotheH S α / (S * Real.sqrt (2 * Real.exp 1) * Real.sqrt α))
      atTop (𝓝 1) := by
  let wFn : ℝ → ℝ := fun α ↦
    -(1 / (4 * α)) + (α - 1 / 2) * (-Real.log (1 - 1 / (2 * α)) - 1 / (2 * α))
  have hw_lim : Tendsto wFn atTop (𝓝 0) := by
    have hlo_lim : Tendsto (fun α : ℝ ↦ -(1 / (4 * α))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))).neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds
      (eventually_atTop.mpr ⟨1, fun α hα ↦ (hadelerRotheH_eq_asymp_mul_exp S hα).2.1⟩)
      (eventually_atTop.mpr ⟨1, fun α hα ↦ (hadelerRotheH_eq_asymp_mul_exp S hα).2.2⟩)
  have hexp_lim : Tendsto (fun α ↦ Real.exp (wFn α)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hw_lim
  refine hexp_lim.congr' (eventually_atTop.mpr ⟨1, fun α hα ↦ ?_⟩)
  obtain ⟨hH_eq, -, -⟩ := hadelerRotheH_eq_asymp_mul_exp S hα
  have hden_ne : S * Real.sqrt (2 * Real.exp 1) * Real.sqrt α ≠ 0 :=
    mul_ne_zero (mul_ne_zero hS (Real.sqrt_pos.mpr (by positivity)).ne')
      (Real.sqrt_pos.mpr (by linarith)).ne'
  dsimp only
  rw [hH_eq, mul_div_cancel_left₀ _ hden_ne]

/-- Counterexample to the unscaled formula in `MBCG.tex:1138`: whenever `S \ne 1`,
`H(\alpha) - \sqrt{2e}\sqrt{\alpha}` is not `O(1/\sqrt{\alpha})` as `\alpha \to \infty`. -/
theorem hadelerRotheH_asymptotics_counterexample {S : ℝ} (hS : S ≠ 1) :
    ¬ IsBigO atTop (fun α ↦ hadelerRotheH S α - Real.sqrt (2 * Real.exp 1) * Real.sqrt α)
      (fun α ↦ 1 / Real.sqrt α) := by
  intro hbig
  have hdiff := (hadelerRotheH_asymptotics_repaired S).sub hbig
  have heq : (fun α ↦ (hadelerRotheH S α - S * Real.sqrt (2 * Real.exp 1) * Real.sqrt α) -
      (hadelerRotheH S α - Real.sqrt (2 * Real.exp 1) * Real.sqrt α)) =
      fun α ↦ (1 - S) * Real.sqrt (2 * Real.exp 1) * Real.sqrt α := funext fun α ↦ by ring
  rw [heq, Asymptotics.isBigO_iff] at hdiff
  obtain ⟨c, hc⟩ := hdiff
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  set A := |(1 - S) * Real.sqrt (2 * Real.exp 1)|
  have hA_pos : 0 < A := abs_pos.mpr (mul_ne_zero (sub_ne_zero.mpr hS.symm)
    (Real.sqrt_pos.mpr (by positivity)).ne')
  set α := max (max N 1) (|c| / A + 1)
  have hα_ge1 : 1 ≤ α := (le_max_right _ _).trans (le_max_left _ _)
  have hbd := hN α ((le_max_left _ _).trans (le_max_left _ _))
  have hsq_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hsq_pos.le,
    abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt α)] at hbd
  have hmul := mul_le_mul_of_nonneg_right hbd hsq_pos.le
  rw [mul_assoc, Real.mul_self_sqrt (by linarith : 0 ≤ α), mul_assoc c,
    one_div_mul_cancel hsq_pos.ne', mul_one] at hmul
  have hlt_mul : |c| < A * α :=
    (div_lt_iff₀' hA_pos).mp (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  dsimp only [A] at hlt_mul
  linarith [le_abs_self c]

/-- Concrete Burgers-flux example (`f(v) = v^2 / 2`, `u_+ = 0`, `u_- = 2`): `S = 1/2`. -/
theorem maxNegG_burgers_zero_two : maxNegG (fun v : ℝ ↦ v ^ 2 / 2) 0 2 = 1 / 2 := by
  have hwave : waveSpeed (fun v : ℝ ↦ v ^ 2 / 2) 0 2 = 1 := by rw [waveSpeed_apply]; norm_num
  have hg_eq : ∀ v : ℝ, -reactionG (fun v : ℝ ↦ v ^ 2 / 2) 0 2 v =
      1 / 2 - (v - 1) ^ 2 / 2 := fun v ↦ by rw [reactionG_apply, hwave]; ring
  rw [maxNegG_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨-reactionG (fun v : ℝ ↦ v ^ 2 / 2) 0 2 1,
      ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
    rintro y ⟨v, -, rfl⟩
    dsimp only; rw [hg_eq]; linarith [sq_nonneg (v - 1)]
  · refine le_csSup ⟨1 / 2, ?_⟩
      ⟨1, ⟨by norm_num, by norm_num⟩, by dsimp only; rw [hg_eq]; norm_num⟩
    rintro y ⟨v, -, rfl⟩
    dsimp only; rw [hg_eq]; linarith [sq_nonneg (v - 1)]

/-- Concrete counterexample for `f(v) = v^2 / 2`, `u_+ = 0`, `u_- = 2`, where `S = 1/2 \ne 1`. -/
theorem hadelerRotheH_asymptotics_counterexample_burgers :
    ¬ IsBigO atTop
      (fun α ↦ hadelerRotheH (maxNegG (fun v : ℝ ↦ v ^ 2 / 2) 0 2) α -
        Real.sqrt (2 * Real.exp 1) * Real.sqrt α)
      (fun α ↦ 1 / Real.sqrt α) := by
  rw [maxNegG_burgers_zero_two]
  exact hadelerRotheH_asymptotics_counterexample (by norm_num)

end HadelerRotheAsymptotics

/-! ### 3. Strict Inequality `\tilde{\epsilon}(\alpha) < \epsilon_{\min}(\alpha)` -/

section EpsTildeInequality

/-- Corollary `\ref{epsineq}` (`MBCG.tex:1154-1158`): for all `\alpha > 1/2`,
`\tilde{\epsilon}(\alpha) = \inf_{\delta > 0} \epsilon_{\min}(\alpha, \delta) <
\epsilon_{\min}(\alpha)`. -/
theorem epsTilde_lt_epsMinZeroDisp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α : ℝ} (hu : uPlus < uMinus)
    (hα : 1 / 2 < α) :
    epsTilde f uPlus uMinus α < epsMinZeroDisp f uPlus uMinus α := by
  have hα_nn : 0 ≤ α := by linarith
  set H := hadelerRotheH (maxNegG f uPlus uMinus) α
  have hH_pos : 0 < H := hadelerRotheH_pos (maxNegG_pos hf hf_pos hu) hα
  obtain ⟨δ₀, hδ₀, hsm⟩ := smdelta_case2 hf hf_pos hu hα
  set a := -deriv (reactionG f uPlus uMinus) uPlus
  have ha_pos : 0 < a := neg_pos.mpr (deriv_reactionG_uPlus_neg hf hf_pos hu)
  set δ := min (δ₀ / 2) (H ^ 2 / (8 * a))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (div_pos (sq_pos_of_pos hH_pos) (by positivity))
  obtain ⟨hex, hmain_all⟩ := hsm δ ⟨hδ_pos, (min_le_left _ _).trans_lt (half_lt_self hδ₀)⟩
  have hlin_lt : linearThreshold f uPlus uMinus δ < H := by
    have hsq : linearThreshold f uPlus uMinus δ ^ 2 = 4 * δ * a := by
      rw [linearThreshold_def]
      calc (2 * Real.sqrt δ * Real.sqrt a) ^ 2
          = 4 * Real.sqrt δ ^ 2 * Real.sqrt a ^ 2 := by ring
        _ = 4 * δ * a := by rw [Real.sq_sqrt hδ_pos.le, Real.sq_sqrt ha_pos.le]
    have h1 : 4 * δ * a ≤ H ^ 2 / 2 := by
      have hm := mul_le_mul_of_nonneg_right (min_le_right (δ₀ / 2) (H ^ 2 / (8 * a))) ha_pos.le
      have heq : (H ^ 2 / (8 * a)) * a = H ^ 2 / 8 := by field_simp [ha_pos.ne']
      linarith
    nlinarith [sq_pos_of_pos hH_pos, linearThreshold_pos hf hf_pos hu hδ_pos]
  have hle : epsMin f uPlus uMinus α δ ≤ H :=
    (isMonotoneTravellingWave_iff_epsMin_le hf hf_pos hu hα_nn hδ_pos hH_pos.le).mp hex
  have hlt : epsMin f uPlus uMinus α δ < H := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨v, hv⟩ := isMonotoneTravellingWave_iff.mp hex
    have hmain := hmain_all v hv
    have hside := approachesSide_at_epsMin hf hf_pos hu hα_nn hδ_pos
      (by
        rwa [heq] :
          IsMonotoneTravellingWaveSol f uPlus uMinus α δ (epsMin f uPlus uMinus α δ) v)
    rw [heq] at hside
    exact not_both_approachesMain_and_approachesSide hf hf_pos hu hδ_pos hlin_lt ⟨hmain, hside⟩
  have htilde_le : epsTilde f uPlus uMinus α ≤ epsMin f uPlus uMinus α δ := by
    rw [epsTilde_def]
    refine csInf_le ⟨0, ?_⟩ ⟨δ, hδ_pos, rfl⟩
    rintro y ⟨d, hd, rfl⟩
    exact (epsMin_pos hf hf_pos hu hα_nn hd).le
  rw [epsMinZeroDisp_eq_hadelerRotheH hf hf_pos hu hα]
  exact htilde_le.trans_lt hlt

end EpsTildeInequality

end Papers.arxiv_2408_14631

end
