module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh J. Bagul, Bharti O. Fande,
   "Classical exponential bounds for p-generalized circular and hyperbolic functions",
   arXiv:2403.09649 (v1), https://arxiv.org/abs/2403.09649v1, DOI:
   https://doi.org/10.5831/hmj.2025.47.1.34. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GeneralizedSine
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import PaperLib.Analysis.Calculus.MonotoneRatio.LHopital
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalized Circular and Hyperbolic Preliminaries and Auxiliary Monotonicity Lemmas

This module formalizes the preliminary theory of one-parameter $p$-generalized circular and
hyperbolic functions, the Anderson--Vamanamurthy--Vuorinen monotone l'Hôpital rule, and the
monotonicity lemmas for $x / \tan_p x$ and $x / \tanh_p x$ from Yogesh J. Bagul and Bharti O.
Fande, *Classical exponential bounds for $p$-generalized circular and hyperbolic functions*
(`arXiv:2403.09649v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_09649.arcsinP_eq_integral_of_mem_Icc`,
  `Papers.arxiv_2403_09649.arcsinP_one_eq_piP_div_two`,
  `Papers.arxiv_2403_09649.strictMonoOn_sinP_Icc_zero`,
  `Papers.arxiv_2403_09649.two_lt_piP`, `Papers.arxiv_2403_09649.cosP_eq_rpow_one_sub_sinP`,
  `Papers.arxiv_2403_09649.strictAntiOn_cosP_Icc`, `Papers.arxiv_2403_09649.hasDerivAt_cosP`,
  `Papers.arxiv_2403_09649.hasDerivAt_cosP_of_mem_Ico`,
  `Papers.arxiv_2403_09649.hasDerivAt_cosP_piP_div_two_of_le_two`,
  `Papers.arxiv_2403_09649.not_differentiableAt_cosP_piP_div_two`,
  `Papers.arxiv_2403_09649.cosP_eq_zero_iff`: circular calculus, monotonicity, and zero locus.
* `Papers.arxiv_2403_09649.tanP`, `Papers.arxiv_2403_09649.secP`,
  `Papers.arxiv_2403_09649.hasDerivAt_tanP`,
  `Papers.arxiv_2403_09649.hasDerivAt_tanP_of_mem_Ico`,
  `Papers.arxiv_2403_09649.secP_rpow_eq_one_add_tanP_rpow`,
  `Papers.arxiv_2403_09649.hasDerivAt_secP_of_mem_Ico`: generalized tangent and secant functions.
* `Papers.arxiv_2403_09649.arcsinhP`, `Papers.arxiv_2403_09649.sinhP`,
  `Papers.arxiv_2403_09649.coshP`, `Papers.arxiv_2403_09649.tanhP`,
  `Papers.arxiv_2403_09649.sechP`: generalized hyperbolic functions for $p > 0$, their inverse
  and Pythagorean relations, derivatives for $p > 1$, and specializations at $p \in \{1, 2\}$.
* `Papers.arxiv_2403_09649.monotone_lhopital_monotoneOn`,
  `Papers.arxiv_2403_09649.monotone_lhopital_antitoneOn`,
  `Papers.arxiv_2403_09649.monotone_lhopital_strictMonoOn`,
  `Papers.arxiv_2403_09649.monotone_lhopital_strictAntiOn`,
  `Papers.arxiv_2403_09649.strictAntiOn_div_tanP`,
  `Papers.arxiv_2403_09649.strictMonoOn_div_tanhP`,
  `Papers.arxiv_2403_09649.divTanhPExt`,
  `Papers.arxiv_2403_09649.strictMonoOn_divTanhPExt_Ici`: monotone l'Hôpital rules and strict
  monotonicity of $x / \tan_p x$ and $x / \tanh_p x$.
* `Papers.arxiv_2403_09649.exp_bounds_and_best_of_strictAntiOn_log_div`,
  `Papers.arxiv_2403_09649.exp_bounds_and_best_of_strictMonoOn_log_div`: sharp exponential bounds
  and best-possible-constant optimality from strict monotonicity of $\ln \Phi(x) / x^p$.

## Source correspondence

* Section 1 (`\label{sec1}`, lines 74–79): `arcsinP_eq_integral_of_mem_Icc`,
  `arcsinP_one_eq_piP_div_two`, `strictMonoOn_sinP_Icc_zero`, `two_lt_piP`,
  `sinP_lt_self_of_mem_Ioo`.
* Section 2, circular preliminaries (lines 85–101): `cosP_eq_rpow_one_sub_sinP`,
  `cosP_rpow_add_sinP_rpow`, `strictAntiOn_cosP_Icc`, `hasDerivAt_cosP`,
  `hasDerivAt_cosP_of_mem_Ico`, `hasDerivAt_cosP_piP_div_two_of_le_two`,
  `not_differentiableAt_cosP_piP_div_two`, `cosP_eq_zero_iff`, `tanP`, `tanP_def`, `tanP_zero`,
  `tanP_neg`, `tanP_two`, `tanP_pos_of_mem_Ioo`, `tanP_nonneg_of_mem_Ico`, `continuousOn_tanP`,
  `hasDerivAt_tanP`, `hasDerivAt_tanP_of_mem_Ico`, `strictMonoOn_tanP`, `secP`, `secP_def`,
  `secP_zero`, `secP_two`, `secP_pos_of_mem_Ioo`, `secP_rpow_eq_one_add_tanP_rpow`,
  `hasDerivAt_secP_of_mem_Ico`, `tendsto_sinP_div_self_nhdsGT_zero`,
  `tendsto_tanP_div_self_nhdsGT_zero`, `tendsto_div_tanP_nhdsGT_zero`.
* Section 2, hyperbolic preliminaries (lines 103–118): `arcsinhP`, `arcsinhP_def`, `arcsinhP_zero`,
  `arcsinhP_neg`, `arcsinhP_of_nonneg`, `hasDerivAt_arcsinhP`, `strictMono_arcsinhP`,
  `bijective_arcsinhP`, `arcsinhP_two`, `arcsinhP_one_of_nonneg`, `sinhP`, `sinhP_def`,
  `arcsinhP_sinhP`, `sinhP_arcsinhP`, `sinhP_zero`, `sinhP_neg`, `strictMono_sinhP`,
  `continuous_sinhP`, `sinhP_pos_of_pos`, `sinhP_nonneg_of_nonneg`, `sinhP_two`,
  `sinhP_one_of_nonneg`, `self_lt_sinhP_of_pos`, `coshP`, `coshP_def`, `hasDerivAt_sinhP`,
  `coshP_eq_rpow_one_add_abs_sinhP`, `coshP_zero`, `coshP_neg`, `one_le_coshP`, `coshP_pos`,
  `one_lt_coshP_of_ne_zero`, `continuous_coshP`, `coshP_rpow_sub_abs_sinhP_rpow`,
  `coshP_rpow_sub_sinhP_rpow`, `hasDerivAt_coshP`, `hasDerivAt_coshP_of_nonneg`,
  `strictMonoOn_coshP_Ici`, `strictMonoOn_coshP_Ici_of_pos`, `coshP_two`, `coshP_one_of_nonneg`,
  `tanhP`, `sechP`, `tanhP_def`, `sechP_def`, `tanhP_zero`, `sechP_zero`, `tanhP_neg`, `sechP_neg`,
  `tanhP_two`, `sechP_two`, `tanhP_pos_of_pos`, `tanhP_nonneg_of_nonneg`, `sechP_pos`,
  `continuous_tanhP`, `continuous_sechP`, `one_sub_abs_tanhP_rpow_eq_sechP_rpow`,
  `hasDerivAt_tanhP`, `hasDerivAt_tanhP_of_nonneg`, `hasDerivAt_tanhP_eq_sechP_rpow`,
  `hasDerivAt_sechP_of_nonneg`, `tendsto_sinhP_div_self_nhdsGT_zero`,
  `tendsto_div_sinhP_nhdsGT_zero`, `tendsto_tanhP_div_self_nhdsGT_zero`,
  `tendsto_div_tanhP_nhdsGT_zero`.
* Lemma 2.1 (`\label{lemm2.1}`, lines 119–129): `monotone_lhopital_monotoneOn`,
  `monotone_lhopital_antitoneOn`, `monotone_lhopital_strictMonoOn`,
  `monotone_lhopital_strictAntiOn`.
* Lemma 2.2 (`\label{lemm2.2}`, lines 132–144): `strictAntiOn_div_tanP`, `div_tanP_pos`,
  `div_tanP_lt_one`.
* Lemma 2.3 (`\label{lemm2.3}`, lines 146–154): `strictMonoOn_div_tanhP`, `one_lt_div_tanhP`,
  `divTanhPExt`, `divTanhPExt_def`, `divTanhPExt_zero`, `divTanhPExt_of_ne_zero`,
  `strictMonoOn_divTanhPExt_Ici`.
* Section 3 optimality schema: `exp_bounds_and_best_of_strictAntiOn_log_div`,
  `exp_bounds_and_best_of_strictMonoOn_log_div`.

## Formalization Notes

* Section 2 (line 89) states $\frac{d}{dx}\cos_p x = -\cos_p^{2-p} x \sin_p^{p-1} x$ on
  $[0, \pi_p/2]$. The identity holds on $[0, \pi_p/2)$ for every $p > 1$
  (`hasDerivAt_cosP_of_mem_Ico`) and at $x = \pi_p/2$ when $1 < p \le 2$
  (`hasDerivAt_cosP_piP_div_two_of_le_two`), whereas for $p > 2$ the function $\cos_p$ is not
  differentiable at $\pi_p/2$ (`not_differentiableAt_cosP_piP_div_two`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Manifold
open scoped Topology

namespace Papers.arxiv_2403_09649

/-! ### Private calculus helpers -/

/-- For `1 < p`, `s ↦ |s| ^ p` is differentiable on `ℝ` with derivative `p * signedPower p s`. -/
private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * signedPower p s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 s] (fun t : ℝ ↦ (-t) ^ p) := by
      filter_upwards [gt_mem_nhds hs] with t ht
      rw [abs_of_neg ht]
    have hneg : HasDerivAt (fun t : ℝ ↦ (-t) ^ p) (p * (-s) ^ (p - 1) * (-1)) s :=
      (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hs).ne')).comp s (hasDerivAt_id s).neg
    refine hneg.congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [signedPower_of_neg p hs]
    ring
  · rw [signedPower_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hcont : ContinuousAt (fun t : ℝ ↦ |t| ^ (p - 1)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr (sub_pos.mpr hp).le)
    have htend : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_ne_zero.mpr hp.ne')] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ htend
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [mem_compl_singleton_iff] at ht
    have ht0 : 0 < |t| := abs_pos.mpr ht
    rw [slope_def_field, sub_zero, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', sub_zero,
      Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
    calc |t| ^ p / |t| = |t| ^ (p - 1 + 1) / |t| := by ring_nf
      _ = |t| ^ (p - 1) * |t| / |t| := by rw [Real.rpow_add_one ht0.ne']
      _ = |t| ^ (p - 1) := mul_div_cancel_right₀ _ ht0.ne'
      _ ≤ |t| ^ (p - 1) := le_rfl
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 s] (fun t : ℝ ↦ t ^ p) := by
      filter_upwards [lt_mem_nhds hs] with t ht
      rw [abs_of_pos ht]
    have hpos : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * s ^ (p - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    refine hpos.congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [signedPower_of_nonneg hp hs.le]

/-- For `2 < q`, `signedPower q` has derivative `0` at `0`. -/
private lemma hasDerivAt_signedPower_zero {q : ℝ} (hq : 2 < q) :
    HasDerivAt (signedPower q) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : ContinuousAt (fun t : ℝ ↦ |t| ^ (q - 2)) 0 :=
    continuousAt_id.abs.rpow_const (Or.inr (sub_pos.mpr hq).le)
  have htend : Tendsto (fun t : ℝ ↦ |t| ^ (q - 2)) (𝓝[≠] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (sub_pos.mpr hq).ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [mem_compl_singleton_iff] at ht
  rw [slope_def_field, signedPower_zero, sub_zero, sub_zero, signedPower_def,
    mul_div_cancel_right₀ _ ht]

/-- If `HasDerivAt f 1 0` and `f 0 = 0`, then `x ↦ f x / x` tends to `1` along `𝓝[>] 0`. -/
private lemma tendsto_div_self_nhdsGT_zero_of_hasDerivAt_one {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hd : HasDerivAt f 1 0) :
    Tendsto (fun x ↦ f x / x) (𝓝[>] 0) (𝓝 1) := by
  have hsl : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ hx.ne')
  refine hsl.congr fun x ↦ ?_
  rw [slope_def_field, hf0, sub_zero, sub_zero]

/-! ### Circular preliminaries: `arcsin_p`, `π_p`, `sin_p`, and `cos_p` -/

/-- Integral representation of $\arcsin_p$ on $[0, 1]$: for $p > 1$ and $x \in [0, 1]$,
$\arcsin_p(x) = \int_0^x \frac{1}{(1 - t^p)^{1/p}}\,dt$. -/
theorem arcsinP_eq_integral_of_mem_Icc {p x : ℝ} (hp : 1 < p) (hx : x ∈ Set.Icc 0 1) :
    Real.arcsinP p x = ∫ t in (0 : ℝ)..x, 1 / (1 - t ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [Real.arcsinP_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hx.1] at ht
  have htp : t ^ p ≤ 1 := by
    calc t ^ p ≤ 1 ^ p := Real.rpow_le_rpow ht.1 (ht.2.trans hx.2) hp0.le
      _ = 1 := Real.one_rpow p
  rw [abs_of_nonneg ht.1, Real.rpow_neg (sub_nonneg.mpr htp), ← one_div]

/-- Evaluation of $\arcsin_p(1)$ for $p > 1$:
$\arcsin_p(1) = \frac{\pi}{p \sin(\pi / p)} = \frac{\pi_p}{2}$. -/
theorem arcsinP_one_eq_piP_div_two {p : ℝ} (hp : 1 < p) :
    Real.arcsinP p 1 = Real.pi / (p * Real.sin (Real.pi / p)) ∧
      Real.arcsinP p 1 = Real.piP p / 2 := by
  have h1 := Real.arcsinP_one hp
  refine ⟨?_, h1⟩
  rw [h1, Real.piP_def]
  ring

/-- For $p > 1$, $\sin_p$ is strictly increasing on $[0, \pi_p / 2]$. -/
theorem strictMonoOn_sinP_Icc_zero {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (Real.sinP p) (Set.Icc 0 (Real.piP p / 2)) :=
  (Real.strictMonoOn_sinP hp).mono (Set.Icc_subset_Icc_left (by linarith [Real.piP_pos hp]))

/-- Nonnegativity of $\sin_p$ on $[0, \pi_p / 2]$ for $p > 1$. -/
private lemma sinP_nonneg_of_mem_Icc {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Icc 0 (Real.piP p / 2)) : 0 ≤ Real.sinP p x := by
  rw [← Real.sinP_zero hp]
  exact (strictMonoOn_sinP_Icc_zero hp).monotoneOn
    ⟨le_rfl, by linarith [Real.piP_pos hp]⟩ hx hx.1

/-- Nonnegativity of $\cos_p$ on $[0, \pi_p / 2]$ for $p > 1$. -/
private lemma cosP_nonneg_of_mem_Icc {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Icc 0 (Real.piP p / 2)) : 0 ≤ Real.cosP p x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [Real.cosP_piP_div_two hp]
  · exact (Real.cosP_pos_of_mem_Ioo hp ⟨by linarith [Real.piP_pos hp, hx.1], hlt⟩).le

/-- For every $p > 1$, the generalized constant satisfies $2 < \pi_p$. -/
theorem two_lt_piP {p : ℝ} (hp : 1 < p) : 2 < Real.piP p := by
  have hT : 0 < Real.piP p := Real.piP_pos hp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (Real.sinP p) (Real.cosP p) (half_pos hT)
    (Real.continuous_sinP hp).continuousOn (fun x _ ↦ Real.hasDerivAt_sinP hp x)
  rw [Real.sinP_piP_div_two hp, Real.sinP_zero hp, sub_zero, sub_zero] at hslope
  have hsin_pos : 0 < Real.sinP p c :=
    Real.sinP_pos_of_mem_Ioo hp ⟨hc.1, by linarith [hc.2]⟩
  have hcos_pos : 0 < Real.cosP p c :=
    Real.cosP_pos_of_mem_Ioo hp ⟨by linarith [hc.1], hc.2⟩
  have hcos_lt_one : Real.cosP p c < 1 := by
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hsp : 0 < |Real.sinP p c| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hsin_pos.ne') p
    have hcp : (Real.cosP p c) ^ p < 1 := by
      have hpyth := Real.abs_sinP_rpow_add_abs_cosP_rpow hp c
      rw [abs_of_pos hcos_pos] at hpyth
      linarith
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ≤ (Real.cosP p c) ^ p := by
      calc (1 : ℝ) = 1 ^ p := (Real.one_rpow p).symm
        _ ≤ (Real.cosP p c) ^ p := Real.rpow_le_rpow zero_le_one hge hp0.le
    linarith
  have hdiv : 2 / Real.piP p < 1 := by
    have heq : 1 / (Real.piP p / 2) = 2 / Real.piP p := by ring
    linarith [hslope, heq]
  exact (div_lt_one hT).mp hdiv

/-- Radical representation of $\cos_p$ on $[0, \pi_p / 2]$: for $p > 1$,
$\cos_p x = (1 - \sin_p^p x)^{1/p}$. -/
theorem cosP_eq_rpow_one_sub_sinP {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Icc 0 (Real.piP p / 2)) :
    Real.cosP p x = (1 - Real.sinP p x ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hs : 0 ≤ Real.sinP p x := sinP_nonneg_of_mem_Icc hp hx
  have hc : 0 ≤ Real.cosP p x := cosP_nonneg_of_mem_Icc hp hx
  have hpyth := Real.abs_sinP_rpow_add_abs_cosP_rpow hp x
  rw [abs_of_nonneg hs, abs_of_nonneg hc] at hpyth
  have hcp : Real.cosP p x ^ p = 1 - Real.sinP p x ^ p := by linarith
  have hpow := congrArg (· ^ (1 / p)) hcp
  rwa [← Real.rpow_mul hc, mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow

/-- First-quadrant Pythagorean identity without absolute values: for $p > 1$ and
$x \in [0, \pi_p / 2]$, $\cos_p^p x + \sin_p^p x = 1$. -/
theorem cosP_rpow_add_sinP_rpow {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Icc 0 (Real.piP p / 2)) :
    Real.cosP p x ^ p + Real.sinP p x ^ p = 1 := by
  have h := Real.abs_sinP_rpow_add_abs_cosP_rpow hp x
  rw [abs_of_nonneg (sinP_nonneg_of_mem_Icc hp hx),
    abs_of_nonneg (cosP_nonneg_of_mem_Icc hp hx)] at h
  linarith

/-- For $p > 1$, $\cos_p$ is strictly decreasing on $[0, \pi_p / 2]$. -/
theorem strictAntiOn_cosP_Icc {p : ℝ} (hp : 1 < p) :
    StrictAntiOn (Real.cosP p) (Set.Icc 0 (Real.piP p / 2)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  intro x hx y hy hxy
  rw [cosP_eq_rpow_one_sub_sinP hp hx, cosP_eq_rpow_one_sub_sinP hp hy]
  have hsx : 0 ≤ Real.sinP p x := sinP_nonneg_of_mem_Icc hp hx
  have hlt_sin : Real.sinP p x < Real.sinP p y := strictMonoOn_sinP_Icc_zero hp hx hy hxy
  have hsy_le : Real.sinP p y ≤ 1 := (abs_le.mp (Real.abs_sinP_le_one hp y)).2
  have hsyp : Real.sinP p y ^ p ≤ 1 := by
    calc Real.sinP p y ^ p ≤ 1 ^ p := Real.rpow_le_rpow (hsx.trans hlt_sin.le) hsy_le hp0.le
      _ = 1 := Real.one_rpow p
  have hlt_p : Real.sinP p x ^ p < Real.sinP p y ^ p := Real.rpow_lt_rpow hsx hlt_sin hp0
  exact Real.rpow_lt_rpow (sub_nonneg.mpr hsyp) (by linarith) (one_div_pos.mpr hp0)

/-- For $p > 1$ and $x \in (0, \pi_p / 2)$, $\sin_p x < x$. -/
theorem sinP_lt_self_of_mem_Ioo {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Ioo 0 (Real.piP p / 2)) : Real.sinP p x < x := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (Real.sinP p) (Real.cosP p) hx.1
    (Real.continuous_sinP hp).continuousOn (fun t _ ↦ Real.hasDerivAt_sinP hp t)
  rw [Real.sinP_zero hp, sub_zero, sub_zero] at hslope
  have hc_lt : Real.cosP p c < 1 := by
    rw [← Real.cosP_zero hp]
    exact strictAntiOn_cosP_Icc hp ⟨le_rfl, by linarith [hx.1, hx.2]⟩
      ⟨hc.1.le, (hc.2.trans hx.2).le⟩ hc.1
  have hmul : Real.cosP p c * x < 1 * x := mul_lt_mul_of_pos_right hc_lt hx.1
  have heq : Real.cosP p c * x = Real.sinP p x := (eq_div_iff hx.1.ne').mp hslope
  linarith

/-- Derivative of $\cos_p$ on $(-\pi_p / 2, \pi_p / 2)$ for $p > 1$:
$\frac{d}{dx}\cos_p x = -\cos_p^{2-p} x \, \Phi_p(\sin_p x)$. -/
theorem hasDerivAt_cosP {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Ioo (-(Real.piP p / 2)) (Real.piP p / 2)) :
    HasDerivAt (Real.cosP p) (-(Real.cosP p x ^ (2 - p) * signedPower p (Real.sinP p x))) x := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hc : 0 < Real.cosP p x := Real.cosP_pos_of_mem_Ioo hp hx
  have hsp_pos : 0 < signedPower p (Real.cosP p x) := by
    rw [signedPower_of_nonneg hp hc.le]
    exact Real.rpow_pos_of_pos hc _
  have hev : (fun t ↦ (signedPower p (Real.cosP p t)) ^ (1 / (p - 1))) =ᶠ[𝓝 x] Real.cosP p := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    have hct : 0 < Real.cosP p t := Real.cosP_pos_of_mem_Ioo hp ht
    rw [signedPower_of_nonneg hp hct.le, ← Real.rpow_mul hct.le,
      mul_one_div_cancel hp1.ne', Real.rpow_one]
  have hout := Real.hasDerivAt_rpow_const (x := signedPower p (Real.cosP p x))
    (p := 1 / (p - 1)) (Or.inl hsp_pos.ne')
  have hcomp := hout.comp x (Real.hasDerivAt_signedPower_cosP hp x)
  refine hcomp.congr_of_eventuallyEq hev.symm |>.congr_deriv ?_
  rw [signedPower_of_nonneg hp hc.le, ← Real.rpow_mul hc.le]
  have hexp : (p - 1) * (1 / (p - 1) - 1) = 2 - p := by field_simp [hp1.ne']; ring
  rw [hexp]
  field_simp [hp1.ne']

/-- Derivative of $\cos_p$ on $[0, \pi_p / 2)$ for $p > 1$:
$\frac{d}{dx}\cos_p x = -\cos_p^{2-p} x \sin_p^{p-1} x$. -/
theorem hasDerivAt_cosP_of_mem_Ico {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Ico 0 (Real.piP p / 2)) :
    HasDerivAt (Real.cosP p) (-(Real.cosP p x ^ (2 - p) * Real.sinP p x ^ (p - 1))) x := by
  have hx_oo : x ∈ Set.Ioo (-(Real.piP p / 2)) (Real.piP p / 2) :=
    ⟨by linarith [Real.piP_pos hp, hx.1], hx.2⟩
  have hs : 0 ≤ Real.sinP p x := sinP_nonneg_of_mem_Icc hp ⟨hx.1, hx.2.le⟩
  simpa only [signedPower_of_nonneg hp hs] using hasDerivAt_cosP hp hx_oo

/-- For $1 < p \le 2$, $\cos_p$ is differentiable at $\pi_p / 2$ and satisfies
$\frac{d}{dx}\cos_p(\pi_p / 2) = -\cos_p^{2-p}(\pi_p / 2)\sin_p^{p-1}(\pi_p / 2)$. -/
theorem hasDerivAt_cosP_piP_div_two_of_le_two {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) :
    HasDerivAt (Real.cosP p)
      (-(Real.cosP p (Real.piP p / 2) ^ (2 - p) *
        Real.sinP p (Real.piP p / 2) ^ (p - 1)))
      (Real.piP p / 2) := by
  rcases eq_or_lt_of_le hp2 with rfl | hlt
  · rw [Real.piP_two, Real.cosP_two, Real.sinP_two, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hfun : Real.cosP 2 = Real.cos := funext Real.cosP_two
    rw [hfun]
    simpa using Real.hasDerivAt_cos (Real.pi / 2)
  · have hp1 : 0 < p - 1 := sub_pos.mpr hp
    set q : ℝ := p / (p - 1)
    have hq2 : 2 < q := (lt_div_iff₀ hp1).mpr (by linarith)
    have hexp : (p - 1) * (q - 1) = 1 := by
      change (p - 1) * (p / (p - 1) - 1) = 1
      field_simp [hp1.ne']
      ring
    have hinv : ∀ t : ℝ, signedPower q (signedPower p (Real.cosP p t)) = Real.cosP p t := by
      intro t
      rcases lt_trichotomy (Real.cosP p t) 0 with hneg | hzero | hpos
      · have hsp : signedPower p (Real.cosP p t) < 0 := by
          rw [signedPower_of_neg p hneg]
          exact neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hneg) _)
        rw [signedPower_of_neg q hsp, signedPower_of_neg p hneg, neg_neg,
          ← Real.rpow_mul (neg_pos.mpr hneg).le, hexp, Real.rpow_one, neg_neg]
      · simp [hzero]
      · have hsp : 0 ≤ signedPower p (Real.cosP p t) :=
          (signedPower_nonneg_iff p _).mpr hpos.le
        rw [signedPower_of_nonneg (one_lt_two.trans hq2) hsp, signedPower_of_nonneg hp hpos.le,
          ← Real.rpow_mul hpos.le, hexp, Real.rpow_one]
    have h0 : signedPower p (Real.cosP p (Real.piP p / 2)) = 0 := by
      rw [Real.cosP_piP_div_two hp, signedPower_zero]
    have hout : HasDerivAt (signedPower q) 0 (signedPower p (Real.cosP p (Real.piP p / 2))) := by
      rw [h0]
      exact hasDerivAt_signedPower_zero hq2
    have hcomp := hout.comp (Real.piP p / 2)
      (Real.hasDerivAt_signedPower_cosP hp (Real.piP p / 2))
    have hfun : (signedPower q ∘ fun t ↦ signedPower p (Real.cosP p t)) = Real.cosP p :=
      funext hinv
    rw [hfun] at hcomp
    refine hcomp.congr_deriv ?_
    rw [Real.cosP_piP_div_two hp, Real.zero_rpow (sub_pos.mpr hlt).ne']
    ring

/-- For $p > 2$, $\cos_p$ is not differentiable at $\pi_p / 2$. -/
theorem not_differentiableAt_cosP_piP_div_two {p : ℝ} (hp : 2 < p) :
    ¬ DifferentiableAt ℝ (Real.cosP p) (Real.piP p / 2) := by
  intro hd
  have hp1 : 1 < p := one_lt_two.trans hp
  have hout : HasDerivAt (signedPower p) 0 (Real.cosP p (Real.piP p / 2)) := by
    rw [Real.cosP_piP_div_two hp1]
    exact hasDerivAt_signedPower_zero hp
  have hcomp := hout.comp (Real.piP p / 2) hd.hasDerivAt
  have htrue := Real.hasDerivAt_signedPower_cosP hp1 (Real.piP p / 2)
  have heq := hcomp.unique htrue
  rw [zero_mul, Real.sinP_piP_div_two hp1, signedPower_of_nonneg hp1 zero_le_one,
    Real.one_rpow, mul_one] at heq
  linarith

/-- Shift invariance of the zero set of $\cos_p$ by integer multiples of $\pi_p$. -/
private lemma cosP_add_zsmul_piP_eq_zero_iff {p : ℝ} (hp : 1 < p) (y : ℝ) (k : ℤ) :
    Real.cosP p (y + k * Real.piP p) = 0 ↔ Real.cosP p y = 0 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show y + (n + 1) * Real.piP p = (y + n * Real.piP p) + Real.piP p by ring,
      Real.cosP_add_piP hp, neg_eq_zero, ih]
  | pred n ih =>
    push_cast at ih ⊢
    have hanti := Real.cosP_add_piP hp (y + (-↑n - 1) * Real.piP p)
    rw [show (y + (-↑n - 1) * Real.piP p) + Real.piP p = y + -↑n * Real.piP p by ring] at hanti
    exact ⟨fun h ↦ ih.mp (by linarith), fun h ↦ by linarith [ih.mpr h]⟩

/-- Characterization of the zeros of $\cos_p$ for $p > 1$:
$\cos_p x = 0 \iff \exists k \in \mathbb{Z},\, x = k \pi_p + \frac{\pi_p}{2}$. -/
theorem cosP_eq_zero_iff {p : ℝ} (hp : 1 < p) (x : ℝ) :
    Real.cosP p x = 0 ↔ ∃ k : ℤ, x = k * Real.piP p + Real.piP p / 2 := by
  have hT : 0 < Real.piP p := Real.piP_pos hp
  constructor
  · intro hx
    set k : ℤ := ⌊(x + Real.piP p / 2) / Real.piP p⌋
    set y : ℝ := x - k * Real.piP p
    have hx_eq : x = y + k * Real.piP p := by simp [y]
    have hy0 : Real.cosP p y = 0 := by
      rwa [hx_eq, cosP_add_zsmul_piP_eq_zero_iff hp] at hx
    have hlo_div : (k : ℝ) ≤ (x + Real.piP p / 2) / Real.piP p := Int.floor_le _
    have hhi_div : (x + Real.piP p / 2) / Real.piP p < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hy_lo : -(Real.piP p / 2) ≤ y := by
      have h1 := (le_div_iff₀ hT).mp hlo_div
      linarith [show y = x - k * Real.piP p from rfl]
    have hy_hi : y < Real.piP p / 2 := by
      have h1 := (div_lt_iff₀ hT).mp hhi_div
      linarith [show y = x - k * Real.piP p from rfl]
    rcases eq_or_lt_of_le hy_lo with hy_eq | hy_gt
    · refine ⟨k - 1, ?_⟩
      push_cast
      linarith [hx_eq, hy_eq]
    · exfalso
      exact (Real.cosP_pos_of_mem_Ioo hp ⟨hy_gt, hy_hi⟩).ne' hy0
  · rintro ⟨k, rfl⟩
    rw [show (k : ℝ) * Real.piP p + Real.piP p / 2 = Real.piP p / 2 + k * Real.piP p by ring,
      cosP_add_zsmul_piP_eq_zero_iff hp]
    exact Real.cosP_piP_div_two hp

/-! ### Generalized tangent `tan_p` and secant `sec_p` -/

/-- The $p$-generalized tangent function $\tan_p x = \frac{\sin_p x}{\cos_p x}$. -/
def tanP (p x : ℝ) : ℝ := Real.sinP p x / Real.cosP p x

/-- Definitional unfolding of `tanP`. -/
theorem tanP_def (p x : ℝ) : tanP p x = Real.sinP p x / Real.cosP p x := by rw [tanP]

/-- At $x = 0$, $\tan_p 0 = 0$ for $p > 1$. -/
@[simp, grind =]
theorem tanP_zero {p : ℝ} (hp : 1 < p) : tanP p 0 = 0 := by
  rw [tanP_def, Real.sinP_zero hp, zero_div]

/-- Oddness of $\tan_p$: for $p > 1$, $\tan_p(-x) = -\tan_p x$. -/
theorem tanP_neg {p : ℝ} (hp : 1 < p) (x : ℝ) : tanP p (-x) = -tanP p x := by
  rw [tanP_def, tanP_def, Real.sinP_neg hp, Real.cosP_neg hp, neg_div]

/-- At $p = 2$, $\tan_2$ agrees with the classical tangent function. -/
@[simp, grind =]
theorem tanP_two (x : ℝ) : tanP 2 x = Real.tan x := by
  rw [tanP_def, Real.sinP_two, Real.cosP_two, Real.tan_eq_sin_div_cos]

/-- Strict positivity of $\tan_p$ on $(0, \pi_p / 2)$ for $p > 1$. -/
theorem tanP_pos_of_mem_Ioo {p x : ℝ} (hp : 1 < p) (hx : x ∈ Set.Ioo 0 (Real.piP p / 2)) :
    0 < tanP p x := by
  rw [tanP_def]
  exact div_pos (Real.sinP_pos_of_mem_Ioo hp ⟨hx.1, by linarith [hx.1, hx.2]⟩)
    (Real.cosP_pos_of_mem_Ioo hp ⟨by linarith [hx.1, hx.2], hx.2⟩)

/-- Nonnegativity of $\tan_p$ on $[0, \pi_p / 2)$ for $p > 1$. -/
theorem tanP_nonneg_of_mem_Ico {p x : ℝ} (hp : 1 < p) (hx : x ∈ Set.Ico 0 (Real.piP p / 2)) :
    0 ≤ tanP p x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · rw [tanP_zero hp]
  · exact (tanP_pos_of_mem_Ioo hp ⟨hpos, hx.2⟩).le

/-- Continuity of $\tan_p$ on $(-\pi_p / 2, \pi_p / 2)$ for $p > 1$. -/
theorem continuousOn_tanP {p : ℝ} (hp : 1 < p) :
    ContinuousOn (tanP p) (Set.Ioo (-(Real.piP p / 2)) (Real.piP p / 2)) :=
  (Real.continuous_sinP hp).continuousOn.div (Real.continuous_cosP hp).continuousOn
    fun _ hx ↦ (Real.cosP_pos_of_mem_Ioo hp hx).ne'

/-- Derivative of $\tan_p$ on $(-\pi_p / 2, \pi_p / 2)$ for $p > 1$:
$\frac{d}{dx}\tan_p x = 1 + |\tan_p x|^p$. -/
theorem hasDerivAt_tanP {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Ioo (-(Real.piP p / 2)) (Real.piP p / 2)) :
    HasDerivAt (tanP p) (1 + |tanP p x| ^ p) x := by
  have hc : 0 < Real.cosP p x := Real.cosP_pos_of_mem_Ioo hp hx
  have hdiv := (Real.hasDerivAt_sinP hp x).div (hasDerivAt_cosP hp hx) hc.ne'
  refine hdiv.congr_deriv ?_
  have hsp : signedPower p (Real.sinP p x) * Real.sinP p x = |Real.sinP p x| ^ p :=
    signedPower_mul_self hp (Real.sinP p x)
  have hnum : Real.cosP p x * Real.cosP p x -
      Real.sinP p x * -(Real.cosP p x ^ (2 - p) * signedPower p (Real.sinP p x)) =
      Real.cosP p x ^ 2 + Real.cosP p x ^ (2 - p) * |Real.sinP p x| ^ p := by
    calc Real.cosP p x * Real.cosP p x -
          Real.sinP p x * -(Real.cosP p x ^ (2 - p) * signedPower p (Real.sinP p x))
        = Real.cosP p x ^ 2 + Real.cosP p x ^ (2 - p) *
            (signedPower p (Real.sinP p x) * Real.sinP p x) := by ring
      _ = Real.cosP p x ^ 2 + Real.cosP p x ^ (2 - p) * |Real.sinP p x| ^ p := by rw [hsp]
  have hc_pow : Real.cosP p x ^ (2 - p) / Real.cosP p x ^ 2 = (Real.cosP p x ^ p)⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_sub hc, show (2 : ℝ) - p - 2 = -p by ring,
      Real.rpow_neg hc.le]
  rw [hnum, add_div, div_self (pow_ne_zero 2 hc.ne'), tanP_def, abs_div, abs_of_pos hc,
    Real.div_rpow (abs_nonneg _) hc.le, mul_div_right_comm, hc_pow, inv_mul_eq_div]

/-- Derivative of $\tan_p$ on $[0, \pi_p / 2)$ for $p > 1$:
$\frac{d}{dx}\tan_p x = 1 + \tan_p^p x$. -/
theorem hasDerivAt_tanP_of_mem_Ico {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Ico 0 (Real.piP p / 2)) :
    HasDerivAt (tanP p) (1 + tanP p x ^ p) x := by
  have hx_oo : x ∈ Set.Ioo (-(Real.piP p / 2)) (Real.piP p / 2) :=
    ⟨by linarith [Real.piP_pos hp, hx.1], hx.2⟩
  simpa only [abs_of_nonneg (tanP_nonneg_of_mem_Ico hp hx)] using hasDerivAt_tanP hp hx_oo

/-- Strict monotonicity of $\tan_p$ on $(-\pi_p / 2, \pi_p / 2)$ for $p > 1$. -/
theorem strictMonoOn_tanP {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (tanP p) (Set.Ioo (-(Real.piP p / 2)) (Real.piP p / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (continuousOn_tanP hp) fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_tanP hp hx).deriv]
  linarith [Real.rpow_nonneg (abs_nonneg (tanP p x)) p]

/-- The $p$-generalized secant function $\sec_p x = \frac{1}{\cos_p x}$. -/
def secP (p x : ℝ) : ℝ := 1 / Real.cosP p x

/-- Definitional unfolding of `secP`. -/
theorem secP_def (p x : ℝ) : secP p x = 1 / Real.cosP p x := by rw [secP]

/-- At $x = 0$, $\sec_p 0 = 1$ for $p > 1$. -/
@[simp, grind =]
theorem secP_zero {p : ℝ} (hp : 1 < p) : secP p 0 = 1 := by
  rw [secP_def, Real.cosP_zero hp, div_one]

/-- At $p = 2$, $\sec_2 x = 1 / \cos x$. -/
@[simp, grind =]
theorem secP_two (x : ℝ) : secP 2 x = 1 / Real.cos x := by
  rw [secP_def, Real.cosP_two]

/-- Strict positivity of $\sec_p$ on $(-\pi_p / 2, \pi_p / 2)$ for $p > 1$. -/
theorem secP_pos_of_mem_Ioo {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Ioo (-(Real.piP p / 2)) (Real.piP p / 2)) :
    0 < secP p x :=
  one_div_pos.mpr (Real.cosP_pos_of_mem_Ioo hp hx)

/-- Generalized tangent-secant identity: for $p > 1$ and $x \in [0, \pi_p / 2)$,
$\sec_p^p x = 1 + \tan_p^p x$. -/
theorem secP_rpow_eq_one_add_tanP_rpow {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Ico 0 (Real.piP p / 2)) :
    secP p x ^ p = 1 + tanP p x ^ p := by
  have hc : 0 < Real.cosP p x :=
    Real.cosP_pos_of_mem_Ioo hp ⟨by linarith [Real.piP_pos hp, hx.1], hx.2⟩
  have hs : 0 ≤ Real.sinP p x := sinP_nonneg_of_mem_Icc hp ⟨hx.1, hx.2.le⟩
  have hcp_ne : Real.cosP p x ^ p ≠ 0 := (Real.rpow_pos_of_pos hc p).ne'
  rw [secP_def, tanP_def, Real.div_rpow zero_le_one hc.le, Real.one_rpow,
    Real.div_rpow hs hc.le, one_add_div hcp_ne, cosP_rpow_add_sinP_rpow hp ⟨hx.1, hx.2.le⟩]

/-- Derivative of $\sec_p$ on $[0, \pi_p / 2)$ for $p > 1$:
$\frac{d}{dx}\sec_p x = \sec_p x \tan_p^{p-1} x$. -/
theorem hasDerivAt_secP_of_mem_Ico {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Ico 0 (Real.piP p / 2)) :
    HasDerivAt (secP p) (secP p x * tanP p x ^ (p - 1)) x := by
  have hc : 0 < Real.cosP p x :=
    Real.cosP_pos_of_mem_Ioo hp ⟨by linarith [Real.piP_pos hp, hx.1], hx.2⟩
  have hs : 0 ≤ Real.sinP p x := sinP_nonneg_of_mem_Icc hp ⟨hx.1, hx.2.le⟩
  have hinv := (hasDerivAt_cosP_of_mem_Ico hp hx).inv hc.ne'
  have hfun : (Real.cosP p)⁻¹ = secP p := funext fun t ↦ (one_div (Real.cosP p t)).symm
  rw [hfun] at hinv
  refine hinv.congr_deriv ?_
  have hc_pow : Real.cosP p x ^ (2 - p) / Real.cosP p x ^ 2 =
      1 / (Real.cosP p x * Real.cosP p x ^ (p - 1)) := by
    have hmul : Real.cosP p x * Real.cosP p x ^ (p - 1) = Real.cosP p x ^ p := by
      calc Real.cosP p x * Real.cosP p x ^ (p - 1)
          = Real.cosP p x ^ (p - 1) * Real.cosP p x := mul_comm _ _
        _ = Real.cosP p x ^ (p - 1 + 1) := (Real.rpow_add_one hc.ne' (p - 1)).symm
        _ = Real.cosP p x ^ p := by congr 1; ring
    rw [hmul, ← Real.rpow_two, ← Real.rpow_sub hc, show (2 : ℝ) - p - 2 = -p by ring,
      Real.rpow_neg hc.le, one_div]
  rw [neg_neg, secP_def, tanP_def, Real.div_rpow hs hc.le]
  calc Real.cosP p x ^ (2 - p) * Real.sinP p x ^ (p - 1) / Real.cosP p x ^ 2
      = (Real.cosP p x ^ (2 - p) / Real.cosP p x ^ 2) * Real.sinP p x ^ (p - 1) := by ring
    _ = 1 / (Real.cosP p x * Real.cosP p x ^ (p - 1)) * Real.sinP p x ^ (p - 1) := by rw [hc_pow]
    _ = 1 / Real.cosP p x * (Real.sinP p x ^ (p - 1) / Real.cosP p x ^ (p - 1)) := by ring

/-- Right-hand limit $\lim_{x \to 0^+} \frac{\sin_p x}{x} = 1$ for $p > 1$. -/
theorem tendsto_sinP_div_self_nhdsGT_zero {p : ℝ} (hp : 1 < p) :
    Tendsto (fun x ↦ Real.sinP p x / x) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (Real.sinP p) 1 0 := by
    simpa only [Real.cosP_zero hp] using Real.hasDerivAt_sinP hp 0
  exact tendsto_div_self_nhdsGT_zero_of_hasDerivAt_one (Real.sinP_zero hp) hd

/-- Right-hand limit $\lim_{x \to 0^+} \frac{\tan_p x}{x} = 1$ for $p > 1$. -/
theorem tendsto_tanP_div_self_nhdsGT_zero {p : ℝ} (hp : 1 < p) :
    Tendsto (fun x ↦ tanP p x / x) (𝓝[>] 0) (𝓝 1) := by
  have hc : Tendsto (Real.cosP p) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.cosP_zero hp] using
      ((Real.continuous_cosP hp).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hdiv := Tendsto.div (tendsto_sinP_div_self_nhdsGT_zero hp) hc one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr fun x ↦ by dsimp only [Pi.div_apply]; rw [tanP_def, div_right_comm]

/-- Right-hand limit $\lim_{x \to 0^+} \frac{x}{\tan_p x} = 1$ for $p > 1$. -/
theorem tendsto_div_tanP_nhdsGT_zero {p : ℝ} (hp : 1 < p) :
    Tendsto (fun x ↦ x / tanP p x) (𝓝[>] 0) (𝓝 1) := by
  simpa only [inv_div, inv_one] using (tendsto_tanP_div_self_nhdsGT_zero hp).inv₀ one_ne_zero

/-! ### Hyperbolic preliminaries: `arcsinh_p`, `sinh_p`, `cosh_p`, `tanh_p`, and `sech_p` -/

/-- The $p$-generalized inverse hyperbolic sine function
$\mathrm{arcsinh}_p x = \int_0^x (1 + |t|^p)^{-1/p}\,dt$. -/
def arcsinhP (p x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, (1 + |t| ^ p) ^ (-(1 / p))

/-- Definitional unfolding of `arcsinhP`. -/
theorem arcsinhP_def (p x : ℝ) :
    arcsinhP p x = ∫ t in (0 : ℝ)..x, (1 + |t| ^ p) ^ (-(1 / p)) := by rw [arcsinhP]

/-- For `0 < p`, the integrand `t ↦ (1 + |t| ^ p) ^ (-(1 / p))` is continuous on `ℝ`. -/
private lemma continuous_arcsinhP_integrand {p : ℝ} (hp : 0 < p) :
    Continuous (fun t : ℝ ↦ (1 + |t| ^ p) ^ (-(1 / p))) :=
  (continuous_const.add (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le)).rpow_const
    fun t ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (abs_nonneg t) p)).ne'

/-- At $x = 0$, $\mathrm{arcsinh}_p 0 = 0$. -/
@[simp, grind =]
theorem arcsinhP_zero (p : ℝ) : arcsinhP p 0 = 0 := by
  simp [arcsinhP_def]

/-- Oddness of $\mathrm{arcsinh}_p$: $\mathrm{arcsinh}_p(-x) = -\mathrm{arcsinh}_p x$. -/
@[simp, grind =]
theorem arcsinhP_neg (p x : ℝ) : arcsinhP p (-x) = -arcsinhP p x := by
  rw [arcsinhP_def, arcsinhP_def]
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
    (fun t : ℝ ↦ (1 + |t| ^ p) ^ (-(1 / p)))
  simp only [neg_zero, abs_neg] at h
  rw [intervalIntegral.integral_symm (-x) 0, h]

/-- Integral representation of $\mathrm{arcsinh}_p$ on $[0, \infty)$: for $p > 0$ and $x \ge 0$,
$\mathrm{arcsinh}_p x = \int_0^x \frac{1}{(1 + t^p)^{1/p}}\,dt$. -/
theorem arcsinhP_of_nonneg {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    arcsinhP p x = ∫ t in (0 : ℝ)..x, 1 / (1 + t ^ p) ^ (1 / p) := by
  rw [arcsinhP_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hx] at ht
  have hpos : 0 < 1 + t ^ p := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [Real.zero_rpow hp.ne']; norm_num
    · exact add_pos zero_lt_one (Real.rpow_pos_of_pos ht_pos p)
  rw [abs_of_nonneg ht.1, Real.rpow_neg hpos.le, ← one_div]

/-- Derivative of $\mathrm{arcsinh}_p$ for $p > 0$:
$\frac{d}{dx}\mathrm{arcsinh}_p x = (1 + |x|^p)^{-1/p}$. -/
theorem hasDerivAt_arcsinhP {p : ℝ} (hp : 0 < p) (x : ℝ) :
    HasDerivAt (arcsinhP p) ((1 + |x| ^ p) ^ (-(1 / p))) x := by
  have hc := continuous_arcsinhP_integrand hp
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 + |t| ^ p) ^ (-(1 / p))) volume 0 x :=
    hc.intervalIntegrable 0 x
  have hmeas := hc.stronglyMeasurableAtFilter volume (𝓝 x)
  simpa only [← arcsinhP_def] using
    intervalIntegral.integral_hasDerivAt_right hint hmeas hc.continuousAt

/-- Strict monotonicity of $\mathrm{arcsinh}_p$ on $\mathbb{R}$ for $p > 0$. -/
theorem strictMono_arcsinhP {p : ℝ} (hp : 0 < p) : StrictMono (arcsinhP p) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_arcsinhP hp x).deriv]
  exact Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (abs_nonneg x) p)) _

/-- Bijectivity of $\mathrm{arcsinh}_p : \mathbb{R} \to \mathbb{R}$ for $p > 0$. -/
theorem bijective_arcsinhP {p : ℝ} (hp : 0 < p) : Function.Bijective (arcsinhP p) := by
  refine ⟨(strictMono_arcsinhP hp).injective, fun y ↦ ?_⟩
  have hbound : ∀ x : ℝ, 1 ≤ x → 2 ^ (-(1 / p)) * Real.log x ≤ arcsinhP p x := by
    intro x hx1
    have hc := continuous_arcsinhP_integrand hp
    have hint01 : IntervalIntegrable (fun t : ℝ ↦ (1 + |t| ^ p) ^ (-(1 / p))) volume 0 1 :=
      hc.intervalIntegrable 0 1
    have hint1x : IntervalIntegrable (fun t : ℝ ↦ (1 + |t| ^ p) ^ (-(1 / p))) volume 1 x :=
      hc.intervalIntegrable 1 x
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint01 hint1x
    have h01 : 0 ≤ arcsinhP p 1 := by
      rw [← arcsinhP_zero p]
      exact (strictMono_arcsinhP hp).monotone zero_le_one
    have hmono : (∫ t in (1 : ℝ)..x, 2 ^ (-(1 / p)) * t⁻¹) ≤
        ∫ t in (1 : ℝ)..x, (1 + |t| ^ p) ^ (-(1 / p)) := by
      refine intervalIntegral.integral_mono_on hx1
        ((continuousOn_const.mul (continuousOn_inv₀.mono fun t ht ↦ ?_)).intervalIntegrable_of_Icc
          hx1)
        hint1x fun t ht ↦ ?_
      · exact (lt_of_lt_of_le zero_lt_one ht.1).ne'
      · have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
        have htp : 1 ≤ t ^ p := Real.one_le_rpow ht.1 hp.le
        have hle : 1 + t ^ p ≤ 2 * t ^ p := by linarith
        have hrpow : (1 + t ^ p) ^ (1 / p) ≤ 2 ^ (1 / p) * t := by
          calc (1 + t ^ p) ^ (1 / p) ≤ (2 * t ^ p) ^ (1 / p) :=
                Real.rpow_le_rpow (by positivity) hle (one_div_pos.mpr hp).le
            _ = 2 ^ (1 / p) * (t ^ p) ^ (1 / p) :=
                Real.mul_rpow zero_le_two (Real.rpow_nonneg ht_pos.le p)
            _ = 2 ^ (1 / p) * t := by
                rw [← Real.rpow_mul ht_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one]
        have hinv := inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (1 / p)) hrpow
        rw [mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_neg (by positivity)] at hinv
        rwa [abs_of_pos ht_pos]
    have hlog : (∫ t in (1 : ℝ)..x, 2 ^ (-(1 / p)) * t⁻¹) = 2 ^ (-(1 / p)) * Real.log x := by
      rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hx1), div_one]
    rw [arcsinhP_def, ← hadj, ← arcsinhP_def]
    linarith
  have htop : Tendsto (arcsinhP p) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Tendsto.const_mul_atTop (Real.rpow_pos_of_pos zero_lt_two (-(1 / p))) Real.tendsto_log_atTop)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact hbound x hx
  obtain ⟨b, hb⟩ := (tendsto_atTop.mp htop (|y| + 1)).exists
  have h1 : |y| + 1 ≤ arcsinhP p (max 1 b) :=
    hb.trans ((strictMono_arcsinhP hp).monotone (le_max_right 1 b))
  have hlo : arcsinhP p (-(max 1 b)) ≤ y := by rw [arcsinhP_neg]; linarith [neg_abs_le y]
  have hhi : y ≤ arcsinhP p (max 1 b) := by linarith [le_abs_self y]
  have hm : -(max 1 b) ≤ max 1 b := by linarith [le_max_left (1 : ℝ) b]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hm
    (fun t _ ↦ (hasDerivAt_arcsinhP hp t).continuousAt.continuousWithinAt) ⟨hlo, hhi⟩
  exact ⟨x, hx⟩

/-- At $p = 2$, $\mathrm{arcsinh}_2$ coincides with the classical inverse hyperbolic sine. -/
@[simp, grind =]
theorem arcsinhP_two (x : ℝ) : arcsinhP 2 x = Real.arsinh x := by
  have hdiff : ∀ t : ℝ, HasDerivAt (fun s ↦ arcsinhP 2 s - Real.arsinh s) 0 t := by
    intro t
    have h1 := hasDerivAt_arcsinhP zero_lt_two t
    have h2 := Real.hasDerivAt_arsinh t
    have hpos : 0 ≤ 1 + t ^ 2 := by positivity
    have heq : (1 + |t| ^ (2 : ℝ)) ^ (-(1 / (2 : ℝ))) = (√(1 + t ^ 2))⁻¹ := by
      rw [Real.rpow_two, sq_abs, Real.rpow_neg hpos, Real.sqrt_eq_rpow]
    rw [heq] at h1
    exact (h1.sub h2).congr_deriv (sub_self _)
  have hconst := is_const_of_deriv_eq_zero
    (fun t ↦ (hdiff t).differentiableAt) (fun t ↦ (hdiff t).deriv) x 0
  simp only [arcsinhP_zero, Real.arsinh_zero, sub_zero] at hconst
  linarith

/-- At $p = 1$, $\mathrm{arcsinh}_1 x = \ln(1 + x)$ for $x \ge 0$. -/
theorem arcsinhP_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    arcsinhP 1 x = Real.log (1 + x) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · let g : ℝ → ℝ := fun t ↦ arcsinhP 1 t - Real.log (1 + t)
    have hderiv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt g 0 t := by
      intro t ht
      have h1 := hasDerivAt_arcsinhP zero_lt_one t
      rw [abs_of_pos ht.1, Real.rpow_one, div_one, Real.rpow_neg_one] at h1
      have h2 : HasDerivAt (fun s ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log (by dsimp; linarith [ht.1])
      exact (h1.sub h2).congr_deriv (sub_self _)
    have hcont : ContinuousOn g (Set.Icc 0 x) := by
      refine ContinuousOn.sub
        (fun t _ ↦ (hasDerivAt_arcsinhP zero_lt_one t).continuousAt.continuousWithinAt) ?_
      exact (continuousOn_const.add continuousOn_id).log fun t ht ↦ by dsimp; linarith [ht.1]
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hpos hcont
      fun t ht ↦ hderiv t ht
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero] at hslope
    have hgx : g x = 0 := by
      have := (eq_div_iff hpos.ne').mp hslope
      linarith
    linarith [show g x = arcsinhP 1 x - Real.log (1 + x) from rfl]

/-- The $p$-generalized hyperbolic sine function $\sinh_p$, defined as the inverse of
$\mathrm{arcsinh}_p$. -/
def sinhP (p x : ℝ) : ℝ := Function.invFun (arcsinhP p) x

/-- Definitional unfolding of `sinhP`. -/
theorem sinhP_def (p x : ℝ) : sinhP p x = Function.invFun (arcsinhP p) x := by rw [sinhP]

/-- Right-inverse identity: for $p > 0$, $\mathrm{arcsinh}_p(\sinh_p x) = x$. -/
theorem arcsinhP_sinhP {p : ℝ} (hp : 0 < p) (x : ℝ) : arcsinhP p (sinhP p x) = x :=
  Function.rightInverse_invFun (bijective_arcsinhP hp).2 x

/-- Left-inverse identity: for $p > 0$, $\sinh_p(\mathrm{arcsinh}_p y) = y$. -/
theorem sinhP_arcsinhP {p : ℝ} (hp : 0 < p) (y : ℝ) : sinhP p (arcsinhP p y) = y :=
  Function.leftInverse_invFun (bijective_arcsinhP hp).1 y

/-- Order isomorphism `ℝ ≃o ℝ` associated with `arcsinhP p` for `0 < p`. -/
private def arcsinhPOrderIso {p : ℝ} (hp : 0 < p) : ℝ ≃o ℝ :=
  (strictMono_arcsinhP hp).orderIsoOfSurjective (arcsinhP p) (bijective_arcsinhP hp).2

private lemma arcsinhPOrderIso_symm_apply {p : ℝ} (hp : 0 < p) (x : ℝ) :
    (arcsinhPOrderIso hp).symm x = sinhP p x := by
  apply (bijective_arcsinhP hp).1
  rw [arcsinhP_sinhP hp]
  exact (arcsinhPOrderIso hp).apply_symm_apply x

/-- At $x = 0$, $\sinh_p 0 = 0$ for $p > 0$. -/
@[simp, grind =]
theorem sinhP_zero {p : ℝ} (hp : 0 < p) : sinhP p 0 = 0 := by
  simpa only [arcsinhP_zero] using sinhP_arcsinhP hp 0

/-- Oddness of $\sinh_p$: for $p > 0$, $\sinh_p(-x) = -\sinh_p x$. -/
theorem sinhP_neg {p : ℝ} (hp : 0 < p) (x : ℝ) : sinhP p (-x) = -sinhP p x := by
  apply (bijective_arcsinhP hp).1
  rw [arcsinhP_sinhP hp, arcsinhP_neg, arcsinhP_sinhP hp]

/-- Strict monotonicity of $\sinh_p$ on $\mathbb{R}$ for $p > 0$. -/
theorem strictMono_sinhP {p : ℝ} (hp : 0 < p) : StrictMono (sinhP p) := by
  have hfun : sinhP p = (arcsinhPOrderIso hp).symm :=
    funext fun x ↦ (arcsinhPOrderIso_symm_apply hp x).symm
  rw [hfun]
  exact (arcsinhPOrderIso hp).symm.strictMono

/-- Continuity of $\sinh_p$ on $\mathbb{R}$ for $p > 0$. -/
theorem continuous_sinhP {p : ℝ} (hp : 0 < p) : Continuous (sinhP p) := by
  have hfun : sinhP p = (arcsinhPOrderIso hp).toHomeomorph.symm :=
    funext fun x ↦ (arcsinhPOrderIso_symm_apply hp x).symm
  rw [hfun]
  exact (arcsinhPOrderIso hp).toHomeomorph.symm.continuous

/-- Strict positivity of $\sinh_p x$ for $p > 0$ and $x > 0$. -/
theorem sinhP_pos_of_pos {p x : ℝ} (hp : 0 < p) (hx : 0 < x) : 0 < sinhP p x := by
  rw [← sinhP_zero hp]
  exact strictMono_sinhP hp hx

/-- Nonnegativity of $\sinh_p x$ for $p > 0$ and $x \ge 0$. -/
theorem sinhP_nonneg_of_nonneg {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) : 0 ≤ sinhP p x := by
  rw [← sinhP_zero hp]
  exact (strictMono_sinhP hp).monotone hx

/-- At $p = 2$, $\sinh_2$ coincides with the classical hyperbolic sine. -/
@[simp, grind =]
theorem sinhP_two (x : ℝ) : sinhP 2 x = Real.sinh x := by
  apply Real.arsinh_injective
  rw [← arcsinhP_two, arcsinhP_sinhP zero_lt_two, Real.arsinh_sinh]

/-- At $p = 1$, $\sinh_1 x = e^x - 1$ for $x \ge 0$. -/
theorem sinhP_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) : sinhP 1 x = Real.exp x - 1 := by
  have hnonneg : 0 ≤ Real.exp x - 1 := sub_nonneg.mpr (Real.one_le_exp hx)
  have heq : arcsinhP 1 (Real.exp x - 1) = x := by
    rw [arcsinhP_one_of_nonneg hnonneg, add_sub_cancel, Real.log_exp]
  have h := sinhP_arcsinhP zero_lt_one (Real.exp x - 1)
  rwa [heq] at h

/-- Explicit derivative formula for `sinhP p` for `0 < p`. -/
private lemma hasDerivAt_sinhP_explicit {p : ℝ} (hp : 0 < p) (x : ℝ) :
    HasDerivAt (sinhP p) ((1 + |sinhP p x| ^ p) ^ (1 / p)) x := by
  have hpos : 0 < 1 + |sinhP p x| ^ p :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (abs_nonneg _) p)
  have hd_pos : 0 < (1 + |sinhP p x| ^ p) ^ (-(1 / p)) := Real.rpow_pos_of_pos hpos _
  have hinv := (hasDerivAt_arcsinhP hp (sinhP p x)).of_local_left_inverse
    (continuous_sinhP hp).continuousAt hd_pos.ne' (Eventually.of_forall (arcsinhP_sinhP hp))
  refine hinv.congr_deriv ?_
  rw [Real.rpow_neg hpos.le, inv_inv]

/-- The $p$-generalized hyperbolic cosine function $\cosh_p x = \frac{d}{dx}\sinh_p x$. -/
def coshP (p x : ℝ) : ℝ := deriv (sinhP p) x

/-- Definitional unfolding of `coshP`. -/
theorem coshP_def (p x : ℝ) : coshP p x = deriv (sinhP p) x := by rw [coshP]

/-- Radical representation of $\cosh_p$: for $p > 0$,
$\cosh_p x = (1 + |\sinh_p x|^p)^{1/p}$. -/
theorem coshP_eq_rpow_one_add_abs_sinhP {p : ℝ} (hp : 0 < p) (x : ℝ) :
    coshP p x = (1 + |sinhP p x| ^ p) ^ (1 / p) := by
  rw [coshP_def, (hasDerivAt_sinhP_explicit hp x).deriv]

/-- Derivative of $\sinh_p$: for $p > 0$, $\frac{d}{dx}\sinh_p x = \cosh_p x$. -/
theorem hasDerivAt_sinhP {p : ℝ} (hp : 0 < p) (x : ℝ) :
    HasDerivAt (sinhP p) (coshP p x) x := by
  rw [coshP_eq_rpow_one_add_abs_sinhP hp]
  exact hasDerivAt_sinhP_explicit hp x

/-- At $x = 0$, $\cosh_p 0 = 1$ for $p > 0$. -/
@[simp, grind =]
theorem coshP_zero {p : ℝ} (hp : 0 < p) : coshP p 0 = 1 := by
  rw [coshP_eq_rpow_one_add_abs_sinhP hp, sinhP_zero hp, abs_zero, Real.zero_rpow hp.ne',
    add_zero, Real.one_rpow]

/-- Evenness of $\cosh_p$: for $p > 0$, $\cosh_p(-x) = \cosh_p x$. -/
theorem coshP_neg {p : ℝ} (hp : 0 < p) (x : ℝ) : coshP p (-x) = coshP p x := by
  rw [coshP_eq_rpow_one_add_abs_sinhP hp, coshP_eq_rpow_one_add_abs_sinhP hp, sinhP_neg hp,
    abs_neg]

/-- Lower bound $\cosh_p x \ge 1$ for $p > 0$. -/
theorem one_le_coshP {p : ℝ} (hp : 0 < p) (x : ℝ) : 1 ≤ coshP p x := by
  rw [coshP_eq_rpow_one_add_abs_sinhP hp]
  exact Real.one_le_rpow
    (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) p)) (one_div_pos.mpr hp).le

/-- Strict positivity $\cosh_p x > 0$ for $p > 0$. -/
theorem coshP_pos {p : ℝ} (hp : 0 < p) (x : ℝ) : 0 < coshP p x :=
  zero_lt_one.trans_le (one_le_coshP hp x)

/-- Strict lower bound $\cosh_p x > 1$ for $p > 0$ and $x \ne 0$. -/
theorem one_lt_coshP_of_ne_zero {p x : ℝ} (hp : 0 < p) (hx : x ≠ 0) : 1 < coshP p x := by
  have hs_ne : sinhP p x ≠ 0 := by
    intro hs
    apply hx
    have h0 := congrArg (arcsinhP p) hs
    rwa [arcsinhP_sinhP hp, arcsinhP_zero] at h0
  rw [coshP_eq_rpow_one_add_abs_sinhP hp]
  exact Real.one_lt_rpow
    (lt_add_of_pos_right 1 (Real.rpow_pos_of_pos (abs_pos.mpr hs_ne) p)) (one_div_pos.mpr hp)

/-- Strict inequality $x < \sinh_p x$ for $p > 0$ and $x > 0$. -/
theorem self_lt_sinhP_of_pos {p x : ℝ} (hp : 0 < p) (hx : 0 < x) : x < sinhP p x := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (sinhP p) (coshP p) hx
    (continuous_sinhP hp).continuousOn (fun t _ ↦ hasDerivAt_sinhP hp t)
  rw [sinhP_zero hp, sub_zero, sub_zero] at hslope
  have hc_gt : 1 < coshP p c := one_lt_coshP_of_ne_zero hp hc.1.ne'
  have hmul : 1 * x < coshP p c * x := mul_lt_mul_of_pos_right hc_gt hx
  have heq : coshP p c * x = sinhP p x := (eq_div_iff hx.ne').mp hslope
  linarith

/-- Continuity of $\cosh_p$ on $\mathbb{R}$ for $p > 0$. -/
theorem continuous_coshP {p : ℝ} (hp : 0 < p) : Continuous (coshP p) := by
  have hfun : coshP p = fun x ↦ (1 + |sinhP p x| ^ p) ^ (1 / p) :=
    funext (coshP_eq_rpow_one_add_abs_sinhP hp)
  rw [hfun]
  exact (continuous_const.add ((continuous_sinhP hp).abs.rpow_const fun _ ↦
    Or.inr hp.le)).rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hp).le

/-- Global hyperbolic Pythagorean identity: for $p > 0$,
$\cosh_p^p x - |\sinh_p x|^p = 1$. -/
theorem coshP_rpow_sub_abs_sinhP_rpow {p : ℝ} (hp : 0 < p) (x : ℝ) :
    coshP p x ^ p - |sinhP p x| ^ p = 1 := by
  have hpos : 0 ≤ 1 + |sinhP p x| ^ p :=
    add_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) p)
  rw [coshP_eq_rpow_one_add_abs_sinhP hp, ← Real.rpow_mul hpos, one_div_mul_cancel hp.ne',
    Real.rpow_one]
  ring

/-- Hyperbolic Pythagorean identity on $[0, \infty)$: for $p > 0$ and $x \ge 0$,
$\cosh_p^p x - \sinh_p^p x = 1$. -/
theorem coshP_rpow_sub_sinhP_rpow {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    coshP p x ^ p - sinhP p x ^ p = 1 := by
  simpa only [abs_of_nonneg (sinhP_nonneg_of_nonneg hp hx)] using
    coshP_rpow_sub_abs_sinhP_rpow hp x

/-- Derivative of $\cosh_p$ on $\mathbb{R}$ for $p > 1$:
$\frac{d}{dx}\cosh_p x = \cosh_p^{2-p} x \, \Phi_p(\sinh_p x)$. -/
theorem hasDerivAt_coshP {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (coshP p) (coshP p x ^ (2 - p) * signedPower p (sinhP p x)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hc : 0 < coshP p x := coshP_pos hp0 x
  have hsum_pos : 0 < 1 + |sinhP p x| ^ p :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (abs_nonneg _) p)
  have hin : HasDerivAt (fun t ↦ 1 + |sinhP p t| ^ p)
      (p * signedPower p (sinhP p x) * coshP p x) x := by
    have h1 := (hasDerivAt_abs_rpow hp (sinhP p x)).comp x (hasDerivAt_sinhP hp0 x)
    exact ((hasDerivAt_const x (1 : ℝ)).add h1).congr_deriv (zero_add _)
  have hout := Real.hasDerivAt_rpow_const (x := 1 + |sinhP p x| ^ p) (p := 1 / p)
    (Or.inl hsum_pos.ne')
  have hcomp := hout.comp x hin
  have hfun : ((fun x ↦ x ^ (1 / p)) ∘ fun t ↦ 1 + |sinhP p t| ^ p) = coshP p :=
    funext fun t ↦ (coshP_eq_rpow_one_add_abs_sinhP hp0 t).symm
  rw [hfun] at hcomp
  refine hcomp.congr_deriv ?_
  have hsum_eq : 1 + |sinhP p x| ^ p = coshP p x ^ p := by
    linarith [coshP_rpow_sub_abs_sinhP_rpow hp0 x]
  have hpow : (1 + |sinhP p x| ^ p) ^ (1 / p - 1) * coshP p x = coshP p x ^ (2 - p) := by
    rw [hsum_eq, ← Real.rpow_mul hc.le]
    have hexp : p * (1 / p - 1) = 1 - p := by field_simp [hp0.ne']
    rw [hexp, ← Real.rpow_add_one hc.ne']
    congr 1; ring
  calc 1 / p * (1 + |sinhP p x| ^ p) ^ (1 / p - 1) *
        (p * signedPower p (sinhP p x) * coshP p x)
      = (1 / p * p) * ((1 + |sinhP p x| ^ p) ^ (1 / p - 1) * coshP p x) *
          signedPower p (sinhP p x) := by ring
    _ = coshP p x ^ (2 - p) * signedPower p (sinhP p x) := by
        rw [one_div_mul_cancel hp0.ne', one_mul, hpow]

/-- Derivative of $\cosh_p$ on $[0, \infty)$ for $p > 1$:
$\frac{d}{dx}\cosh_p x = \cosh_p^{2-p} x \sinh_p^{p-1} x$. -/
theorem hasDerivAt_coshP_of_nonneg {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    HasDerivAt (coshP p) (coshP p x ^ (2 - p) * sinhP p x ^ (p - 1)) x := by
  have hs : 0 ≤ sinhP p x := sinhP_nonneg_of_nonneg (zero_lt_one.trans hp) hx
  simpa only [signedPower_of_nonneg hp hs] using hasDerivAt_coshP hp x

/-- Strict monotonicity of $\cosh_p$ on $[0, \infty)$ for $p > 0$. -/
theorem strictMonoOn_coshP_Ici_of_pos {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (coshP p) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [coshP_eq_rpow_one_add_abs_sinhP hp, coshP_eq_rpow_one_add_abs_sinhP hp,
    abs_of_nonneg (sinhP_nonneg_of_nonneg hp hx), abs_of_nonneg (sinhP_nonneg_of_nonneg hp hy)]
  have hsx : 0 ≤ sinhP p x := sinhP_nonneg_of_nonneg hp hx
  have hlt : sinhP p x ^ p < sinhP p y ^ p :=
    Real.rpow_lt_rpow hsx (strictMono_sinhP hp hxy) hp
  exact Real.rpow_lt_rpow (by positivity) (by linarith) (one_div_pos.mpr hp)

/-- Strict monotonicity of $\cosh_p$ on $[0, \infty)$ for $p > 1$. -/
theorem strictMonoOn_coshP_Ici {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (coshP p) (Set.Ici 0) :=
  strictMonoOn_coshP_Ici_of_pos (zero_lt_one.trans hp)

/-- At $p = 2$, $\cosh_2$ coincides with the classical hyperbolic cosine. -/
@[simp, grind =]
theorem coshP_two (x : ℝ) : coshP 2 x = Real.cosh x := by
  rw [coshP_def, show sinhP 2 = Real.sinh from funext sinhP_two, (Real.hasDerivAt_sinh x).deriv]

/-- At $p = 1$, $\cosh_1 x = e^x$ for $x \ge 0$. -/
theorem coshP_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) : coshP 1 x = Real.exp x := by
  rw [coshP_eq_rpow_one_add_abs_sinhP zero_lt_one, sinhP_one_of_nonneg hx,
    abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx)), Real.rpow_one, div_one, Real.rpow_one,
    add_sub_cancel]

/-- The $p$-generalized hyperbolic tangent function $\tanh_p x = \frac{\sinh_p x}{\cosh_p x}$. -/
def tanhP (p x : ℝ) : ℝ := sinhP p x / coshP p x

/-- The $p$-generalized hyperbolic secant function $\mathrm{sech}_p x = \frac{1}{\cosh_p x}$. -/
def sechP (p x : ℝ) : ℝ := 1 / coshP p x

/-- Definitional unfolding of `tanhP`. -/
theorem tanhP_def (p x : ℝ) : tanhP p x = sinhP p x / coshP p x := by rw [tanhP]

/-- Definitional unfolding of `sechP`. -/
theorem sechP_def (p x : ℝ) : sechP p x = 1 / coshP p x := by rw [sechP]

/-- At $x = 0$, $\tanh_p 0 = 0$ for $p > 0$. -/
@[simp, grind =]
theorem tanhP_zero {p : ℝ} (hp : 0 < p) : tanhP p 0 = 0 := by
  rw [tanhP_def, sinhP_zero hp, zero_div]

/-- At $x = 0$, $\mathrm{sech}_p 0 = 1$ for $p > 0$. -/
@[simp, grind =]
theorem sechP_zero {p : ℝ} (hp : 0 < p) : sechP p 0 = 1 := by
  rw [sechP_def, coshP_zero hp, div_one]

/-- Oddness of $\tanh_p$: for $p > 0$, $\tanh_p(-x) = -\tanh_p x$. -/
theorem tanhP_neg {p : ℝ} (hp : 0 < p) (x : ℝ) : tanhP p (-x) = -tanhP p x := by
  rw [tanhP_def, tanhP_def, sinhP_neg hp, coshP_neg hp, neg_div]

/-- Evenness of $\mathrm{sech}_p$: for $p > 0$, $\mathrm{sech}_p(-x) = \mathrm{sech}_p x$. -/
theorem sechP_neg {p : ℝ} (hp : 0 < p) (x : ℝ) : sechP p (-x) = sechP p x := by
  rw [sechP_def, sechP_def, coshP_neg hp]

/-- At $p = 2$, $\tanh_2$ coincides with the classical hyperbolic tangent. -/
@[simp, grind =]
theorem tanhP_two (x : ℝ) : tanhP 2 x = Real.tanh x := by
  rw [tanhP_def, sinhP_two, coshP_two, Real.tanh_eq_sinh_div_cosh]

/-- At $p = 2$, $\mathrm{sech}_2 x = 1 / \cosh x$. -/
@[simp, grind =]
theorem sechP_two (x : ℝ) : sechP 2 x = 1 / Real.cosh x := by
  rw [sechP_def, coshP_two]

/-- Strict positivity $\tanh_p x > 0$ for $p > 0$ and $x > 0$. -/
theorem tanhP_pos_of_pos {p x : ℝ} (hp : 0 < p) (hx : 0 < x) : 0 < tanhP p x :=
  div_pos (sinhP_pos_of_pos hp hx) (coshP_pos hp x)

/-- Nonnegativity $\tanh_p x \ge 0$ for $p > 0$ and $x \ge 0$. -/
theorem tanhP_nonneg_of_nonneg {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) : 0 ≤ tanhP p x :=
  div_nonneg (sinhP_nonneg_of_nonneg hp hx) (coshP_pos hp x).le

/-- Strict positivity $\mathrm{sech}_p x > 0$ for $p > 0$. -/
theorem sechP_pos {p : ℝ} (hp : 0 < p) (x : ℝ) : 0 < sechP p x :=
  one_div_pos.mpr (coshP_pos hp x)

/-- Continuity of $\tanh_p$ on $\mathbb{R}$ for $p > 0$. -/
theorem continuous_tanhP {p : ℝ} (hp : 0 < p) : Continuous (tanhP p) :=
  (continuous_sinhP hp).div (continuous_coshP hp) fun x ↦ (coshP_pos hp x).ne'

/-- Continuity of $\mathrm{sech}_p$ on $\mathbb{R}$ for $p > 0$. -/
theorem continuous_sechP {p : ℝ} (hp : 0 < p) : Continuous (sechP p) :=
  continuous_const.div (continuous_coshP hp) fun x ↦ (coshP_pos hp x).ne'

/-- Hyperbolic tangent-secant identity: for $p > 0$,
$1 - |\tanh_p x|^p = \mathrm{sech}_p^p x$. -/
theorem one_sub_abs_tanhP_rpow_eq_sechP_rpow {p : ℝ} (hp : 0 < p) (x : ℝ) :
    1 - |tanhP p x| ^ p = sechP p x ^ p := by
  have hc : 0 < coshP p x := coshP_pos hp x
  have hcp_ne : coshP p x ^ p ≠ 0 := (Real.rpow_pos_of_pos hc p).ne'
  rw [tanhP_def, abs_div, abs_of_pos hc, Real.div_rpow (abs_nonneg _) hc.le, sechP_def,
    Real.div_rpow zero_le_one hc.le, Real.one_rpow, sub_div' hcp_ne, one_mul,
    coshP_rpow_sub_abs_sinhP_rpow hp]

/-- Derivative of $\tanh_p$ on $\mathbb{R}$ for $p > 1$:
$\frac{d}{dx}\tanh_p x = 1 - |\tanh_p x|^p$. -/
theorem hasDerivAt_tanhP {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (tanhP p) (1 - |tanhP p x| ^ p) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hc : 0 < coshP p x := coshP_pos hp0 x
  have hdiv := (hasDerivAt_sinhP hp0 x).div (hasDerivAt_coshP hp x) hc.ne'
  refine hdiv.congr_deriv ?_
  have hsp : signedPower p (sinhP p x) * sinhP p x = |sinhP p x| ^ p :=
    signedPower_mul_self hp (sinhP p x)
  have hnum : coshP p x * coshP p x -
      sinhP p x * (coshP p x ^ (2 - p) * signedPower p (sinhP p x)) =
      coshP p x ^ 2 - coshP p x ^ (2 - p) * |sinhP p x| ^ p := by
    calc coshP p x * coshP p x -
          sinhP p x * (coshP p x ^ (2 - p) * signedPower p (sinhP p x))
        = coshP p x ^ 2 - coshP p x ^ (2 - p) *
            (signedPower p (sinhP p x) * sinhP p x) := by ring
      _ = coshP p x ^ 2 - coshP p x ^ (2 - p) * |sinhP p x| ^ p := by rw [hsp]
  have hc_pow : coshP p x ^ (2 - p) / coshP p x ^ 2 = (coshP p x ^ p)⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_sub hc, show (2 : ℝ) - p - 2 = -p by ring,
      Real.rpow_neg hc.le]
  rw [hnum, sub_div, div_self (pow_ne_zero 2 hc.ne'), tanhP_def, abs_div, abs_of_pos hc,
    Real.div_rpow (abs_nonneg _) hc.le, mul_div_right_comm, hc_pow, inv_mul_eq_div]

/-- Derivative of $\tanh_p$ in terms of $\mathrm{sech}_p^p$: for $p > 1$,
$\frac{d}{dx}\tanh_p x = \mathrm{sech}_p^p x$. -/
theorem hasDerivAt_tanhP_eq_sechP_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (tanhP p) (sechP p x ^ p) x := by
  simpa only [one_sub_abs_tanhP_rpow_eq_sechP_rpow (zero_lt_one.trans hp) x] using
    hasDerivAt_tanhP hp x

/-- Derivative of $\tanh_p$ on $[0, \infty)$ for $p > 1$:
$\frac{d}{dx}\tanh_p x = 1 - \tanh_p^p x$. -/
theorem hasDerivAt_tanhP_of_nonneg {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    HasDerivAt (tanhP p) (1 - tanhP p x ^ p) x := by
  simpa only [abs_of_nonneg (tanhP_nonneg_of_nonneg (zero_lt_one.trans hp) hx)] using
    hasDerivAt_tanhP hp x

/-- Derivative of $\mathrm{sech}_p$ on $[0, \infty)$ for $p > 1$:
$\frac{d}{dx}\mathrm{sech}_p x = -\mathrm{sech}_p x \tanh_p^{p-1} x$. -/
theorem hasDerivAt_sechP_of_nonneg {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    HasDerivAt (sechP p) (-(sechP p x * tanhP p x ^ (p - 1))) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hc : 0 < coshP p x := coshP_pos hp0 x
  have hs : 0 ≤ sinhP p x := sinhP_nonneg_of_nonneg hp0 hx
  have hinv := (hasDerivAt_coshP_of_nonneg hp hx).inv hc.ne'
  have hfun : (coshP p)⁻¹ = sechP p := funext fun t ↦ (one_div (coshP p t)).symm
  rw [hfun] at hinv
  refine hinv.congr_deriv ?_
  have hc_pow : coshP p x ^ (2 - p) / coshP p x ^ 2 =
      1 / (coshP p x * coshP p x ^ (p - 1)) := by
    have hmul : coshP p x * coshP p x ^ (p - 1) = coshP p x ^ p := by
      calc coshP p x * coshP p x ^ (p - 1)
          = coshP p x ^ (p - 1) * coshP p x := mul_comm _ _
        _ = coshP p x ^ (p - 1 + 1) := (Real.rpow_add_one hc.ne' (p - 1)).symm
        _ = coshP p x ^ p := by congr 1; ring
    rw [hmul, ← Real.rpow_two, ← Real.rpow_sub hc, show (2 : ℝ) - p - 2 = -p by ring,
      Real.rpow_neg hc.le, one_div]
  rw [sechP_def, tanhP_def, Real.div_rpow hs hc.le, neg_div]
  congr 1
  calc coshP p x ^ (2 - p) * sinhP p x ^ (p - 1) / coshP p x ^ 2
      = (coshP p x ^ (2 - p) / coshP p x ^ 2) * sinhP p x ^ (p - 1) := by ring
    _ = 1 / (coshP p x * coshP p x ^ (p - 1)) * sinhP p x ^ (p - 1) := by rw [hc_pow]
    _ = 1 / coshP p x * (sinhP p x ^ (p - 1) / coshP p x ^ (p - 1)) := by ring

/-- Right-hand limit $\lim_{x \to 0^+} \frac{\sinh_p x}{x} = 1$ for $p > 0$. -/
theorem tendsto_sinhP_div_self_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x ↦ sinhP p x / x) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (sinhP p) 1 0 := by
    simpa only [coshP_zero hp] using hasDerivAt_sinhP hp 0
  exact tendsto_div_self_nhdsGT_zero_of_hasDerivAt_one (sinhP_zero hp) hd

/-- Right-hand limit $\lim_{x \to 0^+} \frac{x}{\sinh_p x} = 1$ for $p > 0$. -/
theorem tendsto_div_sinhP_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x ↦ x / sinhP p x) (𝓝[>] 0) (𝓝 1) := by
  simpa only [inv_div, inv_one] using (tendsto_sinhP_div_self_nhdsGT_zero hp).inv₀ one_ne_zero

/-- Right-hand limit $\lim_{x \to 0^+} \frac{\tanh_p x}{x} = 1$ for $p > 0$. -/
theorem tendsto_tanhP_div_self_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x ↦ tanhP p x / x) (𝓝[>] 0) (𝓝 1) := by
  have hc : Tendsto (coshP p) (𝓝[>] 0) (𝓝 1) := by
    simpa only [coshP_zero hp] using
      ((continuous_coshP hp).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hdiv := Tendsto.div (tendsto_sinhP_div_self_nhdsGT_zero hp) hc one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr fun x ↦ by dsimp only [Pi.div_apply]; rw [tanhP_def, div_right_comm]

/-- Right-hand limit $\lim_{x \to 0^+} \frac{x}{\tanh_p x} = 1$ for $p > 0$. -/
theorem tendsto_div_tanhP_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x ↦ x / tanhP p x) (𝓝[>] 0) (𝓝 1) := by
  simpa only [inv_div, inv_one] using (tendsto_tanhP_div_self_nhdsGT_zero hp).inv₀ one_ne_zero

/-! ### Monotone l'Hôpital rules and monotonicity of `x / tan_p x` and `x / tanh_p x` -/

/-- Anderson--Vamanamurthy--Vuorinen monotone l'Hôpital rule (nondecreasing) for left- and
right-endpoint chord quotients on $(a, b)$. -/
theorem monotone_lhopital_monotoneOn {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁c : ContinuousOn f₁ (Set.Icc a b)) (hf₂c : ContinuousOn f₂ (Set.Icc a b))
    (hf₁d : DifferentiableOn ℝ f₁ (Set.Ioo a b)) (hf₂d : DifferentiableOn ℝ f₂ (Set.Ioo a b))
    (hf₂' : ∀ x ∈ Set.Ioo a b, deriv f₂ x ≠ 0)
    (hmono : MonotoneOn (fun x ↦ deriv f₁ x / deriv f₂ x) (Set.Ioo a b)) :
    MonotoneOn (fun x ↦ (f₁ x - f₁ a) / (f₂ x - f₂ a)) (Set.Ioo a b) ∧
      MonotoneOn (fun x ↦ (f₁ x - f₁ b) / (f₂ x - f₂ b)) (Set.Ioo a b) :=
  ⟨PaperLib.Real.monotoneOn_div_sub_left_of_deriv_div hf₁c hf₂c hf₁d hf₂d hf₂' hmono,
    PaperLib.Real.monotoneOn_div_sub_right_of_deriv_div hf₁c hf₂c hf₁d hf₂d hf₂' hmono⟩

/-- Anderson--Vamanamurthy--Vuorinen monotone l'Hôpital rule (nonincreasing) for left- and
right-endpoint chord quotients on $(a, b)$. -/
theorem monotone_lhopital_antitoneOn {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁c : ContinuousOn f₁ (Set.Icc a b)) (hf₂c : ContinuousOn f₂ (Set.Icc a b))
    (hf₁d : DifferentiableOn ℝ f₁ (Set.Ioo a b)) (hf₂d : DifferentiableOn ℝ f₂ (Set.Ioo a b))
    (hf₂' : ∀ x ∈ Set.Ioo a b, deriv f₂ x ≠ 0)
    (hanti : AntitoneOn (fun x ↦ deriv f₁ x / deriv f₂ x) (Set.Ioo a b)) :
    AntitoneOn (fun x ↦ (f₁ x - f₁ a) / (f₂ x - f₂ a)) (Set.Ioo a b) ∧
      AntitoneOn (fun x ↦ (f₁ x - f₁ b) / (f₂ x - f₂ b)) (Set.Ioo a b) :=
  ⟨PaperLib.Real.antitoneOn_div_sub_left_of_deriv_div hf₁c hf₂c hf₁d hf₂d hf₂' hanti,
    PaperLib.Real.antitoneOn_div_sub_right_of_deriv_div hf₁c hf₂c hf₁d hf₂d hf₂' hanti⟩

/-- Anderson--Vamanamurthy--Vuorinen monotone l'Hôpital rule (strictly increasing) for left- and
right-endpoint chord quotients on $(a, b)$. -/
theorem monotone_lhopital_strictMonoOn {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁c : ContinuousOn f₁ (Set.Icc a b)) (hf₂c : ContinuousOn f₂ (Set.Icc a b))
    (hf₁d : DifferentiableOn ℝ f₁ (Set.Ioo a b)) (hf₂d : DifferentiableOn ℝ f₂ (Set.Ioo a b))
    (hf₂' : ∀ x ∈ Set.Ioo a b, deriv f₂ x ≠ 0)
    (hmono : StrictMonoOn (fun x ↦ deriv f₁ x / deriv f₂ x) (Set.Ioo a b)) :
    StrictMonoOn (fun x ↦ (f₁ x - f₁ a) / (f₂ x - f₂ a)) (Set.Ioo a b) ∧
      StrictMonoOn (fun x ↦ (f₁ x - f₁ b) / (f₂ x - f₂ b)) (Set.Ioo a b) :=
  ⟨PaperLib.Real.strictMonoOn_div_sub_left_of_deriv_div hf₁c hf₂c hf₁d hf₂d hf₂' hmono,
    PaperLib.Real.strictMonoOn_div_sub_right_of_deriv_div hf₁c hf₂c hf₁d hf₂d hf₂' hmono⟩

/-- Anderson--Vamanamurthy--Vuorinen monotone l'Hôpital rule (strictly decreasing) for left- and
right-endpoint chord quotients on $(a, b)$. -/
theorem monotone_lhopital_strictAntiOn {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁c : ContinuousOn f₁ (Set.Icc a b)) (hf₂c : ContinuousOn f₂ (Set.Icc a b))
    (hf₁d : DifferentiableOn ℝ f₁ (Set.Ioo a b)) (hf₂d : DifferentiableOn ℝ f₂ (Set.Ioo a b))
    (hf₂' : ∀ x ∈ Set.Ioo a b, deriv f₂ x ≠ 0)
    (hanti : StrictAntiOn (fun x ↦ deriv f₁ x / deriv f₂ x) (Set.Ioo a b)) :
    StrictAntiOn (fun x ↦ (f₁ x - f₁ a) / (f₂ x - f₂ a)) (Set.Ioo a b) ∧
      StrictAntiOn (fun x ↦ (f₁ x - f₁ b) / (f₂ x - f₂ b)) (Set.Ioo a b) :=
  ⟨PaperLib.Real.strictAntiOn_div_sub_left_of_deriv_div hf₁c hf₂c hf₁d hf₂d hf₂' hanti,
    PaperLib.Real.strictAntiOn_div_sub_right_of_deriv_div hf₁c hf₂c hf₁d hf₂d hf₂' hanti⟩

/-- Strict positivity of $x / \tan_p x$ on $(0, \pi_p / 2)$ for $p > 1$. -/
theorem div_tanP_pos {p x : ℝ} (hp : 1 < p) (hx : x ∈ Set.Ioo 0 (Real.piP p / 2)) :
    0 < x / tanP p x :=
  div_pos hx.1 (tanP_pos_of_mem_Ioo hp hx)

/-- Strict upper bound $x / \tan_p x < 1$ on $(0, \pi_p / 2)$ for $p > 1$. -/
theorem div_tanP_lt_one {p x : ℝ} (hp : 1 < p) (hx : x ∈ Set.Ioo 0 (Real.piP p / 2)) :
    x / tanP p x < 1 := by
  have ht_pos : 0 < tanP p x := tanP_pos_of_mem_Ioo hp hx
  rw [div_lt_one ht_pos]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (tanP p) (fun t ↦ 1 + tanP p t ^ p) hx.1
    ((continuousOn_tanP hp).mono fun t ht ↦
      ⟨by linarith [Real.piP_pos hp, ht.1], ht.2.trans_lt hx.2⟩)
    (fun t ht ↦ hasDerivAt_tanP_of_mem_Ico hp ⟨ht.1.le, ht.2.trans hx.2⟩)
  rw [tanP_zero hp, sub_zero, sub_zero] at hslope
  have htp_pos : 0 < tanP p c ^ p :=
    Real.rpow_pos_of_pos (tanP_pos_of_mem_Ioo hp ⟨hc.1, hc.2.trans hx.2⟩) p
  have heq : (1 + tanP p c ^ p) * x = tanP p x := (eq_div_iff hx.1.ne').mp hslope
  nlinarith [hx.1]

/-- For $p > 1$, the function $\xi(x) = x / \tan_p x$ is strictly decreasing on $(0, \pi_p / 2)$. -/
theorem strictAntiOn_div_tanP {p : ℝ} (hp : 1 < p) :
    StrictAntiOn (fun x ↦ x / tanP p x) (Set.Ioo 0 (Real.piP p / 2)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  intro x hx y hy hxy
  set b : ℝ := (y + Real.piP p / 2) / 2
  have hb_lt : b < Real.piP p / 2 := by dsimp [b]; linarith [hy.2]
  have hy_lt_b : y < b := by dsimp [b]; linarith [hy.2]
  have hanti_b : StrictAntiOn (fun t ↦ t / tanP p t) (Set.Ioo 0 b) := by
    refine PaperLib.Real.strictAntiOn_div_of_deriv_div continuousOn_id
      ((continuousOn_tanP hp).mono fun t ht ↦
        ⟨by linarith [Real.piP_pos hp, ht.1], ht.2.trans_lt hb_lt⟩)
      differentiableOn_id
      (fun t ht ↦ (hasDerivAt_tanP_of_mem_Ico hp
        ⟨ht.1.le, ht.2.trans hb_lt⟩).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_) rfl (tanP_zero hp) (fun u hu v hv huv ↦ ?_)
    · rw [(hasDerivAt_tanP_of_mem_Ico hp ⟨ht.1.le, ht.2.trans hb_lt⟩).deriv]
      have hpos : 0 ≤ tanP p t ^ p :=
        Real.rpow_nonneg (tanP_nonneg_of_mem_Ico hp ⟨ht.1.le, ht.2.trans hb_lt⟩) p
      linarith
    · change deriv id v / deriv (tanP p) v < deriv id u / deriv (tanP p) u
      rw [deriv_id, deriv_id,
        (hasDerivAt_tanP_of_mem_Ico hp ⟨hu.1.le, hu.2.trans hb_lt⟩).deriv,
        (hasDerivAt_tanP_of_mem_Ico hp ⟨hv.1.le, hv.2.trans hb_lt⟩).deriv]
      have htu : 0 < tanP p u := tanP_pos_of_mem_Ioo hp ⟨hu.1, hu.2.trans hb_lt⟩
      have hlt_tan : tanP p u < tanP p v := strictMonoOn_tanP hp
        ⟨by linarith [Real.piP_pos hp, hu.1], hu.2.trans hb_lt⟩
        ⟨by linarith [Real.piP_pos hp, hv.1], hv.2.trans hb_lt⟩ huv
      have hlt_p : tanP p u ^ p < tanP p v ^ p := Real.rpow_lt_rpow htu.le hlt_tan hp0
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  exact hanti_b ⟨hx.1, hxy.trans hy_lt_b⟩ ⟨hy.1, hy_lt_b⟩ hxy

/-- Strict lower bound $1 < x / \tanh_p x$ for $p > 1$ and $x > 0$. -/
theorem one_lt_div_tanhP {p x : ℝ} (hp : 1 < p) (hx : 0 < x) :
    1 < x / tanhP p x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have ht_pos : 0 < tanhP p x := tanhP_pos_of_pos hp0 hx
  rw [one_lt_div ht_pos]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (tanhP p) (fun t ↦ sechP p t ^ p) hx
    (continuous_tanhP hp0).continuousOn (fun t _ ↦ hasDerivAt_tanhP_eq_sechP_rpow hp t)
  rw [tanhP_zero hp0, sub_zero, sub_zero] at hslope
  have hsech_lt : sechP p c ^ p < 1 := by
    have hc_gt : 1 < coshP p c := one_lt_coshP_of_ne_zero hp0 hc.1.ne'
    have hs_lt : sechP p c < 1 := by
      rw [sechP_def, div_lt_one (coshP_pos hp0 c)]
      exact hc_gt
    calc sechP p c ^ p < 1 ^ p := Real.rpow_lt_rpow (sechP_pos hp0 c).le hs_lt hp0
      _ = 1 := Real.one_rpow p
  have heq : sechP p c ^ p * x = tanhP p x := (eq_div_iff hx.ne').mp hslope
  nlinarith [hx]

/-- For $p > 1$, the function $\varsigma(x) = x / \tanh_p x$ is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_div_tanhP {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (fun x ↦ x / tanhP p x) (Set.Ioi 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  intro x hx y hy hxy
  set b : ℝ := y + 1
  have hy_lt_b : y < b := lt_add_one y
  have hmono_b : StrictMonoOn (fun t ↦ t / tanhP p t) (Set.Ioo 0 b) := by
    refine PaperLib.Real.strictMonoOn_div_of_deriv_div continuousOn_id
      (continuous_tanhP hp0).continuousOn
      differentiableOn_id
      (fun t _ ↦ (hasDerivAt_tanhP_eq_sechP_rpow hp t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ ?_) rfl (tanhP_zero hp0) (fun u hu v hv huv ↦ ?_)
    · rw [(hasDerivAt_tanhP_eq_sechP_rpow hp t).deriv]
      exact (Real.rpow_pos_of_pos (sechP_pos hp0 t) p).ne'
    · change deriv id u / deriv (tanhP p) u < deriv id v / deriv (tanhP p) v
      rw [deriv_id, deriv_id,
        (hasDerivAt_tanhP_eq_sechP_rpow hp u).deriv,
        (hasDerivAt_tanhP_eq_sechP_rpow hp v).deriv]
      have hcu_lt : coshP p u < coshP p v :=
        strictMonoOn_coshP_Ici hp hu.1.le hv.1.le huv
      have hsu_gt : sechP p v < sechP p u :=
        one_div_lt_one_div_of_lt (coshP_pos hp0 u) hcu_lt
      have hlt_p : sechP p v ^ p < sechP p u ^ p :=
        Real.rpow_lt_rpow (sechP_pos hp0 v).le hsu_gt hp0
      exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (sechP_pos hp0 v) p) hlt_p
  exact hmono_b ⟨hx, hxy.trans hy_lt_b⟩ ⟨hy, hy_lt_b⟩ hxy

/-- Continuous extension of $x / \tanh_p x$ to $x = 0$ by the value $1$. -/
def divTanhPExt (p x : ℝ) : ℝ := if x = 0 then 1 else x / tanhP p x

/-- Definitional unfolding of `divTanhPExt`. -/
theorem divTanhPExt_def (p x : ℝ) :
    divTanhPExt p x = if x = 0 then 1 else x / tanhP p x := by rw [divTanhPExt]

/-- At $x = 0$, `divTanhPExt p 0 = 1`. -/
@[simp, grind =]
theorem divTanhPExt_zero (p : ℝ) : divTanhPExt p 0 = 1 := by
  simp [divTanhPExt_def]

/-- Away from $0$, `divTanhPExt p x = x / tanhP p x`. -/
theorem divTanhPExt_of_ne_zero {p x : ℝ} (hx : x ≠ 0) :
    divTanhPExt p x = x / tanhP p x := by
  rw [divTanhPExt_def]
  split_ifs with h
  · exact absurd h hx
  · rfl

/-- For $p > 1$, the continuous extension of $x / \tanh_p x$ is strictly increasing on
$[0, \infty)$. -/
theorem strictMonoOn_divTanhPExt_Ici {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (divTanhPExt p) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hy_pos : 0 < y := lt_of_le_of_lt hx hxy
  rw [divTanhPExt_of_ne_zero hy_pos.ne']
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [divTanhPExt_zero]
    exact one_lt_div_tanhP hp hy_pos
  · rw [divTanhPExt_of_ne_zero hx_pos.ne']
    exact strictMonoOn_div_tanhP hp hx_pos hy_pos hxy

/-! ### Best-possible-constant optimality criteria for exponential bounds -/

/-- If $\Phi > 0$ on $(0, M)$ ($M > 0$) and $x \mapsto \frac{\ln \Phi(x)}{x^p}$ is strictly
decreasing on $(0, M)$ with right limit $\beta$ at $0^+$ and left limit $\alpha$ at $M^-$, then
$e^{\alpha x^p} < \Phi(x) < e^{\beta x^p}$ for all $x \in (0, M)$, and $\alpha$, $\beta$ are the
best possible constants for both strict and non-strict exponential bounds on $(0, M)$. -/
theorem exp_bounds_and_best_of_strictAntiOn_log_div {p M α β : ℝ} {Φ : ℝ → ℝ}
    (hM : 0 < M)
    (hpos : ∀ x ∈ Set.Ioo 0 M, 0 < Φ x)
    (hanti : StrictAntiOn (fun x ↦ Real.log (Φ x) / x ^ p) (Set.Ioo 0 M))
    (h0 : Tendsto (fun x ↦ Real.log (Φ x) / x ^ p) (𝓝[>] 0) (𝓝 β))
    (hM_lim : Tendsto (fun x ↦ Real.log (Φ x) / x ^ p) (𝓝[<] M) (𝓝 α)) :
    (∀ x ∈ Set.Ioo 0 M, Real.exp (α * x ^ p) < Φ x ∧ Φ x < Real.exp (β * x ^ p)) ∧
      IsGreatest {c : ℝ | ∀ x ∈ Set.Ioo 0 M, Real.exp (c * x ^ p) < Φ x} α ∧
      IsLeast {c : ℝ | ∀ x ∈ Set.Ioo 0 M, Φ x < Real.exp (c * x ^ p)} β ∧
      IsGreatest {c : ℝ | ∀ x ∈ Set.Ioo 0 M, Real.exp (c * x ^ p) ≤ Φ x} α ∧
      IsLeast {c : ℝ | ∀ x ∈ Set.Ioo 0 M, Φ x ≤ Real.exp (c * x ^ p)} β := by
  let Q : ℝ → ℝ := fun x ↦ Real.log (Φ x) / x ^ p
  have hQ_bounds : ∀ x ∈ Set.Ioo 0 M, α < Q x ∧ Q x < β := by
    intro x hx
    set x₁ : ℝ := x / 2
    set x₂ : ℝ := (x + M) / 2
    have hx₁_mem : x₁ ∈ Set.Ioo 0 M := ⟨half_pos hx.1, by dsimp [x₁]; linarith [hx.2]⟩
    have hx₂_mem : x₂ ∈ Set.Ioo 0 M := ⟨by dsimp [x₂]; linarith [hx.1, hM],
      by dsimp [x₂]; linarith [hx.2]⟩
    have hlt₁ : Q x < Q x₁ := hanti hx₁_mem hx (by dsimp [x₁]; linarith [hx.1])
    have hlt₂ : Q x₂ < Q x := hanti hx hx₂_mem (by dsimp [x₂]; linarith [hx.2])
    have hle_β : Q x₁ ≤ β := by
      refine ge_of_tendsto h0 ?_
      filter_upwards [Ioo_mem_nhdsGT hx₁_mem.1] with t ht
      exact (hanti ⟨ht.1, ht.2.trans hx₁_mem.2⟩ hx₁_mem ht.2).le
    have hge_α : α ≤ Q x₂ := by
      refine le_of_tendsto hM_lim ?_
      filter_upwards [Ioo_mem_nhdsLT hx₂_mem.2] with t ht
      exact (hanti hx₂_mem ⟨hx₂_mem.1.trans ht.1, ht.2⟩ ht.1).le
    exact ⟨hge_α.trans_lt hlt₂, hlt₁.trans_le hle_β⟩
  have hexp_bounds : ∀ x ∈ Set.Ioo 0 M,
      Real.exp (α * x ^ p) < Φ x ∧ Φ x < Real.exp (β * x ^ p) := by
    intro x hx
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx.1 p
    obtain ⟨hα, hβ⟩ := hQ_bounds x hx
    constructor
    · rw [← Real.exp_log (hpos x hx)]
      exact Real.exp_lt_exp.mpr ((lt_div_iff₀ hxp).mp hα)
    · rw [← Real.exp_log (hpos x hx)]
      exact Real.exp_lt_exp.mpr ((div_lt_iff₀ hxp).mp hβ)
  have hα_max : ∀ c : ℝ, (∀ x ∈ Set.Ioo 0 M, Real.exp (c * x ^ p) ≤ Φ x) → c ≤ α := by
    intro c hc
    refine ge_of_tendsto hM_lim ?_
    filter_upwards [Ioo_mem_nhdsLT hM] with x hx
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx.1 p
    have hlog : c * x ^ p ≤ Real.log (Φ x) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hc x hx)
    exact (le_div_iff₀ hxp).mpr hlog
  have hβ_min : ∀ c : ℝ, (∀ x ∈ Set.Ioo 0 M, Φ x ≤ Real.exp (c * x ^ p)) → β ≤ c := by
    intro c hc
    refine le_of_tendsto h0 ?_
    filter_upwards [Ioo_mem_nhdsGT hM] with x hx
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx.1 p
    have hlog : Real.log (Φ x) ≤ c * x ^ p := by
      simpa only [Real.log_exp] using Real.log_le_log (hpos x hx) (hc x hx)
    exact (div_le_iff₀ hxp).mpr hlog
  refine ⟨hexp_bounds,
    ⟨fun x hx ↦ (hexp_bounds x hx).1, fun c hc ↦ hα_max c fun x hx ↦ (hc x hx).le⟩,
    ⟨fun x hx ↦ (hexp_bounds x hx).2, fun c hc ↦ hβ_min c fun x hx ↦ (hc x hx).le⟩,
    ⟨fun x hx ↦ (hexp_bounds x hx).1.le, hα_max⟩,
    ⟨fun x hx ↦ (hexp_bounds x hx).2.le, hβ_min⟩⟩

/-- If $\Phi > 0$ on $(0, M)$ ($M > 0$) and $x \mapsto \frac{\ln \Phi(x)}{x^p}$ is strictly
increasing on $(0, M)$ with right limit $\alpha$ at $0^+$ and left limit $\beta$ at $M^-$, then
$e^{\alpha x^p} < \Phi(x) < e^{\beta x^p}$ for all $x \in (0, M)$, and $\alpha$, $\beta$ are the
best possible constants for both strict and non-strict exponential bounds on $(0, M)$. -/
theorem exp_bounds_and_best_of_strictMonoOn_log_div {p M α β : ℝ} {Φ : ℝ → ℝ}
    (hM : 0 < M)
    (hpos : ∀ x ∈ Set.Ioo 0 M, 0 < Φ x)
    (hmono : StrictMonoOn (fun x ↦ Real.log (Φ x) / x ^ p) (Set.Ioo 0 M))
    (h0 : Tendsto (fun x ↦ Real.log (Φ x) / x ^ p) (𝓝[>] 0) (𝓝 α))
    (hM_lim : Tendsto (fun x ↦ Real.log (Φ x) / x ^ p) (𝓝[<] M) (𝓝 β)) :
    (∀ x ∈ Set.Ioo 0 M, Real.exp (α * x ^ p) < Φ x ∧ Φ x < Real.exp (β * x ^ p)) ∧
      IsGreatest {c : ℝ | ∀ x ∈ Set.Ioo 0 M, Real.exp (c * x ^ p) < Φ x} α ∧
      IsLeast {c : ℝ | ∀ x ∈ Set.Ioo 0 M, Φ x < Real.exp (c * x ^ p)} β ∧
      IsGreatest {c : ℝ | ∀ x ∈ Set.Ioo 0 M, Real.exp (c * x ^ p) ≤ Φ x} α ∧
      IsLeast {c : ℝ | ∀ x ∈ Set.Ioo 0 M, Φ x ≤ Real.exp (c * x ^ p)} β := by
  have hinv_pos : ∀ x ∈ Set.Ioo 0 M, 0 < (Φ x)⁻¹ := fun x hx ↦ inv_pos.mpr (hpos x hx)
  have hinv_anti : StrictAntiOn (fun x ↦ Real.log ((Φ x)⁻¹) / x ^ p) (Set.Ioo 0 M) := by
    intro x hx y hy hxy
    dsimp only
    rw [Real.log_inv, Real.log_inv, neg_div, neg_div]
    exact neg_lt_neg (hmono hx hy hxy)
  have h0' : Tendsto (fun x ↦ Real.log ((Φ x)⁻¹) / x ^ p) (𝓝[>] 0) (𝓝 (-α)) := by
    simpa only [Real.log_inv, neg_div] using h0.neg
  have hM' : Tendsto (fun x ↦ Real.log ((Φ x)⁻¹) / x ^ p) (𝓝[<] M) (𝓝 (-β)) := by
    simpa only [Real.log_inv, neg_div] using hM_lim.neg
  obtain ⟨hbds, hmax_lt, hmin_lt, hmax_le, hmin_le⟩ :=
    exp_bounds_and_best_of_strictAntiOn_log_div hM hinv_pos hinv_anti h0' hM'
  have hlt_iff₁ : ∀ c x, x ∈ Set.Ioo 0 M →
      (Real.exp ((-c) * x ^ p) < (Φ x)⁻¹ ↔ Φ x < Real.exp (c * x ^ p)) := fun c x hx ↦ by
    rw [neg_mul, Real.exp_neg, inv_lt_inv₀ (Real.exp_pos _) (hpos x hx)]
  have hlt_iff₂ : ∀ c x, x ∈ Set.Ioo 0 M →
      ((Φ x)⁻¹ < Real.exp ((-c) * x ^ p) ↔ Real.exp (c * x ^ p) < Φ x) := fun c x hx ↦ by
    rw [neg_mul, Real.exp_neg, inv_lt_inv₀ (hpos x hx) (Real.exp_pos _)]
  have hle_iff₁ : ∀ c x, x ∈ Set.Ioo 0 M →
      (Real.exp ((-c) * x ^ p) ≤ (Φ x)⁻¹ ↔ Φ x ≤ Real.exp (c * x ^ p)) := fun c x hx ↦ by
    rw [neg_mul, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (hpos x hx)]
  have hle_iff₂ : ∀ c x, x ∈ Set.Ioo 0 M →
      ((Φ x)⁻¹ ≤ Real.exp ((-c) * x ^ p) ↔ Real.exp (c * x ^ p) ≤ Φ x) := fun c x hx ↦ by
    rw [neg_mul, Real.exp_neg, inv_le_inv₀ (hpos x hx) (Real.exp_pos _)]
  refine ⟨fun x hx ↦ ⟨(hlt_iff₂ α x hx).mp (hbds x hx).2, (hlt_iff₁ β x hx).mp (hbds x hx).1⟩,
    ⟨fun x hx ↦ (hlt_iff₂ α x hx).mp (hbds x hx).2,
      fun c hc ↦ neg_le_neg_iff.mp (hmin_lt.2 fun x hx ↦ (hlt_iff₂ c x hx).mpr (hc x hx))⟩,
    ⟨fun x hx ↦ (hlt_iff₁ β x hx).mp (hbds x hx).1,
      fun c hc ↦ neg_le_neg_iff.mp (hmax_lt.2 fun x hx ↦ (hlt_iff₁ c x hx).mpr (hc x hx))⟩,
    ⟨fun x hx ↦ (hle_iff₂ α x hx).mp (hbds x hx).2.le,
      fun c hc ↦ neg_le_neg_iff.mp (hmin_le.2 fun x hx ↦ (hle_iff₂ c x hx).mpr (hc x hx))⟩,
    ⟨fun x hx ↦ (hle_iff₁ β x hx).mp (hbds x hx).1.le,
      fun c hc ↦ neg_le_neg_iff.mp (hmax_le.2 fun x hx ↦ (hle_iff₁ c x hx).mpr (hc x hx))⟩⟩

end Papers.arxiv_2403_09649

end
