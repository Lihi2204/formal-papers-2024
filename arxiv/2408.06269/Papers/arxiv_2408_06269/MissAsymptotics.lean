module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou-Faycal, Ibrahim
   Issa, "Testing the Isotropic Cauchy Hypothesis", arXiv:2408.06269 (v1),
   https://arxiv.org/abs/2408.06269, DOI: https://doi.org/10.3390/e26121084. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06269.OperatingRegimes
public import Papers.arxiv_2408_06269.ThresholdInversion
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Asymptotics and Inversion of the Missed-Detection Probability `1 - P_D`

This module formalizes the Appendix C lower bound and Regime `(R-i)` equivalence for $1 - P_D$,
the `1 - P_D` part of Lemma 1 (`\label{lem:asymptotics}`), the Regime `(R-iii)` limit
$1 - P_D \to 1$ (`\label{lem:regime}`), and the Regime `(R-ii)` limit function
`missRegime2Limit`, its monotonicity/boundary analysis, convergence, and threshold inversion for
Fahs, Abou-Faycal, and Issa (`arXiv:2408.06269v1`).

## Main declarations

* `Papers.«arxiv-2408.06269».pMiss_ge_upperIncompleteGamma`: Appendix C lower bound
  `\eqref{eq:uppbdapp}` on $1 - P_D$ in terms of $\Gamma(1/2, \cdot)$.
* `Papers.«arxiv-2408.06269».tendsto_pMiss_div_upperIncompleteGamma_regime1`: Appendix C
  asymptotic equivalence `\eqref{eq:bdR2fixed}` under Regime `(R-i)`.
* `Papers.«arxiv-2408.06269».tendsto_pMiss_div_regime1`: Lemma 1 (`\label{lem:asymptotics}`)
  missed-detection asymptotic $1 - P_D \sim (2/\sqrt{\pi})\sqrt{\ln(\eta_{\max}/\eta)}/\eta_{\max}$
  under Regime `(R-i)`.
* `Papers.«arxiv-2408.06269».tendsto_pMiss_regime3`: Regime `(R-iii)` limit $1 - P_D \to 1$.
* `Papers.«arxiv-2408.06269».missRegime2Limit`,
  `Papers.«arxiv-2408.06269».continuousOn_missRegime2Limit`,
  `Papers.«arxiv-2408.06269».strictAntiOn_missRegime2Limit`,
  `Papers.«arxiv-2408.06269».tendsto_missRegime2Limit_nhdsGT_zero`,
  `Papers.«arxiv-2408.06269».tendsto_missRegime2Limit_nhdsLT_one`,
  `Papers.«arxiv-2408.06269».existsUnique_kappa_of_mem_Ioo`: Regime `(R-ii)` limit function and
  unique inversion on $(0, 1)$.
* `Papers.«arxiv-2408.06269».tendsto_pMiss_regime2`,
  `Papers.«arxiv-2408.06269».tendsto_div_etaMax_rpow_of_pMiss_eq`: dominated convergence limit
  under Regime `(R-ii)` and threshold inversion from $(1 - P_D) = \varepsilon$.

## Source correspondence

* `Arxiv.tex`:
  - Appendix C (`\label{app:proofeq}`), lines 1475–1508, Eq. `\eqref{eq:uppbdapp}` and
    `\eqref{eq:bdR2fixed}`.
  - Section 4.3 (`\label{lem:asymptotics}`), lines 619–659, Eq. `\eqref{eq:taylorGamma}`–
    `\eqref{eq:finalanswer}`.
  - Section 4.3 (`\label{lem:regime}`), lines 804–827.

-/

public section

noncomputable section

open MeasureTheory Real Set Filter Topology

open scoped Interval

namespace Papers.arxiv_2408_06269

/-! ### Helper integral and analytic bounds -/

private lemma integral_exp_neg_mul_rpow_neg_half {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) :
    ∫ u in a..b, Real.exp (-(c * u)) * u ^ (-(1 / 2 : ℝ)) =
      Real.sqrt (1 / c) *
        (Real.upperIncompleteGamma (1 / 2) (c * a) -
          Real.upperIncompleteGamma (1 / 2) (c * b)) := by
  let g : ℝ → ℝ := fun u ↦ u ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(c * u))
  have ha_int : IntegrableOn g (Ioi a) volume :=
    Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := 1 / 2) hc ha
  have hb_int : IntegrableOn g (Ioi b) volume :=
    Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := 1 / 2) hc (ha.trans_le hab)
  have hunion := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (ha_int.mono_set Ioc_subset_Ioi_self) (ha_int.mono_set (Ioi_subset_Ioi hab))
  rw [Ioc_union_Ioi_eq_Ioi hab] at hunion
  have heq_g : EqOn (fun u ↦ Real.exp (-(c * u)) * u ^ (-(1 / 2 : ℝ))) g (Ioc a b) := by
    intro u _
    dsimp [g]
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, mul_comm]
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_fun measurableSet_Ioc heq_g]
  have hdiff : ∫ u in Ioc a b, g u = (∫ u in Ioi a, g u) - ∫ u in Ioi b, g u :=
    eq_sub_of_add_eq hunion.symm
  rw [hdiff]
  have hIa := Real.integral_Ioi_rpow_mul_exp_neg_mul (1 / 2) hc ha.le
  have hIb := Real.integral_Ioi_rpow_mul_exp_neg_mul (1 / 2) hc (ha.trans_le hab).le
  dsimp only [g]
  rw [hIa, hIb, ← mul_sub]
  congr 1
  rw [Real.rpow_neg hc.le, ← Real.inv_rpow hc.le, ← one_div, ← Real.sqrt_eq_rpow]

private lemma gamma_ratio_mul_sqrt_tendsto :
    Tendsto (fun n : ℕ ↦
      (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        Real.sqrt (2 / ((n : ℝ) + 1)))
      atTop (𝓝 1) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp tendsto_nat_div_add_one
  have hmul := tendsto_Gamma_half_add_one_div_Gamma_half_div_sqrt.mul hsqrt
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq : Real.sqrt ((n : ℝ) / 2) * Real.sqrt (2 / ((n : ℝ) + 1)) =
      Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [← hsq]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < (n : ℝ) / 2)).ne']

private lemma tendsto_log_one_add_div_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (𝓝[>] 0) (𝓝 1) := by
  have hlo : Tendsto (fun t : ℝ ↦ 1 / (1 + t)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + t) (𝓝[>] 0) (𝓝 1) :=
      (continuous_const.add continuous_id).continuousWithinAt.tendsto.trans (by simp)
    simpa only [one_div, inv_one] using h1.inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h1t : 0 < 1 + t := by linarith
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
    rw [Real.log_inv] at hlog
    have hid : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [h1t.ne']; ring
    have hle : t / (1 + t) ≤ Real.log (1 + t) := by linarith [hid, hlog]
    rw [le_div_iff₀ ht]
    calc 1 / (1 + t) * t = t / (1 + t) := by ring
      _ ≤ Real.log (1 + t) := hle
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (div_le_one ht).mpr (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)])

private lemma monotoneOn_sub_log_one_add :
    MonotoneOn (fun u : ℝ ↦ u - Real.log (1 + u)) (Ici 0) := by
  intro u₁ hu₁ u₂ hu₂ h12
  have h1 : 0 < 1 + u₁ := by linarith [mem_Ici.mp hu₁]
  have h2 : 0 < 1 + u₂ := by linarith [mem_Ici.mp hu₂]
  have hlog : Real.log ((1 + u₂) / (1 + u₁)) ≤ (1 + u₂) / (1 + u₁) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h2 h1)
  have hdiv : (1 + u₂) / (1 + u₁) - 1 = (u₂ - u₁) / (1 + u₁) := by
    field_simp [h1.ne']; ring
  have hle : (u₂ - u₁) / (1 + u₁) ≤ u₂ - u₁ :=
    div_le_self (sub_nonneg.mpr h12) (by linarith [mem_Ici.mp hu₁])
  rw [Real.log_div h2.ne' h1.ne'] at hlog
  linarith

/-! ### Appendix C bounds and Regime `(R-i)` equivalence -/

/-- Appendix C lower bound `\eqref{eq:uppbdapp}` on `1 - P_D` in terms of `upperIncompleteGamma`.
-/
theorem pMiss_ge_upperIncompleteGamma {n : ℕ} (hn : 1 ≤ n) {σ γ η : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hη₀ : 0 < η) (hη : η ≤ etaMax n (xiParam σ γ))
    (hr1 : 0 < rootR1Sq n (xiParam σ γ) η) :
    (1 / Real.sqrt Real.pi) *
        (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        Real.sqrt (2 / ((n : ℝ) + 1)) *
        (Real.upperIncompleteGamma (1 / 2)
            (((n : ℝ) + 1) / (2 * rootR2Sq n (xiParam σ γ) η)) -
          Real.upperIncompleteGamma (1 / 2)
            (((n : ℝ) + 1) / (2 * rootR1Sq n (xiParam σ γ) η))) ≤
      pMiss n σ γ η := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  have hr12 : rootR1Sq n ξ η ≤ rootR2Sq n ξ η := rootR1Sq_le_rootR2Sq n hξ hη₀ hη
  have hr2 : 0 < rootR2Sq n ξ η := lt_of_lt_of_le hr1 hr12
  let a : ℝ := (rootR2Sq n ξ η)⁻¹
  let b : ℝ := (rootR1Sq n ξ η)⁻¹
  let c : ℝ := ((n : ℝ) + 1) / 2
  have ha : 0 < a := inv_pos.mpr hr2
  have hab : a ≤ b := inv_anti₀ hr1 hr12
  have hc : 0 < c := by dsimp [c]; positivity
  have hint_exp : IntervalIntegrable
      (fun u : ℝ ↦ Real.exp (-(c * u)) * u ^ (-(1 / 2 : ℝ))) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    refine (Real.continuous_exp.continuousOn.comp
      (continuousOn_const.mul continuousOn_id).neg fun _ _ ↦ mem_univ _).mul ?_
    exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (ha.trans_le hu.1).ne'
  have hint_pow : IntervalIntegrable
      (fun u : ℝ ↦ (1 + u) ^ (-c) * u ^ (-(1 / 2 : ℝ))) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun u hu ↦
        Or.inl (by linarith [ha.trans_le hu.1])
    · exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (ha.trans_le hu.1).ne'
  have hmono : ∫ u in a..b, Real.exp (-(c * u)) * u ^ (-(1 / 2 : ℝ)) ≤
      ∫ u in a..b, (1 + u) ^ (-c) * u ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_mono_on hab hint_exp hint_pow fun u hu ↦ ?_
    have hu_pos : 0 < u := ha.trans_le hu.1
    have h1u : 0 < 1 + u := by linarith
    have hexp_le : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hpow_le : (Real.exp u) ^ (-c) ≤ (1 + u) ^ (-c) :=
      Real.rpow_le_rpow_of_nonpos h1u hexp_le (by linarith)
    rw [← Real.exp_mul, show u * -c = -(c * u) by ring] at hpow_le
    exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hu_pos.le _)
  have heval := integral_exp_neg_mul_rpow_neg_half ha hab hc
  have hc1 : 1 / c = 2 / ((n : ℝ) + 1) := by dsimp [c]; field_simp
  have hca : c * a = ((n : ℝ) + 1) / (2 * rootR2Sq n ξ η) := by
    dsimp [c, a]; field_simp [hr2.ne']
  have hcb : c * b = ((n : ℝ) + 1) / (2 * rootR1Sq n ξ η) := by
    dsimp [c, b]; field_simp [hr1.ne']
  rw [hc1, hca, hcb] at heval
  have hpref_nn : 0 ≤ (1 / Real.sqrt Real.pi) *
      (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) := by
    have hgn : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hgn1 : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  rw [pMiss_eq_inv_sq_integral hn hσ hγ hr1 hη₀ hη]
  calc
    (1 / Real.sqrt Real.pi) * (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        Real.sqrt (2 / ((n : ℝ) + 1)) *
        (Real.upperIncompleteGamma (1 / 2) (((n : ℝ) + 1) / (2 * rootR2Sq n ξ η)) -
          Real.upperIncompleteGamma (1 / 2) (((n : ℝ) + 1) / (2 * rootR1Sq n ξ η)))
      = (1 / Real.sqrt Real.pi) * (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
          ∫ u in a..b, Real.exp (-(c * u)) * u ^ (-(1 / 2 : ℝ)) := by
        rw [heval]; ring
    _ ≤ (1 / Real.sqrt Real.pi) * (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
          ∫ u in a..b, (1 + u) ^ (-c) * u ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hmono hpref_nn

private lemma eventually_roots_pos_regime1 {ξ : ℝ} (hξ : 0 < ξ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n ∧ η n < etaMax n ξ)
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 1)) :
    ∀ᶠ n in atTop,
      0 < rootR1Sq n ξ (η n) ∧ rootR1Sq n ξ (η n) < rootR2Sq n ξ (η n) := by
  have hrmax : Tendsto (fun n : ℕ ↦ ξ ^ 2 * (((n : ℝ) + 1) / 2)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
      zero_lt_two).const_mul_atTop (sq_pos_of_pos hξ)
  have hr1_top : Tendsto (fun n : ℕ ↦ rootR1Sq n ξ (η n)) atTop atTop := by
    refine ((tendsto_rootR1Sq_div_rMax hξ hη hreg).pos_mul_atTop zero_lt_one hrmax).congr' ?_
    filter_upwards with n
    exact div_mul_cancel₀ _ (by positivity)
  filter_upwards [hη, hr1_top.eventually_gt_atTop 0] with n ⟨hn₀, hnm⟩ hr1
  have hlt1 := rootR1Sq_lt_rMaxSq n hξ hn₀ hnm
  have hlt2 := rMaxSq_lt_rootR2Sq n hξ hn₀ hnm
  exact ⟨hr1, lt_trans hlt1 hlt2⟩

/-- Appendix C asymptotic equivalence `\eqref{eq:bdR2fixed}` under Regime `(R-i)`. -/
theorem tendsto_pMiss_div_upperIncompleteGamma_regime1 {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    {η : ℕ → ℝ} (hη : ∀ᶠ n in atTop, 0 < η n ∧ η n < etaMax n (xiParam σ γ))
    (hreg : Tendsto (fun n : ℕ ↦
        (η n / etaMax n (xiParam σ γ)) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ pMiss n σ γ (η n) /
      ((1 / Real.sqrt Real.pi) *
        (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        Real.sqrt (2 / ((n : ℝ) + 1)) *
        (Real.upperIncompleteGamma (1 / 2)
            (((n : ℝ) + 1) / (2 * rootR2Sq n (xiParam σ γ) (η n))) -
          Real.upperIncompleteGamma (1 / 2)
            (((n : ℝ) + 1) / (2 * rootR1Sq n (xiParam σ γ) (η n))))))
      atTop (𝓝 1) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  have hroots := eventually_roots_pos_regime1 hξ hη hreg
  have hrmax : Tendsto (fun n : ℕ ↦ ξ ^ 2 * (((n : ℝ) + 1) / 2)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
      zero_lt_two).const_mul_atTop (sq_pos_of_pos hξ)
  have hr1_top : Tendsto (fun n : ℕ ↦ rootR1Sq n ξ (η n)) atTop atTop := by
    refine ((tendsto_rootR1Sq_div_rMax hξ hη hreg).pos_mul_atTop zero_lt_one hrmax).congr' ?_
    filter_upwards with n
    exact div_mul_cancel₀ _ (by positivity)
  have hb_lim : Tendsto (fun n : ℕ ↦ (rootR1Sq n ξ (η n))⁻¹) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp hr1_top, ?_⟩
    filter_upwards [hroots] with n ⟨hr1, _⟩
    exact inv_pos.mpr hr1
  have hmb_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (2 * rootR1Sq n ξ (η n)))
      atTop (𝓝 (1 / ξ ^ 2)) := by
    have hinv := (tendsto_rootR1Sq_div_rMax hξ hη hreg).inv₀ one_ne_zero
    have hmul := (tendsto_const_nhds (x := (1 : ℝ) / ξ ^ 2)).mul hinv
    rw [inv_one, mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [hroots] with n ⟨hr1, _⟩
    field_simp [hξ.ne', hr1.ne']
  have hlog_rat : Tendsto (fun n : ℕ ↦
      Real.log (1 + (rootR1Sq n ξ (η n))⁻¹) / (rootR1Sq n ξ (η n))⁻¹) atTop (𝓝 1) :=
    tendsto_log_one_add_div_nhdsGT_zero.comp hb_lim
  have hexp_lim : Tendsto (fun n : ℕ ↦
      Real.exp (((n : ℝ) + 1) / 2 *
        ((rootR1Sq n ξ (η n))⁻¹ - Real.log (1 + (rootR1Sq n ξ (η n))⁻¹))))
      atTop (𝓝 1) := by
    have harg : Tendsto (fun n : ℕ ↦
        ((n : ℝ) + 1) / (2 * rootR1Sq n ξ (η n)) -
          (((n : ℝ) + 1) / (2 * rootR1Sq n ξ (η n))) *
            (Real.log (1 + (rootR1Sq n ξ (η n))⁻¹) / (rootR1Sq n ξ (η n))⁻¹))
        atTop (𝓝 0) := by
      simpa only [mul_one, sub_self] using hmb_lim.sub (hmb_lim.mul hlog_rat)
    have hexp := (Real.continuous_exp.tendsto 0).comp harg
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [hroots] with n ⟨hr1, _⟩
    dsimp only [Function.comp_def]
    congr 1
    field_simp [hr1.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hη, hroots] with n hn ⟨hn₀, hnm⟩ ⟨hr1, hr12⟩
    have hbd := pMiss_ge_upperIncompleteGamma hn hσ hγ hn₀ hnm.le hr1
    have hlt_arg : ((n : ℝ) + 1) / (2 * rootR2Sq n ξ (η n)) <
        ((n : ℝ) + 1) / (2 * rootR1Sq n ξ (η n)) :=
      div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
    have hr2 : 0 < rootR2Sq n ξ (η n) := hr1.trans hr12
    have ha_pos : 0 < ((n : ℝ) + 1) / (2 * rootR2Sq n ξ (η n)) := by positivity
    have hb_pos : 0 < ((n : ℝ) + 1) / (2 * rootR1Sq n ξ (η n)) := by positivity
    have hGamma_pos : 0 < Real.upperIncompleteGamma (1 / 2)
          (((n : ℝ) + 1) / (2 * rootR2Sq n ξ (η n))) -
        Real.upperIncompleteGamma (1 / 2)
          (((n : ℝ) + 1) / (2 * rootR1Sq n ξ (η n))) :=
      sub_pos.mpr
        (Real.strictAntiOn_upperIncompleteGamma (by norm_num) ha_pos.le hb_pos.le hlt_arg)
    have hgn : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hgn1 : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hden_pos : 0 < (1 / Real.sqrt Real.pi) *
        (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        Real.sqrt (2 / ((n : ℝ) + 1)) *
        (Real.upperIncompleteGamma (1 / 2) (((n : ℝ) + 1) / (2 * rootR2Sq n ξ (η n))) -
          Real.upperIncompleteGamma (1 / 2) (((n : ℝ) + 1) / (2 * rootR1Sq n ξ (η n)))) := by
      positivity
    exact (one_le_div hden_pos).mpr hbd
  · filter_upwards [eventually_ge_atTop 1, hη, hroots] with n hn ⟨hn₀, hnm⟩ ⟨hr1, hr12⟩
    have hr2 : 0 < rootR2Sq n ξ (η n) := hr1.trans hr12
    let a : ℝ := (rootR2Sq n ξ (η n))⁻¹
    let b : ℝ := (rootR1Sq n ξ (η n))⁻¹
    let c : ℝ := ((n : ℝ) + 1) / 2
    have ha : 0 < a := inv_pos.mpr hr2
    have hab : a ≤ b := inv_anti₀ hr1 hr12.le
    have hc : 0 < c := by dsimp [c]; positivity
    let K : ℝ := Real.exp (c * (b - Real.log (1 + b)))
    have hK_nn : 0 ≤ K := Real.exp_nonneg _
    have hint_pow : IntervalIntegrable
        (fun u : ℝ ↦ (1 + u) ^ (-c) * u ^ (-(1 / 2 : ℝ))) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      refine ContinuousOn.mul ?_ ?_
      · exact ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun u hu ↦
          Or.inl (by linarith [ha.trans_le hu.1])
      · exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (ha.trans_le hu.1).ne'
    have hint_exp : IntervalIntegrable
        (fun u : ℝ ↦ K * (Real.exp (-(c * u)) * u ^ (-(1 / 2 : ℝ)))) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      refine continuousOn_const.mul ((Real.continuous_exp.continuousOn.comp
        (continuousOn_const.mul continuousOn_id).neg fun _ _ ↦ mem_univ _).mul ?_)
      exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (ha.trans_le hu.1).ne'
    have hmono : ∫ u in a..b, (1 + u) ^ (-c) * u ^ (-(1 / 2 : ℝ)) ≤
        ∫ u in a..b, K * (Real.exp (-(c * u)) * u ^ (-(1 / 2 : ℝ))) := by
      refine intervalIntegral.integral_mono_on hab hint_pow hint_exp fun u hu ↦ ?_
      have hu_pos : 0 < u := ha.trans_le hu.1
      have hsub_le : u - Real.log (1 + u) ≤ b - Real.log (1 + b) :=
        monotoneOn_sub_log_one_add hu_pos.le (ha.trans_le hab).le hu.2
      have harg_le : -c * Real.log (1 + u) ≤ c * (b - Real.log (1 + b)) - c * u := by
        have hm := mul_le_mul_of_nonneg_left hsub_le hc.le
        linarith
      have hpow_le : (1 + u) ^ (-c) ≤ K * Real.exp (-(c * u)) := by
        rw [Real.rpow_def_of_pos (by linarith), mul_comm (Real.log (1 + u)) (-c)]
        dsimp [K]
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        (1 + u) ^ (-c) * u ^ (-(1 / 2 : ℝ))
          ≤ K * Real.exp (-(c * u)) * u ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hu_pos.le _)
        _ = K * (Real.exp (-(c * u)) * u ^ (-(1 / 2 : ℝ))) := by ring
    rw [intervalIntegral.integral_const_mul] at hmono
    have heval := integral_exp_neg_mul_rpow_neg_half ha hab hc
    have hc1 : 1 / c = 2 / ((n : ℝ) + 1) := by dsimp [c]; field_simp
    have hca : c * a = ((n : ℝ) + 1) / (2 * rootR2Sq n ξ (η n)) := by
      dsimp [c, a]; field_simp [hr2.ne']
    have hcb : c * b = ((n : ℝ) + 1) / (2 * rootR1Sq n ξ (η n)) := by
      dsimp [c, b]; field_simp [hr1.ne']
    rw [hc1, hca, hcb] at heval
    have hgn : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hgn1 : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hpref_nn : 0 ≤ (1 / Real.sqrt Real.pi) *
        (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) := by positivity
    have hlt_arg : ((n : ℝ) + 1) / (2 * rootR2Sq n ξ (η n)) <
        ((n : ℝ) + 1) / (2 * rootR1Sq n ξ (η n)) :=
      div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
    have ha_pos : 0 < ((n : ℝ) + 1) / (2 * rootR2Sq n ξ (η n)) := by positivity
    have hb_pos : 0 < ((n : ℝ) + 1) / (2 * rootR1Sq n ξ (η n)) := by positivity
    have hGamma_pos : 0 < Real.upperIncompleteGamma (1 / 2)
          (((n : ℝ) + 1) / (2 * rootR2Sq n ξ (η n))) -
        Real.upperIncompleteGamma (1 / 2)
          (((n : ℝ) + 1) / (2 * rootR1Sq n ξ (η n))) :=
      sub_pos.mpr
        (Real.strictAntiOn_upperIncompleteGamma (by norm_num) ha_pos.le hb_pos.le hlt_arg)
    have hden_pos : 0 < (1 / Real.sqrt Real.pi) *
        (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        Real.sqrt (2 / ((n : ℝ) + 1)) *
        (Real.upperIncompleteGamma (1 / 2) (((n : ℝ) + 1) / (2 * rootR2Sq n ξ (η n))) -
          Real.upperIncompleteGamma (1 / 2) (((n : ℝ) + 1) / (2 * rootR1Sq n ξ (η n)))) := by
      positivity
    rw [div_le_iff₀ hden_pos, pMiss_eq_inv_sq_integral hn hσ hγ hr1 hn₀ hnm.le]
    calc
      (1 / Real.sqrt Real.pi) * (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
          ∫ u in a..b, (1 + u) ^ (-c) * u ^ (-(1 / 2 : ℝ))
        ≤ (1 / Real.sqrt Real.pi) * (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
            (K * ∫ u in a..b, Real.exp (-(c * u)) * u ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hmono hpref_nn
      _ = K * ((1 / Real.sqrt Real.pi) *
            (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
            Real.sqrt (2 / ((n : ℝ) + 1)) *
            (Real.upperIncompleteGamma (1 / 2) (((n : ℝ) + 1) / (2 * rootR2Sq n ξ (η n))) -
              Real.upperIncompleteGamma (1 / 2) (((n : ℝ) + 1) / (2 * rootR1Sq n ξ (η n))))) := by
          rw [heval]; ring

/-! ### Lemma 1 (`1 - P_D` under Regime `(R-i)`) -/

/-- Lemma 1 (`\label{lem:asymptotics}`, `1 - P_D` part): under Regime `(R-i)`,
`1 - P_D ~ (2 / √π) * √(ln(η_max / η)) / η_max`. -/
theorem tendsto_pMiss_div_regime1 {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n ∧ η n < etaMax n (xiParam σ γ))
    (hreg : Tendsto (fun n : ℕ ↦
        (η n / etaMax n (xiParam σ γ)) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ pMiss n σ γ (η n) /
      ((2 / Real.sqrt Real.pi) * Real.sqrt (Real.log (etaMax n (xiParam σ γ) / η n)) /
        etaMax n (xiParam σ γ))) atTop (𝓝 1) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  have hroots := eventually_roots_pos_regime1 hξ hη hreg
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / (2 * rootR2Sq n ξ (η n))
  let b : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / (2 * rootR1Sq n ξ (η n))
  have ha_lim : Tendsto a atTop (𝓝 (1 / ξ ^ 2)) := by
    have hinv := (tendsto_rootR2Sq_div_rMax hξ hη hreg).inv₀ one_ne_zero
    have hmul := (tendsto_const_nhds (x := (1 : ℝ) / ξ ^ 2)).mul hinv
    rw [inv_one, mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [hroots] with n ⟨hr1, hr12⟩
    dsimp [a]
    field_simp [hξ.ne', (hr1.trans hr12).ne']
  have hb_lim : Tendsto b atTop (𝓝 (1 / ξ ^ 2)) := by
    have hinv := (tendsto_rootR1Sq_div_rMax hξ hη hreg).inv₀ one_ne_zero
    have hmul := (tendsto_const_nhds (x := (1 : ℝ) / ξ ^ 2)).mul hinv
    rw [inv_one, mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [hroots] with n ⟨hr1, _⟩
    dsimp [b]
    field_simp [hξ.ne', hr1.ne']
  have hder_lim : ∀ {x : ℕ → ℝ}, Tendsto x atTop (𝓝 (1 / ξ ^ 2)) →
      Tendsto (fun n : ℕ ↦ x n ^ (-(1 / 2 : ℝ)) * Real.exp (-x n) / (ξ * Real.exp (-1 / ξ ^ 2)))
        atTop (𝓝 1) := by
    intro x hx
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-t)) (1 / ξ ^ 2) :=
      ((continuousAt_rpow_const _ _ (Or.inl (by positivity))).mul
        (Real.continuous_exp.comp continuous_neg).continuousAt)
    have hval : (1 / ξ ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / ξ ^ 2)) =
        ξ * Real.exp (-1 / ξ ^ 2) := by
      have hr : (1 / ξ ^ 2) ^ (-(1 / 2 : ℝ)) = ξ := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_natCast ξ 2,
          ← Real.rpow_mul hξ.le, ← Real.rpow_mul hξ.le]
        norm_num
      rw [hr, neg_div]
    have hlim := (hcont.tendsto.comp hx).div_const (ξ * Real.exp (-1 / ξ ^ 2))
    rw [Function.comp_def, hval, div_self (by positivity)] at hlim
    exact hlim
  have hr1_inv : Tendsto (fun n : ℕ ↦ (ξ ^ 2 * (((n : ℝ) + 1) / 2)) / rootR1Sq n ξ (η n))
      atTop (𝓝 1) := by
    have h := (tendsto_rootR1Sq_div_rMax hξ hη hreg).inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr fun n ↦ inv_div _ _
  have hr2_inv : Tendsto (fun n : ℕ ↦ (ξ ^ 2 * (((n : ℝ) + 1) / 2)) / rootR2Sq n ξ (η n))
      atTop (𝓝 1) := by
    have h := (tendsto_rootR2Sq_div_rMax hξ hη hreg).inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr fun n ↦ inv_div _ _
  let baseRatio : ℕ → ℝ := fun n ↦
    ((Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        Real.sqrt (2 / ((n : ℝ) + 1))) *
      ((rootR2Sq n ξ (η n) - rootR1Sq n ξ (η n)) /
        (ξ ^ 2 * ((n : ℝ) + 1) * deltaN n ξ (η n))) *
      ((ξ ^ 2 * (((n : ℝ) + 1) / 2)) / rootR1Sq n ξ (η n)) *
      ((ξ ^ 2 * (((n : ℝ) + 1) / 2)) / rootR2Sq n ξ (η n)) *
      (deltaN n ξ (η n) / (2 * Real.sqrt (Real.log (etaMax n ξ / η n) / (n : ℝ)))) *
      (etaMax n ξ / (Real.exp (1 / ξ ^ 2) * (ξ / 2) * Real.sqrt (n : ℝ)))
  have hbase_lim : Tendsto baseRatio atTop (𝓝 1) := by
    have h1234 := (((gamma_ratio_mul_sqrt_tendsto.mul
      (tendsto_rootR2Sq_sub_rootR1Sq_div hξ hη hreg)).mul hr1_inv).mul hr2_inv).mul
      (tendsto_deltaN_div_sqrt_log_nat hξ hη hreg)
    have h5 := h1234.mul (tendsto_etaMax_div_sqrt hξ)
    simpa only [one_mul] using h5
  have hlo : Tendsto (fun n : ℕ ↦
      baseRatio n * (b n ^ (-(1 / 2 : ℝ)) * Real.exp (-b n) / (ξ * Real.exp (-1 / ξ ^ 2))))
      atTop (𝓝 1) := by
    simpa only [one_mul] using hbase_lim.mul (hder_lim hb_lim)
  have hhi : Tendsto (fun n : ℕ ↦
      baseRatio n * (a n ^ (-(1 / 2 : ℝ)) * Real.exp (-a n) / (ξ * Real.exp (-1 / ξ ^ 2))))
      atTop (𝓝 1) := by
    simpa only [one_mul] using hbase_lim.mul (hder_lim ha_lim)
  let I : ℕ → ℝ := fun n ↦
    (1 / Real.sqrt Real.pi) * (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
      Real.sqrt (2 / ((n : ℝ) + 1)) *
      (Real.upperIncompleteGamma (1 / 2) (a n) - Real.upperIncompleteGamma (1 / 2) (b n))
  let T : ℕ → ℝ := fun n ↦
    (2 / Real.sqrt Real.pi) * Real.sqrt (Real.log (etaMax n ξ / η n)) / etaMax n ξ
  have hbound : ∀ᶠ n : ℕ in atTop,
      baseRatio n * (b n ^ (-(1 / 2 : ℝ)) * Real.exp (-b n) / (ξ * Real.exp (-1 / ξ ^ 2))) ≤
          I n / T n ∧
        I n / T n ≤
          baseRatio n *
            (a n ^ (-(1 / 2 : ℝ)) * Real.exp (-a n) / (ξ * Real.exp (-1 / ξ ^ 2))) := by
    filter_upwards [eventually_ge_atTop 1, hη, hroots] with n hn ⟨hn₀, hnm⟩ ⟨hr1, hr12⟩
    have hr2 : 0 < rootR2Sq n ξ (η n) := hr1.trans hr12
    have ha_pos : 0 < a n := by dsimp [a]; positivity
    have hab_lt : a n < b n := by
      dsimp [a, b]
      exact div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
    have hcont : ContinuousOn (Real.upperIncompleteGamma (1 / 2)) (Icc (a n) (b n)) :=
      (Real.continuous_upperIncompleteGamma (by norm_num)).continuousOn
    have hderiv : ∀ x ∈ Ioo (a n) (b n),
        HasDerivAt (Real.upperIncompleteGamma (1 / 2))
          (-(x ^ (-(1 / 2 : ℝ)) * Real.exp (-x))) x := fun x hx ↦ by
      simpa only [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] using
        Real.hasDerivAt_upperIncompleteGamma (1 / 2) (ha_pos.trans hx.1)
    obtain ⟨c, hcIoo, hslope⟩ :=
      exists_hasDerivAt_eq_slope (Real.upperIncompleteGamma (1 / 2)) _ hab_lt hcont hderiv
    have hc_pos : 0 < c := ha_pos.trans hcIoo.1
    have hdiff : Real.upperIncompleteGamma (1 / 2) (a n) -
          Real.upperIncompleteGamma (1 / 2) (b n) =
        (b n - a n) * (c ^ (-(1 / 2 : ℝ)) * Real.exp (-c)) := by
      have hba : b n - a n ≠ 0 := (sub_pos.mpr hab_lt).ne'
      rw [eq_div_iff hba] at hslope
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hm_pos : 0 < etaMax n ξ := etaMax_pos n hξ
    have hlog_pos : 0 < Real.log (etaMax n ξ / η n) := Real.log_pos ((one_lt_div hn₀).mpr hnm)
    have hdelta_pos : 0 < deltaN n ξ (η n) := by
      have hr_lt : (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) < 1 :=
        Real.rpow_lt_one (div_nonneg hn₀.le hm_pos.le) ((div_lt_one hm_pos).mpr hnm)
          (by positivity)
      rw [deltaN_apply]
      positivity
    have hT_pos : 0 < T n := by dsimp [T]; positivity
    have hid : I n / T n =
        baseRatio n * (c ^ (-(1 / 2 : ℝ)) * Real.exp (-c) / (ξ * Real.exp (-1 / ξ ^ 2))) := by
      have hba_eq : b n - a n =
          (((n : ℝ) + 1) / 2) * (rootR2Sq n ξ (η n) - rootR1Sq n ξ (η n)) /
            (rootR1Sq n ξ (η n) * rootR2Sq n ξ (η n)) := by
        dsimp [a, b]; field_simp [hr1.ne', hr2.ne']
      have hsq_log : Real.sqrt (Real.log (etaMax n ξ / η n) / (n : ℝ)) * Real.sqrt (n : ℝ) =
          Real.sqrt (Real.log (etaMax n ξ / η n)) := by
        rw [Real.sqrt_div hlog_pos.le,
          div_mul_cancel₀ _ (Real.sqrt_pos.mpr hn_pos).ne']
      have hsq_n1 : Real.sqrt (2 / ((n : ℝ) + 1)) ≠ 0 := by positivity
      have hexp_mul : Real.exp (1 / ξ ^ 2) * Real.exp (-(1 / ξ ^ 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      dsimp [I, T, baseRatio]
      rw [hdiff, hba_eq]
      field_simp [hξ.ne', hr1.ne', hr2.ne', hdelta_pos.ne', hlog_pos.ne', hm_pos.ne',
        (Real.sqrt_pos.mpr Real.pi_pos).ne', Real.exp_ne_zero _,
        (Real.sqrt_pos.mpr (div_pos hlog_pos hn_pos)).ne', (Real.sqrt_pos.mpr hn_pos).ne',
        (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) / 2)).ne']
      calc
        Real.sqrt (Real.log (etaMax n ξ / η n) / (n : ℝ)) * Real.exp (1 / ξ ^ 2) *
            Real.sqrt (n : ℝ) * Real.exp (-(1 / ξ ^ 2))
          = (Real.sqrt (Real.log (etaMax n ξ / η n) / (n : ℝ)) * Real.sqrt (n : ℝ)) *
              (Real.exp (1 / ξ ^ 2) * Real.exp (-(1 / ξ ^ 2))) := by ring
        _ = Real.sqrt (Real.log (etaMax n ξ / η n)) := by rw [hsq_log, hexp_mul, mul_one]
    have hbase_nn : 0 ≤ baseRatio n := by
      have hgn : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hgn1 : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
      dsimp [baseRatio]
      have hsub_nn : 0 ≤ rootR2Sq n ξ (η n) - rootR1Sq n ξ (η n) := sub_nonneg.mpr hr12.le
      positivity
    have hc_hi : c ^ (-(1 / 2 : ℝ)) * Real.exp (-c) ≤
        a n ^ (-(1 / 2 : ℝ)) * Real.exp (-a n) := by
      have h1 : c ^ (-(1 / 2 : ℝ)) ≤ a n ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ha_pos hcIoo.1.le (by norm_num)
      have h2 : Real.exp (-c) ≤ Real.exp (-a n) :=
        Real.exp_le_exp.mpr (neg_le_neg hcIoo.1.le)
      exact mul_le_mul h1 h2 (Real.exp_nonneg _) (Real.rpow_nonneg ha_pos.le _)
    have hc_lo : b n ^ (-(1 / 2 : ℝ)) * Real.exp (-b n) ≤
        c ^ (-(1 / 2 : ℝ)) * Real.exp (-c) := by
      have h1 : b n ^ (-(1 / 2 : ℝ)) ≤ c ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hc_pos hcIoo.2.le (by norm_num)
      have h2 : Real.exp (-b n) ≤ Real.exp (-c) :=
        Real.exp_le_exp.mpr (neg_le_neg hcIoo.2.le)
      exact mul_le_mul h1 h2 (Real.exp_nonneg _) (Real.rpow_nonneg hc_pos.le _)
    rw [hid]
    exact ⟨mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc_lo (by positivity)) hbase_nn,
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc_hi (by positivity)) hbase_nn⟩
  have hIT : Tendsto (fun n : ℕ ↦ I n / T n) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  have hpI := tendsto_pMiss_div_upperIncompleteGamma_regime1 hσ hγ hη hreg
  have hprod := hpI.mul hIT
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hη, hroots] with n hn ⟨hn₀, hnm⟩ ⟨hr1, hr12⟩
  have hr2 : 0 < rootR2Sq n ξ (η n) := hr1.trans hr12
  have ha_pos : 0 < a n := by dsimp [a]; positivity
  have hb_pos : 0 < b n := by dsimp [b]; positivity
  have hlt_arg : a n < b n := by
    dsimp [a, b]
    exact div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
  have hGamma_pos : 0 < Real.upperIncompleteGamma (1 / 2) (a n) -
      Real.upperIncompleteGamma (1 / 2) (b n) :=
    sub_pos.mpr (Real.strictAntiOn_upperIncompleteGamma (by norm_num) ha_pos.le hb_pos.le hlt_arg)
  have hgn : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hgn1 : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hI_ne : I n ≠ 0 := by dsimp [I]; positivity
  exact div_mul_div_cancel₀ hI_ne

/-! ### Regime `(R-iii)`: `1 - P_D → 1` -/

/-- Under Regime `(R-iii)` (`(η / η_max)^{2 / (n + 1)} → 0`), `1 - P_D → 1`. -/
theorem tendsto_pMiss_regime3 {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n ∧ η n ≤ etaMax n (xiParam σ γ))
    (hreg : Tendsto (fun n : ℕ ↦
        (η n / etaMax n (xiParam σ γ)) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ pMiss n σ γ (η n)) atTop (𝓝 1) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  let η' : ℕ → ℝ := fun n ↦ max (η n) (2 * etaZero n ξ)
  have hη'_pos : ∀ᶠ n in atTop, 0 < η' n := by
    filter_upwards with n
    have hz : 0 < 2 * etaZero n ξ := by have := etaZero_pos n hξ; positivity
    exact lt_of_lt_of_le hz (le_max_right _ _)
  have h2z_rpow : Tendsto (fun n : ℕ ↦
      (2 * etaZero n ξ / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hz_rpow : Tendsto (fun n : ℕ ↦ (etaZero n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
        atTop (𝓝 0) := by
      refine ((tendsto_etaZero_rpow_mul hξ).div_atTop tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      exact mul_div_cancel_right₀ _ hn_pos.ne'
    have h2_rpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
      have hq : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [Function.comp_def, Real.rpow_zero] using
        (Real.continuousAt_const_rpow (a := (2 : ℝ)) two_ne_zero).tendsto.comp hq
    have hlim := (h2_rpow.mul hz_rpow).div (tendsto_etaMax_rpow hξ) one_ne_zero
    rw [one_mul, zero_div] at hlim
    refine hlim.congr fun n ↦ ?_
    dsimp only [Pi.div_def]
    rw [← Real.mul_rpow zero_le_two (etaZero_pos n hξ).le,
      ← Real.div_rpow (mul_nonneg zero_le_two (etaZero_pos n hξ).le) (etaMax_pos n hξ).le]
  have hreg' : Tendsto (fun n : ℕ ↦ (η' n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    have hmax := hreg.max h2z_rpow
    rw [max_self] at hmax
    refine hmax.congr' ?_
    filter_upwards [hη] with n ⟨hn₀, _⟩
    dsimp [η']
    rcases le_total (η n) (2 * etaZero n ξ) with hle | hle
    · rw [max_eq_right hle, max_eq_right]
      exact Real.rpow_le_rpow (div_nonneg hn₀.le (etaMax_pos n hξ).le)
        (div_le_div_of_nonneg_right hle (etaMax_pos n hξ).le) (by positivity)
    · rw [max_eq_left hle, max_eq_left]
      have hz := etaZero_pos n hξ
      exact Real.rpow_le_rpow (div_nonneg (by positivity) (etaMax_pos n hξ).le)
        (div_le_div_of_nonneg_right hle (etaMax_pos n hξ).le) (by positivity)
  have hev_setup : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 2 ≤ ξ ^ 2 * ((n : ℝ) + 1) ∧ etaZero n ξ < η' n ∧ η' n ≤ etaMax n ξ ∧
        0 < rootR1Sq n ξ (η' n) := by
    have hdim : ∀ᶠ n : ℕ in atTop, 2 ≤ ξ ^ 2 * ((n : ℝ) + 1) := by
      have htop : Tendsto (fun n : ℕ ↦ ξ ^ 2 * ((n : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          (sq_pos_of_pos hξ)
      exact htop.eventually_ge_atTop 2
    have hzm : ∀ᶠ n : ℕ in atTop, 2 * etaZero n ξ ≤ etaMax n ξ := by
      have h2z_0 : Tendsto (fun n : ℕ ↦ 2 * etaZero n ξ) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_etaZero_nhds_zero hξ)
      filter_upwards [h2z_0.eventually_le_const (by norm_num : (0 : ℝ) < 1),
        (tendsto_etaMax_atTop hξ).eventually_ge_atTop 1] with n h1 h2
      exact h1.trans h2
    filter_upwards [eventually_ge_atTop 1, hdim, hη, hzm] with n hn hd ⟨_, hnm⟩ hzm_n
    have h0_lt : etaZero n ξ < η' n :=
      lt_of_lt_of_le (by linarith [etaZero_pos n hξ]) (le_max_right _ _)
    have hm_le : η' n ≤ etaMax n ξ := max_le hnm hzm_n
    exact ⟨hn, hd, h0_lt, hm_le, rootR1Sq_pos_of_etaZero_lt n hξ hd h0_lt hm_le⟩
  have ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (2 * rootR2Sq n ξ (η' n)))
      atTop (𝓝 0) := by
    have hrpow0 : Tendsto (fun n : ℕ ↦ (η' n) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) :=
      (tendsto_div_etaMax_rpow_iff hξ hη'_pos).mp hreg'
    have hrpow_inv : Tendsto (fun n : ℕ ↦ (η' n) ^ (-(2 : ℝ) / ((n : ℝ) + 1)))
        atTop atTop := by
      have h0 : Tendsto (fun n : ℕ ↦ ((η' n) ^ ((2 : ℝ) / ((n : ℝ) + 1)))⁻¹) atTop atTop := by
        refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hrpow0, ?_⟩)
        filter_upwards [hη'_pos] with n hn; exact Real.rpow_pos_of_pos hn _
      refine h0.congr' ?_
      filter_upwards [hη'_pos] with n hn; rw [neg_div, Real.rpow_neg hn.le]
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log ((η' n) ^ (-(2 : ℝ) / ((n : ℝ) + 1))))
        atTop atTop := Real.tendsto_log_atTop.comp hrpow_inv
    have hinv_rat : Tendsto (fun n : ℕ ↦
        (ξ ^ 2 / 2 * ((n : ℝ) + 1) * Real.log ((η' n) ^ (-(2 : ℝ) / ((n : ℝ) + 1)))) /
          rootR2Sq n ξ (η' n)) atTop (𝓝 1) := by
      simpa only [inv_one] using
        ((tendsto_rootR2Sq_regime3 hξ hη'_pos hreg').inv₀ one_ne_zero).congr
          fun n ↦ inv_div _ _
    have h0 : Tendsto (fun n : ℕ ↦
        (1 / (ξ ^ 2 * Real.log ((η' n) ^ (-(2 : ℝ) / ((n : ℝ) + 1))))) *
          ((ξ ^ 2 / 2 * ((n : ℝ) + 1) * Real.log ((η' n) ^ (-(2 : ℝ) / ((n : ℝ) + 1)))) /
            rootR2Sq n ξ (η' n))) atTop (𝓝 0) := by
      have hrec : Tendsto (fun n : ℕ ↦
          1 / (ξ ^ 2 * Real.log ((η' n) ^ (-(2 : ℝ) / ((n : ℝ) + 1))))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hlog_top.const_mul_atTop (sq_pos_of_pos hξ))
      simpa only [zero_mul] using hrec.mul hinv_rat
    refine h0.congr' ?_
    filter_upwards [hlog_top.eventually_gt_atTop 0] with n hln
    have hln' : Real.log ((η' n) ^ (-((2 : ℝ) / ((n : ℝ) + 1)))) ≠ 0 := by
      rw [← neg_div]
      exact hln.ne'
    field_simp [hξ.ne', hln.ne', hln']
  have hb_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (2 * rootR1Sq n ξ (η' n)))
      atTop atTop := by
    have hdiv0 : Tendsto (fun n : ℕ ↦ 2 * rootR1Sq n ξ (η' n) / ((n : ℝ) + 1))
        atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hzero : Tendsto (fun n : ℕ ↦ 2 * ((rootR1Sq n ξ (η' n) + 1) / ((n : ℝ) + 1)))
            atTop (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul
            (tendsto_rootR1Sq_add_one_div_regime3 hξ hη'_pos hreg')
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
        · filter_upwards [hev_setup] with n ⟨_, _, _, _, hr1⟩
          exact div_nonneg (mul_nonneg zero_le_two hr1.le) (by positivity)
        · filter_upwards [hev_setup] with n _
          have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (by linarith) hd.le
      · filter_upwards [hev_setup] with n ⟨_, _, _, _, hr1⟩
        exact div_pos (mul_pos zero_lt_two hr1) (Nat.cast_add_one_pos n)
    refine (tendsto_inv_nhdsGT_zero.comp hdiv0).congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [inv_div]
  let L : ℕ → ℝ := fun n ↦
    (1 / Real.sqrt Real.pi) *
      (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
      Real.sqrt (2 / ((n : ℝ) + 1)) *
      (Real.upperIncompleteGamma (1 / 2) (((n : ℝ) + 1) / (2 * rootR2Sq n ξ (η' n))) -
        Real.upperIncompleteGamma (1 / 2) (((n : ℝ) + 1) / (2 * rootR1Sq n ξ (η' n))))
  have hL_lim : Tendsto L atTop (𝓝 1) := by
    have hga : Tendsto (fun n : ℕ ↦
        Real.upperIncompleteGamma (1 / 2) (((n : ℝ) + 1) / (2 * rootR2Sq n ξ (η' n))))
        atTop (𝓝 (Real.sqrt Real.pi)) := by
      have h0 := (Real.continuous_upperIncompleteGamma (s := 1 / 2) (by norm_num)).tendsto (0 : ℝ)
      rw [Real.upperIncompleteGamma_zero_right (by norm_num), Real.Gamma_one_half_eq] at h0
      exact h0.comp ha_lim
    have hgb : Tendsto (fun n : ℕ ↦
        Real.upperIncompleteGamma (1 / 2) (((n : ℝ) + 1) / (2 * rootR1Sq n ξ (η' n))))
        atTop (𝓝 0) :=
      (Real.tendsto_upperIncompleteGamma_atTop (1 / 2)).comp hb_top
    have hlim := ((tendsto_const_nhds (x := 1 / Real.sqrt Real.pi)).mul
      gamma_ratio_mul_sqrt_tendsto).mul (hga.sub hgb)
    rw [mul_one, sub_zero, one_div_mul_cancel (Real.sqrt_pos.mpr Real.pi_pos).ne'] at hlim
    refine hlim.congr fun n ↦ ?_
    dsimp [L]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_setup, hη'_pos] with n ⟨hn, _, _, hnm', hr1'⟩ hη'0
    have hbd := pMiss_ge_upperIncompleteGamma hn hσ hγ hη'0 hnm' hr1'
    have hanti := pMiss_anti n hγ σ (le_max_left (η n) (2 * etaZero n ξ))
    exact hbd.trans hanti
  · filter_upwards with n
    exact (pMiss_mem_Icc n hγ σ (η n)).2

/-! ### Regime `(R-ii)`: limit function, monotonicity, boundary behavior, and inversion -/

/-- Limiting missed-detection probability in Regime `(R-ii)` (`(η / η_max)^{2/(n+1)} → κ`). -/
def missRegime2Limit (ξ κ : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) *
    (Real.upperIncompleteGamma (1 / 2)
        (1 / (ξ ^ 2 * (-Real.lambertWNeg (-κ * Real.exp (-1))))) -
      Real.upperIncompleteGamma (1 / 2)
        (1 / (ξ ^ 2 * (-Real.lambertW (-κ * Real.exp (-1))))))

/-- Unfolding lemma for `missRegime2Limit`. -/
theorem missRegime2Limit_def (ξ κ : ℝ) :
    missRegime2Limit ξ κ =
      (1 / Real.sqrt Real.pi) *
        (Real.upperIncompleteGamma (1 / 2)
            (1 / (ξ ^ 2 * (-Real.lambertWNeg (-κ * Real.exp (-1))))) -
          Real.upperIncompleteGamma (1 / 2)
            (1 / (ξ ^ 2 * (-Real.lambertW (-κ * Real.exp (-1)))))) := by
  rfl

/-- For `0 < ξ`, `missRegime2Limit ξ` is continuous on `(0, 1)`. -/
theorem continuousOn_missRegime2Limit {ξ : ℝ} (hξ : 0 < ξ) :
    ContinuousOn (missRegime2Limit ξ) (Ioo 0 1) := by
  have harg : ContinuousOn (fun κ : ℝ ↦ -κ * Real.exp (-1)) (Ioo 0 1) :=
    continuousOn_id.neg.mul continuousOn_const
  have hW0 : ContinuousOn (fun κ : ℝ ↦ Real.lambertW (-κ * Real.exp (-1))) (Ioo 0 1) := by
    refine Real.continuousOn_lambertW.comp harg fun κ hκ ↦ ?_
    exact (neg_mul_exp_neg_one_mem_Ioo hκ).1.le
  have hW1 : ContinuousOn (fun κ : ℝ ↦ Real.lambertWNeg (-κ * Real.exp (-1))) (Ioo 0 1) := by
    refine Real.continuousOn_lambertWNeg.comp harg fun κ hκ ↦ ?_
    exact ⟨(neg_mul_exp_neg_one_mem_Ioo hκ).1.le, (neg_mul_exp_neg_one_mem_Ioo hκ).2⟩
  have hden0 : ∀ κ ∈ Ioo (0 : ℝ) 1, ξ ^ 2 * (-Real.lambertW (-κ * Real.exp (-1))) ≠ 0 :=
    fun κ hκ ↦ (mul_pos (sq_pos_of_pos hξ) (neg_lambertW_mem_Ioo hκ).1).ne'
  have hden1 : ∀ κ ∈ Ioo (0 : ℝ) 1, ξ ^ 2 * (-Real.lambertWNeg (-κ * Real.exp (-1))) ≠ 0 :=
    fun κ hκ ↦ (mul_pos (sq_pos_of_pos hξ) (zero_lt_one.trans (one_lt_neg_lambertWNeg hκ))).ne'
  have hG : Continuous (Real.upperIncompleteGamma (1 / 2)) :=
    Real.continuous_upperIncompleteGamma (by norm_num)
  have hG1 : ContinuousOn (fun κ : ℝ ↦
      Real.upperIncompleteGamma (1 / 2)
        (1 / (ξ ^ 2 * (-Real.lambertWNeg (-κ * Real.exp (-1)))))) (Ioo 0 1) :=
    hG.comp_continuousOn ((continuousOn_const (c := (1 : ℝ))).div
      (continuousOn_const.mul hW1.neg) hden1)
  have hG0 : ContinuousOn (fun κ : ℝ ↦
      Real.upperIncompleteGamma (1 / 2)
        (1 / (ξ ^ 2 * (-Real.lambertW (-κ * Real.exp (-1)))))) (Ioo 0 1) :=
    hG.comp_continuousOn ((continuousOn_const (c := (1 : ℝ))).div
      (continuousOn_const.mul hW0.neg) hden0)
  rw [show missRegime2Limit ξ = fun κ ↦ (1 / Real.sqrt Real.pi) *
      (Real.upperIncompleteGamma (1 / 2)
          (1 / (ξ ^ 2 * (-Real.lambertWNeg (-κ * Real.exp (-1))))) -
        Real.upperIncompleteGamma (1 / 2)
          (1 / (ξ ^ 2 * (-Real.lambertW (-κ * Real.exp (-1)))))) from rfl]
  exact continuousOn_const.mul (hG1.sub hG0)

/-- For `0 < ξ`, `missRegime2Limit ξ` is strictly antitone on `(0, 1)`. -/
theorem strictAntiOn_missRegime2Limit {ξ : ℝ} (hξ : 0 < ξ) :
    StrictAntiOn (missRegime2Limit ξ) (Ioo 0 1) := by
  intro κ₁ hκ₁ κ₂ hκ₂ h12
  have ha₁ := neg_mul_exp_neg_one_mem_Ioo hκ₁
  have ha₂ := neg_mul_exp_neg_one_mem_Ioo hκ₂
  have harg : -κ₂ * Real.exp (-1) < -κ₁ * Real.exp (-1) := by
    nlinarith [Real.exp_pos (-1)]
  have hW0_lt : Real.lambertW (-κ₂ * Real.exp (-1)) < Real.lambertW (-κ₁ * Real.exp (-1)) :=
    Real.lambertW_strictMonoOn ha₂.1.le ha₁.1.le harg
  have hW1_lt : Real.lambertWNeg (-κ₁ * Real.exp (-1)) <
      Real.lambertWNeg (-κ₂ * Real.exp (-1)) :=
    Real.lambertWNeg_strictAntiOn ⟨ha₂.1.le, ha₂.2⟩ ⟨ha₁.1.le, ha₁.2⟩ harg
  have hw0_1 : 0 < -Real.lambertW (-κ₁ * Real.exp (-1)) := (neg_lambertW_mem_Ioo hκ₁).1
  have hw1_2 : 0 < -Real.lambertWNeg (-κ₂ * Real.exp (-1)) :=
    by linarith [one_lt_neg_lambertWNeg hκ₂]
  have hinv0 : 1 / (ξ ^ 2 * (-Real.lambertW (-κ₂ * Real.exp (-1)))) <
      1 / (ξ ^ 2 * (-Real.lambertW (-κ₁ * Real.exp (-1)))) := by
    refine div_lt_div_of_pos_left zero_lt_one (mul_pos (sq_pos_of_pos hξ) hw0_1) ?_
    nlinarith [sq_pos_of_pos hξ]
  have hinv1 : 1 / (ξ ^ 2 * (-Real.lambertWNeg (-κ₁ * Real.exp (-1)))) <
      1 / (ξ ^ 2 * (-Real.lambertWNeg (-κ₂ * Real.exp (-1)))) := by
    refine div_lt_div_of_pos_left zero_lt_one (mul_pos (sq_pos_of_pos hξ) hw1_2) ?_
    nlinarith [sq_pos_of_pos hξ]
  have hG0 := Real.strictAntiOn_upperIncompleteGamma (by norm_num : (0 : ℝ) < 1 / 2)
    (div_pos zero_lt_one (mul_pos (sq_pos_of_pos hξ) (neg_lambertW_mem_Ioo hκ₂).1)).le
    (div_pos zero_lt_one (mul_pos (sq_pos_of_pos hξ) hw0_1)).le hinv0
  have hG1 := Real.strictAntiOn_upperIncompleteGamma (by norm_num : (0 : ℝ) < 1 / 2)
    (div_pos zero_lt_one (mul_pos (sq_pos_of_pos hξ)
      (zero_lt_one.trans (one_lt_neg_lambertWNeg hκ₁)))).le
    (div_pos zero_lt_one (mul_pos (sq_pos_of_pos hξ) hw1_2)).le hinv1
  rw [missRegime2Limit_def, missRegime2Limit_def]
  exact mul_lt_mul_of_pos_left (sub_lt_sub hG1 hG0)
    (one_div_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))

/-- As `κ → 0⁺`, `missRegime2Limit ξ κ → 1` for `0 < ξ`. -/
theorem tendsto_missRegime2Limit_nhdsGT_zero {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (missRegime2Limit ξ) (𝓝[>] 0) (𝓝 1) := by
  have harg : Tendsto (fun κ : ℝ ↦ -κ * Real.exp (-1)) (𝓝[>] 0) (𝓝[<] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Continuous (fun κ : ℝ ↦ -κ * Real.exp (-1)) :=
        continuous_id.neg.mul continuous_const
      simpa only [neg_zero, zero_mul] using (h0.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
      exact mem_Iio.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hκ) (Real.exp_pos _))
  have hG1 : Tendsto (fun κ : ℝ ↦
      Real.upperIncompleteGamma (1 / 2)
        (1 / (ξ ^ 2 * (-Real.lambertWNeg (-κ * Real.exp (-1))))))
      (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi)) := by
    have hW1 : Tendsto (fun κ : ℝ ↦ Real.lambertWNeg (-κ * Real.exp (-1)))
        (𝓝[>] 0) atBot :=
      Real.tendsto_lambertWNeg_nhdsLT_zero.comp harg
    have hden : Tendsto (fun κ : ℝ ↦ ξ ^ 2 * (-Real.lambertWNeg (-κ * Real.exp (-1))))
        (𝓝[>] 0) atTop :=
      (tendsto_neg_atBot_atTop.comp hW1).const_mul_atTop (sq_pos_of_pos hξ)
    have harg0 : Tendsto (fun κ : ℝ ↦
        1 / (ξ ^ 2 * (-Real.lambertWNeg (-κ * Real.exp (-1))))) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    have hcont := (Real.continuous_upperIncompleteGamma (s := 1 / 2) (by norm_num)).tendsto (0 : ℝ)
    rw [Real.upperIncompleteGamma_zero_right (by norm_num), Real.Gamma_one_half_eq] at hcont
    exact hcont.comp harg0
  have hG0 : Tendsto (fun κ : ℝ ↦
      Real.upperIncompleteGamma (1 / 2)
        (1 / (ξ ^ 2 * (-Real.lambertW (-κ * Real.exp (-1))))))
      (𝓝[>] 0) (𝓝 0) := by
    have hW0_nhds : Tendsto (fun κ : ℝ ↦ -Real.lambertW (-κ * Real.exp (-1)))
        (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Tendsto (fun x : ℝ ↦ -Real.lambertW x) (𝓝 0) (𝓝 0) := by
          have h := (Real.continuousAt_lambertW (x := (0 : ℝ))
            (by linarith [Real.exp_pos (-1)])).tendsto.neg
          simpa only [Real.lambertW_zero, neg_zero] using h
        exact hc.comp (harg.mono_right nhdsWithin_le_nhds)
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ hκ
        exact (neg_lambertW_mem_Ioo hκ).1
    have hden : Tendsto (fun κ : ℝ ↦ ξ ^ 2 * (-Real.lambertW (-κ * Real.exp (-1))))
        (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa only [mul_zero] using
          (tendsto_const_nhds (x := ξ ^ 2)).mul (hW0_nhds.mono_right nhdsWithin_le_nhds)
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ hκ
        exact mul_pos (sq_pos_of_pos hξ) (neg_lambertW_mem_Ioo hκ).1
    have htop : Tendsto (fun κ : ℝ ↦ 1 / (ξ ^ 2 * (-Real.lambertW (-κ * Real.exp (-1)))))
        (𝓝[>] 0) atTop := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp hden
    exact (Real.tendsto_upperIncompleteGamma_atTop (1 / 2)).comp htop
  have hlim := (tendsto_const_nhds (x := 1 / Real.sqrt Real.pi)).mul (hG1.sub hG0)
  rw [sub_zero, one_div_mul_cancel (Real.sqrt_pos.mpr Real.pi_pos).ne'] at hlim
  exact hlim.congr fun κ ↦ (missRegime2Limit_def ξ κ).symm

/-- As `κ → 1⁻`, `missRegime2Limit ξ κ → 0` for `0 < ξ`. -/
theorem tendsto_missRegime2Limit_nhdsLT_one {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (missRegime2Limit ξ) (𝓝[<] 1) (𝓝 0) := by
  have harg : Tendsto (fun κ : ℝ ↦ -κ * Real.exp (-1)) (𝓝[<] 1) (𝓝[>] (-Real.exp (-1))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Continuous (fun κ : ℝ ↦ -κ * Real.exp (-1)) :=
        continuous_id.neg.mul continuous_const
      simpa only [neg_mul, one_mul] using (h1.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with κ (hκ : κ < 1)
      have hlt : -1 * Real.exp (-1) < -κ * Real.exp (-1) :=
        mul_lt_mul_of_pos_right (neg_lt_neg hκ) (Real.exp_pos (-1))
      exact mem_Ioi.mpr (by simpa only [neg_one_mul] using hlt)
  have hW0 : Tendsto (fun κ : ℝ ↦ Real.lambertW (-κ * Real.exp (-1))) (𝓝[<] 1) (𝓝 (-1)) := by
    have hc := (Real.continuousOn_lambertW (-Real.exp (-1)) self_mem_Ici).mono Ioi_subset_Ici_self
    simpa only [Function.comp_def, Real.lambertW_neg_exp_neg_one] using hc.tendsto.comp harg
  have hW1 : Tendsto (fun κ : ℝ ↦ Real.lambertWNeg (-κ * Real.exp (-1))) (𝓝[<] 1) (𝓝 (-1)) := by
    have hIoo : Ioo (-Real.exp (-1)) 0 ∈ 𝓝[>] (-Real.exp (-1)) :=
      Ioo_mem_nhdsGT (neg_lt_zero.mpr (Real.exp_pos (-1)))
    have hc := (Real.continuousOn_lambertWNeg (-Real.exp (-1))
      ⟨le_rfl, neg_lt_zero.mpr (Real.exp_pos (-1))⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset hIoo Ioo_subset_Ico_self))
    simpa only [Function.comp_def, Real.lambertWNeg_neg_exp_neg_one] using hc.comp harg
  have hG :=
    (Real.continuous_upperIncompleteGamma (s := 1 / 2) (by norm_num)).tendsto (1 / ξ ^ 2 : ℝ)
  have hne : ξ ^ 2 * -(-1 : ℝ) ≠ 0 := mul_ne_zero (sq_pos_of_pos hξ).ne' (by norm_num)
  have hlim0 : Tendsto (fun κ : ℝ ↦ 1 / (ξ ^ 2 * (-Real.lambertW (-κ * Real.exp (-1)))))
      (𝓝[<] 1) (𝓝 (1 / ξ ^ 2)) := by
    simpa only [Pi.div_def, neg_neg, mul_one] using
      tendsto_const_nhds.div ((tendsto_const_nhds (x := ξ ^ 2)).mul hW0.neg) hne
  have hlim1 : Tendsto (fun κ : ℝ ↦ 1 / (ξ ^ 2 * (-Real.lambertWNeg (-κ * Real.exp (-1)))))
      (𝓝[<] 1) (𝓝 (1 / ξ ^ 2)) := by
    simpa only [Pi.div_def, neg_neg, mul_one] using
      tendsto_const_nhds.div ((tendsto_const_nhds (x := ξ ^ 2)).mul hW1.neg) hne
  have hdiff := ((hG.comp hlim1).sub (hG.comp hlim0)).const_mul (1 / Real.sqrt Real.pi)
  rw [sub_self, mul_zero] at hdiff
  exact hdiff.congr fun κ ↦ by dsimp only [Function.comp_def]; rw [missRegime2Limit_def]

/-- For `0 < ξ` and `ε ∈ (0, 1)`, there exists a unique `κ ∈ (0, 1)` solving
`missRegime2Limit ξ κ = ε`. -/
theorem existsUnique_kappa_of_mem_Ioo {ξ ε : ℝ} (hξ : 0 < ξ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃! κ ∈ Ioo (0 : ℝ) 1, missRegime2Limit ξ κ = ε := by
  have ha_ev : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ∈ Ioo (0 : ℝ) 1 ∧ ε < missRegime2Limit ξ κ :=
    Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one)
      ((tendsto_missRegime2Limit_nhdsGT_zero hξ).eventually (Ioi_mem_nhds hε.2))
  obtain ⟨a, ha_mem, ha_gt⟩ := ha_ev.exists
  have hb_ev : ∀ᶠ κ in 𝓝[<] (1 : ℝ), κ ∈ Ioo a 1 ∧ missRegime2Limit ξ κ < ε :=
    Filter.inter_mem (Ioo_mem_nhdsLT ha_mem.2)
      ((tendsto_missRegime2Limit_nhdsLT_one hξ).eventually (Iio_mem_nhds hε.1))
  obtain ⟨b, hb_mem, hb_lt⟩ := hb_ev.exists
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨lt_of_lt_of_le ha_mem.1 hx.1, lt_of_le_of_lt hx.2 hb_mem.2⟩
  have hivt := intermediate_value_Icc' hb_mem.1.le
    ((continuousOn_missRegime2Limit hξ).mono hsub) ⟨hb_lt.le, ha_gt.le⟩
  obtain ⟨κ, hκIcc, hκ_eq⟩ := hivt
  refine ⟨κ, ⟨hsub hκIcc, hκ_eq⟩, fun κ' ⟨hκ'mem, hκ'eq⟩ ↦ ?_⟩
  exact (strictAntiOn_missRegime2Limit hξ).injOn hκ'mem (hsub hκIcc) (hκ'eq.trans hκ_eq.symm)

/-! ### Dominated convergence in Regime `(R-ii)` and threshold inversion -/

private lemma one_add_div_rpow_neg_le {m v : ℝ} (hm : 2 ≤ m) (hv : 0 ≤ v) :
    (1 + v / m) ^ (-m) ≤ (1 + v / 2) ^ (-2 : ℝ) := by
  have hm0 : 0 < m := by linarith
  have hrhs : 2 / m * (1 + v / 2) + (1 - 2 / m) * 1 = 1 + v / m := by
    field_simp [hm0.ne']; ring
  have hlhs : (1 + v / 2) ^ (2 / m) * 1 ^ (1 - 2 / m) = (1 + v / 2) ^ (2 / m) := by
    rw [Real.one_rpow, mul_one]
  have hineq : (1 + v / 2) ^ (2 / m) ≤ 1 + v / m := by
    have h0 := Real.geom_mean_le_arith_mean2_weighted (div_nonneg zero_le_two hm0.le)
      (sub_nonneg.mpr ((div_le_one hm0).mpr hm)) (by positivity : 0 ≤ 1 + v / 2) zero_le_one
      (by ring)
    rwa [hlhs, hrhs] at h0
  have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by positivity) _) hineq
    (by linarith : -m ≤ 0)
  rw [← Real.rpow_mul (by positivity : 0 ≤ 1 + v / 2),
    show 2 / m * -m = -2 by field_simp [hm0.ne'] ] at hpow
  exact hpow

private lemma integrableOn_domBound :
    IntegrableOn (fun v : ℝ ↦ (1 + v / 2) ^ (-2 : ℝ) * v ^ (-(1 / 2 : ℝ))) (Ioi 0) volume := by
  have hcont : ContinuousOn (fun v : ℝ ↦ (1 + v / 2) ^ (-2 : ℝ) * v ^ (-(1 / 2 : ℝ))) (Ioi 0) :=
    (ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_id.div_const 2))
      fun v hv ↦ Or.inl (by dsimp; linarith [mem_Ioi.mp hv])).mul
      (ContinuousOn.rpow_const continuousOn_id fun v hv ↦ Or.inl (mem_Ioi.mp hv).ne')
  have hIoc : IntegrableOn (fun v : ℝ ↦ (1 + v / 2) ^ (-2 : ℝ) * v ^ (-(1 / 2 : ℝ)))
      (Ioc 0 1) volume := by
    have hint : IntegrableOn (fun v : ℝ ↦ v ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (by norm_num : (-1 : ℝ) < -(1 / 2))).1
    refine hint.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have h1 : (1 + v / 2) ^ (-2 : ℝ) ≤ (1 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hv.1]) (by norm_num)
    rw [Real.one_rpow] at h1
    have hnn : 0 ≤ (1 + v / 2) ^ (-2 : ℝ) * v ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg (by linarith [hv.1]) _) (Real.rpow_nonneg hv.1.le _)
    rw [Real.norm_of_nonneg hnn]
    calc
      (1 + v / 2) ^ (-2 : ℝ) * v ^ (-(1 / 2 : ℝ))
        ≤ 1 * v ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hv.1.le _)
      _ = v ^ (-(1 / 2 : ℝ)) := one_mul _
  have hIoi : IntegrableOn (fun v : ℝ ↦ (1 + v / 2) ^ (-2 : ℝ) * v ^ (-(1 / 2 : ℝ)))
      (Ioi 1) volume := by
    have hint : IntegrableOn (fun v : ℝ ↦ 4 * v ^ (-2 : ℝ)) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul 4
    refine hint.mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 1 < v)
    have h1 : (1 + v / 2) ^ (-2 : ℝ) ≤ (v / 2) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    have hv2 : (v / 2) ^ (-2 : ℝ) = 4 * v ^ (-2 : ℝ) := by
      rw [Real.div_rpow (by linarith) zero_le_two]
      norm_num
      ring
    have h2 : v ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos zero_lt_one hv.le (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have hnn : 0 ≤ (1 + v / 2) ^ (-2 : ℝ) * v ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
    rw [Real.norm_of_nonneg hnn]
    calc
      (1 + v / 2) ^ (-2 : ℝ) * v ^ (-(1 / 2 : ℝ))
        ≤ (v / 2) ^ (-2 : ℝ) * 1 :=
          mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _)
            (Real.rpow_nonneg (by linarith) _)
      _ = 4 * v ^ (-2 : ℝ) := by rw [mul_one, hv2]
  exact (hIoc.union hIoi).mono_set fun v hv ↦ (le_or_gt v 1).elim (fun h ↦ Or.inl ⟨hv, h⟩) Or.inr

private lemma tendsto_one_add_two_mul_div_rpow_neg {v : ℝ} (hv : 0 < v) :
    Tendsto (fun n : ℕ ↦ (1 + 2 * v / ((n : ℝ) + 1)) ^ (-(((n : ℝ) + 1) / 2)))
      atTop (𝓝 (Real.exp (-v))) := by
  have ht_lim : Tendsto (fun n : ℕ ↦ 2 * v / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds), ?_⟩
    filter_upwards with n
    exact div_pos (mul_pos zero_lt_two hv) (Nat.cast_add_one_pos n)
  have hlog : Tendsto (fun n : ℕ ↦
      Real.log (1 + 2 * v / ((n : ℝ) + 1)) / (2 * v / ((n : ℝ) + 1))) atTop (𝓝 1) :=
    tendsto_log_one_add_div_nhdsGT_zero.comp ht_lim
  have harg : Tendsto (fun n : ℕ ↦
      -v * (Real.log (1 + 2 * v / ((n : ℝ) + 1)) / (2 * v / ((n : ℝ) + 1))))
      atTop (𝓝 (-v)) := by
    simpa only [mul_one] using (tendsto_const_nhds (x := -v)).mul hlog
  have hexp := (Real.continuous_exp.tendsto (-v)).comp harg
  refine hexp.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [Real.rpow_def_of_pos (by positivity)]
  congr 1
  field_simp [hv.ne']

/-- Under Regime `(R-ii)` (`(η / η_max)^{2/(n+1)} → κ ∈ (0, 1)`),
`1 - P_D → missRegime2Limit ξ κ`. -/
theorem tendsto_pMiss_regime2 {σ γ κ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hκ : κ ∈ Ioo 0 1)
    {η : ℕ → ℝ} (hη : ∀ᶠ n in atTop, 0 < η n ∧ η n ≤ etaMax n (xiParam σ γ))
    (hreg : Tendsto (fun n : ℕ ↦
        (η n / etaMax n (xiParam σ γ)) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ ↦ pMiss n σ γ (η n)) atTop (𝓝 (missRegime2Limit (xiParam σ γ) κ)) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  have hw0 := neg_lambertW_mem_Ioo hκ
  have hw1 := one_lt_neg_lambertWNeg hκ
  have hr1_top : Tendsto (fun n : ℕ ↦ rootR1Sq n ξ (η n)) atTop atTop := by
    have hden : Tendsto (fun n : ℕ ↦ ξ ^ 2 * ((n : ℝ) - 2) / 2) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (sq_pos_of_pos hξ)).atTop_div_const zero_lt_two
    refine ((tendsto_rootR1Sq_scaled_regime2 hξ hκ hreg).pos_mul_atTop hw0.1 hden).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    field_simp [hξ.ne', show (n : ℝ) - 2 ≠ 0 by linarith]
  have hroots : ∀ᶠ n in atTop, 3 ≤ n ∧ 0 < η n ∧ η n ≤ etaMax n ξ ∧
      0 < rootR1Sq n ξ (η n) ∧ rootR1Sq n ξ (η n) ≤ rootR2Sq n ξ (η n) := by
    filter_upwards [eventually_ge_atTop 3, hη, hr1_top.eventually_gt_atTop 0] with
        n hn ⟨hn₀, hnm⟩ hr1
    exact ⟨hn, hn₀, hnm, hr1, rootR1Sq_le_rootR2Sq n hξ hn₀ hnm⟩
  let v₂ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / (2 * rootR2Sq n ξ (η n))
  let v₁ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / (2 * rootR1Sq n ξ (η n))
  let L₂ : ℝ := 1 / (ξ ^ 2 * (-Real.lambertWNeg (-κ * Real.exp (-1))))
  let L₁ : ℝ := 1 / (ξ ^ 2 * (-Real.lambertW (-κ * Real.exp (-1))))
  have hL₂_pos : 0 < L₂ := div_pos zero_lt_one (mul_pos (sq_pos_of_pos hξ) (zero_lt_one.trans hw1))
  have hL₁_pos : 0 < L₁ := div_pos zero_lt_one (mul_pos (sq_pos_of_pos hξ) hw0.1)
  have hL₂_lt : L₂ < L₁ := by
    dsimp [L₂, L₁]
    exact div_lt_div_of_pos_left zero_lt_one (mul_pos (sq_pos_of_pos hξ) hw0.1)
      (mul_lt_mul_of_pos_left (hw0.2.trans hw1) (sq_pos_of_pos hξ))
  have hnat_rat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) - 2)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 3 / ((n : ℝ) - 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add h0
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    field_simp [show (n : ℝ) - 2 ≠ 0 by linarith]
    ring
  have hv₁_lim : Tendsto v₁ atTop (𝓝 L₁) := by
    have hlim := hnat_rat.div ((tendsto_const_nhds (x := ξ ^ 2)).mul
      (tendsto_rootR1Sq_scaled_regime2 hξ hκ hreg)) (mul_pos (sq_pos_of_pos hξ) hw0.1).ne'
    refine hlim.congr' ?_
    filter_upwards [hroots] with n ⟨hn, _, _, hr1, _⟩
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [v₁]
    field_simp [hξ.ne', show (n : ℝ) - 2 ≠ 0 by linarith, hr1.ne']
  have hv₂_lim : Tendsto v₂ atTop (𝓝 L₂) := by
    have hlim := hnat_rat.div ((tendsto_const_nhds (x := ξ ^ 2)).mul
      (tendsto_rootR2Sq_scaled_regime2 hξ hκ hreg))
      (mul_pos (sq_pos_of_pos hξ) (zero_lt_one.trans hw1)).ne'
    refine hlim.congr' ?_
    filter_upwards [hroots] with n ⟨hn, _, _, hr1, hr12⟩
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [v₂]
    field_simp [hξ.ne', show (n : ℝ) - 2 ≠ 0 by linarith, (hr1.trans_le hr12).ne']
  let F : ℕ → ℝ → ℝ := fun n v ↦
    if 3 ≤ n then
      (Ioc (v₂ n) (v₁ n)).indicator
        (fun x ↦ (1 + 2 * x / ((n : ℝ) + 1)) ^ (-(((n : ℝ) + 1) / 2)) * x ^ (-(1 / 2 : ℝ))) v
    else 0
  let G : ℝ → ℝ :=
    (Ioc L₂ L₁).indicator (fun x ↦ Real.exp (-x) * x ^ (-(1 / 2 : ℝ)))
  let bound : ℝ → ℝ := fun v ↦ (1 + v / 2) ^ (-2 : ℝ) * v ^ (-(1 / 2 : ℝ))
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := by
    intro n
    by_cases hn : 3 ≤ n
    · have hc : ContinuousOn
          (fun x : ℝ ↦ (1 + 2 * x / ((n : ℝ) + 1)) ^ (-(((n : ℝ) + 1) / 2)) *
            x ^ (-(1 / 2 : ℝ))) (Ioi 0) := by
        refine ContinuousOn.mul ?_ (ContinuousOn.rpow_const continuousOn_id
          fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne')
        refine ContinuousOn.rpow_const (continuousOn_const.add
          ((continuousOn_const.mul continuousOn_id).div_const _)) fun x hx ↦
          Or.inl (by have := mem_Ioi.mp hx; positivity)
      have hae : AEStronglyMeasurable
          (fun x : ℝ ↦ (1 + 2 * x / ((n : ℝ) + 1)) ^ (-(((n : ℝ) + 1) / 2)) *
            x ^ (-(1 / 2 : ℝ))) μ :=
        hc.aestronglyMeasurable measurableSet_Ioi
      simpa only [F, hn, ↓reduceIte] using hae.indicator measurableSet_Ioc
    · simp only [F, hn, ↓reduceIte]; exact aestronglyMeasurable_zero
  have hF_bound : ∀ n : ℕ, ∀ᵐ v ∂μ, ‖F n v‖ ≤ bound v := by
    intro n
    by_cases hn : 3 ≤ n
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      simp only [F, hn, ↓reduceIte, bound]
      by_cases hmem : v ∈ Ioc (v₂ n) (v₁ n)
      · rw [indicator_of_mem hmem]
        have hnn : 0 ≤ (1 + 2 * v / ((n : ℝ) + 1)) ^ (-(((n : ℝ) + 1) / 2)) *
            v ^ (-(1 / 2 : ℝ)) :=
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hv.le _)
        rw [Real.norm_of_nonneg hnn]
        have hm : (2 : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hbd := one_add_div_rpow_neg_le hm hv.le
        rw [show v / (((n : ℝ) + 1) / 2) = 2 * v / ((n : ℝ) + 1) by field_simp] at hbd
        exact mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hv.le _)
      · rw [indicator_of_notMem hmem, norm_zero]
        exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hv.le _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      simp only [F, hn, ↓reduceIte, norm_zero, bound]
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hv.le _)
  have hF_lim : ∀ᵐ v ∂μ, Tendsto (fun n : ℕ ↦ F n v) atTop (𝓝 (G v)) := by
    have hnull : ({L₂, L₁} : Set ℝ)ᶜ ∈ ae μ := by
      have hvol : volume ({L₂, L₁} : Set ℝ) = 0 :=
        Set.Countable.measure_zero (Set.to_countable _) volume
      rw [mem_ae_iff, compl_compl]
      exact le_antisymm (le_trans (Measure.restrict_apply_le _ _) hvol.le) bot_le
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hnull] with v (hv : 0 < v) hv_ne
    have hv_ne2 : v ≠ L₂ := fun h ↦ hv_ne (by simp [h])
    have hv_ne1 : v ≠ L₁ := fun h ↦ hv_ne (by simp [h])
    by_cases hmem : v ∈ Ioc L₂ L₁
    · have hv_lt1 : v < L₁ := lt_of_le_of_ne hmem.2 hv_ne1
      have hpow := (tendsto_one_add_two_mul_div_rpow_neg hv).mul_const (v ^ (-(1 / 2 : ℝ)))
      have hGv : G v = Real.exp (-v) * v ^ (-(1 / 2 : ℝ)) := indicator_of_mem hmem _
      rw [hGv]
      refine hpow.congr' ?_
      filter_upwards [eventually_ge_atTop 3, hv₂_lim.eventually (Iio_mem_nhds hmem.1),
        hv₁_lim.eventually (Ioi_mem_nhds hv_lt1)] with n hn h2 h1
      have hmem_n : v ∈ Ioc (v₂ n) (v₁ n) := ⟨h2, h1.le⟩
      simp only [F, hn, ↓reduceIte, indicator_of_mem hmem_n]
    · have hcase : v < L₂ ∨ L₁ < v := by
        rcases lt_or_gt_of_ne hv_ne2 with h | h
        · exact Or.inl h
        · rcases le_or_gt v L₁ with hle | hgt
          · exact False.elim (hmem ⟨h, hle⟩)
          · exact Or.inr hgt
      have hev_not : ∀ᶠ n in atTop, v ∉ Ioc (v₂ n) (v₁ n) := by
        rcases hcase with hlt2 | hgt1
        · filter_upwards [hv₂_lim.eventually (Ioi_mem_nhds hlt2)] with n hn hmem_n
          linarith [hmem_n.1]
        · filter_upwards [hv₁_lim.eventually (Iio_mem_nhds hgt1)] with n hn hmem_n
          linarith [hmem_n.2]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 3, hev_not] with n hn hnot
      simp only [F, G, hn, ↓reduceIte, indicator_of_notMem hnot, indicator_of_notMem hmem]
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence bound hF_meas
    integrableOn_domBound hF_bound hF_lim
  have hG_eq : ∫ v : ℝ, G v ∂μ =
      Real.upperIncompleteGamma (1 / 2) L₂ - Real.upperIncompleteGamma (1 / 2) L₁ := by
    dsimp [G, μ]
    have hsub : Ioc L₂ L₁ ⊆ Ioi 0 := fun _ hx ↦ hL₂_pos.trans hx.1
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub,
      ← intervalIntegral.integral_of_le hL₂_lt.le]
    simpa only [one_mul, Real.sqrt_one, div_one] using
      integral_exp_neg_mul_rpow_neg_half hL₂_pos hL₂_lt.le zero_lt_one
  rw [hG_eq] at hdct
  have hprod := ((tendsto_const_nhds (x := 1 / Real.sqrt Real.pi)).mul
    gamma_ratio_mul_sqrt_tendsto).mul hdct
  have hlim_eq : (1 / Real.sqrt Real.pi) * 1 *
      (Real.upperIncompleteGamma (1 / 2) L₂ - Real.upperIncompleteGamma (1 / 2) L₁) =
      missRegime2Limit ξ κ := by
    rw [missRegime2Limit_def, mul_one]
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [hroots] with n ⟨hn, hn₀, hnm, hr1, hr12⟩
  have hr2 : 0 < rootR2Sq n ξ (η n) := hr1.trans_le hr12
  have hn1 : 1 ≤ n := by omega
  have hv₂_pos : 0 < v₂ n := by dsimp [v₂]; positivity
  have hv₁₂ : v₂ n ≤ v₁ n := by
    dsimp [v₂, v₁]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hFn_eq : ∫ v : ℝ, F n v ∂μ =
      ∫ v in (v₂ n)..(v₁ n),
        (1 + 2 * v / ((n : ℝ) + 1)) ^ (-(((n : ℝ) + 1) / 2)) * v ^ (-(1 / 2 : ℝ)) := by
    have hsub : Ioc (v₂ n) (v₁ n) ⊆ Ioi 0 := fun _ hx ↦ hv₂_pos.trans hx.1
    simp only [F, μ, hn, ↓reduceIte, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr hsub]
    rw [← intervalIntegral.integral_of_le hv₁₂]
  let c : ℝ := ((n : ℝ) + 1) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let g : ℝ → ℝ := fun v ↦ (1 + v / c) ^ (-c) * (v / c) ^ (-(1 / 2 : ℝ))
  have hsub := intervalIntegral.integral_comp_mul_left g hc.ne'
    (a := (rootR2Sq n ξ (η n))⁻¹) (b := (rootR1Sq n ξ (η n))⁻¹)
  have heq_u : ∫ u in (rootR2Sq n ξ (η n))⁻¹..(rootR1Sq n ξ (η n))⁻¹,
      (1 + u) ^ (-c) * u ^ (-(1 / 2 : ℝ)) =
      c⁻¹ * ∫ v in (v₂ n)..(v₁ n), g v := by
    have hcongr : ∫ u in (rootR2Sq n ξ (η n))⁻¹..(rootR1Sq n ξ (η n))⁻¹,
        (1 + u) ^ (-c) * u ^ (-(1 / 2 : ℝ)) =
        ∫ u in (rootR2Sq n ξ (η n))⁻¹..(rootR1Sq n ξ (η n))⁻¹, g (c * u) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp [g]
      rw [mul_div_cancel_left₀ u hc.ne']
    have hca : c * (rootR2Sq n ξ (η n))⁻¹ = v₂ n := by
      dsimp [c, v₂]; field_simp [hr2.ne']
    have hcb : c * (rootR1Sq n ξ (η n))⁻¹ = v₁ n := by
      dsimp [c, v₁]; field_simp [hr1.ne']
    rw [hcongr, hsub, smul_eq_mul, hca, hcb]
  have hcongr_v : ∫ v in (v₂ n)..(v₁ n), g v =
      c ^ (1 / 2 : ℝ) * ∫ v in (v₂ n)..(v₁ n),
        (1 + 2 * v / ((n : ℝ) + 1)) ^ (-c) * v ^ (-(1 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hv₁₂] at hv
    have hv_pos : 0 < v := hv₂_pos.trans_le hv.1
    dsimp [g]
    have hpow_v : (v / c) ^ (-(1 / 2 : ℝ)) = c ^ (1 / 2 : ℝ) * v ^ (-(1 / 2 : ℝ)) := by
      rw [Real.div_rpow hv_pos.le hc.le, div_eq_mul_inv, ← Real.rpow_neg hc.le, neg_neg,
        mul_comm]
    have hvc : v / c = 2 * v / ((n : ℝ) + 1) := by dsimp [c]; field_simp
    rw [hpow_v, hvc]
    ring
  have hsq_c : c⁻¹ * c ^ (1 / 2 : ℝ) = Real.sqrt (2 / ((n : ℝ) + 1)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hc, show (-1 : ℝ) + 1 / 2 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hc.le, ← Real.inv_rpow hc.le, ← one_div, ← Real.sqrt_eq_rpow]
    dsimp [c]
    congr 1
    field_simp
  have h_eq_c :
      (1 / Real.sqrt Real.pi) * (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2) *
          Real.sqrt (2 / ((n : ℝ) + 1))) *
        ∫ v in (v₂ n)..(v₁ n),
          (1 + 2 * v / ((n : ℝ) + 1)) ^ (-c) * v ^ (-(1 / 2 : ℝ)) =
      (1 / Real.sqrt Real.pi) * (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        ∫ u in (rootR2Sq n ξ (η n))⁻¹..(rootR1Sq n ξ (η n))⁻¹,
          (1 + u) ^ (-c) * u ^ (-(1 / 2 : ℝ)) := by
    rw [heq_u, hcongr_v, ← mul_assoc c⁻¹ _, hsq_c]
    ring
  rw [pMiss_eq_inv_sq_integral hn1 hσ hγ hr1 hn₀ hnm, hFn_eq]
  simpa only [c, ξ] using h_eq_c

/-- Inversion of `(1 - P_D) = ε` in Regime `(R-ii)`: if `missRegime2Limit ξ κ = ε` and
eventually `pMiss n σ γ (η n) = ε`, then `(η n / η_max)^{2 / (n + 1)} → κ`. -/
theorem tendsto_div_etaMax_rpow_of_pMiss_eq {σ γ ε κ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hε : ε ∈ Ioo 0 1) (hκ : κ ∈ Ioo 0 1) (hlim : missRegime2Limit (xiParam σ γ) κ = ε)
    {η : ℕ → ℝ} (heq : ∀ᶠ n in atTop, pMiss n σ γ (η n) = ε) :
    Tendsto (fun n : ℕ ↦ (η n / etaMax n (xiParam σ γ)) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 κ) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  rw [tendsto_order]
  constructor
  · intro a ha
    let κ₁ : ℝ := (max 0 a + κ) / 2
    have hκ₁_gt_a : a < κ₁ := by dsimp [κ₁]; linarith [le_max_right 0 a, ha]
    have hκ₁_lt : κ₁ < κ := by dsimp [κ₁]; linarith [max_lt hκ.1 ha]
    have hκ₁ : κ₁ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [κ₁]; linarith [le_max_left 0 a, hκ.1], hκ₁_lt.trans hκ.2⟩
    let η₁ : ℕ → ℝ := fun n ↦ etaMax n ξ * κ₁ ^ (((n : ℝ) + 1) / 2)
    have hη₁ : ∀ᶠ n in atTop, 0 < η₁ n ∧ η₁ n ≤ etaMax n ξ := by
      filter_upwards with n
      have hm : 0 < etaMax n ξ := etaMax_pos n hξ
      have hp : κ₁ ^ (((n : ℝ) + 1) / 2) ≤ 1 :=
        Real.rpow_le_one hκ₁.1.le hκ₁.2.le (by positivity)
      exact ⟨mul_pos hm (Real.rpow_pos_of_pos hκ₁.1 _), mul_le_of_le_one_right hm.le hp⟩
    have hreg₁ : Tendsto (fun n : ℕ ↦ (η₁ n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
        atTop (𝓝 κ₁) := by
      refine tendsto_const_nhds.congr fun n ↦ ?_
      have hm : etaMax n ξ ≠ 0 := (etaMax_pos n hξ).ne'
      dsimp [η₁]
      rw [mul_div_cancel_left₀ _ hm, ← Real.rpow_mul hκ₁.1.le,
        show (((n : ℝ) + 1) / 2) * (2 / ((n : ℝ) + 1)) = 1 by field_simp, Real.rpow_one]
    have hpm₁ := tendsto_pMiss_regime2 hσ hγ hκ₁ hη₁ hreg₁
    have hgt : ε < missRegime2Limit ξ κ₁ := by
      rw [← hlim]
      exact strictAntiOn_missRegime2Limit hξ hκ₁ hκ hκ₁_lt
    filter_upwards [eventually_ge_atTop 1, heq, hpm₁.eventually (Ioi_mem_nhds hgt)] with
        n hn hpm_eq hpm₁_gt
    have hmem := threshold_mem_Ioo_of_pMiss_eq hn hσ hγ hε hpm_eq
    have hη_lt : η₁ n < η n := by
      by_contra hle
      push Not at hle
      have hanti := pMiss_anti n hγ σ hle
      rw [hpm_eq] at hanti
      linarith
    have hpow_lt : κ₁ < (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) := by
      have hm : 0 < etaMax n ξ := etaMax_pos n hξ
      have hr₁ : (η₁ n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) = κ₁ := by
        dsimp [η₁]
        rw [mul_div_cancel_left₀ _ hm.ne', ← Real.rpow_mul hκ₁.1.le,
          show (((n : ℝ) + 1) / 2) * (2 / ((n : ℝ) + 1)) = 1 by field_simp, Real.rpow_one]
      rw [← hr₁]
      exact Real.rpow_lt_rpow (div_nonneg (mul_pos hm (Real.rpow_pos_of_pos hκ₁.1 _)).le hm.le)
        (div_lt_div_of_pos_right hη_lt hm) (by positivity)
    exact hκ₁_gt_a.trans hpow_lt
  · intro b hb
    let κ₂ : ℝ := (κ + min b 1) / 2
    have hκ₂_gt : κ < κ₂ := by dsimp [κ₂]; linarith [lt_min hb hκ.2]
    have hκ₂_lt_b : κ₂ < b := by dsimp [κ₂]; linarith [min_le_left b 1, hb]
    have hκ₂ : κ₂ ∈ Ioo (0 : ℝ) 1 :=
      ⟨hκ.1.trans hκ₂_gt, by dsimp [κ₂]; linarith [min_le_right b 1, hκ.2]⟩
    let η₂ : ℕ → ℝ := fun n ↦ etaMax n ξ * κ₂ ^ (((n : ℝ) + 1) / 2)
    have hη₂ : ∀ᶠ n in atTop, 0 < η₂ n ∧ η₂ n ≤ etaMax n ξ := by
      filter_upwards with n
      have hm : 0 < etaMax n ξ := etaMax_pos n hξ
      have hp : κ₂ ^ (((n : ℝ) + 1) / 2) ≤ 1 :=
        Real.rpow_le_one hκ₂.1.le hκ₂.2.le (by positivity)
      exact ⟨mul_pos hm (Real.rpow_pos_of_pos hκ₂.1 _), mul_le_of_le_one_right hm.le hp⟩
    have hreg₂ : Tendsto (fun n : ℕ ↦ (η₂ n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
        atTop (𝓝 κ₂) := by
      refine tendsto_const_nhds.congr fun n ↦ ?_
      have hm : etaMax n ξ ≠ 0 := (etaMax_pos n hξ).ne'
      dsimp [η₂]
      rw [mul_div_cancel_left₀ _ hm, ← Real.rpow_mul hκ₂.1.le,
        show (((n : ℝ) + 1) / 2) * (2 / ((n : ℝ) + 1)) = 1 by field_simp, Real.rpow_one]
    have hpm₂ := tendsto_pMiss_regime2 hσ hγ hκ₂ hη₂ hreg₂
    have hlt : missRegime2Limit ξ κ₂ < ε := by
      rw [← hlim]
      exact strictAntiOn_missRegime2Limit hξ hκ hκ₂ hκ₂_gt
    filter_upwards [eventually_ge_atTop 1, heq, hpm₂.eventually (Iio_mem_nhds hlt)] with
        n hn hpm_eq hpm₂_lt
    have hmem := threshold_mem_Ioo_of_pMiss_eq hn hσ hγ hε hpm_eq
    have hη_lt : η n < η₂ n := by
      by_contra hle
      push Not at hle
      have hanti := pMiss_anti n hγ σ hle
      rw [hpm_eq] at hanti
      linarith
    have hpow_lt : (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) < κ₂ := by
      have hm : 0 < etaMax n ξ := etaMax_pos n hξ
      have hr₂ : (η₂ n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) = κ₂ := by
        dsimp [η₂]
        rw [mul_div_cancel_left₀ _ hm.ne', ← Real.rpow_mul hκ₂.1.le,
          show (((n : ℝ) + 1) / 2) * (2 / ((n : ℝ) + 1)) = 1 by field_simp, Real.rpow_one]
      rw [← hr₂]
      exact Real.rpow_lt_rpow (div_nonneg hmem.1.le hm.le)
        (div_lt_div_of_pos_right hη_lt hm) (by positivity)
    exact hpow_lt.trans hκ₂_lt_b

end Papers.arxiv_2408_06269
