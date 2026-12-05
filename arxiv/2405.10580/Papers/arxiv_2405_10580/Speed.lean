module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenia Franco, Juan J. L. Velázquez, "A
   stochastic version of the Hopfield-Ninio kinetic proofreading model", arXiv:2405.10580,
   https://arxiv.org/abs/2405.10580v1, DOI: https://doi.org/10.1137/24m1664861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Papers.arxiv_2405_10580.Specificity
public import Papers.arxiv_2405_10580.SpeedLaplace

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Speed of Multiple Kinetic Proofreading Trials

This module formalizes the large-`N`/large-`M` speed asymptotics of Section 7.2 and Appendix B of
Eugenia Franco and Juan J. L. Velázquez, "A stochastic version of the Hopfield-Ninio kinetic
proofreading model" (`arXiv:2405.10580`, DOI `10.1137/24m1664861`), building on
`Papers.arxiv_2405_10580.SpeedLaplace` under standard Lean axioms:

1. Asymptotic scaling of `\hat{Ψ}_M(ζ / (τ M))` as `N → ∞` with `log (M_N) / N → b > 0`
   (`tendsto_multiTrialResponseLaplace_scaled`, `\label{lem:scaled time}` on `ζ ≠ -exp ξ`),
   the removable-singularity limit at `ζ = -exp ξ`
   (`tendsto_multiTrialResponseLaplace_scaled_at_neg_exp`), and a literal counterexample at
   `ζ = -exp ξ` (`scaled_responseLaplace_literal_erratum`).
2. Weak and distributional convergence of the rescaled response-time laws:
   `speedScaledProbMeasure`, `speedLimitDensity`, `speedLimitMeasure`, `speedLimitProbMeasure`,
   `tendsto_speedScaledProbMeasure`, `tendstoInDistribution_speedScaled`,
   `tendsto_speedLimitProbMeasure_uniform`, `tendsto_speedLimitDensity_atBot`,
   `speedExpScaledProbMeasure`, `speedExpLimitDensity`, `speedExpLimitMeasure`,
   `speedExpLimitProbMeasure`, `tendsto_speedExpScaledProbMeasure`,
   `tendstoInDistribution_speedExpScaled`, `tendsto_speedExpLimitProbMeasure_exp`, and
   `tendsto_speedExpLimitDensity_atTop` (pointwise a.e. density convergence is proved in
   `SpeedDensity.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2405_10580

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal

/-! ### Private analytic and truncated-exponential helpers -/

private lemma complex_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 :=
  fun h ↦ hz.ne' (by simp [h])

private lemma one_sub_exp_neg_exp_ne_zero (ξ : ℝ) :
    1 - Complex.exp (-(Real.exp ξ : ℂ)) ≠ 0 := by
  intro h0
  have hnorm : ‖Complex.exp (-(Real.exp ξ : ℂ))‖ = 1 := by
    rw [(sub_eq_zero.mp h0).symm, norm_one]
  have hlt : ‖Complex.exp (-(Real.exp ξ : ℂ))‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_lt_one_iff, neg_lt_zero]
    exact Real.exp_pos ξ
  linarith

private lemma tendsto_one_add_pow_exp_complex {a : ℂ} {u : ℕ → ℂ} {v : ℕ → ℕ}
    (hv : Tendsto (fun n ↦ (v n : ℝ)) atTop atTop)
    (hu : Tendsto (fun n ↦ (v n : ℂ) * u n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ (1 + u n) ^ (v n)) atTop (𝓝 (Complex.exp a)) := by
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have hvinv : Tendsto (fun n ↦ ((v n : ℂ))⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hv)
    have hprod := hvinv.mul hu
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hv.eventually_gt_atTop 0] with n hn
    have hvn : (v n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast hn.ne')
    field_simp [hvn]
  have hlog : Tendsto (fun n ↦ (v n : ℂ) * Complex.log (1 + u n)) atTop (𝓝 a) := by
    have hdlog : HasDerivAt (fun z : ℂ ↦ Complex.log (1 + z)) 1 0 := by
      have h1 : HasDerivAt (fun z : ℂ ↦ 1 + z) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_add 1
      have hlog1 : HasDerivAt Complex.log ((1 : ℂ) + 0)⁻¹ ((1 : ℂ) + 0) := by
        rw [add_zero]; exact Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl one_pos))
      have hcomp := hlog1.comp (0 : ℂ) h1
      rw [add_zero, inv_one, mul_one] at hcomp; exact hcomp
    have hslope : Tendsto (fun z : ℂ ↦ Complex.log (1 + z) / z) (𝓝[≠] 0) (𝓝 1) := by
      refine hdlog.tendsto_slope_zero.congr fun z ↦ ?_
      simp only [zero_add, add_zero, Complex.log_one, sub_zero, smul_eq_mul]; ring
    have hratio : Tendsto (fun n ↦ if u n = 0 then (1 : ℂ) else Complex.log (1 + u n) / u n)
        atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds] at hslope ⊢
      intro ε hε
      rcases Metric.mem_nhdsWithin_iff.mp (hslope ε hε) with ⟨δ, hδ, hsub⟩
      filter_upwards [(Metric.tendsto_nhds.mp hu0) δ hδ] with n hn
      by_cases h0 : u n = 0
      · simp [h0, hε]
      · simp only [h0, ↓reduceIte]; exact hsub ⟨hn, h0⟩
    have hmul := hu.mul hratio
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards with n
    by_cases h0 : u n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]; field_simp [h0]
  refine (Complex.continuous_exp.continuousAt.tendsto.comp hlog).congr' ?_
  filter_upwards [hu0.eventually (Metric.ball_mem_nhds 0 one_pos)] with n hn
  have hne : 1 + u n ≠ 0 := fun h0 ↦ by
    have hnorm : ‖u n‖ = 1 := by simp [eq_neg_of_add_eq_zero_right h0]
    rw [dist_zero_right] at hn; linarith
  rw [Function.comp_apply, Complex.exp_nat_mul, Complex.exp_log hne]

private lemma tendsto_one_add_pow_exp_real {a : ℝ} {u : ℕ → ℝ} {v : ℕ → ℕ}
    (hv : Tendsto (fun n ↦ (v n : ℝ)) atTop atTop)
    (hu : Tendsto (fun n ↦ (v n : ℝ) * u n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ (1 + u n) ^ (v n)) atTop (𝓝 (Real.exp a)) := by
  have huC : Tendsto (fun n ↦ (v n : ℂ) * (u n : ℂ)) atTop (𝓝 (a : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_natCast] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hu
  have hc := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_one_add_pow_exp_complex hv huC)
  refine hc.congr fun n ↦ ?_
  have hcast : ((1 + u n : ℝ) ^ v n : ℝ) = ((1 + (u n : ℂ)) ^ v n).re := by norm_cast
  simp only [Function.comp_apply] at hcast ⊢; exact hcast.symm

private lemma hasDerivAt_neg_mul_exp (a t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-(a * s))) (-a * Real.exp (-(a * t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(a * s)) (-a) t := by
    simpa using (hasDerivAt_id t).const_mul (-a) |>.congr_deriv (by ring)
  convert hlin.exp using 1; ring

private lemma tendsto_nat_div_of_log_div_tendsto {M : ℕ → ℕ} {b : ℝ} (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) / (M N : ℝ)) atTop (𝓝 0) := by
  have hbd : ∀ᶠ N : ℕ in atTop, (N : ℝ) / (M N : ℝ) ≤ (16 / b ^ 2) / (N : ℝ) := by
    filter_upwards [hlog.eventually (Ioi_mem_nhds (half_lt_self hb)), eventually_gt_atTop 0]
      with N hlogN hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hmul : (b / 2) * (N : ℝ) < Real.log (M N : ℝ) := (lt_div_iff₀ hNpos).mp hlogN
    have hMpos : (0 : ℝ) < (M N : ℝ) := by
      by_contra! hle
      have h0 : M N = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
      simp [h0] at hmul; linarith [mul_pos (half_pos hb) hNpos]
    have hexp_lt : Real.exp ((b / 2) * (N : ℝ)) < (M N : ℝ) := by
      calc Real.exp ((b / 2) * (N : ℝ)) < Real.exp (Real.log (M N : ℝ)) :=
            Real.exp_lt_exp.mpr hmul
        _ = (M N : ℝ) := Real.exp_log hMpos
    have hsq : ((b / 4) * (N : ℝ)) ^ 2 ≤ Real.exp ((b / 2) * (N : ℝ)) := by
      have hx : 0 ≤ (b / 4) * (N : ℝ) := by positivity
      have h1 : (b / 4) * (N : ℝ) ≤ Real.exp ((b / 4) * (N : ℝ)) := by
        linarith [Real.add_one_le_exp ((b / 4) * (N : ℝ))]
      calc ((b / 4) * (N : ℝ)) ^ 2 ≤ (Real.exp ((b / 4) * (N : ℝ))) ^ 2 := by nlinarith
        _ = Real.exp ((b / 2) * (N : ℝ)) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hdiv : (N : ℝ) / (M N : ℝ) ≤ (N : ℝ) / (((b / 4) * (N : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_left hNpos.le (by positivity) (lt_of_le_of_lt hsq hexp_lt).le
    refine hdiv.trans_eq ?_; field_simp [hb.ne', hNpos.ne']; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ ?_ hbd
  · have hlim : Tendsto (fun N : ℕ ↦ (16 / b ^ 2) * (N : ℝ)⁻¹) atTop (𝓝 ((16 / b ^ 2) * 0)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (16 / b ^ 2)
    rw [mul_zero] at hlim; simpa [div_eq_mul_inv] using hlim
  · filter_upwards with N; positivity

private noncomputable def truncExpDensity (a B t : ℝ) : ℝ :=
  if t ∈ Set.Ioc (0 : ℝ) B then a / (1 - Real.exp (-(a * B))) * Real.exp (-(a * t)) else 0

private lemma measurable_truncExpDensity (a B : ℝ) : Measurable (truncExpDensity a B) := by
  unfold truncExpDensity
  exact ((measurable_const.mul (measurable_const.mul measurable_id).neg.exp).ite
    measurableSet_Ioc measurable_const)

private lemma truncExpDensity_nonneg {a B : ℝ} (ha : 0 < a) (hB : 0 < B) (t : ℝ) :
    0 ≤ truncExpDensity a B t := by
  unfold truncExpDensity
  split_ifs with ht
  · have hden : 0 < 1 - Real.exp (-(a * B)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha hB)))
    positivity
  · exact le_rfl

private lemma isProbabilityMeasure_withDensity_truncExp {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    IsProbabilityMeasure (volume.withDensity fun t ↦ ENNReal.ofReal (truncExpDensity a B t)) := by
  have hden : 0 < 1 - Real.exp (-(a * B)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha hB)))
  have h_ind : truncExpDensity a B = (Set.Ioc (0 : ℝ) B).indicator
      (fun t ↦ a / (1 - Real.exp (-(a * B))) * Real.exp (-(a * t))) := by
    ext t; by_cases ht : t ∈ Set.Ioc (0 : ℝ) B <;> simp [truncExpDensity, ht]
  have hint : Integrable (truncExpDensity a B) volume := by
    rw [h_ind, integrable_indicator_iff measurableSet_Ioc]
    have hcont : Continuous fun t ↦ a / (1 - Real.exp (-(a * B))) * Real.exp (-(a * t)) := by
      fun_prop
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_eq : ∫ t : ℝ, truncExpDensity a B t = 1 := by
    rw [h_ind, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hB.le,
      intervalIntegral.integral_const_mul]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) B,
        HasDerivAt (fun s ↦ -a⁻¹ * Real.exp (-(a * s))) (Real.exp (-(a * t))) t := fun t _ ↦ by
      convert (hasDerivAt_neg_mul_exp a t).const_mul (-a⁻¹) using 1; field_simp [ha.ne']
    have hint_exp : ∫ t in (0 : ℝ)..B, Real.exp (-(a * t)) = (1 - Real.exp (-(a * B))) / a := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 B)]
      simp only [mul_zero, neg_zero, Real.exp_zero]; field_simp [ha.ne']; ring
    rw [hint_exp]; field_simp [ha.ne', hden.ne']
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (truncExpDensity_nonneg ha hB)),
    hint_eq, ENNReal.ofReal_one]

private lemma charFun_withDensity_truncExp {a B : ℝ} (ha : 0 < a) (hB : 0 < B) (u : ℝ) :
    charFun (volume.withDensity fun t ↦ ENNReal.ofReal (truncExpDensity a B t)) u =
      ((a : ℂ) / (1 - Complex.exp (-((a : ℂ) * (B : ℂ))))) *
        ((Complex.exp ((Complex.I * (u : ℂ) - (a : ℂ)) * (B : ℂ)) - 1) /
          (Complex.I * (u : ℂ) - (a : ℂ))) := by
  rw [charFun_apply_real, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_truncExpDensity a B).aemeasurable (ae_of_all _ (truncExpDensity_nonneg ha hB))]
  have hcompl : ∀ t ∉ Set.Ioc (0 : ℝ) B,
      truncExpDensity a B t • Complex.exp ((u : ℂ) * (t : ℂ) * Complex.I) = 0 := fun t ht ↦ by
    simp [truncExpDensity, ht]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le hB.le]
  have hcongr : ∫ t in (0 : ℝ)..B,
      truncExpDensity a B t • Complex.exp ((u : ℂ) * (t : ℂ) * Complex.I) =
      ∫ t in (0 : ℝ)..B, ((a : ℂ) / (1 - Complex.exp (-((a : ℂ) * (B : ℂ))))) *
        Complex.exp ((Complex.I * (u : ℂ) - (a : ℂ)) * (t : ℂ)) := by
    rw [intervalIntegral.integral_of_le hB.le, intervalIntegral.integral_of_le hB.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    simp only [truncExpDensity, ht, ↓reduceIte, Complex.real_smul]
    push_cast; rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hc : Complex.I * (u : ℂ) - (a : ℂ) ≠ 0 := by
    intro h0; have hre := congr_arg Complex.re h0; simp at hre; linarith
  rw [hcongr, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]; simp

private lemma tendsto_exp_neg_exp_mul (t : ℝ) :
    Tendsto (fun ξ : ℝ ↦ Real.exp (-(Real.exp ξ * t))) atBot (𝓝 1) := by
  have h0 : Tendsto (fun ξ : ℝ ↦ -(Real.exp ξ * t)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.mul_const t).neg
  simpa [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp h0

/-! ### Section 3: Scaled Laplace-transform asymptotics -/

private lemma tendsto_mul_singleTrialProb_critical {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (ξ : ℝ) :
    Tendsto (fun N : ℕ ↦
      let τ := criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
      (M N : ℝ) * singleTrialProb τ N) atTop (𝓝 (Real.exp ξ)) := by
  have hτc := tendsto_criticalTime_exp hM hb hlog
  have hτc_div : Tendsto (fun N : ℕ ↦ criticalTime (M N) N / N) atTop (𝓝 0) := by
    have h := hτc.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using h
  have hden : Tendsto (fun N : ℕ ↦ 1 + criticalTime (M N) N / N * ξ) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hτc_div.mul_const ξ)
  let u : ℕ → ℝ := fun N ↦ (ξ / N) / (1 + criticalTime (M N) N / N * ξ)
  have hNu : Tendsto (fun N : ℕ ↦ (N : ℝ) * u N) atTop (𝓝 ξ) := by
    have hdiv : Tendsto (fun N : ℕ ↦ ξ / (1 + criticalTime (M N) N / N * ξ)) atTop (𝓝 ξ) := by
      have h := (tendsto_const_nhds (x := ξ)).div hden one_ne_zero
      rwa [div_one] at h
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp only [u]; field_simp [hN']
  have hpow := tendsto_one_add_pow_exp_real tendsto_natCast_atTop_atTop hNu
  refine hpow.congr' ?_
  filter_upwards [hM.eventually_gt_atTop 1, eventually_gt_atTop 0,
    hden.eventually (Ioi_mem_nhds zero_lt_one)] with N hMN hN hden_pos
  have hMN' : 1 < M N := by exact_mod_cast hMN
  set τc := criticalTime (M N) N
  set τ := τc * (1 + ξ * (1 + τc) / N)
  have hτc_pos : 0 < τc := criticalTime_pos hMN' hN
  have h1τc : 0 < 1 + τc := by linarith
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1τ_eq : 1 + τ = (1 + τc) * (1 + τc / N * ξ) := by
    dsimp only [τ]; field_simp [hN']; ring
  have hNτ : (N : ℝ) + τc * ξ ≠ 0 := by
    have hmul : 0 < (N : ℝ) * (1 + τc / N * ξ) := mul_pos (Nat.cast_pos.mpr hN) hden_pos
    have heq : (N : ℝ) * (1 + τc / N * ξ) = (N : ℝ) + τc * ξ := by field_simp [hN']
    linarith
  have hu_eq : u N = (ξ / N) / (1 + τc / N * ξ) := rfl
  have hbase : ((1 + τc) / τc) * (τ / (1 + τ)) = 1 + u N := by
    rw [h1τ_eq, hu_eq]; dsimp only [τ]
    field_simp [hτc_pos.ne', h1τc.ne', hden_pos.ne', hN', hNτ]; ring
  have hM_eq : (M N : ℝ) = (singleTrialProb τc N)⁻¹ :=
    eq_inv_of_mul_eq_one_left (mul_singleTrialProb_criticalTime_eq_one hMN' hN)
  dsimp only
  rw [hM_eq, singleTrialProb_def, singleTrialProb_def, ← inv_pow, ← mul_pow, inv_div, hbase]

private lemma tendsto_scaled_detachmentLaplace_helpers {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b))
    (ξ : ℝ) (ζ : ℂ) :
    let τ : ℕ → ℝ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    (∀ᶠ N : ℕ in atTop, 0 < τ N) ∧
      Tendsto (fun N : ℕ ↦
        (M N : ℂ) * (1 + ζ / ((τ N : ℂ) * (M N : ℂ)) + (((τ N)⁻¹ : ℝ) : ℂ))⁻¹ ^ N)
        atTop (𝓝 (Real.exp ξ : ℂ)) ∧
      Tendsto (fun N : ℕ ↦
        (M N : ℂ) * (1 - detachmentLaplace (τ N) N (ζ / ((τ N : ℂ) * (M N : ℂ)))))
        atTop (𝓝 (ζ + (Real.exp ξ : ℂ))) ∧
      Tendsto (fun N : ℕ ↦ detachmentLaplace (τ N) N (ζ / ((τ N : ℂ) * (M N : ℂ))) ^ M N)
        atTop (𝓝 (Complex.exp (-(ζ + (Real.exp ξ : ℂ))))) := by
  let τc : ℕ → ℝ := fun N ↦ criticalTime (M N) N
  let τ : ℕ → ℝ := fun N ↦ τc N * (1 + ξ * (1 + τc N) / N)
  have hτc := tendsto_criticalTime_exp hM hb hlog
  have hτc_inf_pos : 0 < (Real.exp b - 1)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hb))
  have hτ_lim : Tendsto τ atTop (𝓝 (Real.exp b - 1)⁻¹) := by
    have hinvN : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hfac : Tendsto (fun N : ℕ ↦ 1 + ξ * (1 + τc N) / N) atTop (𝓝 1) := by
      have h0 : Tendsto (fun N : ℕ ↦ ξ * (1 + τc N) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds.add hτc).const_mul ξ).mul hinvN
      simpa [div_eq_mul_inv] using tendsto_const_nhds.add h0
    simpa [τ] using hτc.mul hfac
  have hτ_pos : ∀ᶠ N : ℕ in atTop, 0 < τ N := hτ_lim.eventually (Ioi_mem_nhds hτc_inf_pos)
  have hMgt : ∀ᶠ N : ℕ in atTop, 1 < M N :=
    hM.eventually_gt_atTop 1 |>.mono fun _ h ↦ by exact_mod_cast h
  have hinvM : Tendsto (fun N : ℕ ↦ ((M N : ℂ))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hM)
  have hτC : Tendsto (fun N : ℕ ↦ (τ N : ℂ)) atTop (𝓝 (((Real.exp b - 1)⁻¹ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hτ_lim
  have hτC_inv : Tendsto (fun N : ℕ ↦ ((τ N : ℂ))⁻¹) atTop (𝓝 ((Real.exp b - 1 : ℝ) : ℂ)) := by
    have hne : (((Real.exp b - 1)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hτc_inf_pos.ne'
    simpa using hτC.inv₀ hne
  have hz_scaled_lim : Tendsto (fun N : ℕ ↦ ζ / ((τ N : ℂ) * (M N : ℂ))) atTop (𝓝 0) := by
    have hprod := (hτC_inv.mul hinvM).const_mul ζ
    rw [mul_zero, mul_zero] at hprod
    refine hprod.congr fun N ↦ ?_
    rw [div_eq_mul_inv, mul_inv]
  have hz_M_lim : Tendsto (fun N : ℕ ↦ ζ / (M N : ℂ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinvM.const_mul ζ
  have hz_1τM_lim : Tendsto (fun N : ℕ ↦ ζ / ((1 + (τ N : ℂ)) * (M N : ℂ))) atTop (𝓝 0) := by
    have h1τ : Tendsto (fun N ↦ (1 + (τ N : ℂ))⁻¹) atTop
        (𝓝 (1 + (((Real.exp b - 1)⁻¹ : ℝ) : ℂ))⁻¹) :=
      ((tendsto_const_nhds (x := (1 : ℂ))).add hτC).inv₀
        (by exact_mod_cast (by linarith : (0 : ℝ) < 1 + (Real.exp b - 1)⁻¹).ne')
    have hprod := (h1τ.mul hinvM).const_mul ζ
    rw [mul_zero, mul_zero] at hprod
    refine hprod.congr fun N ↦ ?_
    rw [div_eq_mul_inv, mul_inv]
  have hre_scaled : ∀ᶠ N : ℕ in atTop, -(1 / 2 : ℝ) < (ζ / ((τ N : ℂ) * (M N : ℂ))).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp hz_scaled_lim).eventually
      (Ioi_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0))
  have hre_M : ∀ᶠ N : ℕ in atTop, -(1 / 2 : ℝ) < (ζ / (M N : ℂ)).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp hz_M_lim).eventually
      (Ioi_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0))
  have hre_1τM : ∀ᶠ N : ℕ in atTop, -(1 / 2 : ℝ) < (ζ / ((1 + (τ N : ℂ)) * (M N : ℂ))).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp hz_1τM_lim).eventually
      (Ioi_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0))
  have hz_ne_neg_inv : ∀ᶠ N : ℕ in atTop,
      ζ / ((τ N : ℂ) * (M N : ℂ)) ≠ -(((τ N)⁻¹ : ℝ) : ℂ) := by
    have hsum : Tendsto (fun N : ℕ ↦ ζ / ((τ N : ℂ) * (M N : ℂ)) + (((τ N)⁻¹ : ℝ) : ℂ))
        atTop (𝓝 ((Real.exp b - 1 : ℝ) : ℂ)) := by
      have h' : Tendsto (fun N : ℕ ↦ (((τ N)⁻¹ : ℝ) : ℂ)) atTop
          (𝓝 ((Real.exp b - 1 : ℝ) : ℂ)) := by
        simpa only [Complex.ofReal_inv] using hτC_inv
      simpa using hz_scaled_lim.add h'
    have hne : ((Real.exp b - 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hb)).ne'
    filter_upwards [hsum.eventually_ne hne] with N hN h0
    exact hN (by rw [h0, neg_add_cancel])
  have hMp := tendsto_mul_singleTrialProb_critical hM hb hlog ξ
  have hN_div_M := tendsto_nat_div_of_log_div_tendsto hb hlog
  have hw_corr : Tendsto (fun N ↦ (1 + ζ / ((1 + (τ N : ℂ)) * (M N : ℂ))) ^ N) atTop (𝓝 1) := by
    have hNu : Tendsto (fun N : ℕ ↦
        (N : ℂ) * (ζ / ((1 + (τ N : ℂ)) * (M N : ℂ)))) atTop (𝓝 0) := by
      have h1τ : Tendsto (fun N ↦ (1 + (τ N : ℂ))⁻¹) atTop
          (𝓝 (1 + (((Real.exp b - 1)⁻¹ : ℝ) : ℂ))⁻¹) :=
        ((tendsto_const_nhds (x := (1 : ℂ))).add hτC).inv₀
          (by exact_mod_cast (by linarith : (0 : ℝ) < 1 + (Real.exp b - 1)⁻¹).ne')
      have hNMC : Tendsto (fun N : ℕ ↦ (((N : ℝ) / (M N : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hN_div_M
      have hmul := (hNMC.mul h1τ).const_mul ζ
      rw [zero_mul, mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [hMgt, hτ_pos] with N hMN hτN
      have hM0 : (M N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1τ0 : 1 + (τ N : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 0 < 1 + τ N).ne'
      push_cast; field_simp [hM0, h1τ0]
    simpa [Complex.exp_zero] using
      tendsto_one_add_pow_exp_complex tendsto_natCast_atTop_atTop hNu
  let w : ℕ → ℂ := fun N ↦ (1 + ζ / ((τ N : ℂ) * (M N : ℂ)) + (((τ N)⁻¹ : ℝ) : ℂ))⁻¹
  have hwN : Tendsto (fun N ↦ (M N : ℂ) * w N ^ N) atTop (𝓝 (Real.exp ξ : ℂ)) := by
    have hMpC : Tendsto (fun N ↦ (((M N : ℝ) * singleTrialProb (τ N) N : ℝ) : ℂ))
        atTop (𝓝 (Real.exp ξ : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hMp
    have hdiv := hMpC.div hw_corr one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hMgt, hτ_pos, hre_scaled, hre_1τM] with N hMN hτN hre_s hre_f
    have hM0 : (M N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hτ0 : (τ N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτN.ne'
    have h1τ0 : 1 + (τ N : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 0 < 1 + τ N).ne'
    have hden0 : 1 + ζ / ((τ N : ℂ) * (M N : ℂ)) + (((τ N)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      complex_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
                                    linarith [inv_pos.mpr hτN])
    have hfac0 : 1 + ζ / ((1 + (τ N : ℂ)) * (M N : ℂ)) ≠ 0 :=
      complex_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)
    have hw_eq : w N = (τ N : ℂ) / (1 + (τ N : ℂ)) *
        (1 + ζ / ((1 + (τ N : ℂ)) * (M N : ℂ)))⁻¹ := by
      dsimp only [w]; push_cast; field_simp [hM0, hτ0, h1τ0, hden0, hfac0]; ring
    dsimp only [Pi.div_apply]
    rw [hw_eq, mul_pow, inv_pow, ← div_eq_mul_inv, singleTrialProb_def]
    push_cast; ring
  have h1ζM : Tendsto (fun N : ℕ ↦ (1 + ζ / (M N : ℂ))⁻¹) atTop (𝓝 1) := by
    have hsum : Tendsto (fun N ↦ 1 + ζ * ((M N : ℂ))⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add (hinvM.const_mul ζ)
    simpa [div_eq_mul_inv] using hsum.inv₀ one_ne_zero
  have hs_diff : Tendsto (fun N : ℕ ↦
      (M N : ℂ) * (1 - detachmentLaplace (τ N) N (ζ / ((τ N : ℂ) * (M N : ℂ)))))
      atTop (𝓝 (ζ + (Real.exp ξ : ℂ))) := by
    have hprod := h1ζM.mul ((tendsto_const_nhds (x := ζ)).add hwN)
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hMgt, hτ_pos, hre_scaled, hre_M, hz_ne_neg_inv] with
        N hMN hτN hre_s hre_m hz_ne
    have hM0 : (M N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hτ0 : (τ N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτN.ne'
    have hzN : -(1 + (τ N)⁻¹) < (ζ / ((τ N : ℂ) * (M N : ℂ))).re := by
      linarith [inv_pos.mpr hτN]
    have h1ζM_ne : 1 + ζ / (M N : ℂ) ≠ 0 :=
      complex_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)
    rw [detachmentLaplace_eq hτN N hzN hz_ne]
    have harg : 1 + (τ N : ℂ) * (ζ / ((τ N : ℂ) * (M N : ℂ))) = 1 + ζ / (M N : ℂ) := by
      field_simp [hM0, hτ0]
    change (1 + ζ / (M N : ℂ))⁻¹ * (ζ + (M N : ℂ) * w N ^ N) =
      (M N : ℂ) * (1 - (1 + (τ N : ℂ) * (ζ / ((τ N : ℂ) * (M N : ℂ))))⁻¹ * (1 - w N ^ N))
    rw [harg]
    apply mul_left_cancel₀ h1ζM_ne
    calc (1 + ζ / (M N : ℂ)) * ((1 + ζ / (M N : ℂ))⁻¹ * (ζ + (M N : ℂ) * w N ^ N))
        = ζ + (M N : ℂ) * w N ^ N := by rw [← mul_assoc, mul_inv_cancel₀ h1ζM_ne, one_mul]
      _ = (1 + ζ / (M N : ℂ)) * (M N : ℂ) - (M N : ℂ) * (1 - w N ^ N) := by
          field_simp [hM0]; ring
      _ = (1 + ζ / (M N : ℂ)) *
          ((M N : ℂ) * (1 - (1 + ζ / (M N : ℂ))⁻¹ * (1 - w N ^ N))) := by
          linear_combination ((M N : ℂ) * (1 - w N ^ N)) * mul_inv_cancel₀ h1ζM_ne
  have hs_pow : Tendsto (fun N : ℕ ↦
      detachmentLaplace (τ N) N (ζ / ((τ N : ℂ) * (M N : ℂ))) ^ M N)
      atTop (𝓝 (Complex.exp (-(ζ + (Real.exp ξ : ℂ))))) := by
    have hneg : Tendsto (fun N : ℕ ↦ (M N : ℂ) *
        (-(1 - detachmentLaplace (τ N) N (ζ / ((τ N : ℂ) * (M N : ℂ))))))
        atTop (𝓝 (-(ζ + (Real.exp ξ : ℂ)))) := by
      simpa only [mul_neg] using hs_diff.neg
    refine (tendsto_one_add_pow_exp_complex hM hneg).congr fun N ↦ ?_
    ring
  exact ⟨hτ_pos, hwN, hs_diff, hs_pow⟩

/-- Scaled Laplace-transform limit: under `M_N → ∞`,
`log (M_N) / N → b > 0`, and `τ_N = τ_c * (1 + ξ * (1 + τ_c) / N)`, for every `ζ : ℂ` with
`ζ ≠ -(Real.exp ξ : ℂ)`, `\hat{Ψ}_{M_N}(ζ / (τ_N * M_N))` converges to
`((1 - exp (-ζ) * exp (-exp ξ)) / (1 - exp (-exp ξ))) * (exp ξ / (ζ + exp ξ))`. -/
theorem tendsto_multiTrialResponseLaplace_scaled {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b))
    (ξ : ℝ) {ζ : ℂ} (hζ : ζ ≠ -(Real.exp ξ : ℂ)) :
    Tendsto (fun N : ℕ ↦
      let τ := criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
      multiTrialResponseLaplace τ N (M N) (ζ / ((τ : ℂ) * (M N : ℂ))))
      atTop
      (𝓝 ((1 - Complex.exp (-ζ) * Complex.exp (-(Real.exp ξ : ℂ))) /
        (1 - Complex.exp (-(Real.exp ξ : ℂ))) *
        ((Real.exp ξ : ℂ) / (ζ + (Real.exp ξ : ℂ))))) := by
  let τ : ℕ → ℝ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
  obtain ⟨hτ_pos, hwN, hs_diff, hs_pow⟩ :=
    tendsto_scaled_detachmentLaplace_helpers hM hb hlog ξ ζ
  obtain ⟨_, _, _, hs0_pow⟩ :=
    tendsto_scaled_detachmentLaplace_helpers hM hb hlog ξ 0
  have h1s0_ne : 1 - Complex.exp (-(Real.exp ξ : ℂ)) ≠ 0 := one_sub_exp_neg_exp_ne_zero ξ
  have hζe_ne : ζ + (Real.exp ξ : ℂ) ≠ 0 := fun h0 ↦ hζ (eq_neg_of_add_eq_zero_left h0)
  have hnum : Tendsto (fun N : ℕ ↦
      1 - detachmentLaplace (τ N) N (ζ / ((τ N : ℂ) * (M N : ℂ))) ^ M N)
      atTop (𝓝 (1 - Complex.exp (-ζ) * Complex.exp (-(Real.exp ξ : ℂ)))) := by
    have h := (tendsto_const_nhds (x := (1 : ℂ))).sub hs_pow
    rwa [neg_add, Complex.exp_add] at h
  have hden0 : Tendsto (fun N : ℕ ↦ 1 - detachmentLaplace (τ N) N 0 ^ M N)
      atTop (𝓝 (1 - Complex.exp (-(Real.exp ξ : ℂ)))) := by
    simpa [zero_div, zero_add] using (tendsto_const_nhds (x := (1 : ℂ))).sub hs0_pow
  have hlim : Tendsto (fun N : ℕ ↦
      ((M N : ℂ) * (1 - detachmentLaplace (τ N) N (ζ / ((τ N : ℂ) * (M N : ℂ)))))⁻¹ *
        ((M N : ℂ) * (1 + ζ / ((τ N : ℂ) * (M N : ℂ)) + (((τ N)⁻¹ : ℝ) : ℂ))⁻¹ ^ N) *
        ((1 - detachmentLaplace (τ N) N (ζ / ((τ N : ℂ) * (M N : ℂ))) ^ M N) /
          (1 - detachmentLaplace (τ N) N 0 ^ M N)))
      atTop
      (𝓝 ((ζ + (Real.exp ξ : ℂ))⁻¹ * (Real.exp ξ : ℂ) *
        ((1 - Complex.exp (-ζ) * Complex.exp (-(Real.exp ξ : ℂ))) /
          (1 - Complex.exp (-(Real.exp ξ : ℂ)))))) :=
    ((hs_diff.inv₀ hζe_ne).mul hwN).mul (hnum.div hden0 h1s0_ne)
  have hlim_eq : ((ζ + (Real.exp ξ : ℂ))⁻¹ * (Real.exp ξ : ℂ) *
      ((1 - Complex.exp (-ζ) * Complex.exp (-(Real.exp ξ : ℂ))) /
        (1 - Complex.exp (-(Real.exp ξ : ℂ))))) =
      (1 - Complex.exp (-ζ) * Complex.exp (-(Real.exp ξ : ℂ))) /
        (1 - Complex.exp (-(Real.exp ξ : ℂ))) * ((Real.exp ξ : ℂ) / (ζ + (Real.exp ξ : ℂ))) := by
    ring
  rw [hlim_eq] at hlim
  have hre_scaled : ∀ᶠ N : ℕ in atTop, -(1 / 2 : ℝ) < (ζ / ((τ N : ℂ) * (M N : ℂ))).re := by
    have hτC : Tendsto (fun N : ℕ ↦ (τ N : ℂ)) atTop
        (𝓝 (((Real.exp b - 1)⁻¹ : ℝ) : ℂ)) := by
      have hτc := tendsto_criticalTime_exp hM hb hlog
      have hinvN : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hfac : Tendsto (fun N : ℕ ↦ 1 + ξ * (1 + criticalTime (M N) N) / N) atTop (𝓝 1) := by
        have h0 : Tendsto (fun N : ℕ ↦ ξ * (1 + criticalTime (M N) N) * (N : ℝ)⁻¹)
            atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds.add hτc).const_mul ξ).mul hinvN
        simpa [div_eq_mul_inv] using tendsto_const_nhds.add h0
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp (by simpa [τ] using hτc.mul hfac)
    have hτc_inf_pos : (((Real.exp b - 1)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hb))).ne'
    have hinvM : Tendsto (fun N : ℕ ↦ ((M N : ℂ))⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hM)
    have hz_lim : Tendsto (fun N : ℕ ↦ ζ / ((τ N : ℂ) * (M N : ℂ))) atTop (𝓝 0) := by
      have hprod := ((hτC.inv₀ hτc_inf_pos).mul hinvM).const_mul ζ
      rw [mul_zero, mul_zero] at hprod
      refine hprod.congr fun N ↦ ?_
      rw [div_eq_mul_inv, mul_inv]
    exact (Complex.continuous_re.continuousAt.tendsto.comp hz_lim).eventually
      (Ioi_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0))
  refine hlim.congr' ?_
  filter_upwards [hM.eventually_gt_atTop 1, eventually_gt_atTop 0, hτ_pos,
    hs_diff.eventually_ne hζe_ne, hre_scaled] with N hMN hN hτN hdiff_ne hre_s
  have hMN1 : 1 ≤ M N := Nat.one_le_of_lt (by exact_mod_cast hMN)
  have hM0 : (M N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzN : -(1 + (τ N)⁻¹) < (ζ / ((τ N : ℂ) * (M N : ℂ))).re := by
    linarith [inv_pos.mpr hτN]
  have hs_ne : detachmentLaplace (τ N) N (ζ / ((τ N : ℂ) * (M N : ℂ))) ≠ 1 := by
    intro h1
    apply hdiff_ne
    rw [h1, sub_self, mul_zero]
  have hcancel : ∀ x y w' : ℂ, (M N : ℂ)⁻¹ * x * ((M N : ℂ) * y) * w' = x * y * w' :=
    fun x y w' ↦ by linear_combination (x * y * w') * inv_mul_cancel₀ hM0
  dsimp only
  rw [multiTrialResponseLaplace_eq hτN hN hMN1 hzN hs_ne]
  dsimp only [τ]
  rw [mul_inv, hcancel]

/-- Removable-singularity limit of `\hat{Ψ}_{M_N}(ζ / (τ_N * M_N))` at `ζ = -exp ξ`: under `M_N
→ ∞`, `log (M_N) / N → b > 0`, and
`τ_N = τ_c * (1 + ξ * (1 + τ_c) / N)`, `\hat{Ψ}_{M_N}(-exp ξ / (τ_N * M_N))` converges to
`exp ξ / (1 - exp (-exp ξ))`. -/
theorem tendsto_multiTrialResponseLaplace_scaled_at_neg_exp {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (ξ : ℝ) :
    Tendsto (fun N : ℕ ↦
      let τ := criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
      multiTrialResponseLaplace τ N (M N) (-(Real.exp ξ : ℂ) / ((τ : ℂ) * (M N : ℂ))))
      atTop
      (𝓝 ((Real.exp ξ : ℂ) / (1 - Complex.exp (-(Real.exp ξ : ℂ))))) := by
  let τ : ℕ → ℝ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
  let ζ : ℂ := -(Real.exp ξ : ℂ)
  obtain ⟨hτ_pos, hwN, hs_diff, -⟩ := tendsto_scaled_detachmentLaplace_helpers hM hb hlog ξ ζ
  obtain ⟨_, _, _, hs0_pow⟩ := tendsto_scaled_detachmentLaplace_helpers hM hb hlog ξ 0
  have h1s0_ne : 1 - Complex.exp (-(Real.exp ξ : ℂ)) ≠ 0 := one_sub_exp_neg_exp_ne_zero ξ
  have hden0 : Tendsto (fun N : ℕ ↦ 1 - detachmentLaplace (τ N) N 0 ^ M N)
      atTop (𝓝 (1 - Complex.exp (-(Real.exp ξ : ℂ)))) := by
    simpa [zero_div, zero_add] using (tendsto_const_nhds (x := (1 : ℂ))).sub hs0_pow
  have hpow_sum_norm : ∀ (w : ℂ) (j : ℕ), ‖w ^ j - 1‖ ≤ (1 + ‖w - 1‖) ^ j - 1 := by
    intro w j
    induction j with
    | zero => simp
    | succ j ih =>
      have hdecomp : w ^ (j + 1) - 1 = (w - 1) * (w ^ j - 1) + (w ^ j - 1) + (w - 1) := by ring
      rw [hdecomp]
      calc ‖(w - 1) * (w ^ j - 1) + (w ^ j - 1) + (w - 1)‖
          ≤ ‖(w - 1) * (w ^ j - 1) + (w ^ j - 1)‖ + ‖w - 1‖ := norm_add_le _ _
        _ ≤ ‖(w - 1) * (w ^ j - 1)‖ + ‖w ^ j - 1‖ + ‖w - 1‖ := by
            linarith [norm_add_le ((w - 1) * (w ^ j - 1)) (w ^ j - 1)]
        _ = ‖w - 1‖ * ‖w ^ j - 1‖ + ‖w ^ j - 1‖ + ‖w - 1‖ := by rw [norm_mul]
        _ ≤ ‖w - 1‖ * ((1 + ‖w - 1‖) ^ j - 1) + ((1 + ‖w - 1‖) ^ j - 1) + ‖w - 1‖ := by gcongr
        _ = (1 + ‖w - 1‖) ^ (j + 1) - 1 := by rw [pow_succ']; ring
  have hdiff0 : Tendsto (fun N : ℕ ↦
      (M N : ℝ) * ‖detachmentLaplace (τ N) N (ζ / ((τ N : ℂ) * (M N : ℂ))) - 1‖)
      atTop (𝓝 0) := by
    have hnorm := hs_diff.norm
    rw [neg_add_cancel, norm_zero] at hnorm
    refine hnorm.congr fun N ↦ ?_
    rw [norm_mul, Complex.norm_natCast, norm_sub_rev]
  have havg : Tendsto (fun N : ℕ ↦ ((M N : ℂ))⁻¹ *
      ∑ j ∈ Finset.range (M N), detachmentLaplace (τ N) N (ζ / ((τ N : ℂ) * (M N : ℂ))) ^ j)
      atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd : Tendsto (fun N : ℕ ↦ Real.exp ((M N : ℝ) *
        ‖detachmentLaplace (τ N) N (ζ / ((τ N : ℂ) * (M N : ℂ))) - 1‖) - 1)
        atTop (𝓝 0) := by
      simpa using (Real.continuous_exp.continuousAt.tendsto.comp hdiff0).sub_const 1
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd
    filter_upwards [hM.eventually_gt_atTop 0] with N hMN
    have hMpos : (0 : ℝ) < M N := by exact_mod_cast hMN
    have hM0 : (M N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMpos.ne'
    let sN : ℂ := detachmentLaplace (τ N) N (ζ / ((τ N : ℂ) * (M N : ℂ)))
    have hsub : ((M N : ℂ))⁻¹ * ∑ j ∈ Finset.range (M N), sN ^ j - 1 =
        ((M N : ℂ))⁻¹ * ∑ j ∈ Finset.range (M N), (sN ^ j - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        mul_sub, inv_mul_cancel₀ hM0]
    rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
    calc (M N : ℝ)⁻¹ * ‖∑ j ∈ Finset.range (M N), (sN ^ j - 1)‖
        ≤ (M N : ℝ)⁻¹ * ∑ j ∈ Finset.range (M N), ‖sN ^ j - 1‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (M N : ℝ)⁻¹ * ∑ _j ∈ Finset.range (M N), (Real.exp ((M N : ℝ) * ‖sN - 1‖) - 1) := by
          gcongr with j hj
          have hj_le : j ≤ M N := (Finset.mem_range.mp hj).le
          have h1d : 1 + ‖sN - 1‖ ≤ Real.exp ‖sN - 1‖ := by
            linarith [Real.add_one_le_exp ‖sN - 1‖]
          calc ‖sN ^ j - 1‖ ≤ (1 + ‖sN - 1‖) ^ j - 1 := hpow_sum_norm sN j
            _ ≤ (1 + ‖sN - 1‖) ^ M N - 1 := by
                gcongr; exact le_add_of_nonneg_right (norm_nonneg _)
            _ ≤ (Real.exp ‖sN - 1‖) ^ M N - 1 := by gcongr
            _ = Real.exp ((M N : ℝ) * ‖sN - 1‖) - 1 := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((M N : ℝ) * ‖sN - 1‖) - 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hMpos.ne']
  have hlim : Tendsto (fun N : ℕ ↦
      (((M N : ℂ))⁻¹ * ∑ j ∈ Finset.range (M N),
        detachmentLaplace (τ N) N (ζ / ((τ N : ℂ) * (M N : ℂ))) ^ j) *
      ((M N : ℂ) * (1 + ζ / ((τ N : ℂ) * (M N : ℂ)) + (((τ N)⁻¹ : ℝ) : ℂ))⁻¹ ^ N) /
      (1 - detachmentLaplace (τ N) N 0 ^ M N))
      atTop (𝓝 (1 * (Real.exp ξ : ℂ) / (1 - Complex.exp (-(Real.exp ξ : ℂ))))) :=
    (havg.mul hwN).div hden0 h1s0_ne
  rw [one_mul] at hlim
  have hre_scaled : ∀ᶠ N : ℕ in atTop, -(1 / 2 : ℝ) < (ζ / ((τ N : ℂ) * (M N : ℂ))).re := by
    have hτc := tendsto_criticalTime_exp hM hb hlog
    have hinvN : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hτ_lim : Tendsto τ atTop (𝓝 (Real.exp b - 1)⁻¹) := by
      have hfac : Tendsto (fun N : ℕ ↦ 1 + ξ * (1 + criticalTime (M N) N) / N) atTop (𝓝 1) := by
        have h0 : Tendsto (fun N : ℕ ↦ ξ * (1 + criticalTime (M N) N) * (N : ℝ)⁻¹)
            atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds.add hτc).const_mul ξ).mul hinvN
        simpa [div_eq_mul_inv] using tendsto_const_nhds.add h0
      simpa [τ] using hτc.mul hfac
    have hτC : Tendsto (fun N : ℕ ↦ (τ N : ℂ)) atTop (𝓝 (((Real.exp b - 1)⁻¹ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hτ_lim
    have hτc_inf_pos : (((Real.exp b - 1)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hb))).ne'
    have hinvM : Tendsto (fun N : ℕ ↦ ((M N : ℂ))⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hM)
    have hz_lim : Tendsto (fun N : ℕ ↦ ζ / ((τ N : ℂ) * (M N : ℂ))) atTop (𝓝 0) := by
      have hprod := ((hτC.inv₀ hτc_inf_pos).mul hinvM).const_mul ζ
      rw [mul_zero, mul_zero] at hprod
      refine hprod.congr fun N ↦ ?_
      rw [div_eq_mul_inv, mul_inv]
    exact (Complex.continuous_re.continuousAt.tendsto.comp hz_lim).eventually
      (Ioi_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0))
  refine hlim.congr' ?_
  filter_upwards [hM.eventually_gt_atTop 1, eventually_gt_atTop 0, hτ_pos, hre_scaled] with
      N hMN hN hτN hre_s
  have hMN1 : 1 ≤ M N := Nat.one_le_of_lt (by exact_mod_cast hMN)
  have hM0 : (M N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzN : -(1 + (τ N)⁻¹) < (ζ / ((τ N : ℂ) * (M N : ℂ))).re := by
    linarith [inv_pos.mpr hτN]
  dsimp only
  rw [multiTrialResponseLaplace_eq_sum_geom hτN hN hMN1 hzN]
  dsimp only [τ, ζ]
  have hcancel : ∀ x y : ℂ, ((M N : ℂ)⁻¹ * x) * ((M N : ℂ) * y) = x * y := fun x y ↦ by
    linear_combination (x * y) * inv_mul_cancel₀ hM0
  rw [hcancel]

/-- Literal counterexample at `ζ = -exp ξ` for `\label{lem:scaled time}` (`main.tex` line 1310):
for `M_N = 2 ^ N`, `b = log 2`, and `ξ = 0`, at `ζ = -1 = -exp 0` the scaled Laplace transforms
converge to `(1 - exp (-1))⁻¹ ≠ 0`, whereas the literal right-hand side evaluates to `0` by
division by `ζ + exp ξ = 0`. -/
theorem scaled_responseLaplace_literal_erratum :
    Tendsto (fun N : ℕ ↦ ((2 ^ N : ℕ) : ℝ)) atTop atTop ∧
    (0 : ℝ) < Real.log 2 ∧
    Tendsto (fun N : ℕ ↦ Real.log ((2 ^ N : ℕ) : ℝ) / N) atTop (𝓝 (Real.log 2)) ∧
    Tendsto (fun N : ℕ ↦
      let τ := criticalTime (2 ^ N) N * (1 + (0 : ℝ) * (1 + criticalTime (2 ^ N) N) / N)
      multiTrialResponseLaplace τ N (2 ^ N)
        (-((Real.exp 0 : ℝ) : ℂ) / ((τ : ℂ) * ((2 ^ N : ℕ) : ℂ))))
      atTop (𝓝 ((1 : ℂ) / (1 - Complex.exp (-1)))) ∧
    ((1 : ℂ) / (1 - Complex.exp (-1))) ≠
      ((1 - Complex.exp (-(-1 : ℂ)) * Complex.exp (-(Real.exp 0 : ℂ))) /
        (1 - Complex.exp (-(Real.exp 0 : ℂ))) *
        ((Real.exp 0 : ℂ) / (-1 + (Real.exp 0 : ℂ)))) := by
  have hM : Tendsto (fun N : ℕ ↦ ((2 ^ N : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hb : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Tendsto (fun N : ℕ ↦ Real.log ((2 ^ N : ℕ) : ℝ) / N) atTop (𝓝 (Real.log 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    field_simp [hN']
  have hlim : Tendsto (fun N : ℕ ↦
      let τ := criticalTime (2 ^ N) N * (1 + (0 : ℝ) * (1 + criticalTime (2 ^ N) N) / N)
      multiTrialResponseLaplace τ N (2 ^ N)
        (-((Real.exp 0 : ℝ) : ℂ) / ((τ : ℂ) * ((2 ^ N : ℕ) : ℂ))))
      atTop (𝓝 ((1 : ℂ) / (1 - Complex.exp (-1)))) := by
    simpa only [Real.exp_zero, Complex.ofReal_one] using
      tendsto_multiTrialResponseLaplace_scaled_at_neg_exp hM hb hlog 0
  refine ⟨hM, hb, hlog, hlim, ?_⟩
  have hrhs : ((1 - Complex.exp (-(-1 : ℂ)) * Complex.exp (-(Real.exp 0 : ℂ))) /
      (1 - Complex.exp (-(Real.exp 0 : ℂ))) *
      ((Real.exp 0 : ℂ) / (-1 + (Real.exp 0 : ℂ))) : ℂ) = 0 := by
    simp [Real.exp_zero]
  rw [hrhs]
  exact div_ne_zero one_ne_zero (by simpa using one_sub_exp_neg_exp_ne_zero 0)

/-! ### Section 4: Rescaled convergence to uniform and exponential laws -/

private lemma tendsto_charFun_scaled_multiTrial {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (ξ c u : ℝ) :
    let τ : ℕ → ℝ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    Tendsto (fun N : ℕ ↦
      if h : 0 < τ N ∧ 1 ≤ N ∧ 1 ≤ M N then
        charFun (((multiTrialResponseTimeProbMeasure (τ N) N (M N) h.1 h.2.1 h.2.2).map
          (fun t ↦ (c / (τ N * (M N : ℝ))) * t) : ProbabilityMeasure ℝ) : Measure ℝ) u
      else 1)
      atTop
      (𝓝 ((1 - Complex.exp (Complex.I * ((u * c : ℝ) : ℂ)) * Complex.exp (-(Real.exp ξ : ℂ))) /
        (1 - Complex.exp (-(Real.exp ξ : ℂ))) *
        ((Real.exp ξ : ℂ) / (-(Complex.I * ((u * c : ℝ) : ℂ)) + (Real.exp ξ : ℂ))))) := by
  let τ : ℕ → ℝ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
  let ζ : ℂ := -(Complex.I * ((u * c : ℝ) : ℂ))
  have hζ : ζ ≠ -(Real.exp ξ : ℂ) := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [ζ, Complex.neg_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, neg_zero, Complex.ofReal_re] at hre
    linarith [Real.exp_pos ξ]
  have hlap := tendsto_multiTrialResponseLaplace_scaled hM hb hlog ξ hζ
  obtain ⟨hτ_pos, -, -, -⟩ := tendsto_scaled_detachmentLaplace_helpers hM hb hlog ξ ζ
  have hlim_eq : Complex.exp (-ζ) = Complex.exp (Complex.I * ((u * c : ℝ) : ℂ)) := by simp [ζ]
  have hlap' : Tendsto (fun N : ℕ ↦
      multiTrialResponseLaplace (τ N) N (M N) (ζ / ((τ N : ℂ) * (M N : ℂ))))
      atTop
      (𝓝 ((1 - Complex.exp (Complex.I * ((u * c : ℝ) : ℂ)) * Complex.exp (-(Real.exp ξ : ℂ))) /
        (1 - Complex.exp (-(Real.exp ξ : ℂ))) *
        ((Real.exp ξ : ℂ) / (-(Complex.I * ((u * c : ℝ) : ℂ)) + (Real.exp ξ : ℂ))))) := by
    rwa [hlim_eq] at hlap
  refine hlap'.congr' ?_
  filter_upwards [hτ_pos, eventually_ge_atTop 1, hM.eventually_ge_atTop 1] with N hτN hN hMN
  have hMN1 : 1 ≤ M N := by exact_mod_cast hMN
  have hcond : 0 < τ N ∧ 1 ≤ N ∧ 1 ≤ M N := ⟨hτN, hN, hMN1⟩
  split_ifs with h
  · rw [ProbabilityMeasure.toMeasure_map, coe_multiTrialResponseTimeProbMeasure,
      charFun_apply_real, integral_map (by fun_prop) (by fun_prop), multiTrialResponseLaplace_def]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hτ0 : (τ N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτN.ne'
    have hM0 : (M N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [τ] at hτ0
    dsimp only [ζ, τ]
    apply congrArg Complex.exp
    push_cast; field_simp [hτ0, hM0]
  · exact absurd hcond h

private lemma map_dirac_zero_mul (c : ℝ) :
    ProbabilityMeasure.map
      (⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)
      (fun t ↦ c * t) = ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩ := by
  let d : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
  change ProbabilityMeasure.map d (fun t ↦ c * t) = d
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change (Measure.dirac (0 : ℝ)).map (fun t ↦ c * t) = Measure.dirac 0
  rw [Measure.map_dirac, mul_zero]

private lemma tendstoInDistribution_of_scaled_tendsto {P : ℕ → ProbabilityMeasure ℝ}
    {X : ℕ → ℝ → ℝ} {μ₀ : ProbabilityMeasure ℝ}
    (hX : ∀ N, AEMeasurable (X N) (P N : Measure ℝ))
    (hlim : Tendsto (fun N ↦ (P N).map (X N)) atTop (𝓝 μ₀)) :
    TendstoInDistribution X atTop id (fun N ↦ (P N : Measure ℝ)) (μ₀ : Measure ℝ) where
  forall_aemeasurable := hX
  aemeasurable_limit := measurable_id.aemeasurable
  tendsto := by
    have heq : (⟨(μ₀ : Measure ℝ).map id, inferInstance⟩ : ProbabilityMeasure ℝ) = μ₀ :=
      Subtype.ext Measure.map_id
    rw [heq]
    exact hlim.congr fun N ↦ Subtype.ext rfl

/-- Rescaled multi-trial response-time probability measure `(τ M)⁻¹ * T_M` for Regime 1
(`τ = O(1)`). -/
noncomputable def speedScaledProbMeasure (τ : ℝ) (N M : ℕ)
    (hτ : 0 < τ) (hN : 1 ≤ N) (hM : 1 ≤ M) : ProbabilityMeasure ℝ :=
  (multiTrialResponseTimeProbMeasure τ N M hτ hN hM).map (fun t ↦ (τ * (M : ℝ))⁻¹ * t)

/-- Limiting probability density `(exp ξ / (1 - exp (-exp ξ))) * exp (-exp ξ * t)` on `Ioc 0 1`
in the critical rescaling `T_M / (τ M)`. -/
noncomputable def speedLimitDensity (ξ t : ℝ) : ℝ :=
  if t ∈ Set.Ioc (0 : ℝ) 1 then
    Real.exp ξ / (1 - Real.exp (-Real.exp ξ)) * Real.exp (-(Real.exp ξ * t))
  else 0

/-- Definitional formula for `speedLimitDensity`. -/
theorem speedLimitDensity_def (ξ t : ℝ) :
    speedLimitDensity ξ t =
      if t ∈ Set.Ioc (0 : ℝ) 1 then
        Real.exp ξ / (1 - Real.exp (-Real.exp ξ)) * Real.exp (-(Real.exp ξ * t))
      else 0 := rfl

private lemma speedLimitDensity_eq_truncExp (ξ : ℝ) :
    speedLimitDensity ξ = truncExpDensity (Real.exp ξ) 1 := by
  ext t; simp [speedLimitDensity_def, truncExpDensity]

private lemma measurable_speedLimitDensity (ξ : ℝ) : Measurable (speedLimitDensity ξ) := by
  rw [speedLimitDensity_eq_truncExp]
  exact measurable_truncExpDensity (Real.exp ξ) 1

/-- On `Set.Ioc 0 1`, `speedLimitDensity ξ t` equals
`(exp ξ / (1 - exp (-exp ξ))) * exp (-exp ξ * t)`. -/
@[simp]
theorem speedLimitDensity_of_mem {ξ t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    speedLimitDensity ξ t =
      Real.exp ξ / (1 - Real.exp (-Real.exp ξ)) * Real.exp (-(Real.exp ξ * t)) := by
  simp [speedLimitDensity_def, ht]

/-- Outside `Set.Ioc 0 1`, `speedLimitDensity ξ t` vanishes. -/
@[simp]
theorem speedLimitDensity_of_notMem {ξ t : ℝ} (ht : t ∉ Set.Ioc (0 : ℝ) 1) :
    speedLimitDensity ξ t = 0 := by
  simp [speedLimitDensity_def, ht]

/-- Limiting probability measure on `ℝ` for `T_M / (τ M)` at fixed `ξ ∈ ℝ`. -/
noncomputable def speedLimitMeasure (ξ : ℝ) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (speedLimitDensity ξ t)

/-- Definitional formula for `speedLimitMeasure`. -/
theorem speedLimitMeasure_def (ξ : ℝ) :
    speedLimitMeasure ξ = volume.withDensity fun t ↦ ENNReal.ofReal (speedLimitDensity ξ t) := rfl

/-- `speedLimitMeasure ξ` is a probability measure for every `ξ : ℝ`. -/
instance isProbabilityMeasure_speedLimitMeasure (ξ : ℝ) :
    IsProbabilityMeasure (speedLimitMeasure ξ) := by
  rw [speedLimitMeasure_def, speedLimitDensity_eq_truncExp]
  exact isProbabilityMeasure_withDensity_truncExp (Real.exp_pos ξ) zero_lt_one

/-- `speedLimitMeasure ξ` packaged as a `ProbabilityMeasure ℝ`. -/
noncomputable def speedLimitProbMeasure (ξ : ℝ) : ProbabilityMeasure ℝ :=
  ⟨speedLimitMeasure ξ, isProbabilityMeasure_speedLimitMeasure ξ⟩

/-- Weak convergence of `speedScaledProbMeasure` to `speedLimitProbMeasure ξ` as `N → ∞`
with `M_N → ∞`, `log (M_N) / N → b > 0`, and `τ_N = τ_c * (1 + ξ * (1 + τ_c) / N)`. -/
theorem tendsto_speedScaledProbMeasure {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (ξ : ℝ) :
    Tendsto (fun N : ℕ ↦
      let τ := criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
      if h : 0 < τ ∧ 1 ≤ N ∧ 1 ≤ M N then
        speedScaledProbMeasure τ N (M N) h.1 h.2.1 h.2.2
      else ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩)
      atTop (𝓝 (speedLimitProbMeasure ξ)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro u
  have hcf := tendsto_charFun_scaled_multiTrial hM hb hlog ξ 1 u
  have hlim_cf : charFun (speedLimitProbMeasure ξ : Measure ℝ) u =
      (1 - Complex.exp (Complex.I * ((u * 1 : ℝ) : ℂ)) * Complex.exp (-(Real.exp ξ : ℂ))) /
        (1 - Complex.exp (-(Real.exp ξ : ℂ))) *
        ((Real.exp ξ : ℂ) / (-(Complex.I * ((u * 1 : ℝ) : ℂ)) + (Real.exp ξ : ℂ))) := by
    rw [speedLimitProbMeasure, ProbabilityMeasure.coe_mk, speedLimitMeasure_def,
      speedLimitDensity_eq_truncExp,
      charFun_withDensity_truncExp (Real.exp_pos ξ) zero_lt_one u]
    have hden1 : 1 - Complex.exp (-(Real.exp ξ : ℂ)) ≠ 0 := one_sub_exp_neg_exp_ne_zero ξ
    have hden2 : Complex.I * (u : ℂ) - (Real.exp ξ : ℂ) ≠ 0 := by
      have hne : (Real.exp ξ : ℂ) - Complex.I * (u : ℂ) ≠ 0 :=
        complex_ne_zero_of_re_pos (by
          simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]
          linarith [Real.exp_pos ξ])
      intro h0; exact hne (by linear_combination -h0)
    have hden2' : -(Complex.I * (u : ℂ)) + (Real.exp ξ : ℂ) ≠ 0 := fun h0 ↦
      hden2 (by linear_combination -h0)
    have hexp_eq : Complex.exp ((Complex.I * (u : ℂ) - (Real.exp ξ : ℂ)) * (1 : ℝ)) =
        Complex.exp (Complex.I * (u : ℂ)) * Complex.exp (-(Real.exp ξ : ℂ)) := by
      rw [Complex.ofReal_one, mul_one, sub_eq_add_neg, Complex.exp_add]
    rw [hexp_eq, Complex.ofReal_one, mul_one, mul_one]
    field_simp [hden1, hden2, hden2']; ring
  rw [← hlim_cf] at hcf
  refine hcf.congr fun N ↦ ?_
  dsimp only
  by_cases h : 0 < criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / ↑N) ∧
      1 ≤ N ∧ 1 ≤ M N
  · simp only [eq_true h, ↓reduceDIte, speedScaledProbMeasure, one_div]
  · simp only [eq_false h, ↓reduceDIte, ProbabilityMeasure.coe_mk, charFun_apply_real,
      integral_dirac, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]

/-- Distributional convergence (`TendstoInDistribution`) of the rescaled response time
`T_M / (τ_N * M_N)` to `speedLimitMeasure ξ` (`\label{thm:time}`, part 1). -/
theorem tendstoInDistribution_speedScaled {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (ξ : ℝ) :
    let τ : ℕ → ℝ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    let P : ℕ → ProbabilityMeasure ℝ := fun N ↦
      if h : 0 < τ N ∧ 1 ≤ N ∧ 1 ≤ M N then
        multiTrialResponseTimeProbMeasure (τ N) N (M N) h.1 h.2.1 h.2.2
      else ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
    TendstoInDistribution (fun N t ↦ (τ N * (M N : ℝ))⁻¹ * t) atTop id
      (fun N ↦ (P N : Measure ℝ)) (speedLimitMeasure ξ) := by
  intro τ P
  refine tendstoInDistribution_of_scaled_tendsto (X := fun N t ↦ (τ N * (M N : ℝ))⁻¹ * t)
    (μ₀ := speedLimitProbMeasure ξ) (fun N ↦ by fun_prop) ?_
  refine (tendsto_speedScaledProbMeasure hM hb hlog ξ).congr fun N ↦ ?_
  dsimp only [τ, P]
  by_cases h : 0 < criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / ↑N) ∧
      1 ≤ N ∧ 1 ≤ M N
  · simp only [eq_true h, ↓reduceDIte]; rfl
  · simp only [eq_false h, ↓reduceDIte]; exact (map_dirac_zero_mul _).symm

private lemma tendsto_exp_div_one_sub_exp_neg :
    Tendsto (fun ξ : ℝ ↦ Real.exp ξ / (1 - Real.exp (-Real.exp ξ))) atBot (𝓝 1) := by
  have hd : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 := by
    simpa using (hasDerivAt_neg_mul_exp 1 0).const_sub 1
  have hslope : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝[≠] 0) (𝓝 1) := by
    refine hd.tendsto_slope_zero.congr fun u ↦ ?_
    simp only [zero_add, neg_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul]; ring
  have hinv' : Tendsto (fun u : ℝ ↦ u / (1 - Real.exp (-u))) (𝓝[≠] 0) (𝓝 1) := by
    simpa [inv_div] using hslope.inv₀ one_ne_zero
  have hexp : Tendsto Real.exp atBot (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ Real.tendsto_exp_atBot
      (Eventually.of_forall fun ξ ↦ (Real.exp_pos ξ).ne')
  exact hinv'.comp hexp

/-- Weak convergence of `speedLimitProbMeasure ξ` to the standard uniform law on `(0, 1]` as
`ξ → -∞`. -/
theorem tendsto_speedLimitProbMeasure_uniform :
    Tendsto speedLimitProbMeasure atBot
      (𝓝 (TauCeti.Probability.uniformMeasure 0 1).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hint_lhs : ∀ ξ : ℝ, ∫ t : ℝ, f t ∂(speedLimitProbMeasure ξ : Measure ℝ) =
      ∫ t in Set.Ioc (0 : ℝ) 1, speedLimitDensity ξ t * f t := fun ξ ↦ by
    rw [speedLimitProbMeasure, ProbabilityMeasure.coe_mk, speedLimitMeasure_def,
      speedLimitDensity_eq_truncExp,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_truncExpDensity (Real.exp ξ) 1).aemeasurable
        (ae_of_all _ (truncExpDensity_nonneg (Real.exp_pos ξ) zero_lt_one))]
    have hcompl : ∀ t ∉ Set.Ioc (0 : ℝ) 1,
        truncExpDensity (Real.exp ξ) 1 t • f t = 0 := fun t ht ↦ by
      rw [← speedLimitDensity_eq_truncExp, speedLimitDensity_of_notMem ht, zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    simp_rw [← speedLimitDensity_eq_truncExp]; rfl
  have hint_rhs : ∫ t : ℝ,
      f t ∂((TauCeti.Probability.uniformMeasure 0 1).toProbabilityMeasure : Measure ℝ) =
      ∫ t in Set.Ioc (0 : ℝ) 1, f t := by
    rw [Measure.coe_toProbabilityMeasure, TauCeti.Probability.uniformMeasure_eq_smul,
      sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  simp_rw [hint_lhs, hint_rhs]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Real.exp 1 * ‖f‖)
    (Eventually.of_forall fun ξ ↦
      ((measurable_speedLimitDensity ξ).mul f.continuous.measurable).aestronglyMeasurable)
    ?_ (integrableOn_const (hs := by rw [Real.volume_Ioc]; simp)) ?_
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [speedLimitDensity_of_mem ht, Real.norm_eq_abs, abs_mul]
    have hpos : 0 < Real.exp ξ := Real.exp_pos ξ
    have hle1 : Real.exp ξ ≤ 1 := Real.exp_le_one_iff.mpr hξ
    have hden_lb : Real.exp ξ * Real.exp (-Real.exp ξ) ≤ 1 - Real.exp (-Real.exp ξ) := by
      have h1 := Real.add_one_le_exp (Real.exp ξ)
      have hmul := mul_le_mul_of_nonneg_right (by linarith : Real.exp ξ ≤ Real.exp (Real.exp ξ) - 1)
        (Real.exp_pos (-Real.exp ξ)).le
      simpa [sub_mul, ← Real.exp_add] using hmul
    have hfrac : Real.exp ξ / (1 - Real.exp (-Real.exp ξ)) ≤ Real.exp 1 := by
      rw [div_le_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)))]
      calc Real.exp ξ = Real.exp 1 * (Real.exp ξ * Real.exp (-1)) := by
            rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ Real.exp 1 * (Real.exp ξ * Real.exp (-Real.exp ξ)) := by gcongr
        _ ≤ Real.exp 1 * (1 - Real.exp (-Real.exp ξ)) := by gcongr
    have hexp_t : Real.exp (-(Real.exp ξ * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hpos.le ht.1.le))
    have hfac_nn : 0 ≤ Real.exp ξ / (1 - Real.exp (-Real.exp ξ)) * Real.exp (-(Real.exp ξ * t)) :=
      mul_nonneg (div_nonneg hpos.le (sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (neg_lt_zero.mpr hpos))).le) (Real.exp_pos _).le
    rw [abs_of_nonneg hfac_nn]
    calc Real.exp ξ / (1 - Real.exp (-Real.exp ξ)) * Real.exp (-(Real.exp ξ * t)) * |f t|
        ≤ (Real.exp 1 * 1) * ‖f‖ := by gcongr; exact f.norm_coe_le_norm t
      _ = Real.exp 1 * ‖f‖ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hprod := (tendsto_exp_div_one_sub_exp_neg.mul (tendsto_exp_neg_exp_mul t)).mul_const (f t)
    rw [one_mul, one_mul] at hprod
    refine hprod.congr fun ξ ↦ ?_
    rw [speedLimitDensity_of_mem ht]

/-- Pointwise convergence of the limiting density `speedLimitDensity ξ t` to `1_{(0, 1]}(t)` as
`ξ → -∞` (`\label{thm:time}`, density limit for `ξ → -∞`). -/
theorem tendsto_speedLimitDensity_atBot :
    ∀ t : ℝ,
      Tendsto (fun ξ ↦ speedLimitDensity ξ t) atBot (𝓝 (Set.indicator (Set.Ioc 0 1) 1 t)) := by
  intro t
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
  · rw [Set.indicator_of_mem ht, Pi.one_apply]
    simpa [speedLimitDensity_of_mem ht] using
      tendsto_exp_div_one_sub_exp_neg.mul (tendsto_exp_neg_exp_mul t)
  · rw [Set.indicator_of_notMem ht]
    simp [speedLimitDensity_of_notMem ht]

/-- Rescaled multi-trial response-time probability measure `(exp ξ / (τ M)) * T_M` for Regime 2
(`ξ → +∞`). -/
noncomputable def speedExpScaledProbMeasure (τ : ℝ) (N M : ℕ) (ξ : ℝ)
    (hτ : 0 < τ) (hN : 1 ≤ N) (hM : 1 ≤ M) : ProbabilityMeasure ℝ :=
  (multiTrialResponseTimeProbMeasure τ N M hτ hN hM).map
    (fun t ↦ (Real.exp ξ / (τ * (M : ℝ))) * t)

/-- Limiting probability density `(1 - exp (-exp ξ))⁻¹ * exp (-t)` on `0 < t ∧ t ≤ exp ξ`
in the rescaling `exp ξ * T_M / (τ M)`. -/
noncomputable def speedExpLimitDensity (ξ t : ℝ) : ℝ :=
  if t ∈ Set.Ioc (0 : ℝ) (Real.exp ξ) then
    (1 - Real.exp (-Real.exp ξ))⁻¹ * Real.exp (-t)
  else 0

/-- Definitional formula for `speedExpLimitDensity`. -/
theorem speedExpLimitDensity_def (ξ t : ℝ) :
    speedExpLimitDensity ξ t =
      if t ∈ Set.Ioc (0 : ℝ) (Real.exp ξ) then
        (1 - Real.exp (-Real.exp ξ))⁻¹ * Real.exp (-t)
      else 0 := rfl

private lemma speedExpLimitDensity_eq_truncExp (ξ : ℝ) :
    speedExpLimitDensity ξ = truncExpDensity 1 (Real.exp ξ) := by
  ext t; simp [speedExpLimitDensity_def, truncExpDensity, one_div]

private lemma measurable_speedExpLimitDensity (ξ : ℝ) : Measurable (speedExpLimitDensity ξ) := by
  rw [speedExpLimitDensity_eq_truncExp]
  exact measurable_truncExpDensity 1 (Real.exp ξ)

/-- On `0 < t ∧ t ≤ exp ξ`, `speedExpLimitDensity ξ t` equals
`(1 - exp (-exp ξ))⁻¹ * exp (-t)`. -/
@[simp]
theorem speedExpLimitDensity_of_mem {ξ t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) (Real.exp ξ)) :
    speedExpLimitDensity ξ t = (1 - Real.exp (-Real.exp ξ))⁻¹ * Real.exp (-t) := by
  simp [speedExpLimitDensity_def, ht]

/-- Outside `Set.Ioc 0 (exp ξ)`, `speedExpLimitDensity ξ t` vanishes. -/
@[simp]
theorem speedExpLimitDensity_of_notMem {ξ t : ℝ} (ht : t ∉ Set.Ioc (0 : ℝ) (Real.exp ξ)) :
    speedExpLimitDensity ξ t = 0 := by
  simp [speedExpLimitDensity_def, ht]

/-- On `(-∞, 0]`, `speedExpLimitDensity ξ t` vanishes for every `ξ : ℝ`. -/
theorem speedExpLimitDensity_of_nonpos {ξ t : ℝ} (ht : t ≤ 0) :
    speedExpLimitDensity ξ t = 0 :=
  speedExpLimitDensity_of_notMem fun h ↦ ht.not_gt h.1

/-- Limiting probability measure on `ℝ` for `exp ξ * T_M / (τ M)` at fixed `ξ ∈ ℝ`. -/
noncomputable def speedExpLimitMeasure (ξ : ℝ) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (speedExpLimitDensity ξ t)

/-- Definitional formula for `speedExpLimitMeasure`. -/
theorem speedExpLimitMeasure_def (ξ : ℝ) :
    speedExpLimitMeasure ξ = volume.withDensity fun t ↦ ENNReal.ofReal (speedExpLimitDensity ξ t) :=
  rfl

/-- `speedExpLimitMeasure ξ` is a probability measure for every `ξ : ℝ`. -/
instance isProbabilityMeasure_speedExpLimitMeasure (ξ : ℝ) :
    IsProbabilityMeasure (speedExpLimitMeasure ξ) := by
  rw [speedExpLimitMeasure_def, speedExpLimitDensity_eq_truncExp]
  exact isProbabilityMeasure_withDensity_truncExp one_pos (Real.exp_pos ξ)

/-- `speedExpLimitMeasure ξ` packaged as a `ProbabilityMeasure ℝ`. -/
noncomputable def speedExpLimitProbMeasure (ξ : ℝ) : ProbabilityMeasure ℝ :=
  ⟨speedExpLimitMeasure ξ, isProbabilityMeasure_speedExpLimitMeasure ξ⟩

/-- Weak convergence of `speedExpScaledProbMeasure` to `speedExpLimitProbMeasure ξ` as `N → ∞`
with `M_N → ∞`, `log (M_N) / N → b > 0`, and `τ_N = τ_c * (1 + ξ * (1 + τ_c) / N)`. -/
theorem tendsto_speedExpScaledProbMeasure {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (ξ : ℝ) :
    Tendsto (fun N : ℕ ↦
      let τ := criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
      if h : 0 < τ ∧ 1 ≤ N ∧ 1 ≤ M N then
        speedExpScaledProbMeasure τ N (M N) ξ h.1 h.2.1 h.2.2
      else ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩)
      atTop (𝓝 (speedExpLimitProbMeasure ξ)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro u
  have hcf := tendsto_charFun_scaled_multiTrial hM hb hlog ξ (Real.exp ξ) u
  have hlim_cf : charFun (speedExpLimitProbMeasure ξ : Measure ℝ) u =
      (1 - Complex.exp (Complex.I * ((u * Real.exp ξ : ℝ) : ℂ)) *
        Complex.exp (-(Real.exp ξ : ℂ))) / (1 - Complex.exp (-(Real.exp ξ : ℂ))) *
        ((Real.exp ξ : ℂ) / (-(Complex.I * ((u * Real.exp ξ : ℝ) : ℂ)) + (Real.exp ξ : ℂ))) := by
    rw [speedExpLimitProbMeasure, ProbabilityMeasure.coe_mk, speedExpLimitMeasure_def,
      speedExpLimitDensity_eq_truncExp,
      charFun_withDensity_truncExp one_pos (Real.exp_pos ξ) u]
    have hexp_pos : (Real.exp ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos ξ).ne'
    have hden_eq : -(Complex.I * ((u * Real.exp ξ : ℝ) : ℂ)) + (Real.exp ξ : ℂ) =
        (Real.exp ξ : ℂ) * -(Complex.I * (u : ℂ) - 1) := by
      rw [Complex.ofReal_mul]; ring
    have hexp_eq : Complex.exp ((Complex.I * (u : ℂ) - 1) * (Real.exp ξ : ℂ)) =
        Complex.exp (Complex.I * ((u * Real.exp ξ : ℝ) : ℂ)) * Complex.exp (-(Real.exp ξ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; rw [Complex.ofReal_mul]; ring
    rw [Complex.ofReal_one, one_mul, hexp_eq, hden_eq, div_mul_cancel_left₀ hexp_pos, inv_neg]
    ring
  rw [← hlim_cf] at hcf
  refine hcf.congr fun N ↦ ?_
  dsimp only
  by_cases h : 0 < criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / ↑N) ∧
      1 ≤ N ∧ 1 ≤ M N
  · simp only [eq_true h, ↓reduceDIte, speedExpScaledProbMeasure]
  · simp only [eq_false h, ↓reduceDIte, ProbabilityMeasure.coe_mk, charFun_apply_real,
      integral_dirac, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]

/-- Distributional convergence (`TendstoInDistribution`) of the rescaled response time
`exp ξ * T_M / (τ_N * M_N)` to `speedExpLimitMeasure ξ` (`\label{thm:time}`, part 2). -/
theorem tendstoInDistribution_speedExpScaled {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (ξ : ℝ) :
    let τ : ℕ → ℝ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    let P : ℕ → ProbabilityMeasure ℝ := fun N ↦
      if h : 0 < τ N ∧ 1 ≤ N ∧ 1 ≤ M N then
        multiTrialResponseTimeProbMeasure (τ N) N (M N) h.1 h.2.1 h.2.2
      else ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
    TendstoInDistribution (fun N t ↦ (Real.exp ξ / (τ N * (M N : ℝ))) * t) atTop id
      (fun N ↦ (P N : Measure ℝ)) (speedExpLimitMeasure ξ) := by
  intro τ P
  refine tendstoInDistribution_of_scaled_tendsto
    (X := fun N t ↦ (Real.exp ξ / (τ N * (M N : ℝ))) * t)
    (μ₀ := speedExpLimitProbMeasure ξ) (fun N ↦ by fun_prop) ?_
  refine (tendsto_speedExpScaledProbMeasure hM hb hlog ξ).congr fun N ↦ ?_
  dsimp only [τ, P]
  by_cases h : 0 < criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / ↑N) ∧
      1 ≤ N ∧ 1 ≤ M N
  · simp only [eq_true h, ↓reduceDIte]; rfl
  · simp only [eq_false h, ↓reduceDIte]; exact (map_dirac_zero_mul _).symm

private lemma tendsto_inv_one_sub_exp_neg_exp :
    Tendsto (fun ξ : ℝ ↦ (1 - Real.exp (-Real.exp ξ))⁻¹) atTop (𝓝 1) := by
  have h0 : Tendsto (fun ξ : ℝ ↦ Real.exp (-Real.exp ξ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop)
  have h1 : Tendsto (fun ξ : ℝ ↦ 1 - Real.exp (-Real.exp ξ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h0
  simpa using h1.inv₀ one_ne_zero

/-- Weak convergence of `speedExpLimitProbMeasure ξ` to `expMeasure 1` as `ξ → +∞`. -/
theorem tendsto_speedExpLimitProbMeasure_exp :
    Tendsto speedExpLimitProbMeasure atTop
      (𝓝 (@Measure.toProbabilityMeasure ℝ _ (expMeasure 1)
        (isProbabilityMeasure_expMeasure one_pos))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hint_lhs : ∀ ξ : ℝ, ∫ t : ℝ, f t ∂(speedExpLimitProbMeasure ξ : Measure ℝ) =
      ∫ t : ℝ, speedExpLimitDensity ξ t * f t := fun ξ ↦ by
    rw [speedExpLimitProbMeasure, ProbabilityMeasure.coe_mk, speedExpLimitMeasure_def,
      speedExpLimitDensity_eq_truncExp,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_truncExpDensity 1 (Real.exp ξ)).aemeasurable
        (ae_of_all _ (truncExpDensity_nonneg one_pos (Real.exp_pos ξ)))]
    simp_rw [← speedExpLimitDensity_eq_truncExp]; rfl
  have hint_rhs : ∫ t : ℝ, f t ∂((@Measure.toProbabilityMeasure ℝ _ (expMeasure 1)
      (isProbabilityMeasure_expMeasure one_pos) : Measure ℝ)) =
      ∫ t : ℝ, exponentialPDFReal 1 t * f t := by
    rw [Measure.coe_toProbabilityMeasure, TauCeti.Probability.integral_expMeasure_eq one_pos]; rfl
  have hint_dom : Integrable (fun t : ℝ ↦ ((1 - Real.exp (-1))⁻¹ * ‖f‖) * exponentialPDFReal 1 t)
      volume := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have h1 := (TauCeti.Probability.integrable_expMeasure_iff one_pos).mp (integrable_const (1 : ℝ))
    exact (by simpa using h1 : Integrable (exponentialPDFReal 1) volume).const_mul _
  simp_rw [hint_lhs, hint_rhs]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ ↦ ((1 - Real.exp (-1))⁻¹ * ‖f‖) * exponentialPDFReal 1 t)
    (Eventually.of_forall fun ξ ↦
      ((measurable_speedExpLimitDensity ξ).mul f.continuous.measurable).aestronglyMeasurable)
    ?_ hint_dom ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ξ hξ
    filter_upwards with t
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) (Real.exp ξ)
    · rw [speedExpLimitDensity_of_mem ht, Real.norm_eq_abs, abs_mul]
      have hexp1 : 1 ≤ Real.exp ξ := Real.one_le_exp hξ
      have hpos1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      have hden_le : (1 - Real.exp (-Real.exp ξ))⁻¹ ≤ (1 - Real.exp (-1))⁻¹ := by gcongr
      have hden_nn : 0 ≤ (1 - Real.exp (-Real.exp ξ))⁻¹ :=
        inv_nonneg.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos ξ)))).le
      have hpdf : exponentialPDFReal 1 t = Real.exp (-t) := by
        rw [exponentialPDFReal, TauCeti.Probability.gammaPDFReal_of_nonneg ht.1.le]; simp
      rw [hpdf, abs_of_nonneg (mul_nonneg hden_nn (Real.exp_pos _).le)]
      calc (1 - Real.exp (-Real.exp ξ))⁻¹ * Real.exp (-t) * |f t|
          ≤ (1 - Real.exp (-1))⁻¹ * Real.exp (-t) * ‖f‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hden_le (Real.exp_pos _).le)
              (f.norm_coe_le_norm t) (abs_nonneg _)
              (mul_nonneg (inv_nonneg.mpr hpos1.le) (Real.exp_pos _).le)
        _ = ((1 - Real.exp (-1))⁻¹ * ‖f‖) * Real.exp (-t) := by ring
    · rw [speedExpLimitDensity_of_notMem ht, zero_mul, norm_zero]
      have h1 : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr h1) (norm_nonneg f))
        (exponentialPDFReal_nonneg one_pos t)
  · filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht0
    rcases lt_or_gt_of_ne ht0 with ht | ht
    · have hpdf0 : exponentialPDFReal 1 t = 0 := by
        rw [exponentialPDFReal, gammaPDFReal]; split_ifs <;> [linarith; rfl]
      simp only [speedExpLimitDensity_of_nonpos ht.le, zero_mul, hpdf0, tendsto_const_nhds]
    · have hpdf : exponentialPDFReal 1 t = Real.exp (-t) := by
        rw [exponentialPDFReal, TauCeti.Probability.gammaPDFReal_of_nonneg ht.le]; simp
      rw [hpdf]
      have hlim : Tendsto (fun ξ : ℝ ↦ (1 - Real.exp (-Real.exp ξ))⁻¹ * Real.exp (-t) * f t)
          atTop (𝓝 (Real.exp (-t) * f t)) := by
        simpa using (tendsto_inv_one_sub_exp_neg_exp.mul_const (Real.exp (-t))).mul_const (f t)
      refine hlim.congr' ?_
      filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop t] with ξ hξt
      rw [speedExpLimitDensity_of_mem ⟨ht, hξt⟩]

/-- Pointwise convergence of the limiting density `speedExpLimitDensity ξ t` to `exp (-t)` on
`(0, ∞)` as `ξ → +∞`, together with vanishing on `(-∞, 0]` (`\label{thm:time}`, density limit
for `ξ → +∞`). -/
theorem tendsto_speedExpLimitDensity_atTop :
    (∀ t ∈ Set.Ioi (0 : ℝ),
      Tendsto (fun ξ ↦ speedExpLimitDensity ξ t) atTop (𝓝 (Real.exp (-t)))) ∧
      (∀ ξ : ℝ, ∀ t ≤ 0, speedExpLimitDensity ξ t = 0) := by
  refine ⟨fun t ht ↦ ?_, fun _ _ ht ↦ speedExpLimitDensity_of_nonpos ht⟩
  have hlim : Tendsto (fun ξ : ℝ ↦ (1 - Real.exp (-Real.exp ξ))⁻¹ * Real.exp (-t))
      atTop (𝓝 (Real.exp (-t))) := by
    simpa using tendsto_inv_one_sub_exp_neg_exp.mul_const (Real.exp (-t))
  refine hlim.congr' ?_
  filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop t] with ξ hξt
  rw [speedExpLimitDensity_of_mem ⟨ht, hξt⟩]

end Papers.arxiv_2405_10580
