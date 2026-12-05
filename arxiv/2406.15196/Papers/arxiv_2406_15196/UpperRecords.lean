module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Kayid, "Stochastic comparisons of
   record values based on their relative aging", arXiv:2406.15196,
   https://arxiv.org/abs/2406.15196. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15196.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.GeneralizedPareto.Basic
import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf
import TauCeti.Probability.Distributions.GeneralizedPareto.PDF
import TauCeti.Probability.Hazard
import TauCeti.Probability.Independence.InfinitePi

/-!
# Relative Aging of Upper Record Values

This module formalizes the upper-record results of Mohamed Kayid, "Stochastic comparisons of
record values based on their relative aging" (arXiv:2406.15196), under standard Lean axioms:

1. **Upper-record hazard rate identity** (`hazardRate_upperRecordLaw`).
2. **Preservation under stochastic dominance**: `relHazardRateOrder_upperRecord_same`,
   `relHazardRateOrder_upperRecord_same_index`, `thm1` (`X_{U_m} ⪯_c Y_{U_n}` when `1 ≤ n ≤ m`,
   `X ⪰_st Y`, `X ⪯_c Y`), and the exponential/Erlang partial-sum application (`example1`,
   `map_sum_expMeasure_eq_upperRecordLaw`, `hazardRate_sum_expMeasure`, `example1_sum_expMeasure`).
3. **Relaxed preservation without stochastic dominance**: `thm2`, common-distribution
   specialization `rem1`, and the Lomax application `exa7` where `X ⋡_st Y`.
4. **Upper-record IFR inheritance and conditional tail-ratio analysis**:
   `isIFR_upperRecordLaw_of_relHazardRateOrder`, the finite-`δ` counterexample
   `errata_line604_counterexample`, and the `δ → 0⁺` repair `errata_line604_infinitesimal_repair`.

## Main declarations

* `Papers.arxiv_2406_15196.hazardRate_upperRecordLaw`: upper-record hazard rate identity.
* `Papers.arxiv_2406_15196.relHazardRateOrder_upperRecord_same`,
  `Papers.arxiv_2406_15196.relHazardRateOrder_upperRecord_same_index`,
  `Papers.arxiv_2406_15196.thm1`: preservation of relative hazard rate order under `X ⪰_st Y`.
* `Papers.arxiv_2406_15196.upperRecordLaw_expMeasure_eq_gammaMeasure`,
  `Papers.arxiv_2406_15196.map_sum_expMeasure_eq_upperRecordLaw`,
  `Papers.arxiv_2406_15196.map_sum_expMeasure_eq_map_nthRecordValue`,
  `Papers.arxiv_2406_15196.hazardRate_sum_expMeasure`,
  `Papers.arxiv_2406_15196.example1`, `Papers.arxiv_2406_15196.example1_gammaMeasure`,
  `Papers.arxiv_2406_15196.example1_sum_expMeasure`: Erlang/exponential convolution comparison.
* `Papers.arxiv_2406_15196.thm2`, `Papers.arxiv_2406_15196.rem1`: relaxed preservation theorem
  and common-distribution remark.
* `Papers.arxiv_2406_15196.lomaxXPDF`, `Papers.arxiv_2406_15196.lomaxYPDF`,
  `Papers.arxiv_2406_15196.lomaxXMeasure`, `Papers.arxiv_2406_15196.lomaxYMeasure`,
  `Papers.arxiv_2406_15196.exa7`: Lomax application of `thm2` with `X ⋡_st Y`.
* `Papers.arxiv_2406_15196.isIFR_upperRecordLaw_of_relHazardRateOrder`,
  `Papers.arxiv_2406_15196.errata_line604_counterexample`,
  `Papers.arxiv_2406_15196.errata_line604_infinitesimal_repair`: IFR inheritance and
  finite-`δ` versus infinitesimal conditional-probability ratio analysis.

## Source correspondence

Read against `a20243.tex`:
* `\label{hrur1}`, `\label{hrur2}`: `hazardRate_upperRecordLaw`.
* `\label{thm1}`: `relHazardRateOrder_upperRecord_same`,
  `relHazardRateOrder_upperRecord_same_index`, `thm1`.
* `\label{example1}`: `upperRecordLaw_expMeasure_eq_gammaMeasure`,
  `upperRecordPDF_expMeasure_eq_gammaPDFReal`, `example1`, `example1_gammaMeasure`.
* `\label{thm2}`, `\label{eq8}`: `thm2`; `\label{rem1}`: `rem1`.
* `\label{exa7}`: `lomaxXPDF`, `lomaxYPDF`, `lomaxXMeasure`, `lomaxYMeasure`, `exa7`,
  `hazardRate_upperRecordLaw_lomaxX`, `hazardRate_upperRecordLaw_lomaxY`.
* `\label{sec:5}`: `isIFR_upperRecordLaw_of_relHazardRateOrder`,
  `errata_line604_counterexample`, `errata_line604_infinitesimal_repair`.

## Formalization Notes

* Line 604: asserts `t ↦ P(X_{U_m} ≤ t + δ | X_{U_m} > t) /
  P(Y_{U_n} ≤ t + δ | Y_{U_n} > t)` is nondecreasing for small `δ > 0` when `X_{U_m} ⪯_c Y_{U_n}`.
  For `m = n = 1`, `lomaxOneMeasure` (`(1 + t)⁻¹`), and `lomaxTwoMeasure` (`(1 + t)⁻²`),
  `X_{U_1} ⪯_c Y_{U_1}` holds (`h_X / h_Y = 1 / 2`), yet for every `δ > 0` the ratio equals
  `(1 + t + δ) / (2 * (1 + t) + δ)` and strictly decreases for all `0 ≤ t₁ < t₂` (dropping
  from `(2 + δ) / (4 + δ)` at `t₁ = 1` to `(3 + δ) / (6 + δ)` at `t₂ = 2`;
  `errata_line604_counterexample`). The property holds as `δ → 0⁺`
  (`errata_line604_infinitesimal_repair`).
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2406_15196

/-! ### 1. Upper-Record Hazard Rate Identity -/

section HazardRateIdentity

private lemma continuous_cdf_of_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    Continuous (cdf μ) := by
  have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  exact Measure.continuous_cdf_of_noAtoms μ

private lemma survivalFun_pos_of_upperRecordLaw_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < survivalFun (upperRecordLaw μ m) t) : 0 < survivalFun μ t := by
  by_contra! hle
  rw [survivalFun_upperRecordLaw hcont hm t, le_antisymm hle (survivalFun_nonneg μ t), zero_mul]
    at ht
  exact lt_irrefl 0 ht

private lemma survivalFun_upperRecordLaw_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < survivalFun μ t) :
    0 < survivalFun (upperRecordLaw μ m) t := by
  rw [survivalFun_upperRecordLaw hcont hm t]
  exact mul_pos ht (Finset.sum_pos' (fun k _ ↦ div_nonneg (pow_nonneg
    (neg_nonneg.mpr (Real.log_nonpos ht.le (survivalFun_le_one μ t))) k) (Nat.cast_nonneg _))
    ⟨0, Finset.mem_range.mpr hm, by norm_num⟩)

private lemma survivalFun_upperRecordLaw_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (t : ℝ) :
    survivalFun (upperRecordLaw μ 1) t = survivalFun μ t := by
  rw [survivalFun_upperRecordLaw hcont le_rfl t]; simp

private lemma hazardRate_upperRecordLaw_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (f : ℝ → ℝ) (t : ℝ) :
    densityHazardRate (upperRecordLaw μ 1) (upperRecordPDF μ f 1) t =
      densityHazardRate μ f t := by
  rw [densityHazardRate_def, densityHazardRate_def, upperRecordPDF_def,
    survivalFun_upperRecordLaw_one hcont t]
  simp

private lemma upperRecordPDF_eq_zero_of_survivalFun_eq_one {μ : Measure ℝ} {f : ℝ → ℝ}
    {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (hS : survivalFun μ t = 1) :
    upperRecordPDF μ f m t = 0 := by
  rw [upperRecordPDF_def, hS, Real.log_one, neg_zero, zero_pow (by omega), zero_div, zero_mul]

private lemma hazardRate_upperRecordLaw_zero_of_Iio {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) (f : ℝ → ℝ) {m : ℕ} (hm : 2 ≤ m) [NullSingletonClass μ] :
    densityHazardRate (upperRecordLaw μ m) (upperRecordPDF μ f m) 0 = 0 := by
  rw [densityHazardRate_def, upperRecordPDF_eq_zero_of_survivalFun_eq_one hm
    (survivalFun_zero_eq_one_of_measure_Iio_eq_zero hμ0), zero_div]

private lemma relHazardRateOrder_upperRecord_one {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hcont_μ : Continuous (cdf μ)) (hcont_ν : Continuous (cdf ν))
    {f g : ℝ → ℝ} (hrel : relHazardRateOrder μ ν f g) :
    relHazardRateOrder (upperRecordLaw μ 1) (upperRecordLaw ν 1)
      (upperRecordPDF μ f 1) (upperRecordPDF ν g 1) := by
  rw [relHazardRateOrder_iff, relHazardRateLe_iff]
  intro s hs t ht hst
  dsimp only
  simp only [Set.mem_ofPred_eq, survivalFun_upperRecordLaw_one hcont_μ,
    hazardRate_upperRecordLaw_one hcont_ν] at hs ht
  rw [hazardRate_upperRecordLaw_one hcont_μ, hazardRate_upperRecordLaw_one hcont_ν,
    hazardRate_upperRecordLaw_one hcont_μ, hazardRate_upperRecordLaw_one hcont_ν]
  exact (relHazardRateLe_iff.mp (relHazardRateOrder_iff.mp hrel)) hs ht hst

/-- Hazard rate of the 1-based `m`-th upper record law (`1 ≤ m`) for an absolutely continuous
probability measure `μ` with density `f`, at any point `t` with `0 < survivalFun μ t < 1`. -/
theorem hazardRate_upperRecordLaw {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht0 : 0 < survivalFun μ t) (ht1 : survivalFun μ t < 1) :
    densityHazardRate (upperRecordLaw μ m) (upperRecordPDF μ f m) t =
      densityHazardRate μ f t / xi m (survivalFun μ t) := by
  have hlog : 0 < -Real.log (survivalFun μ t) := neg_pos.mpr (Real.log_neg ht0 ht1)
  have hpow : (-Real.log (survivalFun μ t)) ^ (m - 1) ≠ 0 := (pow_pos hlog _).ne'
  have hfac : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsum : ∑ k ∈ Finset.range m, (-Real.log (survivalFun μ t)) ^ k / (k.factorial : ℝ) ≠ 0 :=
    (Finset.sum_pos' (fun k _ ↦ div_nonneg (pow_nonneg hlog.le k) (Nat.cast_nonneg _))
      ⟨0, Finset.mem_range.mpr hm, by norm_num⟩).ne'
  rw [densityHazardRate_def, densityHazardRate_def, upperRecordPDF_def,
    survivalFun_upperRecordLaw (continuous_cdf_of_eq_withDensity hμ) hm t,
    xi_eq_div hm ⟨ht0, ht1⟩]
  field_simp [ht0.ne', hpow, hfac, hsum]

end HazardRateIdentity

/-! ### 2. Preservation of Relative Hazard Rate Order under Stochastic Dominance -/

section TheoremOne

private lemma integrableOn_densityHazardRate_Ioc_of_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {a b : ℝ} (hab : a ≤ b)
    (hS : ∀ t ∈ Set.Icc a b, 0 < survivalFun μ t) :
    IntegrableOn (densityHazardRate μ f) (Set.Ioc a b) := by
  have hfn : densityHazardRate μ f = fun t ↦ f t / (1 - cdf μ t) := by
    funext t; rw [densityHazardRate_def, survivalFun_def]
  rw [hfn]
  exact (TauCeti.Probability.intervalIntegrable_div_one_sub_cdf_of_eq_withDensity hμ hfm hnn
    a b (fun t ht ↦ survivalFun_pos_iff_cdf_lt_one.mp (hS t (Set.uIcc_of_le hab ▸ ht)))).1

/-- For `1 ≤ n ≤ m`, the `m`-th upper record ages faster in hazard rate than the `n`-th upper
record from the same continuous distribution (`X_{U_m} ⪯_c X_{U_n}`). -/
theorem relHazardRateOrder_upperRecord_same {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    relHazardRateOrder (upperRecordLaw μ m) (upperRecordLaw μ n)
      (upperRecordPDF μ f m) (upperRecordPDF μ f n) := by
  rw [relHazardRateOrder_iff]
  have hcont := continuous_cdf_of_eq_withDensity hμ
  have hm : 1 ≤ m := hn.trans hnm
  rcases hnm.eq_or_lt with rfl | hlt
  · exact relHazardRateLe_refl _ _
  · rw [relHazardRateLe_iff]
    intro s hs t ht hst
    dsimp only
    rcases (survivalFun_le_one μ s).eq_or_lt with hSs1 | hSs1
    · rcases hn.eq_or_lt with rfl | hn2
      · rw [densityHazardRate_def, upperRecordPDF_eq_zero_of_survivalFun_eq_one (by omega) hSs1,
          zero_div, zero_div]
        exact div_nonneg (densityHazardRate_nonneg (upperRecordPDF_nonneg (hf_nn t ht.1))) ht.2.2.le
      · have hr0 : densityHazardRate (upperRecordLaw μ n) (upperRecordPDF μ f n) s = 0 := by
          rw [densityHazardRate_def, upperRecordPDF_eq_zero_of_survivalFun_eq_one hn2 hSs1,
            zero_div]
        exact absurd (hr0 ▸ hs.2.2) (lt_irrefl 0)
    · have hSs0 : 0 < survivalFun μ s := survivalFun_pos_of_upperRecordLaw_pos hcont hm hs.2.1
      have hSt0 : 0 < survivalFun μ t := by
        by_contra! hle
        have hSun0 : survivalFun (upperRecordLaw μ n) t = 0 := by
          rw [survivalFun_upperRecordLaw hcont hn t,
            le_antisymm hle (survivalFun_nonneg μ t), zero_mul]
        exact absurd ((densityHazardRate_of_survivalFun_eq_zero hSun0) ▸ ht.2.2) (lt_irrefl 0)
      have hSt1 : survivalFun μ t < 1 := (antitone_survivalFun μ hst).trans_lt hSs1
      rw [hazardRate_upperRecordLaw hμ hm hSs0 hSs1, hazardRate_upperRecordLaw hμ hn hSs0 hSs1,
        hazardRate_upperRecordLaw hμ hm hSt0 hSt1, hazardRate_upperRecordLaw hμ hn hSt0 hSt1]
      have hxim_s := xi_pos hm ⟨hSs0, hSs1⟩; have hxin_s := xi_pos hn ⟨hSs0, hSs1⟩
      have hxim_t := xi_pos hm ⟨hSt0, hSt1⟩; have hxin_t := xi_pos hn ⟨hSt0, hSt1⟩
      have hrs : 0 < densityHazardRate μ f s := by
        have hs' := hs.2.2; rw [hazardRate_upperRecordLaw hμ hn hSs0 hSs1] at hs'
        exact pos_of_mul_pos_left hs' (inv_pos.mpr hxin_s).le
      have hrt : 0 < densityHazardRate μ f t := by
        have ht' := ht.2.2; rw [hazardRate_upperRecordLaw hμ hn hSt0 hSt1] at ht'
        exact pos_of_mul_pos_left ht' (inv_pos.mpr hxin_t).le
      rw [show (densityHazardRate μ f s / xi m (survivalFun μ s)) /
          (densityHazardRate μ f s / xi n (survivalFun μ s)) =
          xi n (survivalFun μ s) / xi m (survivalFun μ s) by
        field_simp [hrs.ne', hxim_s.ne', hxin_s.ne'],
        show (densityHazardRate μ f t / xi m (survivalFun μ t)) /
          (densityHazardRate μ f t / xi n (survivalFun μ t)) =
          xi n (survivalFun μ t) / xi m (survivalFun μ t) by
        field_simp [hrt.ne', hxim_t.ne', hxin_t.ne'],
        xi_div_xi_eq_recordRatioKernel hn hnm _ ⟨hSs0, hSs1⟩,
        xi_div_xi_eq_recordRatioKernel hn hnm _ ⟨hSt0, hSt1⟩]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact monotoneOn_recordRatioKernel hn hnm (neg_pos.mpr (Real.log_neg hSs0 hSs1))
        (neg_pos.mpr (Real.log_neg hSt0 hSt1))
        (neg_le_neg (Real.log_le_log hSt0 (antitone_survivalFun μ hst)))

/-- For `1 ≤ n`, if `X ⪰_st Y` and `X ⪯_c Y`, then `X_{U_n} ⪯_c Y_{U_n}`. -/
theorem relHazardRateOrder_upperRecord_same_index {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn_f : 0 ≤ᵐ[volume] f) (hμ0 : μ (Set.Iio 0) = 0)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x))
    (hgm : AEMeasurable g) (hnn_g : 0 ≤ᵐ[volume] g) (hν0 : ν (Set.Iio 0) = 0)
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) {n : ℕ} (hn : 1 ≤ n)
    (hSμ : ∀ t > 0, 0 < survivalFun μ t ∧ survivalFun μ t < 1)
    (hSν : ∀ t > 0, 0 < survivalFun ν t ∧ survivalFun ν t < 1)
    (hrν : ∀ t > 0, 0 < densityHazardRate ν g t)
    (hst : stochOrder ν μ) (hrel : relHazardRateOrder μ ν f g) :
    relHazardRateOrder (upperRecordLaw μ n) (upperRecordLaw ν n)
      (upperRecordPDF μ f n) (upperRecordPDF ν g n) := by
  have hcont_μ := continuous_cdf_of_eq_withDensity hμ
  have hcont_ν := continuous_cdf_of_eq_withDensity hν
  rcases hn.eq_or_lt with rfl | hn2
  · exact relHazardRateOrder_upperRecord_one hcont_μ hcont_ν hrel
  · have hν_noAtoms : NullSingletonClass ν := by rw [hν]; infer_instance
    let p : ℕ → ℝ → ℝ := fun i u ↦ (cumHazardFun μ u) ^ i / (i.factorial : ℝ)
    have hp_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < ∑ i ∈ Finset.range n, p i u := fun u _ ↦
      Finset.sum_pos' (fun i _ ↦ div_nonneg (pow_nonneg (cumHazardFun_nonneg μ u) i)
        (Nat.cast_nonneg _)) ⟨0, Finset.mem_range.mpr hn, by simp [p]⟩
    have hp_tp2 : ∀ ⦃i₁ i₂⦄, i₁ < n → i₂ < n → i₁ ≤ i₂ →
        ∀ ⦃u₁ u₂⦄, u₁ ∈ Set.Ioi (0 : ℝ) → u₂ ∈ Set.Ioi (0 : ℝ) → u₁ ≤ u₂ →
          p i₁ u₂ * p i₂ u₁ ≤ p i₁ u₁ * p i₂ u₂ := by
      intro i₁ i₂ _ _ hij u₁ u₂ hu₁ hu₂ hu
      have hpow := Convex.nat_pow_tp2 hij (cumHazardFun_nonneg μ u₁)
        (monotoneOn_cumHazardFun μ (hSμ u₁ hu₁).1 (hSμ u₂ hu₂).1 hu)
      have hfac : (0 : ℝ) < (i₁.factorial : ℝ) * (i₂.factorial : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
      dsimp only [p]
      rw [div_mul_div_comm, div_mul_div_comm, mul_comm (cumHazardFun μ u₂ ^ i₁)]
      exact div_le_div_of_nonneg_right hpow hfac.le
    have hxi_eq : ∀ u ∈ Set.Ioi (0 : ℝ),
        xi n (survivalFun ν u) / xi n (survivalFun μ u) =
          (∑ i ∈ Finset.range n, p i u *
            (cumHazardFun ν u / cumHazardFun μ u) ^ ((i : ℤ) - (n : ℤ) + 1)) /
          (∑ i ∈ Finset.range n, p i u) := by
      intro u hu
      have hΛμ_pos : 0 < cumHazardFun μ u := by
        rw [cumHazardFun_def]; exact neg_pos.mpr (Real.log_neg (hSμ u hu).1 (hSμ u hu).2)
      have hfac : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpow_ne : (cumHazardFun μ u) ^ (n - 1) ≠ 0 := (pow_pos hΛμ_pos _).ne'
      have hnum : ∑ i ∈ Finset.range n, p i u *
          (cumHazardFun ν u / cumHazardFun μ u) ^ ((i : ℤ) - (n : ℤ) + 1) =
          (cumHazardFun μ u) ^ (n - 1) * ∑ i ∈ Finset.range n,
            (cumHazardFun ν u) ^ ((i : ℤ) - (n : ℤ) + 1) / (i.factorial : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [p]
        rw [div_zpow, ← zpow_natCast (cumHazardFun μ u) i,
          ← zpow_natCast (cumHazardFun μ u) (n - 1)]
        have hdiv : (cumHazardFun μ u) ^ (i : ℤ) / (cumHazardFun μ u) ^ ((i : ℤ) - (n : ℤ) + 1) =
            (cumHazardFun μ u) ^ ((n - 1 : ℕ) : ℤ) := by
          rw [← zpow_sub₀ hΛμ_pos.ne',
            show (i : ℤ) - ((i : ℤ) - (n : ℤ) + 1) = ((n - 1 : ℕ) : ℤ) by omega]
        calc ((cumHazardFun μ u) ^ (i : ℤ) / (i.factorial : ℝ)) *
              ((cumHazardFun ν u) ^ ((i : ℤ) - (n : ℤ) + 1) /
                (cumHazardFun μ u) ^ ((i : ℤ) - (n : ℤ) + 1))
            = ((cumHazardFun μ u) ^ (i : ℤ) / (cumHazardFun μ u) ^ ((i : ℤ) - (n : ℤ) + 1)) *
                ((cumHazardFun ν u) ^ ((i : ℤ) - (n : ℤ) + 1) / (i.factorial : ℝ)) := by ring
          _ = (cumHazardFun μ u) ^ ((n - 1 : ℕ) : ℤ) *
                ((cumHazardFun ν u) ^ ((i : ℤ) - (n : ℤ) + 1) / (i.factorial : ℝ)) := by rw [hdiv]
      have hden : ∑ i ∈ Finset.range n, p i u = (cumHazardFun μ u) ^ (n - 1) *
          ∑ i ∈ Finset.range n,
            (cumHazardFun μ u) ^ ((i : ℤ) - (n : ℤ) + 1) / (i.factorial : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [p]
        rw [← zpow_natCast (cumHazardFun μ u) i, ← zpow_natCast (cumHazardFun μ u) (n - 1),
          mul_div_assoc', ← zpow_add₀ hΛμ_pos.ne',
          show ((n - 1 : ℕ) : ℤ) + ((i : ℤ) - (n : ℤ) + 1) = (i : ℤ) by omega]
      rw [hnum, hden, mul_div_mul_left _ _ hpow_ne, xi_def, xi_def, cumHazardFun_def,
        cumHazardFun_def, mul_div_mul_left _ _ hfac]
    have hxi_mono : MonotoneOn (fun u ↦ xi n (survivalFun ν u) / xi n (survivalFun μ u))
        (Set.Ioi 0) := by
      intro u₁ hu₁ u₂ hu₂ hu
      dsimp only
      have hΛ : ∀ {σ : Measure ℝ} {u : ℝ},
          0 < survivalFun σ u → survivalFun σ u < 1 → 0 < cumHazardFun σ u := fun h0 h1 ↦ by
        rw [cumHazardFun_def]; exact neg_pos.mpr (Real.log_neg h0 h1)
      have hΛμ₁ := hΛ (hSμ u₁ hu₁).1 (hSμ u₁ hu₁).2
      have hΛμ₂ := hΛ (hSμ u₂ hu₂).1 (hSμ u₂ hu₂).2
      have hΛν₂ := hΛ (hSν u₂ hu₂).1 (hSν u₂ hu₂).2
      have hratio_ge1 : 1 ≤ cumHazardFun ν u₂ / cumHazardFun μ u₂ := by
        rw [one_le_div hΛμ₂, cumHazardFun_def, cumHazardFun_def]
        exact neg_le_neg (Real.log_le_log (hSν u₂ hu₂).1
          ((stochOrderLe_iff.mp (stochOrder_def.mp hst)) u₂))
      let phi₂ : ℕ → ℝ := fun i ↦
        (cumHazardFun ν u₂ / cumHazardFun μ u₂) ^ ((i : ℤ) - (n : ℤ) + 1)
      have hstep1 := Convex.monotoneOn_sum_mul_div_of_tp2_monotone n p phi₂ (Set.Ioi 0)
        hp_pos hp_tp2 (fun _ _ _ _ hij ↦ zpow_le_zpow_right₀ hratio_ge1 (by omega)) hu₁ hu₂ hu
      have hanti := antitoneOn_cumHazardFun_div_of_relHazardRateLe hμ hfm hnn_f hμ0 hν hgm
        hnn_g hν0 (relHazardRateOrder_iff.mp hrel) hu₁ hu (hSμ u₂ hu₂).1 (hSν u₂ hu₂).1
        (fun _ hw ↦ hrν _ hw.1) hΛμ₁
      have hstep2 : (∑ i ∈ Finset.range n, p i u₁ *
          (cumHazardFun ν u₁ / cumHazardFun μ u₁) ^ ((i : ℤ) - (n : ℤ) + 1)) /
          (∑ i ∈ Finset.range n, p i u₁) ≤
          (∑ i ∈ Finset.range n, p i u₁ * phi₂ i) / (∑ i ∈ Finset.range n, p i u₁) := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left ?_ (div_nonneg (pow_nonneg (cumHazardFun_nonneg μ u₁) i)
            (Nat.cast_nonneg _))) (hp_pos u₁ hu₁).le
        have hi_lt : i < n := Finset.mem_range.mp hi
        have hpos_r : 0 < cumHazardFun ν u₂ / cumHazardFun μ u₂ := div_pos hΛν₂ hΛμ₂
        dsimp only [phi₂]
        rw [show (i : ℤ) - (n : ℤ) + 1 = -((n - 1 - i : ℕ) : ℤ) by omega,
          zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hpos_r _) (pow_le_pow_left₀ hpos_r.le hanti _)
      rw [hxi_eq u₁ hu₁, hxi_eq u₂ hu₂]
      exact hstep2.trans hstep1
    rw [relHazardRateOrder_iff, relHazardRateLe_iff]
    intro s hs t ht hst'
    dsimp only
    have hs_pos : 0 < s := lt_of_le_of_ne hs.1 fun h ↦ by
      subst h; have hs0 := hs.2.2
      rw [hazardRate_upperRecordLaw_zero_of_Iio hν0 g hn2] at hs0; exact lt_irrefl 0 hs0
    have ht_pos : 0 < t := hs_pos.trans_le hst'
    have hSμs := hSμ s hs_pos; have hSμt := hSμ t ht_pos
    have hSνs := hSν s hs_pos; have hSνt := hSν t ht_pos
    rw [hazardRate_upperRecordLaw hμ hn hSμs.1 hSμs.2,
      hazardRate_upperRecordLaw hν hn hSνs.1 hSνs.2,
      hazardRate_upperRecordLaw hμ hn hSμt.1 hSμt.2,
      hazardRate_upperRecordLaw hν hn hSνt.1 hSνt.2]
    have hxis_pos := xi_pos hn hSμs; have hxνs_pos := xi_pos hn hSνs
    have hxit_pos := xi_pos hn hSμt; have hxνt_pos := xi_pos hn hSνt
    have hrs_ν := hrν s hs_pos; have hrt_ν := hrν t ht_pos
    rw [show (densityHazardRate μ f s / xi n (survivalFun μ s)) /
        (densityHazardRate ν g s / xi n (survivalFun ν s)) =
        (densityHazardRate μ f s / densityHazardRate ν g s) *
          (xi n (survivalFun ν s) / xi n (survivalFun μ s)) by
        field_simp [hxis_pos.ne', hxνs_pos.ne', hrs_ν.ne'],
      show (densityHazardRate μ f t / xi n (survivalFun μ t)) /
        (densityHazardRate ν g t / xi n (survivalFun ν t)) =
        (densityHazardRate μ f t / densityHazardRate ν g t) *
          (xi n (survivalFun ν t) / xi n (survivalFun μ t)) by
        field_simp [hxit_pos.ne', hxνt_pos.ne', hrt_ν.ne']]
    have hq_le := (relHazardRateLe_iff.mp (relHazardRateOrder_iff.mp hrel))
      ⟨hs_pos.le, hSμs.1, hrs_ν⟩ ⟨ht_pos.le, hSμt.1, hrt_ν⟩ hst'
    exact mul_le_mul hq_le (hxi_mono hs_pos ht_pos hst')
      (div_nonneg hxνs_pos.le hxis_pos.le)
      ((div_nonneg (densityHazardRate_nonneg (hf_nn s hs_pos.le)) hrs_ν.le).trans hq_le)

/-- Preservation of relative hazard rate order under stochastic dominance: if `1 ≤ n ≤ m`,
`X ⪰_st Y`, and `X ⪯_c Y`, then `X_{U_m} ⪯_c Y_{U_n}`. -/
theorem thm1 {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn_f : 0 ≤ᵐ[volume] f) (hμ0 : μ (Set.Iio 0) = 0)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x))
    (hgm : AEMeasurable g) (hnn_g : 0 ≤ᵐ[volume] g) (hν0 : ν (Set.Iio 0) = 0)
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hSμ : ∀ t > 0, 0 < survivalFun μ t ∧ survivalFun μ t < 1)
    (hSν : ∀ t > 0, 0 < survivalFun ν t ∧ survivalFun ν t < 1)
    (hrμ : ∀ t > 0, 0 < densityHazardRate μ f t)
    (hrν : ∀ t > 0, 0 < densityHazardRate ν g t)
    (hst : stochOrder ν μ) (hrel : relHazardRateOrder μ ν f g) :
    relHazardRateOrder (upperRecordLaw μ m) (upperRecordLaw ν n)
      (upperRecordPDF μ f m) (upperRecordPDF ν g n) := by
  have h1 := relHazardRateOrder_upperRecord_same hμ hf_nn hn hnm
  have h2 := relHazardRateOrder_upperRecord_same_index hμ hfm hnn_f hμ0 hν hgm hnn_g hν0
    hf_nn hn hSμ hSν hrν hst hrel
  have hcont_μ := continuous_cdf_of_eq_withDensity hμ
  have hm : 1 ≤ m := hn.trans hnm
  rcases hnm.eq_or_lt with rfl | hlt
  · exact h2
  · rcases hn.eq_or_lt with rfl | hn2
    · rw [relHazardRateOrder_iff, relHazardRateLe_iff]
      intro s hs t ht hst'
      dsimp only
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
        rw [hazardRate_upperRecordLaw_zero_of_Iio hμ0 f (by omega : 2 ≤ m), zero_div]
        exact div_nonneg (densityHazardRate_nonneg (upperRecordPDF_nonneg (hf_nn t ht.1))) ht.2.2.le
      · have ht_pos : 0 < t := hs_pos.trans_le hst'
        have hr1 : ∀ {u}, 0 < u →
            0 < densityHazardRate (upperRecordLaw μ 1) (upperRecordPDF μ f 1) u := fun hu ↦ by
          rw [hazardRate_upperRecordLaw_one hcont_μ]; exact hrμ _ hu
        have h1' := (relHazardRateLe_iff.mp (relHazardRateOrder_iff.mp h1))
          ⟨hs.1, hs.2.1, hr1 hs_pos⟩ ⟨ht.1, ht.2.1, hr1 ht_pos⟩ hst'
        have h2' := (relHazardRateLe_iff.mp (relHazardRateOrder_iff.mp h2))
          ⟨hs.1, survivalFun_upperRecordLaw_pos hcont_μ le_rfl (hSμ s hs_pos).1, hs.2.2⟩
          ⟨ht.1, survivalFun_upperRecordLaw_pos hcont_μ le_rfl (hSμ t ht_pos).1, ht.2.2⟩ hst'
        dsimp only at h1' h2'
        have hmul := mul_le_mul h1' h2' (div_nonneg (hr1 hs_pos).le hs.2.2.le)
          (div_nonneg (densityHazardRate_nonneg (upperRecordPDF_nonneg (hf_nn t ht.1)))
            (hr1 ht_pos).le)
        rwa [div_mul_div_cancel₀ (hr1 hs_pos).ne', div_mul_div_cancel₀ (hr1 ht_pos).ne'] at hmul
    · rw [relHazardRateOrder_iff]
      refine relHazardRateLe_trans (relHazardRateOrder_iff.mp h1) (relHazardRateOrder_iff.mp h2)
        (fun t _ hSt ↦ survivalFun_upperRecordLaw_pos hcont_μ hn
          (survivalFun_pos_of_upperRecordLaw_pos hcont_μ hm hSt))
        (fun t ht0 _ hrνt ↦ ?_) (fun t ht0 ↦ upperRecordPDF_nonneg (hf_nn t ht0))
      rcases ht0.eq_or_lt with rfl | ht_pos
      · have _ : NullSingletonClass ν := by rw [hν]; infer_instance
        exact absurd ((hazardRate_upperRecordLaw_zero_of_Iio hν0 g hn2) ▸ hrνt) (lt_irrefl 0)
      · rw [hazardRate_upperRecordLaw hμ hn (hSμ t ht_pos).1 (hSμ t ht_pos).2]
        exact div_pos (hrμ t ht_pos) (xi_pos hn (hSμ t ht_pos))

end TheoremOne

/-! ### 3. Convolutions of Exponential Random Variables -/

section ExampleOne

private lemma expMeasure_eq_withDensity_ofReal' (r : ℝ) :
    expMeasure r = volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r x) :=
  TauCeti.Probability.expMeasure_eq_withDensity r

private lemma expMeasure_Iio_zero' (r : ℝ) : expMeasure r (Set.Iio 0) = 0 :=
  measure_eq_zero_iff_ae_notMem.mpr
    ((TauCeti.Probability.ae_pos_expMeasure r).mono fun _ hx hlt ↦ hx.not_gt hlt)

/-- The 1-based `m`-th upper record law of `expMeasure r` (`0 < r`, `1 ≤ m`) equals the Erlang
law `gammaMeasure m r`. -/
theorem upperRecordLaw_expMeasure_eq_gammaMeasure {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 1 ≤ m) :
    upperRecordLaw (expMeasure r) m = gammaMeasure m r := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h := map_nthRecordValue_expMeasure_eq_gammaMeasure
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ expMeasure r)) hr
    (fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩) (m - 1)
  rw [show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast Nat.sub_add_cancel hm] at h
  simpa [upperRecordLaw_def] using h

/-- Pointwise identity between `upperRecordPDF (expMeasure r) (exponentialPDFReal r) m` and the
Erlang density `gammaPDFReal m r` for `0 < r` and `1 ≤ m`. -/
theorem upperRecordPDF_expMeasure_eq_gammaPDFReal {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 1 ≤ m)
    (t : ℝ) :
    upperRecordPDF (expMeasure r) (exponentialPDFReal r) m t = gammaPDFReal m r t := by
  rcases le_or_gt 0 t with ht | ht
  · rw [upperRecordPDF_def, survivalFun_expMeasure_of_nonneg hr ht, neg_mul, Real.log_exp,
      neg_neg, exponentialPDFReal, TauCeti.Probability.gammaPDFReal_of_nonneg ht,
      TauCeti.Probability.gammaPDFReal_nat_eq hm ht, Real.rpow_one, Real.Gamma_one, div_one,
      sub_self, Real.rpow_zero, mul_one, mul_pow,
      ← show r * r ^ (m - 1) = r ^ m by rw [← pow_succ', Nat.sub_add_cancel hm]]
    ring
  · rw [upperRecordPDF_def, exponentialPDFReal, gammaPDFReal, gammaPDFReal,
      ite_eq_right (not_le.mpr ht), ite_eq_right (not_le.mpr ht), mul_zero]

/-- Stochastic ordering between exponential laws: `lam₁ ≤ lam₂` implies `expMeasure lam₂ ⪯_st
expMeasure lam₁`. -/
theorem stochOrder_expMeasure_of_le {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : 0 < lam₂)
    (hle : lam₁ ≤ lam₂) : stochOrder (expMeasure lam₂) (expMeasure lam₁) :=
  stochOrder_def.mpr ((stochOrderLe_expMeasure_iff h2 h1).mpr hle)

/-- Any two positive-rate exponential laws are comparable in the relative hazard rate order. -/
theorem relHazardRateOrder_expMeasure {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : 0 < lam₂) :
    relHazardRateOrder (expMeasure lam₁) (expMeasure lam₂)
      (exponentialPDFReal lam₁) (exponentialPDFReal lam₂) :=
  relHazardRateOrder_def.mpr (relHazardRateLe_expMeasure h1 h2)

/-- For `0 < lam₁ < lam₂` and `1 ≤ n ≤ m`, the `m`-th upper record of `expMeasure lam₁` ages
faster in hazard rate than the `n`-th upper record of `expMeasure lam₂`. -/
theorem example1 {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h12 : lam₁ < lam₂) {m n : ℕ} (hn : 1 ≤ n)
    (hnm : n ≤ m) :
    relHazardRateOrder (upperRecordLaw (expMeasure lam₁) m) (upperRecordLaw (expMeasure lam₂) n)
      (upperRecordPDF (expMeasure lam₁) (exponentialPDFReal lam₁) m)
      (upperRecordPDF (expMeasure lam₂) (exponentialPDFReal lam₂) n) := by
  have h2 : 0 < lam₂ := h1.trans h12
  let _ : IsProbabilityMeasure (expMeasure lam₁) := isProbabilityMeasure_expMeasure h1
  let _ : IsProbabilityMeasure (expMeasure lam₂) := isProbabilityMeasure_expMeasure h2
  have hS : ∀ {r : ℝ}, 0 < r → ∀ t > 0,
      0 < survivalFun (expMeasure r) t ∧ survivalFun (expMeasure r) t < 1 := fun {r} hr t ht ↦ by
    rw [survivalFun_expMeasure_of_nonneg hr ht.le]
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩
  have hr : ∀ {r : ℝ}, 0 < r → ∀ t > 0,
      0 < densityHazardRate (expMeasure r) (exponentialPDFReal r) t := fun {r} hr t ht ↦ by
    rwa [densityHazardRate_expMeasure hr ht.le]
  exact thm1 (expMeasure_eq_withDensity_ofReal' lam₁)
    (measurable_exponentialPDFReal lam₁).aemeasurable
    (ae_of_all _ (exponentialPDFReal_nonneg h1)) (expMeasure_Iio_zero' lam₁)
    (expMeasure_eq_withDensity_ofReal' lam₂) (measurable_exponentialPDFReal lam₂).aemeasurable
    (ae_of_all _ (exponentialPDFReal_nonneg h2)) (expMeasure_Iio_zero' lam₂)
    (fun _ _ ↦ exponentialPDFReal_nonneg h1 _) hn hnm (hS h1) (hS h2) (hr h1) (hr h2)
    (stochOrder_expMeasure_of_le h1 h2 h12.le) (relHazardRateOrder_expMeasure h1 h2)

/-- Erlang formulation: for `0 < lam₁ < lam₂` and `1 ≤ n ≤ m`,
`gammaMeasure m lam₁ ⪯_c gammaMeasure n lam₂`. -/
theorem example1_gammaMeasure {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h12 : lam₁ < lam₂) {m n : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) :
    relHazardRateOrder (gammaMeasure m lam₁) (gammaMeasure n lam₂)
      (gammaPDFReal m lam₁) (gammaPDFReal n lam₂) := by
  have hrec := example1 h1 h12 hn hnm
  rwa [upperRecordLaw_expMeasure_eq_gammaMeasure h1 (hn.trans hnm),
    upperRecordLaw_expMeasure_eq_gammaMeasure (h1.trans h12) hn,
    show upperRecordPDF (expMeasure lam₁) (exponentialPDFReal lam₁) m = gammaPDFReal m lam₁ from
      funext (upperRecordPDF_expMeasure_eq_gammaPDFReal h1 (hn.trans hnm)),
    show upperRecordPDF (expMeasure lam₂) (exponentialPDFReal lam₂) n = gammaPDFReal n lam₂ from
      funext (upperRecordPDF_expMeasure_eq_gammaPDFReal (h1.trans h12) hn)] at hrec

/-- Equality in distribution between the partial sum `∑ i ∈ Finset.range m, X i` of an i.i.d.
exponential sequence (`0 < r`, `1 ≤ m`) and the `m`-th upper record law `upperRecordLaw`. -/
theorem map_sum_expMeasure_eq_upperRecordLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {r : ℝ} (hind : iIndepFun X P) (hr : 0 < r)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure r) P) {m : ℕ} (hm : 1 ≤ m) :
    P.map (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) = upperRecordLaw (expMeasure r) m := by
  have hsum := hind.hasLaw_sum_gammaMeasure (s := Finset.range m) (a := fun _ ↦ (1 : ℝ)) hr
    (Finset.nonempty_range_iff.mpr (by omega)) (fun _ _ ↦ one_pos)
    (fun j _ ↦ by simpa only [expMeasure] using hlaw j)
  have hmap : P.map (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) = gammaMeasure m r := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hsum.map_eq
  exact hmap.trans (upperRecordLaw_expMeasure_eq_gammaMeasure hr hm).symm

/-- Any i.i.d. exponential sequence has its `m`-th partial sum `∑ i ∈ Finset.range m, X i` equal
in distribution to its 1-based `m`-th strict upper record `nthRecordValue (X · ω) (m - 1)`. -/
theorem map_sum_expMeasure_eq_map_nthRecordValue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {r : ℝ} (hind : iIndepFun X P) (hr : 0 < r)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure r) P) {m : ℕ} (hm : 1 ≤ m) :
    P.map (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) =
      P.map (fun ω ↦ nthRecordValue (fun i ↦ X i ω) (m - 1)) :=
  (map_sum_expMeasure_eq_upperRecordLaw hind hr hlaw hm).trans
    (map_nthRecordValue_eq_upperRecordLaw hind hlaw m).symm

/-- Closed-form hazard rate of the partial sum `∑ i ∈ Finset.range m, X i` of `m ≥ 1` i.i.d.
exponential random variables with rate `r > 0` at `t > 0`. -/
theorem hazardRate_sum_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {r : ℝ} (hind : iIndepFun X P) (hr : 0 < r)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure r) P) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    densityHazardRate (P.map (fun ω ↦ ∑ i ∈ Finset.range m, X i ω)) (gammaPDFReal m r) t =
      r / (((m - 1).factorial : ℝ) *
        ∑ i ∈ Finset.range m, (r * t) ^ ((i : ℤ) - (m : ℤ) + 1) / (i.factorial : ℝ)) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hS0 : 0 < survivalFun (expMeasure r) t := by
    rw [survivalFun_expMeasure_of_nonneg hr ht.le]; exact Real.exp_pos _
  have hS1 : survivalFun (expMeasure r) t < 1 := by
    rw [survivalFun_expMeasure_of_nonneg hr ht.le]
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  rw [map_sum_expMeasure_eq_upperRecordLaw hind hr hlaw hm,
    ← show upperRecordPDF (expMeasure r) (exponentialPDFReal r) m = gammaPDFReal m r from
      funext (upperRecordPDF_expMeasure_eq_gammaPDFReal hr hm),
    hazardRate_upperRecordLaw (expMeasure_eq_withDensity_ofReal' r) hm hS0 hS1,
    densityHazardRate_expMeasure hr ht.le, xi_def,
    survivalFun_expMeasure_of_nonneg hr ht.le, neg_mul, Real.log_exp, neg_neg]

/-- Convolution formulation of Example 3.1: for two i.i.d. exponential sequences with rates
`0 < lam₁ < lam₂` and `1 ≤ n ≤ m`, the partial sums satisfy
`∑_{i=0}^{m-1} X_i ⪯_c ∑_{j=0}^{n-1} Y_j`. -/
theorem example1_sum_expMeasure {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : ℕ → Ω₁ → ℝ} {Y : ℕ → Ω₂ → ℝ}
    {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h12 : lam₁ < lam₂)
    (hindX : iIndepFun X P₁) (hlawX : ∀ j, HasLaw (X j) (expMeasure lam₁) P₁)
    (hindY : iIndepFun Y P₂) (hlawY : ∀ j, HasLaw (Y j) (expMeasure lam₂) P₂)
    {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    relHazardRateOrder
      (P₁.map (fun ω ↦ ∑ i ∈ Finset.range m, X i ω))
      (P₂.map (fun ω ↦ ∑ j ∈ Finset.range n, Y j ω))
      (gammaPDFReal m lam₁) (gammaPDFReal n lam₂) := by
  have h2 : 0 < lam₂ := h1.trans h12
  rw [map_sum_expMeasure_eq_upperRecordLaw hindX h1 hlawX (hn.trans hnm),
    map_sum_expMeasure_eq_upperRecordLaw hindY h2 hlawY hn,
    upperRecordLaw_expMeasure_eq_gammaMeasure h1 (hn.trans hnm),
    upperRecordLaw_expMeasure_eq_gammaMeasure h2 hn]
  exact example1_gammaMeasure h1 h12 hn hnm

end ExampleOne

/-! ### 4. Relaxing Stochastic Dominance via Endpoint Elasticity -/

section TheoremTwo

private lemma rpow_survivalFun_le_of_hazardRate_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn_f : 0 ≤ᵐ[volume] f) (hμ0 : μ (Set.Iio 0) = 0)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x))
    (hgm : AEMeasurable g) (hnn_g : 0 ≤ᵐ[volume] g) (hν0 : ν (Set.Iio 0) = 0)
    {c₁ t : ℝ} (ht : 0 < t) (hSμ : ∀ u > 0, 0 < survivalFun μ u)
    (hSν : ∀ u > 0, 0 < survivalFun ν u)
    (hle : ∀ u ∈ Set.Ioc 0 t, densityHazardRate μ f u ≤ c₁ * densityHazardRate ν g u) :
    survivalFun ν t ^ c₁ ≤ survivalFun μ t := by
  have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  have _ : NullSingletonClass ν := by rw [hν]; infer_instance
  have hint_le : ∫ u in (0 : ℝ)..t, densityHazardRate μ f u ≤
      c₁ * ∫ u in (0 : ℝ)..t, densityHazardRate ν g u := by
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le,
      ← integral_const_mul]
    refine setIntegral_mono_on
      (integrableOn_densityHazardRate_Ioc_of_pos hμ hfm hnn_f ht.le fun u hu ↦
        hu.1.eq_or_lt.elim
          (fun h ↦ h ▸ by rw [survivalFun_zero_eq_one_of_measure_Iio_eq_zero hμ0]; norm_num)
          (hSμ u))
      ((integrableOn_densityHazardRate_Ioc_of_pos hν hgm hnn_g ht.le fun u hu ↦
        hu.1.eq_or_lt.elim
          (fun h ↦ h ▸ by rw [survivalFun_zero_eq_one_of_measure_Iio_eq_zero hν0]; norm_num)
          (hSν u)).const_mul c₁)
      measurableSet_Ioc hle
  rw [integral_densityHazardRate_eq_cumHazardFun hμ hfm hnn_f hμ0 (hSμ t ht),
    integral_densityHazardRate_eq_cumHazardFun hν hgm hnn_g hν0 (hSν t ht),
    cumHazardFun_def, cumHazardFun_def] at hint_le
  have hexp := Real.exp_le_exp.mpr (by linarith :
    c₁ * Real.log (survivalFun ν t) ≤ Real.log (survivalFun μ t))
  rwa [Real.exp_log (hSμ t ht), mul_comm c₁, ← Real.rpow_def_of_pos (hSν t ht)] at hexp

private lemma hasDerivAt_log_xi_survivalFun {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hcont : ContinuousOn f (Set.Ioi 0)) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (hS : survivalFun μ t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ Real.log (xi m (survivalFun μ x)))
      (-(densityHazardRate μ f t * psi m (survivalFun μ t))) t := by
  have hcdf := TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ hfm hnn
    (hcont.continuousAt (isOpen_Ioi.mem_nhds ht))
  have hsurv : HasDerivAt (survivalFun μ) (-f t) t := by
    have heq : survivalFun μ = fun x ↦ 1 - cdf μ x := funext (survivalFun_def μ)
    simpa only [heq] using hcdf.const_sub 1
  have hxi := ((hasDerivAt_xi hm (survivalFun μ t) hS).comp t hsurv).log (xi_pos hm hS).ne'
  dsimp only [Function.comp_apply] at hxi
  rwa [show (xiDeriv m (survivalFun μ t) * -f t) / xi m (survivalFun μ t) =
      -(densityHazardRate μ f t * psi m (survivalFun μ t)) by
    rw [densityHazardRate_def, psi_def]; field_simp [hS.1.ne', (xi_pos hm hS).ne']] at hxi

/-- Replacing `X ⪰_st Y` by the asymptotic hazard-ratio limits `c₀` at `0⁺` and `c₁` at `+∞`
with `psi n u ≤ c₀ * psi m (u ^ c₁)` on `(0, 1)`, `X ⪯_c Y` implies `X_{U_m} ⪯_c Y_{U_n}`. -/
theorem thm2 {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn_f : 0 ≤ᵐ[volume] f) (hμ0 : μ (Set.Iio 0) = 0)
    (hcont_f : ContinuousOn f (Set.Ioi 0))
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x))
    (hgm : AEMeasurable g) (hnn_g : 0 ≤ᵐ[volume] g) (hν0 : ν (Set.Iio 0) = 0)
    (hcont_g : ContinuousOn g (Set.Ioi 0))
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hSμ : ∀ t > 0, 0 < survivalFun μ t ∧ survivalFun μ t < 1)
    (hSν : ∀ t > 0, 0 < survivalFun ν t ∧ survivalFun ν t < 1)
    (hrν : ∀ t > 0, 0 < densityHazardRate ν g t)
    (hrel : relHazardRateOrder μ ν f g) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (htend₀ : Tendsto (fun t ↦ densityHazardRate μ f t / densityHazardRate ν g t)
      (𝓝[>] 0) (𝓝 c₀))
    (htend₁ : Tendsto (fun t ↦ densityHazardRate μ f t / densityHazardRate ν g t) atTop (𝓝 c₁))
    (hpsi : ∀ u ∈ Set.Ioo (0 : ℝ) 1, psi n u ≤ c₀ * psi m (u ^ c₁)) :
    relHazardRateOrder (upperRecordLaw μ m) (upperRecordLaw ν n)
      (upperRecordPDF μ f m) (upperRecordPDF ν g n) := by
  have hc₀_le : ∀ t > 0, c₀ ≤ densityHazardRate μ f t / densityHazardRate ν g t := fun t ht ↦ by
    refine le_of_tendsto htend₀ ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact (relHazardRateLe_iff.mp (relHazardRateOrder_iff.mp hrel))
      ⟨hs.1.le, (hSμ s hs.1).1, hrν s hs.1⟩ ⟨ht.le, (hSμ t ht).1, hrν t ht⟩ hs.2.le
  have hle_c₁ : ∀ t > 0, densityHazardRate μ f t / densityHazardRate ν g t ≤ c₁ := fun t ht ↦ by
    refine ge_of_tendsto htend₁ ?_
    filter_upwards [Ici_mem_atTop t] with u hu
    have hu_pos : 0 < u := ht.trans_le hu
    exact (relHazardRateLe_iff.mp (relHazardRateOrder_iff.mp hrel))
      ⟨ht.le, (hSμ t ht).1, hrν t ht⟩ ⟨hu_pos.le, (hSμ u hu_pos).1, hrν u hu_pos⟩ hu
  have hrμ : ∀ t > 0, 0 < densityHazardRate μ f t := fun t ht ↦
    pos_of_mul_pos_left (hc₀.trans_le (hc₀_le t ht)) (inv_pos.mpr (hrν t ht)).le
  have hf_pos : ∀ t > 0, 0 < f t := fun t ht ↦ by
    have h := hrμ t ht; rw [densityHazardRate_def] at h
    exact pos_of_mul_pos_left h (inv_pos.mpr (hSμ t ht).1).le
  have hpow_le : ∀ t > 0, survivalFun ν t ^ c₁ ≤ survivalFun μ t := fun t ht ↦
    rpow_survivalFun_le_of_hazardRate_le hμ hfm hnn_f hμ0 hν hgm hnn_g hν0 ht
      (fun u hu ↦ (hSμ u hu).1) (fun u hu ↦ (hSν u hu).1) fun u hu ↦
        (div_le_iff₀ (hrν u hu.1)).mp (hle_c₁ u hu.1)
  let F : ℝ → ℝ := fun t ↦ Real.log (xi n (survivalFun ν t)) - Real.log (xi m (survivalFun μ t))
  let F' : ℝ → ℝ := fun t ↦
    densityHazardRate μ f t * psi m (survivalFun μ t) -
      densityHazardRate ν g t * psi n (survivalFun ν t)
  have hF_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' t) t := fun t (ht : 0 < t) ↦ by
    have hsub := (hasDerivAt_log_xi_survivalFun hν hgm hnn_g hcont_g hn ht (hSν t ht)).sub
      (hasDerivAt_log_xi_survivalFun hμ hfm hnn_f hcont_f hm ht (hSμ t ht))
    dsimp only [F, F']
    convert hsub using 1
    ring
  have hF_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ F' t := fun t (ht : 0 < t) ↦ by
    have hSμt := hSμ t ht; have hSνt := hSν t ht
    have hrpow_mem : survivalFun ν t ^ c₁ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.rpow_pos_of_pos hSνt.1 c₁, Real.rpow_lt_one hSνt.1.le hSνt.2 hc₁⟩
    have hstep1 := mul_le_mul_of_nonneg_left ((hpsi (survivalFun ν t) hSνt).trans
      (mul_le_mul_of_nonneg_left (monotoneOn_psi hm hrpow_mem hSμt (hpow_le t ht)) hc₀.le))
      (hrν t ht).le
    have hstep3 := mul_le_mul_of_nonneg_right ((le_div_iff₀ (hrν t ht)).mp (hc₀_le t ht))
      (psi_nonneg hm hSμt)
    dsimp only [F']; linarith
  have hF_mono : MonotoneOn F (Set.Ioi 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hF_deriv t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hF_nonneg t (interior_subset ht))
  have hxi_mono : MonotoneOn (fun t ↦ xi n (survivalFun ν t) / xi m (survivalFun μ t))
      (Set.Ioi 0) := fun s hs t ht hst ↦ by
    simpa only [F, Real.exp_sub, Real.exp_log (xi_pos hn (hSν s hs)),
      Real.exp_log (xi_pos hm (hSμ s hs)), Real.exp_log (xi_pos hn (hSν t ht)),
      Real.exp_log (xi_pos hm (hSμ t ht))] using Real.exp_le_exp.mpr (hF_mono hs ht hst)
  have hcont_μ := continuous_cdf_of_eq_withDensity hμ
  have hcont_ν := continuous_cdf_of_eq_withDensity hν
  rw [relHazardRateOrder_iff, relHazardRateLe_iff]
  intro s hs t ht hst
  dsimp only
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
    have _ : NullSingletonClass ν := by rw [hν]; infer_instance
    rcases hn.eq_or_lt with rfl | hn2
    · rcases hm.eq_or_lt with rfl | hm2
      · rw [hazardRate_upperRecordLaw_one hcont_μ, hazardRate_upperRecordLaw_one hcont_ν,
          hazardRate_upperRecordLaw_one hcont_μ, hazardRate_upperRecordLaw_one hcont_ν]
        simp only [Set.mem_ofPred_eq, survivalFun_upperRecordLaw_one hcont_μ,
          hazardRate_upperRecordLaw_one hcont_ν] at hs ht
        exact (relHazardRateLe_iff.mp (relHazardRateOrder_iff.mp hrel)) hs ht hst
      · rw [hazardRate_upperRecordLaw_zero_of_Iio hμ0 f hm2, zero_div]
        rcases ht.1.eq_or_lt with ht0 | ht_pos
        · rw [← ht0, hazardRate_upperRecordLaw_zero_of_Iio hμ0 f hm2, zero_div]
        · exact div_nonneg
            (densityHazardRate_nonneg (upperRecordPDF_nonneg (hf_pos t ht_pos).le)) ht.2.2.le
    · exact absurd ((hazardRate_upperRecordLaw_zero_of_Iio hν0 g hn2) ▸ hs.2.2) (lt_irrefl 0)
  · have ht_pos : 0 < t := hs_pos.trans_le hst
    have hSμs := hSμ s hs_pos; have hSμt := hSμ t ht_pos
    have hSνs := hSν s hs_pos; have hSνt := hSν t ht_pos
    rw [hazardRate_upperRecordLaw hμ hm hSμs.1 hSμs.2,
      hazardRate_upperRecordLaw hν hn hSνs.1 hSνs.2,
      hazardRate_upperRecordLaw hμ hm hSμt.1 hSμt.2,
      hazardRate_upperRecordLaw hν hn hSνt.1 hSνt.2]
    have hxims_pos := xi_pos hm hSμs; have hxνs_pos := xi_pos hn hSνs
    have hximt_pos := xi_pos hm hSμt; have hxνt_pos := xi_pos hn hSνt
    have hrs_ν := hrν s hs_pos; have hrt_ν := hrν t ht_pos
    rw [show (densityHazardRate μ f s / xi m (survivalFun μ s)) /
        (densityHazardRate ν g s / xi n (survivalFun ν s)) =
        (densityHazardRate μ f s / densityHazardRate ν g s) *
          (xi n (survivalFun ν s) / xi m (survivalFun μ s)) by
        field_simp [hxims_pos.ne', hxνs_pos.ne', hrs_ν.ne'],
      show (densityHazardRate μ f t / xi m (survivalFun μ t)) /
        (densityHazardRate ν g t / xi n (survivalFun ν t)) =
        (densityHazardRate μ f t / densityHazardRate ν g t) *
          (xi n (survivalFun ν t) / xi m (survivalFun μ t)) by
        field_simp [hximt_pos.ne', hxνt_pos.ne', hrt_ν.ne']]
    have hq_le := (relHazardRateLe_iff.mp (relHazardRateOrder_iff.mp hrel))
      ⟨hs_pos.le, hSμs.1, hrs_ν⟩ ⟨ht_pos.le, hSμt.1, hrt_ν⟩ hst
    exact mul_le_mul hq_le (hxi_mono hs_pos ht_pos hst)
      (div_nonneg hxνs_pos.le hxims_pos.le)
      ((div_nonneg (hrμ s hs_pos).le hrs_ν.le).trans hq_le)

/-- Specializing endpoint elasticity comparison to a common parent law `μ = ν` (`c₀ = c₁ = 1`)
recovers `X_{U_m} ⪯_c X_{U_n}` for `1 ≤ n ≤ m` via `sup_psi_div_le_one_of_le`. -/
theorem rem1 {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn_f : 0 ≤ᵐ[volume] f) (hμ0 : μ (Set.Iio 0) = 0)
    (hcont_f : ContinuousOn f (Set.Ioi 0)) {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hSμ : ∀ t > 0, 0 < survivalFun μ t ∧ survivalFun μ t < 1)
    (hrμ : ∀ t > 0, 0 < densityHazardRate μ f t) :
    relHazardRateOrder (upperRecordLaw μ m) (upperRecordLaw μ n)
      (upperRecordPDF μ f m) (upperRecordPDF μ f n) := by
  refine thm2 hμ hfm hnn_f hμ0 hcont_f hμ hfm hnn_f hμ0 hcont_f (hn.trans hnm) hn hSμ hSμ hrμ
    (relHazardRateOrder_def.mpr (relHazardRateLe_refl μ f)) zero_lt_one zero_lt_one
    (tendsto_const_nhds.congr' ?_) (tendsto_const_nhds.congr' ?_)
    fun u hu ↦ by rw [Real.rpow_one]; exact sup_psi_div_le_one_of_le hn hnm u hu
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact (div_self (hrμ t ht).ne').symm
  · filter_upwards [Ioi_mem_atTop 0] with t (ht : 0 < t); exact (div_self (hrμ t ht).ne').symm

end TheoremTwo

/-! ### 5. Lomax Distributions Without Stochastic Dominance -/

section ExampleTwo

/-- Probability density function of the Lomax law `X` (`3 / (1 + t)^4` on `[0, ∞)`). -/
noncomputable def lomaxXPDF (t : ℝ) : ℝ :=
  if 0 ≤ t then 3 / (1 + t) ^ 4 else 0

/-- Definitional unfolding of `lomaxXPDF`. -/
theorem lomaxXPDF_def (t : ℝ) : lomaxXPDF t = if 0 ≤ t then 3 / (1 + t) ^ 4 else 0 := by rfl

/-- Probability density function of the Lomax law `Y` (`72 / (3 + 4 * t)^3` on `[0, ∞)`). -/
noncomputable def lomaxYPDF (t : ℝ) : ℝ :=
  if 0 ≤ t then 72 / (3 + 4 * t) ^ 3 else 0

/-- Definitional unfolding of `lomaxYPDF`. -/
theorem lomaxYPDF_def (t : ℝ) : lomaxYPDF t = if 0 ≤ t then 72 / (3 + 4 * t) ^ 3 else 0 := by rfl

/-- Probability measure of the Lomax law `X` with density `lomaxXPDF`. -/
noncomputable def lomaxXMeasure : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (lomaxXPDF t)

/-- Definitional unfolding of `lomaxXMeasure`. -/
theorem lomaxXMeasure_def :
    lomaxXMeasure = volume.withDensity fun t ↦ ENNReal.ofReal (lomaxXPDF t) := by rfl

/-- Probability measure of the Lomax law `Y` with density `lomaxYPDF`. -/
noncomputable def lomaxYMeasure : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (lomaxYPDF t)

/-- Definitional unfolding of `lomaxYMeasure`. -/
theorem lomaxYMeasure_def :
    lomaxYMeasure = volume.withDensity fun t ↦ ENNReal.ofReal (lomaxYPDF t) := by rfl

private lemma lomaxXPDF_nonneg (t : ℝ) : 0 ≤ lomaxXPDF t := by
  rw [lomaxXPDF_def]; split_ifs <;> positivity

private lemma lomaxYPDF_nonneg (t : ℝ) : 0 ≤ lomaxYPDF t := by
  rw [lomaxYPDF_def]; split_ifs <;> positivity

@[fun_prop]
private lemma measurable_lomaxXPDF : Measurable lomaxXPDF :=
  (show lomaxXPDF = fun t ↦ if 0 ≤ t then 3 / (1 + t) ^ 4 else 0 from funext lomaxXPDF_def) ▸
    Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

@[fun_prop]
private lemma measurable_lomaxYPDF : Measurable lomaxYPDF :=
  (show lomaxYPDF = fun t ↦ if 0 ≤ t then 72 / (3 + 4 * t) ^ 3 else 0 from funext lomaxYPDF_def) ▸
    Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private lemma withDensity_eq_generalizedPareto_of_ae {f : ℝ → ℝ} {s ξ : ℝ}
    (hneg : ∀ t < 0, f t = 0)
    (hpos : ∀ t > 0, f t = TauCeti.Probability.generalizedParetoPDFReal s ξ t) :
    (volume.withDensity fun t ↦ ENNReal.ofReal (f t)) =
      TauCeti.Probability.generalizedParetoMeasure s ξ := by
  rw [TauCeti.Probability.generalizedParetoMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht
  rw [TauCeti.Probability.generalizedParetoPDF_eq_ofReal]
  rcases lt_or_gt_of_ne ht with h | h
  · rw [hneg t h, TauCeti.Probability.generalizedParetoPDFReal_of_nonpos h.le]
  · rw [hpos t h]

private lemma lomaxXMeasure_eq_generalizedParetoMeasure :
    lomaxXMeasure = TauCeti.Probability.generalizedParetoMeasure (1 / 3) (1 / 3) := by
  rw [lomaxXMeasure_def]
  refine withDensity_eq_generalizedPareto_of_ae
    (fun t ht ↦ by rw [lomaxXPDF_def, ite_eq_right (not_le.mpr ht)]) fun t ht ↦ ?_
  have hw : 0 < 1 + (1 / 3 : ℝ) * t / (1 / 3 : ℝ) := by linarith
  rw [lomaxXPDF_def, ite_eq_left ht.le,
    TauCeti.Probability.generalizedParetoPDFReal_of_shape_ne_zero (by norm_num) (by norm_num) ht hw,
    show 1 + (1 / 3 : ℝ) * t / (1 / 3 : ℝ) = 1 + t by field_simp,
    show -((1 / 3 : ℝ)⁻¹) - 1 = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
    Real.rpow_natCast]
  field_simp

private lemma lomaxYMeasure_eq_generalizedParetoMeasure :
    lomaxYMeasure = TauCeti.Probability.generalizedParetoMeasure (3 / 8) (1 / 2) := by
  rw [lomaxYMeasure_def]
  refine withDensity_eq_generalizedPareto_of_ae
    (fun t ht ↦ by rw [lomaxYPDF_def, ite_eq_right (not_le.mpr ht)]) fun t ht ↦ ?_
  have hw : 0 < 1 + (1 / 2 : ℝ) * t / (3 / 8 : ℝ) := by positivity
  rw [lomaxYPDF_def, ite_eq_left ht.le,
    TauCeti.Probability.generalizedParetoPDFReal_of_shape_ne_zero (by norm_num) (by norm_num) ht hw,
    show 1 + (1 / 2 : ℝ) * t / (3 / 8 : ℝ) = (3 + 4 * t) / 3 by field_simp; ring,
    show -((1 / 2 : ℝ)⁻¹) - 1 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast, div_pow]
  field_simp; ring

/-- `lomaxXMeasure` is a probability measure. -/
instance isProbabilityMeasure_lomaxXMeasure : IsProbabilityMeasure lomaxXMeasure := by
  rw [lomaxXMeasure_eq_generalizedParetoMeasure]
  exact TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure (by norm_num) (1 / 3)

/-- `lomaxYMeasure` is a probability measure. -/
instance isProbabilityMeasure_lomaxYMeasure : IsProbabilityMeasure lomaxYMeasure := by
  rw [lomaxYMeasure_eq_generalizedParetoMeasure]
  exact TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure (by norm_num) (1 / 2)

private lemma generalizedParetoMeasure_Iio_zero (s ξ : ℝ) :
    TauCeti.Probability.generalizedParetoMeasure s ξ (Set.Iio 0) = 0 :=
  measure_eq_zero_iff_ae_notMem.mpr
    ((TauCeti.Probability.ae_pos_and_one_add_mul_div_pos_generalizedParetoMeasure s ξ).mono
      fun _ hx hlt ↦ hx.1.not_gt hlt)

/-- Closed-form survival function of `lomaxXMeasure` on `[0, ∞)`: `1 / (1 + t) ^ 3`. -/
theorem survivalFun_lomaxXMeasure {t : ℝ} (ht : 0 ≤ t) :
    survivalFun lomaxXMeasure t = 1 / (1 + t) ^ 3 := by
  have hw : 0 < 1 + (1 / 3 : ℝ) * t / (1 / 3 : ℝ) := by linarith
  rw [survivalFun_def, lomaxXMeasure_eq_generalizedParetoMeasure,
    TauCeti.Probability.cdf_generalizedParetoMeasure_of_shape_ne_zero (by norm_num) (by norm_num)
      ht hw, sub_sub_cancel, show 1 + (1 / 3 : ℝ) * t / (1 / 3 : ℝ) = 1 + t by field_simp,
    show -1 / (1 / 3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
    Real.rpow_natCast, one_div]

/-- Closed-form survival function of `lomaxYMeasure` on `[0, ∞)`: `9 / (3 + 4 * t) ^ 2`. -/
theorem survivalFun_lomaxYMeasure {t : ℝ} (ht : 0 ≤ t) :
    survivalFun lomaxYMeasure t = 9 / (3 + 4 * t) ^ 2 := by
  have hw : 0 < 1 + (1 / 2 : ℝ) * t / (3 / 8 : ℝ) := by positivity
  rw [survivalFun_def, lomaxYMeasure_eq_generalizedParetoMeasure,
    TauCeti.Probability.cdf_generalizedParetoMeasure_of_shape_ne_zero (by norm_num) (by norm_num)
      ht hw, sub_sub_cancel,
    show 1 + (1 / 2 : ℝ) * t / (3 / 8 : ℝ) = (3 + 4 * t) / 3 by field_simp; ring,
    show -1 / (1 / 2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast, div_pow]
  field_simp; norm_num

/-- Closed-form hazard rate of `lomaxXMeasure` on `[0, ∞)`: `3 / (1 + t)`. -/
theorem hazardRate_lomaxXMeasure {t : ℝ} (ht : 0 ≤ t) :
    densityHazardRate lomaxXMeasure lomaxXPDF t = 3 / (1 + t) := by
  rw [densityHazardRate_def, lomaxXPDF_def, ite_eq_left ht, survivalFun_lomaxXMeasure ht]
  field_simp

/-- Closed-form hazard rate of `lomaxYMeasure` on `[0, ∞)`: `8 / (3 + 4 * t)`. -/
theorem hazardRate_lomaxYMeasure {t : ℝ} (ht : 0 ≤ t) :
    densityHazardRate lomaxYMeasure lomaxYPDF t = 8 / (3 + 4 * t) := by
  rw [densityHazardRate_def, lomaxYPDF_def, ite_eq_left ht, survivalFun_lomaxYMeasure ht]
  field_simp; ring

/-- Relative hazard rate ordering `lomaxXMeasure ⪯_c lomaxYMeasure`. -/
theorem relHazardRateOrder_lomaxX_lomaxY :
    relHazardRateOrder lomaxXMeasure lomaxYMeasure lomaxXPDF lomaxYPDF := by
  rw [relHazardRateOrder_iff, relHazardRateLe_iff]
  intro s hs t ht _
  dsimp only
  rw [hazardRate_lomaxXMeasure hs.1, hazardRate_lomaxYMeasure hs.1,
    hazardRate_lomaxXMeasure ht.1, hazardRate_lomaxYMeasure ht.1,
    show (3 / (1 + s)) / (8 / (3 + 4 * s)) = (9 + 12 * s) / (8 + 8 * s) by field_simp; ring,
    show (3 / (1 + t)) / (8 / (3 + 4 * t)) = (9 + 12 * t) / (8 + 8 * t) by field_simp; ring,
    div_le_div_iff₀ (by linarith [hs.1]) (by linarith [ht.1])]
  nlinarith

/-- Right limit at `0⁺` of the hazard-rate ratio for the Lomax pair is `c₀ = 9 / 8`. -/
theorem tendsto_hazardRate_div_lomax_zero :
    Tendsto
      (fun t ↦ densityHazardRate lomaxXMeasure lomaxXPDF t /
        densityHazardRate lomaxYMeasure lomaxYPDF t)
      (𝓝[>] 0) (𝓝 (9 / 8)) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ (9 + 12 * t) / (8 + 8 * t)) 0 :=
    ((by fun_prop : Continuous fun t : ℝ ↦ 9 + 12 * t).continuousAt.div
      (by fun_prop) (by norm_num))
  have hlim : Tendsto (fun t : ℝ ↦ (9 + 12 * t) / (8 + 8 * t)) (𝓝[>] 0) (𝓝 (9 / 8)) := by
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [hazardRate_lomaxXMeasure ht.le, hazardRate_lomaxYMeasure ht.le]; field_simp; ring

/-- Limit at `+∞` of the hazard-rate ratio for the Lomax pair is `c₁ = 3 / 2`. -/
theorem tendsto_hazardRate_div_lomax_atTop :
    Tendsto
      (fun t ↦ densityHazardRate lomaxXMeasure lomaxXPDF t /
        densityHazardRate lomaxYMeasure lomaxYPDF t)
      atTop (𝓝 (3 / 2)) := by
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hnum : Tendsto (fun t : ℝ ↦ 9 * t⁻¹ + 12) atTop (𝓝 (9 * 0 + 12)) :=
    (hinv.const_mul 9).add tendsto_const_nhds
  have hden : Tendsto (fun t : ℝ ↦ 8 * t⁻¹ + 8) atTop (𝓝 (8 * 0 + 8)) :=
    (hinv.const_mul 8).add tendsto_const_nhds
  have hlim : Tendsto (fun t : ℝ ↦ (9 * t⁻¹ + 12) / (8 * t⁻¹ + 8)) atTop (𝓝 (3 / 2)) := by
    rw [show (3 / 2 : ℝ) = (9 * 0 + 12) / (8 * 0 + 8) by norm_num]
    exact hnum.div hden (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [Ioi_mem_atTop 0] with t (ht : 0 < t)
  rw [hazardRate_lomaxXMeasure ht.le, hazardRate_lomaxYMeasure ht.le]; field_simp; ring

/-- Hazard rate order `lomaxXMeasure ⪯_hr lomaxYMeasure` for the Lomax pair. -/
theorem hazardRateOrder_lomaxX_lomaxY :
    hazardRateOrder lomaxXMeasure lomaxYMeasure := by
  rw [hazardRateOrder_def, hazardRateLe_iff]
  intro s t hs hst
  have ht : 0 ≤ t := hs.trans hst
  rw [survivalFun_lomaxXMeasure ht, survivalFun_lomaxYMeasure hs,
    survivalFun_lomaxXMeasure hs, survivalFun_lomaxYMeasure ht,
    div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  set u : ℝ := t - s
  have hu : 0 ≤ u := sub_nonneg.mpr hst
  rw [show t = s + u by dsimp only [u]; ring]
  have h1 : 0 ≤ (1 + s) ^ 2 * (3 + 4 * s) * (1 + 4 * s) := by positivity
  have h2 : 0 ≤ 32 * (1 + s) ^ 2 - 24 * (1 + s) + 3 := by nlinarith
  have hdiff : (9 * (1 + (s + u)) ^ 3 * (3 + 4 * s) ^ 2) -
      (9 * (1 + s) ^ 3 * (3 + 4 * (s + u)) ^ 2) = 9 * u *
      ((1 + s) ^ 2 * (3 + 4 * s) * (1 + 4 * s) +
        u * (1 + s) * (32 * (1 + s) ^ 2 - 24 * (1 + s) + 3) + u ^ 2 * (3 + 4 * s) ^ 2) := by ring
  have hprod : 0 ≤ 9 * u * ((1 + s) ^ 2 * (3 + 4 * s) * (1 + 4 * s) +
      u * (1 + s) * (32 * (1 + s) ^ 2 - 24 * (1 + s) + 3) + u ^ 2 * (3 + 4 * s) ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) hu)
      (add_nonneg (add_nonneg h1 (mul_nonneg (mul_nonneg hu (by linarith)) h2)) (by positivity))
  linarith

/-- For the Lomax pair, `lomaxXMeasure ⋡_st lomaxYMeasure`. -/
theorem not_stochOrder_lomaxY_lomaxX : ¬ stochOrder lomaxYMeasure lomaxXMeasure := by
  intro h
  have h1 := (stochOrderLe_iff.mp (stochOrder_def.mp h)) 1
  rw [survivalFun_lomaxYMeasure zero_le_one, survivalFun_lomaxXMeasure zero_le_one] at h1
  norm_num at h1

/-- Explicit formula for `psi 2 u` on `(0, 1)`. -/
theorem psi_two_eq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    psi 2 u = 1 / ((-Real.log u) * (-Real.log u + 1)) := by
  have hx : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  rw [psi_eq_sum_div (by norm_num) hu]
  set x : ℝ := -Real.log u
  have hlu : Real.log u = -x := by dsimp only [x]; ring
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [hlu]
  field_simp [hx.ne', (show 0 < x + 1 by linarith).ne']; ring

/-- Explicit formula for `psi 3 u` on `(0, 1)`. -/
theorem psi_three_eq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    psi 3 u =
      (-2 * Real.log u + 4) / ((-Real.log u) * ((-Real.log u) ^ 2 - 2 * Real.log u + 2)) := by
  have hx : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  rw [psi_eq_sum_div (by norm_num) hu]
  set x : ℝ := -Real.log u
  have hlu : Real.log u = -x := by dsimp only [x]; ring
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [hlu]
  field_simp [hx.ne', (by positivity : 0 < x ^ 2 + 2 * x + 2).ne',
    (by positivity : 0 < (x ^ 2)⁻¹ + x⁻¹ + 1 / 2).ne']; ring

/-- Key elasticity bound for the Lomax example:
`psi 2 u ≤ (9 / 8) * psi 3 (u ^ (3 / 2))` on `(0, 1)`. -/
theorem psi_two_le_lomax_bound :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, psi 2 u ≤ (9 / 8 : ℝ) * psi 3 (u ^ (3 / 2 : ℝ)) := by
  intro u hu
  have hur : u ^ (3 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_lt_one hu.1.le hu.2 (by norm_num)⟩
  have hx : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  rw [psi_two_eq hu, psi_three_eq hur, Real.log_rpow hu.1]
  set x : ℝ := -Real.log u
  have hsub : -((3 / 2 : ℝ) * Real.log u) = (3 / 2 : ℝ) * x := by dsimp only [x]; ring
  have hneg_rpow : Real.log u = -x := by dsimp only [x]; ring
  rw [hsub, hneg_rpow,
    show (3 / 2 * x) ^ 2 - 2 * (3 / 2 * -x) + 2 = (9 * x ^ 2 + 12 * x + 8) / 4 by ring,
    show (9 / 8 : ℝ) * ((-2 * (3 / 2 * -x) + 4) /
      ((3 / 2 * x) * ((9 * x ^ 2 + 12 * x + 8) / 4))) =
      (3 * (3 * x + 4)) / (x * (9 * x ^ 2 + 12 * x + 8)) by
      field_simp [hx.ne', (by positivity : 0 < 9 * x ^ 2 + 12 * x + 8).ne']; ring,
    div_le_div_iff₀ (by positivity : 0 < x * (x + 1)) (by positivity)]
  nlinarith

/-- Explicit hazard rate of `upperRecordLaw lomaxXMeasure 3` on `[0, ∞)`. -/
theorem hazardRate_upperRecordLaw_lomaxX {t : ℝ} (ht : 0 ≤ t) :
    densityHazardRate (upperRecordLaw lomaxXMeasure 3)
        (upperRecordPDF lomaxXMeasure lomaxXPDF 3) t =
      27 * (Real.log (1 + t)) ^ 2 /
        ((1 + t) * (2 + 6 * Real.log (1 + t) + 9 * (Real.log (1 + t)) ^ 2)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [densityHazardRate_def, upperRecordPDF_def, survivalFun_lomaxXMeasure le_rfl]; norm_num
  · have hS0 : 0 < survivalFun lomaxXMeasure t := by rw [survivalFun_lomaxXMeasure ht]; positivity
    have hS1 : survivalFun lomaxXMeasure t < 1 := by
      rw [survivalFun_lomaxXMeasure ht, div_lt_one (by positivity)]
      exact one_lt_pow₀ (by linarith) (by norm_num)
    have hlog_pos : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
    rw [hazardRate_upperRecordLaw lomaxXMeasure_def (by norm_num) hS0 hS1,
      hazardRate_lomaxXMeasure ht, xi_def, survivalFun_lomaxXMeasure ht,
      show -Real.log (1 / (1 + t) ^ 3) = 3 * Real.log (1 + t) by
        rw [one_div, Real.log_inv, neg_neg, Real.log_pow]; norm_num]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
    field_simp [hlog_pos.ne',
      (by positivity : 0 < 2 + 6 * Real.log (1 + t) + 9 * Real.log (1 + t) ^ 2).ne']; ring

/-- Explicit hazard rate of `upperRecordLaw lomaxYMeasure 2` on `[0, ∞)`. -/
theorem hazardRate_upperRecordLaw_lomaxY {t : ℝ} (ht : 0 ≤ t) :
    densityHazardRate (upperRecordLaw lomaxYMeasure 2)
        (upperRecordPDF lomaxYMeasure lomaxYPDF 2) t =
      8 * (-Real.log 9 + 2 * Real.log (3 + 4 * t)) /
        ((3 + 4 * t) * (1 - Real.log 9 + 2 * Real.log (3 + 4 * t))) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hlog9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [densityHazardRate_def, upperRecordPDF_def, survivalFun_lomaxYMeasure le_rfl]
    norm_num [hlog9]
  · have hS0 : 0 < survivalFun lomaxYMeasure t := by rw [survivalFun_lomaxYMeasure ht]; positivity
    have hS1 : survivalFun lomaxYMeasure t < 1 := by
      rw [survivalFun_lomaxYMeasure ht, div_lt_one (by positivity)]; nlinarith
    have hlog : -Real.log (9 / (3 + 4 * t) ^ 2) = -Real.log 9 + 2 * Real.log (3 + 4 * t) := by
      rw [Real.log_div (by norm_num) (by positivity), Real.log_pow]; ring
    have hL : 0 < -Real.log 9 + 2 * Real.log (3 + 4 * t) := by
      rw [← hlog, ← survivalFun_lomaxYMeasure ht]; exact neg_pos.mpr (Real.log_neg hS0 hS1)
    rw [hazardRate_upperRecordLaw lomaxYMeasure_def (by norm_num) hS0 hS1,
      hazardRate_lomaxYMeasure ht, xi_def, survivalFun_lomaxYMeasure ht, hlog]
    set L : ℝ := -Real.log 9 + 2 * Real.log (3 + 4 * t)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
    have hden : L⁻¹ + 1 = (1 + L) / L := by field_simp [hL.ne']
    rw [hden, div_div_eq_mul_div, div_mul_eq_mul_div, div_div]
    dsimp only [L]; congr 1; ring

/-- For the Lomax laws `lomaxXMeasure` and `lomaxYMeasure`, `X_{U_3} ⪯_c Y_{U_2}` even though
`X ⋡_st Y`. -/
theorem exa7 :
    relHazardRateOrder (upperRecordLaw lomaxXMeasure 3) (upperRecordLaw lomaxYMeasure 2)
      (upperRecordPDF lomaxXMeasure lomaxXPDF 3) (upperRecordPDF lomaxYMeasure lomaxYPDF 2) := by
  have hcont_X : ContinuousOn lomaxXPDF (Set.Ioi 0) :=
    (ContinuousOn.div (f := fun _ ↦ (3 : ℝ)) (g := fun t ↦ (1 + t) ^ 4) continuousOn_const
      (by fun_prop) fun t (ht : 0 < t) ↦ by positivity).congr
      fun t ht ↦ by rw [lomaxXPDF_def, ite_eq_left (mem_Ioi.mp ht).le]; rfl
  have hcont_Y : ContinuousOn lomaxYPDF (Set.Ioi 0) :=
    (ContinuousOn.div (f := fun _ ↦ (72 : ℝ)) (g := fun t ↦ (3 + 4 * t) ^ 3) continuousOn_const
      (by fun_prop) fun t (ht : 0 < t) ↦ by positivity).congr
      fun t ht ↦ by rw [lomaxYPDF_def, ite_eq_left (mem_Ioi.mp ht).le]; rfl
  have hSX : ∀ t > 0, 0 < survivalFun lomaxXMeasure t ∧ survivalFun lomaxXMeasure t < 1 :=
    fun t ht ↦ by
      rw [survivalFun_lomaxXMeasure ht.le]
      exact ⟨by positivity,
        (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by linarith) (by norm_num))⟩
  have hSY : ∀ t > 0, 0 < survivalFun lomaxYMeasure t ∧ survivalFun lomaxYMeasure t < 1 :=
    fun t ht ↦ by
      rw [survivalFun_lomaxYMeasure ht.le]
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by nlinarith)⟩
  have hrY : ∀ t > 0, 0 < densityHazardRate lomaxYMeasure lomaxYPDF t := fun t ht ↦ by
    rw [hazardRate_lomaxYMeasure ht.le]; positivity
  exact thm2 lomaxXMeasure_def measurable_lomaxXPDF.aemeasurable
    (ae_of_all _ lomaxXPDF_nonneg)
    (lomaxXMeasure_eq_generalizedParetoMeasure ▸ generalizedParetoMeasure_Iio_zero (1 / 3) (1 / 3))
    hcont_X lomaxYMeasure_def measurable_lomaxYPDF.aemeasurable
    (ae_of_all _ lomaxYPDF_nonneg)
    (lomaxYMeasure_eq_generalizedParetoMeasure ▸ generalizedParetoMeasure_Iio_zero (3 / 8) (1 / 2))
    hcont_Y (by norm_num) (by norm_num) hSX hSY hrY relHazardRateOrder_lomaxX_lomaxY
    (by norm_num) (by norm_num) tendsto_hazardRate_div_lomax_zero
    tendsto_hazardRate_div_lomax_atTop psi_two_le_lomax_bound

end ExampleTwo

/-! ### 6. Section 5 Upper-Record Results and Conditional Probability Ratio Analysis -/

section SectionFive

private lemma aemeasurable_upperRecordPDF {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f) (m : ℕ) : AEMeasurable (upperRecordPDF μ f m) := by
  have heq : upperRecordPDF μ f m = fun x ↦
      ((-Real.log (survivalFun μ x)) ^ (m - 1) / ((m - 1).factorial : ℝ)) * f x :=
    funext (upperRecordPDF_def μ f m)
  rw [heq]
  exact (((((Real.measurable_log.comp (measurable_survivalFun μ)).neg).pow_const
    (m - 1)).div_const _).aemeasurable).mul hf

private lemma continuousAt_upperRecordPDF {μ : Measure ℝ}
    (hcont : Continuous (cdf μ)) {f : ℝ → ℝ} {m : ℕ} {t : ℝ}
    (hft : ContinuousAt f t) (hSt : 0 < survivalFun μ t) :
    ContinuousAt (upperRecordPDF μ f m) t := by
  have heq : upperRecordPDF μ f m = fun x ↦
      ((-Real.log (survivalFun μ x)) ^ (m - 1) / ((m - 1).factorial : ℝ)) * f x :=
    funext (upperRecordPDF_def μ f m)
  rw [heq]
  have hS_cont : ContinuousAt (survivalFun μ) t := by
    have heqS : survivalFun μ = fun x ↦ 1 - cdf μ x := funext (survivalFun_def μ)
    rw [heqS]; exact (continuous_const.sub hcont).continuousAt
  exact ((((hS_cont.log hSt.ne').neg.pow (m - 1)).div_const _).mul hft)

/-- IFR inheritance under relative hazard rate order: if `Y_{U_n}` has an increasing failure
rate distribution and `X_{U_m} ⪯_c Y_{U_n}`, then `X_{U_m}` also has an increasing failure rate
distribution. -/
theorem isIFR_upperRecordLaw_of_relHazardRateOrder {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn_f : 0 ≤ᵐ[volume] f) (hcont_f : ContinuousOn f (Set.Ioi 0))
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x))
    (hgm : AEMeasurable g) (hnn_g : 0 ≤ᵐ[volume] g) (hcont_g : ContinuousOn g (Set.Ioi 0))
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hSν : ∀ t > 0, 0 < survivalFun ν t ∧ survivalFun ν t < 1)
    (hrν : ∀ t > 0, 0 < densityHazardRate ν g t)
    (hIFR : isIFR (upperRecordLaw ν n))
    (hrel : relHazardRateOrder (upperRecordLaw μ m) (upperRecordLaw ν n)
      (upperRecordPDF μ f m) (upperRecordPDF ν g n)) :
    isIFR (upperRecordLaw μ m) := by
  have hcont_μ := continuous_cdf_of_eq_withDensity hμ
  have hcont_ν := continuous_cdf_of_eq_withDensity hν
  have hm_law := upperRecordLaw_eq_withDensity hμ hfm hnn_f hm
  have hn_law := upperRecordLaw_eq_withDensity hν hgm hnn_g hn
  have hm_nn : 0 ≤ᵐ[volume] upperRecordPDF μ f m := hnn_f.mono fun _ h ↦ upperRecordPDF_nonneg h
  have hn_nn : 0 ≤ᵐ[volume] upperRecordPDF ν g n := hnn_g.mono fun _ h ↦ upperRecordPDF_nonneg h
  have _ : NullSingletonClass (upperRecordLaw μ m) := by rw [hm_law]; infer_instance
  have _ : NullSingletonClass (upperRecordLaw ν n) := by rw [hn_law]; infer_instance
  rw [isIFR_def]
  refine isIFR_of_relHazardRateLe (isIFR_def.mp hIFR) (relHazardRateOrder_iff.mp hrel)
    (fun t ht ↦ upperRecordPDF_nonneg (hf_nn t ht))
    (fun t ht _ ↦ by
      rw [hazardRate_upperRecordLaw hν hn (hSν t ht).1 (hSν t ht).2]
      exact div_pos (hrν t ht) (xi_pos hn (hSν t ht)))
    (fun t ht _ ↦ survivalFun_upperRecordLaw_pos hcont_ν hn (hSν t ht).1)
    (continuous_survivalFun_of_noAtoms (upperRecordLaw μ m)).continuousOn
    (continuous_survivalFun_of_noAtoms (upperRecordLaw ν n)).continuousOn
    (fun t ht hS ↦ TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hm_law
      (aemeasurable_upperRecordPDF hfm m) hm_nn
      (continuousAt_upperRecordPDF hcont_μ (hcont_f.continuousAt (isOpen_Ioi.mem_nhds ht))
        (survivalFun_pos_of_upperRecordLaw_pos hcont_μ hm hS)))
    (fun t ht hS ↦ TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hn_law
      (aemeasurable_upperRecordPDF hgm n) hn_nn
      (continuousAt_upperRecordPDF hcont_ν (hcont_g.continuousAt (isOpen_Ioi.mem_nhds ht))
        (survivalFun_pos_of_upperRecordLaw_pos hcont_ν hn hS)))

/-- Density of the Lomax(1, 1) law (`S(t) = (1 + t)⁻¹`, `f(t) = (1 + t)⁻²` on `[0, ∞)`). -/
noncomputable def lomaxOnePDF (t : ℝ) : ℝ := if 0 ≤ t then 1 / (1 + t) ^ 2 else 0

/-- Definitional unfolding of `lomaxOnePDF`. -/
theorem lomaxOnePDF_def (t : ℝ) : lomaxOnePDF t = if 0 ≤ t then 1 / (1 + t) ^ 2 else 0 := by rfl

/-- Density of the Lomax(2, 1) law (`S(t) = (1 + t)⁻²`, `g(t) = 2 / (1 + t)³` on `[0, ∞)`). -/
noncomputable def lomaxTwoPDF (t : ℝ) : ℝ := if 0 ≤ t then 2 / (1 + t) ^ 3 else 0

/-- Definitional unfolding of `lomaxTwoPDF`. -/
theorem lomaxTwoPDF_def (t : ℝ) : lomaxTwoPDF t = if 0 ≤ t then 2 / (1 + t) ^ 3 else 0 := by rfl

/-- Lomax(1, 1) probability measure. -/
noncomputable def lomaxOneMeasure : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (lomaxOnePDF t)

/-- Definitional unfolding of `lomaxOneMeasure`. -/
theorem lomaxOneMeasure_def :
    lomaxOneMeasure = volume.withDensity fun t ↦ ENNReal.ofReal (lomaxOnePDF t) := by rfl

/-- Lomax(2, 1) probability measure. -/
noncomputable def lomaxTwoMeasure : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (lomaxTwoPDF t)

/-- Definitional unfolding of `lomaxTwoMeasure`. -/
theorem lomaxTwoMeasure_def :
    lomaxTwoMeasure = volume.withDensity fun t ↦ ENNReal.ofReal (lomaxTwoPDF t) := by rfl

private lemma lomaxOneMeasure_eq_generalizedParetoMeasure :
    lomaxOneMeasure = TauCeti.Probability.generalizedParetoMeasure 1 1 := by
  rw [lomaxOneMeasure_def]
  refine withDensity_eq_generalizedPareto_of_ae
    (fun t ht ↦ by rw [lomaxOnePDF_def, ite_eq_right (not_le.mpr ht)]) fun t ht ↦ ?_
  rw [lomaxOnePDF_def, ite_eq_left ht.le,
    TauCeti.Probability.generalizedParetoPDFReal_of_shape_ne_zero one_pos one_ne_zero ht
      (by linarith)]
  simp only [inv_one, one_mul, div_one]
  rw [show (-1 - 1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
    Real.rpow_natCast, one_div]

private lemma lomaxTwoMeasure_eq_generalizedParetoMeasure :
    lomaxTwoMeasure = TauCeti.Probability.generalizedParetoMeasure (1 / 2) (1 / 2) := by
  rw [lomaxTwoMeasure_def]
  refine withDensity_eq_generalizedPareto_of_ae
    (fun t ht ↦ by rw [lomaxTwoPDF_def, ite_eq_right (not_le.mpr ht)]) fun t ht ↦ ?_
  rw [lomaxTwoPDF_def, ite_eq_left ht.le,
    TauCeti.Probability.generalizedParetoPDFReal_of_shape_ne_zero (by norm_num) (by norm_num) ht
      (by linarith), show 1 + (1 / 2 : ℝ) * t / (1 / 2 : ℝ) = 1 + t by field_simp,
    show -((1 / 2 : ℝ)⁻¹) - 1 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
    Real.rpow_natCast]
  field_simp

/-- `lomaxOneMeasure` is a probability measure. -/
instance isProbabilityMeasure_lomaxOneMeasure : IsProbabilityMeasure lomaxOneMeasure :=
  lomaxOneMeasure_eq_generalizedParetoMeasure ▸
    TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure one_pos 1

/-- `lomaxTwoMeasure` is a probability measure. -/
instance isProbabilityMeasure_lomaxTwoMeasure : IsProbabilityMeasure lomaxTwoMeasure :=
  lomaxTwoMeasure_eq_generalizedParetoMeasure ▸
    TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure (by norm_num) (1 / 2)

private lemma survivalFun_lomaxOneMeasure {t : ℝ} (ht : 0 ≤ t) :
    survivalFun lomaxOneMeasure t = (1 + t)⁻¹ := by
  rw [survivalFun_def, lomaxOneMeasure_eq_generalizedParetoMeasure,
    TauCeti.Probability.cdf_generalizedParetoMeasure_of_shape_ne_zero one_pos one_ne_zero ht
      (by linarith), sub_sub_cancel]
  simp only [one_mul, div_one, Real.rpow_neg_one]

private lemma survivalFun_lomaxTwoMeasure {t : ℝ} (ht : 0 ≤ t) :
    survivalFun lomaxTwoMeasure t = ((1 + t) ^ 2)⁻¹ := by
  rw [survivalFun_def, lomaxTwoMeasure_eq_generalizedParetoMeasure,
    TauCeti.Probability.cdf_generalizedParetoMeasure_of_shape_ne_zero (by norm_num) (by norm_num)
      ht (by linarith), sub_sub_cancel,
    show 1 + (1 / 2 : ℝ) * t / (1 / 2 : ℝ) = 1 + t by field_simp,
    show -1 / (1 / 2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
    Real.rpow_natCast]

/-- Conditional interval probability identity: for any probability measure `σ` and `0 ≤ δ`,
`P(Z ≤ t + δ | Z > t) = (S_σ(t) - S_σ(t + δ)) / S_σ(t)`. -/
theorem cond_Iic_add_Ioi_eq (σ : Measure ℝ) [IsProbabilityMeasure σ] {t δ : ℝ} (hδ : 0 ≤ δ) :
    (σ[|Set.Ioi t]).real (Set.Iic (t + δ)) =
      (survivalFun σ t - survivalFun σ (t + δ)) / survivalFun σ t := by
  have hinter : Set.Ioi t ∩ Set.Iic (t + δ) = Set.Ioc t (t + δ) := by ext x; simp
  rw [measureReal_def, ProbabilityTheory.cond_apply measurableSet_Ioi σ (Set.Iic (t + δ)),
    ENNReal.toReal_mul, ENNReal.toReal_inv, hinter, ← measureReal_def, ← measureReal_def,
    ← survivalFun_eq_measureReal_Ioi,
    Measure.measureReal_Ioc_eq_cdf_sub σ (le_add_of_nonneg_right hδ),
    inv_mul_eq_div, survivalFun_def, survivalFun_def]
  ring

/-- Finite-`δ` counterexample to conditional failure-probability ratio monotonicity for every
`δ > 0`: on `lomaxOneMeasure` (`S_X(t) = (1 + t)⁻¹`) and `lomaxTwoMeasure`
(`S_Y(t) = (1 + t)⁻²`) with `m = n = 1`, `X_{U_1} ⪯_c Y_{U_1}` holds (`h_X / h_Y = 1 / 2`),
yet for every `δ > 0` and every `0 ≤ t₁ < t₂`, the conditional failure-probability ratio
`P(X_{U_1} ≤ t + δ | X_{U_1} > t) / P(Y_{U_1} ≤ t + δ | Y_{U_1} > t)` equals
`(1 + t + δ) / (2 * (1 + t) + δ)` and strictly decreases from `t₁` to `t₂` (in particular
dropping from `(2 + δ) / (4 + δ)` at `t₁ = 1` to `(3 + δ) / (6 + δ)` at `t₂ = 2`). -/
theorem errata_line604_counterexample :
    IsProbabilityMeasure lomaxOneMeasure ∧ IsProbabilityMeasure lomaxTwoMeasure ∧
    lomaxOneMeasure (Set.Iio 0) = 0 ∧ lomaxTwoMeasure (Set.Iio 0) = 0 ∧
    relHazardRateOrder (upperRecordLaw lomaxOneMeasure 1) (upperRecordLaw lomaxTwoMeasure 1)
      (upperRecordPDF lomaxOneMeasure lomaxOnePDF 1)
      (upperRecordPDF lomaxTwoMeasure lomaxTwoPDF 1) ∧
    (∀ ⦃t δ : ℝ⦄, 0 ≤ t → 0 < δ →
      (upperRecordLaw lomaxOneMeasure 1)[|Set.Ioi t].real (Set.Iic (t + δ)) /
        (upperRecordLaw lomaxTwoMeasure 1)[|Set.Ioi t].real (Set.Iic (t + δ)) =
        (1 + t + δ) / (2 * (1 + t) + δ)) ∧
    (∀ ⦃t₁ t₂ δ : ℝ⦄, 0 ≤ t₁ → t₁ < t₂ → 0 < δ →
      (upperRecordLaw lomaxOneMeasure 1)[|Set.Ioi t₂].real (Set.Iic (t₂ + δ)) /
        (upperRecordLaw lomaxTwoMeasure 1)[|Set.Ioi t₂].real (Set.Iic (t₂ + δ)) <
      (upperRecordLaw lomaxOneMeasure 1)[|Set.Ioi t₁].real (Set.Iic (t₁ + δ)) /
        (upperRecordLaw lomaxTwoMeasure 1)[|Set.Ioi t₁].real (Set.Iic (t₁ + δ))) ∧
    (∀ ⦃δ : ℝ⦄, 0 < δ →
      (upperRecordLaw lomaxOneMeasure 1)[|Set.Ioi (1 : ℝ)].real (Set.Iic (1 + δ)) /
        (upperRecordLaw lomaxTwoMeasure 1)[|Set.Ioi (1 : ℝ)].real (Set.Iic (1 + δ)) =
          (2 + δ) / (4 + δ) ∧
      (upperRecordLaw lomaxOneMeasure 1)[|Set.Ioi (2 : ℝ)].real (Set.Iic (2 + δ)) /
        (upperRecordLaw lomaxTwoMeasure 1)[|Set.Ioi (2 : ℝ)].real (Set.Iic (2 + δ)) =
          (3 + δ) / (6 + δ) ∧
      (upperRecordLaw lomaxOneMeasure 1)[|Set.Ioi (2 : ℝ)].real (Set.Iic (2 + δ)) /
        (upperRecordLaw lomaxTwoMeasure 1)[|Set.Ioi (2 : ℝ)].real (Set.Iic (2 + δ)) <
      (upperRecordLaw lomaxOneMeasure 1)[|Set.Ioi (1 : ℝ)].real (Set.Iic (1 + δ)) /
        (upperRecordLaw lomaxTwoMeasure 1)[|Set.Ioi (1 : ℝ)].real (Set.Iic (1 + δ))) := by
  have hIio₁ := lomaxOneMeasure_eq_generalizedParetoMeasure ▸ generalizedParetoMeasure_Iio_zero 1 1
  have hIio₂ :=
    lomaxTwoMeasure_eq_generalizedParetoMeasure ▸ generalizedParetoMeasure_Iio_zero (1 / 2) (1 / 2)
  have hcont₁ := continuous_cdf_of_eq_withDensity lomaxOneMeasure_def
  have hcont₂ := continuous_cdf_of_eq_withDensity lomaxTwoMeasure_def
  have hrel : relHazardRateOrder (upperRecordLaw lomaxOneMeasure 1)
      (upperRecordLaw lomaxTwoMeasure 1)
      (upperRecordPDF lomaxOneMeasure lomaxOnePDF 1)
      (upperRecordPDF lomaxTwoMeasure lomaxTwoPDF 1) := by
    rw [relHazardRateOrder_iff, relHazardRateLe_iff]
    intro s hs t ht _
    dsimp only
    rw [hazardRate_upperRecordLaw_one hcont₁, hazardRate_upperRecordLaw_one hcont₂,
      hazardRate_upperRecordLaw_one hcont₁, hazardRate_upperRecordLaw_one hcont₂,
      densityHazardRate_def, densityHazardRate_def, densityHazardRate_def, densityHazardRate_def,
      survivalFun_lomaxOneMeasure hs.1, survivalFun_lomaxTwoMeasure hs.1,
      survivalFun_lomaxOneMeasure ht.1, survivalFun_lomaxTwoMeasure ht.1]
    simp only [lomaxOnePDF_def, lomaxTwoPDF_def, hs.1, ht.1, ↓reduceIte]
    rw [show (1 / (1 + s) ^ 2 / (1 + s)⁻¹) / (2 / (1 + s) ^ 3 / ((1 + s) ^ 2)⁻¹) = 1 / 2 by
        have : (1 + s) ≠ 0 := by linarith [hs.1]
        field_simp [this],
      show (1 / (1 + t) ^ 2 / (1 + t)⁻¹) / (2 / (1 + t) ^ 3 / ((1 + t) ^ 2)⁻¹) = 1 / 2 by
        have : (1 + t) ≠ 0 := by linarith [ht.1]
        field_simp [this]]
  have hr_eq : ∀ ⦃t δ : ℝ⦄, 0 ≤ t → 0 < δ →
      (upperRecordLaw lomaxOneMeasure 1)[|Set.Ioi t].real (Set.Iic (t + δ)) /
        (upperRecordLaw lomaxTwoMeasure 1)[|Set.Ioi t].real (Set.Iic (t + δ)) =
        (1 + t + δ) / (2 * (1 + t) + δ) := fun {t δ} ht hδ ↦ by
    rw [cond_Iic_add_Ioi_eq _ hδ.le, cond_Iic_add_Ioi_eq _ hδ.le,
      survivalFun_upperRecordLaw_one hcont₁, survivalFun_upperRecordLaw_one hcont₁,
      survivalFun_upperRecordLaw_one hcont₂, survivalFun_upperRecordLaw_one hcont₂,
      survivalFun_lomaxOneMeasure ht, survivalFun_lomaxOneMeasure (by linarith),
      survivalFun_lomaxTwoMeasure ht, survivalFun_lomaxTwoMeasure (by linarith)]
    have h1t : (1 + t) ≠ 0 := by linarith
    have h1td : (1 + (t + δ)) ≠ 0 := by linarith
    have h2td : (2 * (1 + t) + δ) ≠ 0 := by linarith
    have hnum : ((1 + t)⁻¹ - (1 + (t + δ))⁻¹) / (1 + t)⁻¹ = δ / (1 + t + δ) := by
      field_simp [h1t, h1td]; ring
    have hden : (((1 + t) ^ 2)⁻¹ - ((1 + (t + δ)) ^ 2)⁻¹) / ((1 + t) ^ 2)⁻¹ =
        δ * (2 * (1 + t) + δ) / (1 + t + δ) ^ 2 := by
      field_simp [h1t, h1td]; ring
    rw [hnum, hden]
    field_simp [hδ.ne', h1td, h2td]
  have hlt : ∀ ⦃t₁ t₂ δ : ℝ⦄, 0 ≤ t₁ → t₁ < t₂ → 0 < δ →
      (upperRecordLaw lomaxOneMeasure 1)[|Set.Ioi t₂].real (Set.Iic (t₂ + δ)) /
        (upperRecordLaw lomaxTwoMeasure 1)[|Set.Ioi t₂].real (Set.Iic (t₂ + δ)) <
      (upperRecordLaw lomaxOneMeasure 1)[|Set.Ioi t₁].real (Set.Iic (t₁ + δ)) /
        (upperRecordLaw lomaxTwoMeasure 1)[|Set.Ioi t₁].real (Set.Iic (t₁ + δ)) :=
    fun {t₁ t₂ δ} ht₁ ht₁₂ hδ ↦ by
      rw [hr_eq (ht₁.trans ht₁₂.le) hδ, hr_eq ht₁ hδ,
        div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  refine ⟨inferInstance, inferInstance, hIio₁, hIio₂, hrel, hr_eq, hlt, fun {δ} hδ ↦ ?_⟩
  refine ⟨?_, ?_, hlt zero_le_one one_lt_two hδ⟩
  · rw [hr_eq zero_le_one hδ]; ring_nf
  · rw [hr_eq zero_le_two hδ]; ring_nf

private lemma tendsto_survivalFun_slope_upperRecord {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn_f : 0 ≤ᵐ[volume] f) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (hcont_f : ContinuousAt f t) (hSt : 0 < survivalFun μ t) :
    Tendsto (fun δ : ℝ ↦
      ((survivalFun (upperRecordLaw μ m) t - survivalFun (upperRecordLaw μ m) (t + δ)) /
        survivalFun (upperRecordLaw μ m) t) / δ)
      (𝓝[>] 0) (𝓝 (densityHazardRate (upperRecordLaw μ m) (upperRecordPDF μ f m) t)) := by
  have hcont_μ := continuous_cdf_of_eq_withDensity hμ
  have hm_law := upperRecordLaw_eq_withDensity hμ hfm hnn_f hm
  have hc := TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hm_law
    (aemeasurable_upperRecordPDF (μ := μ) hfm m) (hnn_f.mono fun _ h ↦ upperRecordPDF_nonneg h)
    (continuousAt_upperRecordPDF hcont_μ hcont_f hSt)
  have hderiv : HasDerivAt (survivalFun (upperRecordLaw μ m)) (-upperRecordPDF μ f m t) t := by
    have heq : survivalFun (upperRecordLaw μ m) = fun x ↦ 1 - cdf (upperRecordLaw μ m) x :=
      funext (survivalFun_def _)
    simpa only [heq] using hc.const_sub 1
  have hslope :=
    (hderiv.tendsto_slope_zero_right.neg).div_const (survivalFun (upperRecordLaw μ m) t)
  rw [neg_neg, ← densityHazardRate_def] at hslope
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [smul_eq_mul]; field_simp [hδ.ne']; ring

/-- Infinitesimal repair for conditional failure-probability ratios: as `δ → 0⁺`,
`P(X_{U_m} ≤ t + δ | X_{U_m} > t) / P(Y_{U_n} ≤ t + δ | Y_{U_n} > t)` converges to
`densityHazardRate (upperRecordLaw μ m) ... t / densityHazardRate (upperRecordLaw ν n) ... t`. -/
theorem errata_line604_infinitesimal_repair {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn_f : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x))
    (hgm : AEMeasurable g) (hnn_g : 0 ≤ᵐ[volume] g)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {t : ℝ}
    (hcont_f : ContinuousAt f t) (hcont_g : ContinuousAt g t)
    (hSμt : 0 < survivalFun μ t) (hSνt : 0 < survivalFun ν t)
    (hrνt : 0 < densityHazardRate (upperRecordLaw ν n) (upperRecordPDF ν g n) t) :
    Tendsto (fun δ : ℝ ↦
      ((survivalFun (upperRecordLaw μ m) t - survivalFun (upperRecordLaw μ m) (t + δ)) /
        survivalFun (upperRecordLaw μ m) t) /
      ((survivalFun (upperRecordLaw ν n) t - survivalFun (upperRecordLaw ν n) (t + δ)) /
        survivalFun (upperRecordLaw ν n) t))
      (𝓝[>] 0)
      (𝓝 (densityHazardRate (upperRecordLaw μ m) (upperRecordPDF μ f m) t /
        densityHazardRate (upperRecordLaw ν n) (upperRecordPDF ν g n) t)) := by
  have htend_μ := tendsto_survivalFun_slope_upperRecord hμ hfm hnn_f hm hcont_f hSμt
  have htend_ν := tendsto_survivalFun_slope_upperRecord hν hgm hnn_g hn hcont_g hSνt
  refine (htend_μ.div htend_ν hrνt.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  dsimp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ hδ.ne']

/-- Under `X_{U_m} ⪯_c Y_{U_n}`, the `δ → 0⁺` infinitesimal limits from
`errata_line604_infinitesimal_repair` are monotone nondecreasing in `t`. -/
theorem errata_line604_infinitesimal_repair_monotone {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    {m n : ℕ} (hm : 1 ≤ m)
    (hrel : relHazardRateOrder (upperRecordLaw μ m) (upperRecordLaw ν n)
      (upperRecordPDF μ f m) (upperRecordPDF ν g n))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hSμ₁ : 0 < survivalFun μ t₁) (hSμ₂ : 0 < survivalFun μ t₂)
    (hrν₁ : 0 < densityHazardRate (upperRecordLaw ν n) (upperRecordPDF ν g n) t₁)
    (hrν₂ : 0 < densityHazardRate (upperRecordLaw ν n) (upperRecordPDF ν g n) t₂) :
    densityHazardRate (upperRecordLaw μ m) (upperRecordPDF μ f m) t₁ /
        densityHazardRate (upperRecordLaw ν n) (upperRecordPDF ν g n) t₁ ≤
      densityHazardRate (upperRecordLaw μ m) (upperRecordPDF μ f m) t₂ /
        densityHazardRate (upperRecordLaw ν n) (upperRecordPDF ν g n) t₂ := by
  have hcont_μ := continuous_cdf_of_eq_withDensity hμ
  exact (relHazardRateLe_iff.mp (relHazardRateOrder_iff.mp hrel))
    ⟨ht₁, survivalFun_upperRecordLaw_pos hcont_μ hm hSμ₁, hrν₁⟩
    ⟨ht₁.trans ht₁₂, survivalFun_upperRecordLaw_pos hcont_μ hm hSμ₂, hrν₂⟩ ht₁₂

end SectionFive

end Papers.arxiv_2406_15196
