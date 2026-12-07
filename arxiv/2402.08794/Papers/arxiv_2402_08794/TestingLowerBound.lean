module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John C. Duchi, Saminul Haque, "An
   information-theoretic lower bound in time-uniform estimation", arXiv:2402.08794 (v2),
   https://arxiv.org/abs/2402.08794. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2402_08794.Defs
public import Papers.arxiv_2402_08794.Reduction

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.SubSigma
import Mathlib.Analysis.PSeries
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Information-Theoretic Testing Lower Bound and Time-Uniform Estimation Corollary

This module formalizes Section 2.2 (`sections/testing-lb.tex`) and its
supporting lemmas
from `arXiv:2402.08794v2`.

## Main declarations

- `Papers.arxiv_2402_08794.le_cam_two_point`,
  `Papers.arxiv_2402_08794.bretagnolle_huber`,
  `Papers.arxiv_2402_08794.le_cam_bretagnolle_huber`: Le Cam's two-point inequality and the
  Bretagnolle–Huber total-variation and event-error bounds.
- `Papers.arxiv_2402_08794.mul_toReal_klDiv_cond_cond_le`,
  `Papers.arxiv_2402_08794.toReal_klDiv_cond_cond_le`,
  `Papers.arxiv_2402_08794.klDiv_cond_cond_le`: KL divergence bound between conditioned
  probability measures `P[|S]` and `Q[|S]`.
- `Papers.arxiv_2402_08794.condErr`,
  `Papers.arxiv_2402_08794.indiv_cond_err_lb`,
  `Papers.arxiv_2402_08794.cond_err_lb`,
  `Papers.arxiv_2402_08794.cond_err_ub`: sequential conditional error probability and its
  prefix-averaged lower bound and time-uniform series upper bound.
- `Papers.arxiv_2402_08794.det_testing_lower_bound`,
  `Papers.arxiv_2402_08794.testing_lower_bound`: Theorem 1 for
  deterministic and randomized sequential tests.
- `Papers.arxiv_2402_08794.estimation_lower_bound`,
  `Papers.arxiv_2402_08794.estimation_lower_bound_floor`: Corollary 2.1
  combining Proposition 1 and Theorem 1.

## Source correspondence

- `arXiv:2402.08794v2`:
  - `lemmas/le-cam-st.tex`: `le_cam_two_point`, `le_cam_two_point_compl`.
  - `lemmas/bh-st.tex`: `bretagnolle_huber`, `le_cam_bretagnolle_huber`.
  - `lemmas/kl-cond-st.tex`, `lemmas/kl-cond-pf.tex`:
    `mul_toReal_klDiv_cond_cond_le`, `toReal_klDiv_cond_cond_le`, `klDiv_cond_cond_le`.
  - `sections/testing-lb.tex` & `lemmas/indiv-cond-err-lb-{st,pf}.tex`: `condErr`,
    `indiv_cond_err_lb`.
  - `lemmas/cond-err-lb-{st,pf}.tex`: `cond_err_lb`.
  - `lemmas/cond-err-ub-{st,pf}.tex`: `cond_err_sum_le`,
    `cond_err_ub`.
  - `sections/testing-lb.tex`:
    `det_testing_lower_bound`, `testing_lower_bound`, `estimation_lower_bound`,
    `estimation_lower_bound_floor`.

## Formalization Notes

- `sections/testing-lb.tex:5-6` defines distribution closeness with a 1-index offset
  (`v_{1:k} = v'_{1:k}`); Theorem 1 and Corollary 2.1 use `HasDistributionCloseness` (`v_{1:k-1} =
  v'_{1:k-1}` in 1-indexed notation), matching `lemmas/indiv-cond-err-lb-pf.tex`.
- `lemmas/indiv-cond-err-lb-pf.tex:18` embeds `A_b × \tilde{𝒳}^{n_k - n_{k-1}}`, which implicitly
  requires `Monotone n` and `∀ k, 1 ≤ n k`; both are explicit hypotheses here (and hold
  automatically for `reductionSampleSize t δ` when `δ` is antitone).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_08794

section TwoPointAndCondKL

/-- **Le Cam's two-point method**: for probability measures `P, Q` and
any measurable event `S`, `1 - tvDist P Q / 2 ≤ P.real S + Q.real Sᶜ` (where `tvDist P Q` is the
signed-measure total variation norm in `[0, 2]`, twice the `[0, 1]` total variation distance). -/
theorem le_cam_two_point {𝒳 : Type*} [MeasurableSpace 𝒳] (P Q : Measure 𝒳)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {S : Set 𝒳} (hS : MeasurableSet S) :
    1 - tvDist P Q / 2 ≤ P.real S + Q.real Sᶜ := by
  have htv_event : Q S ≤ P S + etvDist Q P / 2 := by
    refine (etvDist_le_two_mul_iff (μ := Q) (ν := P) (by simp)).mp ?_ S hS
    rw [ENNReal.mul_div_cancel (by norm_num) (by simp)]
  have hdiv_ne : etvDist Q P / 2 ≠ ∞ := ENNReal.div_ne_top (etvDist_ne_top Q P) (by norm_num)
  have htv_real : Q.real S ≤ P.real S + tvDist P Q / 2 := by
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P S, hdiv_ne⟩) htv_event
    rwa [ENNReal.toReal_add (measure_ne_top P S) hdiv_ne, ENNReal.toReal_div,
      ENNReal.toReal_ofNat, ← tvDist, tvDist_comm] at hr
  have hP := probReal_add_probReal_compl (μ := P) hS
  have hQ := probReal_add_probReal_compl (μ := Q) hS
  linarith

/-- Complement form of Le Cam's two-point method: `1 - tvDist P Q / 2 ≤ P.real Sᶜ + Q.real S`. -/
theorem le_cam_two_point_compl {𝒳 : Type*} [MeasurableSpace 𝒳] (P Q : Measure 𝒳)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {S : Set 𝒳} (hS : MeasurableSet S) :
    1 - tvDist P Q / 2 ≤ P.real Sᶜ + Q.real S := by
  simpa only [compl_compl] using le_cam_two_point P Q hS.compl

/-- **Bretagnolle–Huber inequality**: for probability measures `P, Q` with
`klDiv P Q ≠ ∞`, `tvDist P Q / 2 ≤ 1 - (1 / 2) * Real.exp (-(klDiv P Q).toReal)`. -/
theorem bretagnolle_huber {𝒳 : Type*} [MeasurableSpace 𝒳] (P Q : Measure 𝒳)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hfin : klDiv P Q ≠ ∞) :
    tvDist P Q / 2 ≤ 1 - (1 / 2 : ℝ) * Real.exp (-(klDiv P Q).toReal) := by
  set z := Real.exp (-(klDiv P Q).toReal)
  have hz_le : z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
  have hsub_nn : 0 ≤ 1 - z := sub_nonneg.mpr hz_le
  have hsq : (tvDist P Q / 2) ^ 2 ≤ (√(1 - z)) ^ 2 := by
    rw [Real.sq_sqrt hsub_nn]
    linarith [tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv hfin]
  have htv : tvDist P Q / 2 ≤ √(1 - z) := le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  have hsqrt : √(1 - z) ≤ 1 - (1 / 2 : ℝ) * z := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - (1 / 2 : ℝ) * z)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z])
  exact htv.trans hsqrt

/-- Combined Le Cam–Bretagnolle–Huber testing error bound:
`(1 / 2) * Real.exp (-(klDiv P Q).toReal) ≤ P.real S + Q.real Sᶜ`. -/
theorem le_cam_bretagnolle_huber {𝒳 : Type*} [MeasurableSpace 𝒳] (P Q : Measure 𝒳)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hfin : klDiv P Q ≠ ∞)
    {S : Set 𝒳} (hS : MeasurableSet S) :
    (1 / 2 : ℝ) * Real.exp (-(klDiv P Q).toReal) ≤ P.real S + Q.real Sᶜ := by
  simpa only [compl_compl, one_div] using
    half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add (μ := P) (ν := Q) hfin hS.compl

private lemma cond_absolutelyContinuous_cond {𝒳 : Type*} [MeasurableSpace 𝒳] {P Q : Measure 𝒳}
    [IsFiniteMeasure Q] (hPQ : P ≪ Q) (S : Set 𝒳) : P[|S] ≪ Q[|S] := by
  refine Measure.AbsolutelyContinuous.mk fun A hA_meas hA ↦ ?_
  simp only [ProbabilityTheory.cond, smul_apply, smul_eq_mul, mul_eq_zero,
    ENNReal.inv_eq_zero, measure_ne_top, false_or, Measure.restrict_apply hA_meas] at hA ⊢
  exact Or.inr (hPQ hA)

private lemma llr_cond_cond_ae_eq {𝒳 : Type*} [MeasurableSpace 𝒳] {P Q : Measure 𝒳}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {S : Set 𝒳} (hS : MeasurableSet S)
    (hPS : P S ≠ 0) (hPQ : P ≪ Q) :
    llr (P[|S]) (Q[|S]) =ᵐ[P[|S]] fun x ↦ Real.log (Q.real S / P.real S) + llr P Q x := by
  have hQS : Q S ≠ 0 := fun h0 ↦ hPS (hPQ h0)
  have hac_PQ : P[|S] ≪ Q := cond_absolutelyContinuous.trans hPQ
  have hchain : (P[|S]).rnDeriv (Q[|S]) * (Q[|S]).rnDeriv Q =ᵐ[Q] (P[|S]).rnDeriv Q :=
    Measure.rnDeriv_mul_rnDeriv (cond_absolutelyContinuous_cond hPQ S)
  have hP_rn : (P[|S]).rnDeriv Q =ᵐ[Q] (P S)⁻¹ • S.indicator (P.rnDeriv Q) := by
    have h1 : (P[|S]).rnDeriv Q =ᵐ[Q] (P S)⁻¹ • (P.restrict S).rnDeriv Q := by
      simpa [ProbabilityTheory.cond] using
        Measure.rnDeriv_smul_left_of_ne_top (P.restrict S) Q (ENNReal.inv_ne_top.mpr hPS)
    filter_upwards [h1, Measure.rnDeriv_restrict P Q hS] with x hx1 hx2
    simp [hx1, hx2]
  have hQ_rn : (Q[|S]).rnDeriv Q =ᵐ[Q] (Q S)⁻¹ • S.indicator 1 := by
    have h1 : (Q[|S]).rnDeriv Q =ᵐ[Q] (Q S)⁻¹ • (Q.restrict S).rnDeriv Q := by
      simpa [ProbabilityTheory.cond] using
        Measure.rnDeriv_smul_left_of_ne_top (Q.restrict S) Q (ENNReal.inv_ne_top.mpr hQS)
    filter_upwards [h1, Measure.rnDeriv_restrict Q Q hS, Measure.rnDeriv_self Q] with x hx1 hx2 hx3
    by_cases hx : x ∈ S <;> simp [hx1, hx2, hx3, hx]
  filter_upwards [ae_cond_mem hS, hac_PQ.ae_le hchain, hac_PQ.ae_le hP_rn, hac_PQ.ae_le hQ_rn,
    cond_absolutelyContinuous.ae_le (Measure.rnDeriv_pos hPQ),
    hac_PQ.ae_le (Measure.rnDeriv_lt_top P Q)] with x hxS hch hPr hQr hx_pos hx_top
  have hp_pos : 0 < P.real S := ENNReal.toReal_pos hPS (measure_ne_top P S)
  have hq_pos : 0 < Q.real S := ENNReal.toReal_pos hQS (measure_ne_top Q S)
  have hmul_eq : ((P[|S]).rnDeriv (Q[|S]) x).toReal * (Q.real S)⁻¹ =
      (P.real S)⁻¹ * (P.rnDeriv Q x).toReal := by
    have h1 := congrArg ENNReal.toReal (hch : _)
    simp only [Pi.mul_apply, hPr, hQr, Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hxS,
      Pi.one_apply, mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv] at h1
    exact h1
  have hrn_eq : ((P[|S]).rnDeriv (Q[|S]) x).toReal =
      (Q.real S / P.real S) * (P.rnDeriv Q x).toReal := by
    calc ((P[|S]).rnDeriv (Q[|S]) x).toReal
        = (((P[|S]).rnDeriv (Q[|S]) x).toReal * (Q.real S)⁻¹) * Q.real S := by
          rw [mul_assoc, inv_mul_cancel₀ hq_pos.ne', mul_one]
      _ = ((P.real S)⁻¹ * (P.rnDeriv Q x).toReal) * Q.real S := by rw [hmul_eq]
      _ = (Q.real S / P.real S) * (P.rnDeriv Q x).toReal := by ring
  change Real.log ((P[|S]).rnDeriv (Q[|S]) x).toReal =
    Real.log (Q.real S / P.real S) + Real.log (P.rnDeriv Q x).toReal
  rw [hrn_eq, Real.log_mul (div_pos hq_pos hp_pos).ne'
    (ENNReal.toReal_pos hx_pos.ne' hx_top.ne).ne']

/-- **KL divergence of conditional distributions (`lemmas/kl-cond-st.tex`, real product form)**:
`P.real S * (klDiv (P[|S]) (Q[|S])).toReal ≤ (klDiv P Q).toReal`. -/
theorem mul_toReal_klDiv_cond_cond_le {𝒳 : Type*} [MeasurableSpace 𝒳] (P Q : Measure 𝒳)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {S : Set 𝒳} (hS : MeasurableSet S)
    (hPS : P S ≠ 0) (hfin : klDiv P Q ≠ ∞) :
    P.real S * (klDiv (P[|S]) (Q[|S])).toReal ≤ (klDiv P Q).toReal := by
  obtain ⟨hPQ, hllr⟩ := klDiv_ne_top_iff.mp hfin
  have hQS : Q S ≠ 0 := fun h0 ↦ hPS (hPQ h0)
  have hPS_prob : IsProbabilityMeasure (P[|S]) := cond_isProbabilityMeasure hPS
  have hQS_prob : IsProbabilityMeasure (Q[|S]) := cond_isProbabilityMeasure hQS
  have h_on : Integrable (llr P Q) (P[|S]) :=
    (hllr.integrableOn (s := S)).smul_measure (ENNReal.inv_ne_top.mpr hPS)
  have hcond_eq : (klDiv (P[|S]) (Q[|S])).toReal =
      Real.log (Q.real S / P.real S) + (P.real S)⁻¹ * ∫ x in S, llr P Q x ∂P := by
    rw [toReal_klDiv_of_measure_eq (cond_absolutelyContinuous_cond hPQ S) (by simp),
      integral_congr_ae (llr_cond_cond_ae_eq hS hPS hPQ),
      integral_add (integrable_const _) h_on, integral_const, probReal_univ, smul_eq_mul, one_mul]
    congr 1; simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv]; rfl
  have hp_pos : 0 < P.real S := ENNReal.toReal_pos hPS (measure_ne_top P S)
  have hq_pos : 0 < Q.real S := ENNReal.toReal_pos hQS (measure_ne_top Q S)
  have hmul_cond : P.real S * (klDiv (P[|S]) (Q[|S])).toReal =
      P.real S * Real.log (Q.real S / P.real S) + ∫ x in S, llr P Q x ∂P := by
    rw [hcond_eq, mul_add, ← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
  have hkl_split : (klDiv P Q).toReal =
      ∫ x in S, llr P Q x ∂P + ∫ x in Sᶜ, llr P Q x ∂P := by
    rw [toReal_klDiv_of_measure_eq hPQ (by simp), integral_add_compl hS hllr]
  by_cases hPSc : P Sᶜ = 0
  · have hp1 : P.real S = 1 := by
      have h0 : P.real Sᶜ = 0 := by simp [Measure.real, hPSc]
      linarith [probReal_add_probReal_compl (μ := P) hS]
    have hint_c0 : ∫ x in Sᶜ, llr P Q x ∂P = 0 := setIntegral_measure_zero _ hPSc
    have hlog_nonpos : Real.log (Q.real S / P.real S) ≤ 0 := by
      rw [hp1, div_one]
      exact Real.log_nonpos hq_pos.le measureReal_le_one
    simp only [hp1, one_mul, div_one] at hmul_cond hlog_nonpos ⊢
    linarith
  · have hPSc_prob : IsProbabilityMeasure (P[|Sᶜ]) := cond_isProbabilityMeasure hPSc
    have hPSc_pos : 0 < P.real Sᶜ := ENNReal.toReal_pos hPSc (measure_ne_top P Sᶜ)
    have hPSc_real_eq : (P[|Sᶜ]).real Sᶜ = 1 := by
      simp only [Measure.real, ProbabilityTheory.cond_apply hS.compl, Set.inter_self,
        ENNReal.toReal_mul, ENNReal.toReal_inv]
      exact inv_mul_cancel₀ hPSc_pos.ne'
    obtain ⟨hQSc_pos, hneg_log⟩ := measureReal_pos_and_neg_log_le_toReal_klDiv hS.compl
      (klDiv_cond_ne_top hS.compl hPSc hfin) hPSc_real_eq
    have hcond_c := toReal_klDiv_cond hS.compl hPSc hfin
    have hcompl_bound : P.real Sᶜ * Real.log (P.real Sᶜ / Q.real Sᶜ) ≤ ∫ x in Sᶜ, llr P Q x ∂P := by
      have hmul_c := mul_le_mul_of_nonneg_left (hneg_log.trans_eq hcond_c) hPSc_pos.le
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hPSc_pos.ne', one_mul] at hmul_c
      rw [Real.log_div hPSc_pos.ne' hQSc_pos.ne']
      linarith
    have hp_compl : 1 - P.real S = P.real Sᶜ := by
      linarith [probReal_add_probReal_compl (μ := P) hS]
    have hq_compl : 1 - Q.real S = Q.real Sᶜ := by
      linarith [probReal_add_probReal_compl (μ := Q) hS]
    have hp_lt1 : P.real S < 1 := by linarith
    have hq_lt1 : Q.real S < 1 := by linarith
    have hbin_nonneg : 0 ≤ P.real S * Real.log (P.real S / Q.real S) +
        P.real Sᶜ * Real.log (P.real Sᶜ / Q.real Sᶜ) := by
      let p0 : unitInterval := ⟨P.real S, ⟨hp_pos.le, hp_lt1.le⟩⟩
      let q0 : unitInterval := ⟨Q.real S, ⟨hq_pos.le, hq_lt1.le⟩⟩
      by_cases hpq_eq : p0 = q0
      · have hsr : P.real S = Q.real S := congrArg (fun x : unitInterval ↦ (x : ℝ)) hpq_eq
        have hscr : P.real Sᶜ = Q.real Sᶜ := by linarith
        simp [hsr, hscr]
      · have hbin_pos : 0 < binaryKL p0 q0 :=
          pos_iff_ne_zero.mpr (mt binaryKL_eq_zero_iff.mp hpq_eq)
        rw [binaryKL_of_pos_of_lt_one p0 hq_pos hq_lt1, ENNReal.ofReal_pos,
          hp_compl, hq_compl] at hbin_pos
        linarith
    have hlog_neg : P.real S * Real.log (Q.real S / P.real S) =
        -(P.real S * Real.log (P.real S / Q.real S)) := by
      rw [← inv_div, Real.log_inv, mul_neg]
    linarith

/-- **KL divergence of conditional distributions (`lemmas/kl-cond-st.tex`, real quotient form)**:
`(klDiv (P[|S]) (Q[|S])).toReal ≤ (P.real S)⁻¹ * (klDiv P Q).toReal`. -/
theorem toReal_klDiv_cond_cond_le {𝒳 : Type*} [MeasurableSpace 𝒳] (P Q : Measure 𝒳)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {S : Set 𝒳} (hS : MeasurableSet S)
    (hPS : P S ≠ 0) (hfin : klDiv P Q ≠ ∞) :
    (klDiv (P[|S]) (Q[|S])).toReal ≤ (P.real S)⁻¹ * (klDiv P Q).toReal := by
  have hp_pos : 0 < P.real S := ENNReal.toReal_pos hPS (measure_ne_top P S)
  have hmul := mul_toReal_klDiv_cond_cond_le P Q hS hPS hfin
  have h := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hp_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul] at h

/-- **KL divergence of conditional distributions (`lemmas/kl-cond-st.tex`, bounded form)**:
if `klDiv P Q ≤ ENNReal.ofReal D` and `P S ≠ 0`, then
`klDiv (P[|S]) (Q[|S]) ≤ ENNReal.ofReal ((P.real S)⁻¹ * D)`. -/
theorem klDiv_cond_cond_le {𝒳 : Type*} [MeasurableSpace 𝒳] (P Q : Measure 𝒳)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {S : Set 𝒳} (hS : MeasurableSet S)
    (hPS : P S ≠ 0) {D : ℝ} (hD : klDiv P Q ≤ ENNReal.ofReal D) :
    klDiv (P[|S]) (Q[|S]) ≤ ENNReal.ofReal ((P.real S)⁻¹ * D) := by
  have hfin : klDiv P Q ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD
  obtain ⟨hPQ, hllr⟩ := klDiv_ne_top_iff.mp hfin
  have hQS : Q S ≠ 0 := fun h0 ↦ hPS (hPQ h0)
  have hPS_prob : IsProbabilityMeasure (P[|S]) := cond_isProbabilityMeasure hPS
  have hQS_prob : IsProbabilityMeasure (Q[|S]) := cond_isProbabilityMeasure hQS
  have h_on : Integrable (llr P Q) (P[|S]) :=
    (hllr.integrableOn (s := S)).smul_measure (ENNReal.inv_ne_top.mpr hPS)
  have hcond_fin : klDiv (P[|S]) (Q[|S]) ≠ ∞ := by
    refine klDiv_ne_top_iff.mpr ⟨cond_absolutelyContinuous_cond hPQ S, ?_⟩
    rw [integrable_congr (llr_cond_cond_ae_eq hS hPS hPQ)]
    exact (integrable_const _).add h_on
  by_cases hD0 : 0 ≤ D
  · rw [← ENNReal.ofReal_toReal hcond_fin]
    refine ENNReal.ofReal_le_ofReal ((toReal_klDiv_cond_cond_le P Q hS hPS hfin).trans ?_)
    have hD' : ENNReal.ofReal (klDiv P Q).toReal ≤ ENNReal.ofReal D := by
      rwa [ENNReal.ofReal_toReal hfin]
    exact mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal_iff hD0).mp hD')
      (inv_nonneg.mpr measureReal_nonneg)
  · push Not at hD0
    have hD_zero : klDiv P Q = 0 :=
      le_antisymm (hD.trans_eq (ENNReal.ofReal_of_nonpos hD0.le)) zero_le
    have hcond_le0 : (klDiv (P[|S]) (Q[|S])).toReal ≤ 0 := by
      have h := toReal_klDiv_cond_cond_le P Q hS hPS hfin
      rw [hD_zero, ENNReal.toReal_zero, mul_zero] at h
      exact h
    have hcond_zero : klDiv (P[|S]) (Q[|S]) = 0 := by
      rw [← ENNReal.ofReal_toReal hcond_fin]
      exact ENNReal.ofReal_eq_zero.mpr hcond_le0
    rw [hcond_zero]
    exact zero_le

end TwoPointAndCondKL

section CondErrDefs

/-- Finite sample prefix `ω ↦ (ω 0, ..., ω (m - 1))` of an infinite sequence `ω : ℕ → 𝒳`. -/
def prefixSample {𝒳 : Type*} (m : ℕ) (ω : ℕ → 𝒳) : Fin m → 𝒳 :=
  fun i : Fin m ↦ ω i

lemma prefixSample_def {𝒳 : Type*} (m : ℕ) (ω : ℕ → 𝒳) :
    prefixSample m ω = fun i : Fin m ↦ ω i := by rfl

private lemma measurable_prefixSample {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℕ) :
    Measurable (prefixSample (𝒳 := 𝒳) m) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)

private lemma iidLaw_map_prefixSample {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsProbabilityMeasure P] (m : ℕ) :
    (iidLaw P).map (prefixSample m) = Measure.pi (fun _ : Fin m ↦ P) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_prefixSample m) (.univ_pi hs)]
  let I : Finset ℕ := Finset.range m
  let t : ℕ → Set 𝒳 := fun i ↦ if hi : i < m then s ⟨i, hi⟩ else Set.univ
  have hpre : prefixSample m ⁻¹' (Set.univ.pi s) = Set.pi (I : Set ℕ) t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Finset.mem_coe,
      Finset.mem_range, I, t, prefixSample_def]
    exact ⟨fun h i hi ↦ by simpa [hi] using h ⟨i, hi⟩,
      fun h i ↦ by simpa [i.2] using h i.1 i.2⟩
  rw [hpre, iidLaw_def, Measure.infinitePi_pi]
  · calc ∏ i ∈ I, P (t i)
        = ∏ i ∈ I, if hi : i < m then P (s ⟨i, hi⟩) else P Set.univ :=
          Finset.prod_congr rfl fun i _ ↦ by dsimp [t]; split_ifs <;> rfl
      _ = ∏ i : Fin m, P (s i) := by
          rw [← Fin.prod_univ_eq_prod_range
            (fun i ↦ if hi : i < m then P (s ⟨i, hi⟩) else P Set.univ) m]
          exact Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
  · intro i _
    by_cases hi : i < m <;> simp [t, hi, hs]

/-- Cylinder event on `ℕ → 𝒳` where the first `k` deterministic tests `V 0, ..., V (k - 1)`
output the binary prefix `b : Fin k → Bool`. -/
def testPrefixEvent {𝒳 : Type*} {n : ℕ → ℕ}
    (V : (j : ℕ) → (Fin (n j) → 𝒳) → Bool) (k : ℕ) (b : Fin k → Bool) : Set (ℕ → 𝒳) :=
  {ω : ℕ → 𝒳 | ∀ j : Fin k, V j (prefixSample (n j) ω) = b j}

lemma testPrefixEvent_def {𝒳 : Type*} {n : ℕ → ℕ}
    (V : (j : ℕ) → (Fin (n j) → 𝒳) → Bool) (k : ℕ) (b : Fin k → Bool) :
    testPrefixEvent V k b = {ω : ℕ → 𝒳 | ∀ j : Fin k, V j (prefixSample (n j) ω) = b j} := by rfl

theorem measurableSet_testPrefixEvent {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ → ℕ}
    {V : (j : ℕ) → (Fin (n j) → 𝒳) → Bool} (hV : ∀ j : ℕ, Measurable (V j))
    (k : ℕ) (b : Fin k → Bool) : MeasurableSet (testPrefixEvent V k b) := by
  have h : testPrefixEvent V k b =
      ⋂ j : Fin k, (fun ω : ℕ → 𝒳 ↦ V j (prefixSample (n j) ω)) ⁻¹' {b j} := by
    ext ω; simp [testPrefixEvent]
  rw [h]
  exact MeasurableSet.iInter fun j ↦
    ((hV j).comp (measurable_prefixSample (n j))) (measurableSet_singleton _)

/-- Conditional error probability `\conderr(V, v, k) = ℙ_v(V_k ≠ v_k | V_{0:k-1} = v_{0:k-1})`
of a deterministic sequential test sequence `V` at stage `k` under hypothesis `v : ℕ → Bool`. -/
noncomputable def condErr {𝒳 : Type*} [MeasurableSpace 𝒳] (P : (ℕ → Bool) → Measure 𝒳)
    (n : ℕ → ℕ) (V : (k : ℕ) → (Fin (n k) → 𝒳) → Bool) (v : ℕ → Bool) (k : ℕ) : ℝ :=
  ((iidLaw (P v))[|testPrefixEvent V k (fun j : Fin k ↦ v j)]).real
    {ω : ℕ → 𝒳 | V k (prefixSample (n k) ω) ≠ v k}

lemma condErr_def {𝒳 : Type*} [MeasurableSpace 𝒳] (P : (ℕ → Bool) → Measure 𝒳)
    (n : ℕ → ℕ) (V : (k : ℕ) → (Fin (n k) → 𝒳) → Bool) (v : ℕ → Bool) (k : ℕ) :
    condErr P n V v k =
      ((iidLaw (P v))[|testPrefixEvent V k (fun j : Fin k ↦ v j)]).real
        {ω : ℕ → 𝒳 | V k (prefixSample (n k) ω) ≠ v k} := by rfl

theorem condErr_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳] (P : (ℕ → Bool) → Measure 𝒳)
    (n : ℕ → ℕ) (V : (k : ℕ) → (Fin (n k) → 𝒳) → Bool) (v : ℕ → Bool) (k : ℕ) :
    0 ≤ condErr P n V v k :=
  measureReal_nonneg

theorem condErr_le_one {𝒳 : Type*} [MeasurableSpace 𝒳] (P : (ℕ → Bool) → Measure 𝒳)
    (n : ℕ → ℕ) (V : (k : ℕ) → (Fin (n k) → 𝒳) → Bool) (v : ℕ → Bool) (k : ℕ) :
    condErr P n V v k ≤ 1 :=
  measureReal_le_one

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] (e : α ≃ᵐ β) :
    klDiv (P.map e) (Q.map e) = klDiv P Q := by
  refine le_antisymm (klDiv_map_le P Q e.measurable) ?_
  have h1 := klDiv_map_le (P.map e) (Q.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable] at h1
  simpa using h1

private lemma klDiv_pi_const {𝒳 : Type*} [MeasurableSpace 𝒳] (P Q : Measure 𝒳)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∀ m : ℕ, klDiv (Measure.pi fun _ : Fin m ↦ P) (Measure.pi fun _ : Fin m ↦ Q) =
      (m : ℝ≥0∞) * klDiv P Q
  | 0 => by
    have h0 : (Measure.pi fun _ : Fin 0 ↦ P) = Measure.pi fun _ : Fin 0 ↦ Q := by
      ext s _
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp
      · rw [Subsingleton.eq_univ_of_nonempty hne, measure_univ, measure_univ]
    rw [h0, klDiv_self, Nat.cast_zero, zero_mul]
  | m + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ 𝒳) 0
    have hP : (Measure.pi fun _ : Fin (m + 1) ↦ P).map e =
        P.prod (Measure.pi fun _ : Fin m ↦ P) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ P) 0).map_eq
    have hQ : (Measure.pi fun _ : Fin (m + 1) ↦ Q).map e =
        Q.prod (Measure.pi fun _ : Fin m ↦ Q) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ Q) 0).map_eq
    rw [← klDiv_map_measurableEquiv _ _ e, hP, hQ, TauCeti.klDiv_prod_prod, klDiv_pi_const P Q m]
    push_cast
    ring

end CondErrDefs

section SequentialCondErrBounds

private def truncSample {𝒳 : Type*} {a b : ℕ} (hab : a ≤ b) (x : Fin b → 𝒳) : Fin a → 𝒳 :=
  fun i : Fin a ↦ x ⟨i.1, lt_of_lt_of_le i.2 hab⟩

private lemma measurable_truncSample {𝒳 : Type*} [MeasurableSpace 𝒳] {a b : ℕ} (hab : a ≤ b) :
    Measurable (truncSample (𝒳 := 𝒳) hab) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

private def prefixAcceptSet {𝒳 : Type*} (n : ℕ → ℕ) (hn : Monotone n)
    (V : (j : ℕ) → (Fin (n j) → 𝒳) → Bool) (k : ℕ) (b : Fin k → Bool) :
    Set (Fin (n k) → 𝒳) :=
  {x : Fin (n k) → 𝒳 | ∀ j : Fin k, V j (truncSample (hn (le_of_lt j.2)) x) = b j}

private lemma measurableSet_prefixAcceptSet {𝒳 : Type*} [MeasurableSpace 𝒳] (n : ℕ → ℕ)
    (hn : Monotone n) {V : (j : ℕ) → (Fin (n j) → 𝒳) → Bool} (hV : ∀ j : ℕ, Measurable (V j))
    (k : ℕ) (b : Fin k → Bool) : MeasurableSet (prefixAcceptSet n hn V k b) := by
  have h : prefixAcceptSet n hn V k b =
      ⋂ j : Fin k, (fun x : Fin (n k) → 𝒳 ↦ V j (truncSample (hn (le_of_lt j.2)) x)) ⁻¹' {b j} := by
    ext x; simp [prefixAcceptSet]
  rw [h]
  exact MeasurableSet.iInter fun j ↦
    ((hV j).comp (measurable_truncSample _)) (measurableSet_singleton _)

private lemma preimage_prefixAcceptSet {𝒳 : Type*} (n : ℕ → ℕ) (hn : Monotone n)
    (V : (j : ℕ) → (Fin (n j) → 𝒳) → Bool) (k : ℕ) (b : Fin k → Bool) :
    prefixSample (n k) ⁻¹' (prefixAcceptSet n hn V k b) = testPrefixEvent V k b := by
  ext ω; rfl

private lemma measurable_pi_const {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : (ℕ → Bool) → Measure 𝒳} (hprob : ∀ v, IsProbabilityMeasure (P v))
    (hP_meas : Measurable P) (m : ℕ) :
    Measurable (fun v : ℕ → Bool ↦ Measure.pi fun _ : Fin m ↦ P v) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨s, hs, rfl⟩
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    (Measure.measurable_coe (hs i trivial)).comp hP_meas

private lemma measurable_cond_pi_apply {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : (ℕ → Bool) → Measure 𝒳} (hprob : ∀ v, IsProbabilityMeasure (P v))
    (hP_meas : Measurable P) (m : ℕ) {S A : Set (Fin m → 𝒳)}
    (hS : MeasurableSet S) (hA : MeasurableSet A) :
    Measurable (fun v : ℕ → Bool ↦ ((Measure.pi fun _ : Fin m ↦ P v)[|S]) A) := by
  have hpi := measurable_pi_const hprob hP_meas m
  simp_rw [ProbabilityTheory.cond_apply hS]
  exact ((Measure.measurable_coe hS).comp hpi).inv.mul
    ((Measure.measurable_coe (hS.inter hA)).comp hpi)

private lemma measurable_cond_pi {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : (ℕ → Bool) → Measure 𝒳} (hprob : ∀ v, IsProbabilityMeasure (P v))
    (hP_meas : Measurable P) (m : ℕ) {S : Set (Fin m → 𝒳)} (hS : MeasurableSet S) :
    Measurable (fun v : ℕ → Bool ↦ (Measure.pi fun _ : Fin m ↦ P v)[|S]) :=
  Measure.measurable_of_measurable_coe _ fun _ hA ↦
    measurable_cond_pi_apply hprob hP_meas m hS hA

private lemma integrable_condErr {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : (ℕ → Bool) → Measure 𝒳} (hprob : ∀ v, IsProbabilityMeasure (P v))
    (hP_meas : Measurable P) {n : ℕ → ℕ} (hn : Monotone n)
    {V : (j : ℕ) → (Fin (n j) → 𝒳) → Bool} (hV : ∀ j : ℕ, Measurable (V j))
    (k : ℕ) {m : ℕ} (b : Fin m → Bool) :
    Integrable (fun v ↦ condErr P n V v k) (condUniformSeq b) := by
  let g : ((Fin k → Bool) × Bool) → (ℕ → Bool) → ℝ := fun c v ↦
    (((Measure.pi fun _ : Fin (n k) ↦ P v)[|prefixAcceptSet n hn V k c.1])
      {x | V k x ≠ c.2}).toReal
  have hrew : (fun v : ℕ → Bool ↦ condErr P n V v k) =
      fun v ↦ g ((fun j : Fin k ↦ v j), v k) v := by
    ext v
    have : IsProbabilityMeasure (P v) := hprob v
    have hS := measurableSet_prefixAcceptSet n hn hV k (fun j : Fin k ↦ v j)
    have hE : MeasurableSet {x : Fin (n k) → 𝒳 | V k x ≠ v k} :=
      (hV k (measurableSet_singleton (v k))).compl
    have hpreE : prefixSample (n k) ⁻¹' {x : Fin (n k) → 𝒳 | V k x ≠ v k} =
        {ω : ℕ → 𝒳 | V k (prefixSample (n k) ω) ≠ v k} := rfl
    simp only [g, condErr_def, Measure.real, ProbabilityTheory.cond_apply
      (measurableSet_testPrefixEvent hV k _), ProbabilityTheory.cond_apply hS]
    congr 1
    rw [← preimage_prefixAcceptSet n hn V k _, ← hpreE, ← Set.preimage_inter,
      ← Measure.map_apply (measurable_prefixSample (n k)) hS,
      ← Measure.map_apply (measurable_prefixSample (n k)) (hS.inter hE),
      iidLaw_map_prefixSample (P v) (n k)]
  have hg : ∀ c : (Fin k → Bool) × Bool, Measurable (g c) := fun c ↦ by
    have hS := measurableSet_prefixAcceptSet n hn hV k c.1
    have hE : MeasurableSet {x : Fin (n k) → 𝒳 | V k x ≠ c.2} :=
      (hV k (measurableSet_singleton c.2)).compl
    exact (measurable_cond_pi_apply hprob hP_meas (n k) hS hE).ennreal_toReal
  let idx : (ℕ → Bool) → (Fin k → Bool) × Bool := fun v ↦ ((fun j : Fin k ↦ v j), v k)
  have hidx : Measurable idx :=
    (Measurable.of_eval fun j : Fin k ↦ measurable_pi_apply (j : ℕ)).prodMk
      (measurable_pi_apply k)
  have hmeas : Measurable (fun v : ℕ → Bool ↦ condErr P n V v k) := by
    rw [hrew]
    intro B hB
    have hpre : (fun v ↦ g (idx v) v) ⁻¹' B =
        ⋃ c : (Fin k → Bool) × Bool, (idx ⁻¹' {c}) ∩ (g c ⁻¹' B) := by
      ext v; simp [idx]
    rw [hpre]
    exact MeasurableSet.iUnion fun c ↦
      (hidx (measurableSet_singleton c)).inter (hg c hB)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_of_nonneg (condErr_nonneg P n V v k)]
  exact condErr_le_one P n V v k

private lemma integrable_sum_condErr {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : (ℕ → Bool) → Measure 𝒳} (hprob : ∀ v, IsProbabilityMeasure (P v))
    (hP_meas : Measurable P) {n : ℕ → ℕ} (hn : Monotone n)
    {V : (j : ℕ) → (Fin (n j) → 𝒳) → Bool} (hV : ∀ j : ℕ, Measurable (V j))
    (ℓ : ℕ) {m : ℕ} (b : Fin m → Bool) :
    Integrable (fun v ↦ ∑ k ∈ Finset.range ℓ, condErr P n V v k) (condUniformSeq b) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (integrable_condErr hprob hP_meas hn hV ℓ b)

private lemma integral_bind_bounded {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m : Measure α) [IsProbabilityMeasure m] (μ : α → Measure β) (hμ : Measurable μ)
    (hμ_prob : ∀ᵐ a ∂m, IsProbabilityMeasure (μ a)) {f : β → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂(m.bind μ) = ∫ a, ∫ x, f x ∂(μ a) ∂m := by
  have hbind_prob : IsProbabilityMeasure (m.bind μ) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hμ.aemeasurable]
    have h1 : (fun a ↦ μ a Set.univ) =ᵐ[m] fun _ ↦ (1 : ℝ≥0∞) :=
      hμ_prob.mono fun a _ ↦ measure_univ
    rw [lintegral_congr_ae h1]; simp⟩
  have hf_shift_nn : ∀ x, 0 ≤ f x + C := fun x ↦ by linarith [(abs_le.mp (hC x)).1]
  have hf_shift_le : ∀ x, f x + C ≤ 2 * C := fun x ↦ by linarith [(abs_le.mp (hC x)).2]
  have hint_shift : ∀ (ρ : Measure β) [IsProbabilityMeasure ρ],
      Integrable (fun x ↦ f x + C) ρ := fun ρ _ ↦
    Integrable.of_bound (hf.add measurable_const).aestronglyMeasurable (2 * C)
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hf_shift_nn x)]; exact hf_shift_le x)
  have hint_outer : Integrable (fun a ↦ ∫ x, (f x + C) ∂(μ a)) m := by
    refine Integrable.of_bound ?_ (2 * C) (hμ_prob.mono fun a ha ↦ ?_)
    · have hmeas_lint :
          Measurable (fun a ↦ (∫⁻ x, ENNReal.ofReal (f x + C) ∂(μ a)).toReal) :=
        ((Measure.measurable_lintegral ((hf.add measurable_const).ennreal_ofReal)).comp
          hμ).ennreal_toReal
      have heq_f : (fun a ↦ ∫ x, (f x + C) ∂(μ a)) =ᵐ[m]
          fun a ↦ (∫⁻ x, ENNReal.ofReal (f x + C) ∂(μ a)).toReal :=
        hμ_prob.mono fun a ha ↦ by
          have : IsProbabilityMeasure (μ a) := ha
          dsimp only
          rw [← ofReal_integral_eq_lintegral_ofReal (hint_shift (μ a)) (ae_of_all _ hf_shift_nn),
            ENNReal.toReal_ofReal (integral_nonneg hf_shift_nn)]
      exact hmeas_lint.aestronglyMeasurable.congr heq_f.symm
    · have : IsProbabilityMeasure (μ a) := ha
      rw [Real.norm_of_nonneg (integral_nonneg hf_shift_nn)]
      calc ∫ x, (f x + C) ∂(μ a) ≤ ∫ _, (2 * C) ∂(μ a) :=
            integral_mono (hint_shift (μ a)) (integrable_const _) hf_shift_le
        _ = 2 * C := by simp
  have hshift_eq : ∫ x, (f x + C) ∂(m.bind μ) = ∫ a, ∫ x, (f x + C) ∂(μ a) ∂m := by
    have hl := Measure.lintegral_bind (m := m) (μ := μ)
      (f := fun x ↦ ENNReal.ofReal (f x + C)) hμ.aemeasurable
      ((hf.add measurable_const).ennreal_ofReal.aemeasurable)
    have hlhs : ENNReal.ofReal (∫ x, (f x + C) ∂(m.bind μ)) =
        ∫⁻ x, ENNReal.ofReal (f x + C) ∂(m.bind μ) :=
      ofReal_integral_eq_lintegral_ofReal (hint_shift (m.bind μ)) (ae_of_all _ hf_shift_nn)
    have hrhs : ENNReal.ofReal (∫ a, ∫ x, (f x + C) ∂(μ a) ∂m) =
        ∫⁻ a, ∫⁻ x, ENNReal.ofReal (f x + C) ∂(μ a) ∂m := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_outer
        (ae_of_all _ fun _ ↦ integral_nonneg hf_shift_nn)]
      refine lintegral_congr_ae (hμ_prob.mono fun a ha ↦ ?_)
      have : IsProbabilityMeasure (μ a) := ha
      exact ofReal_integral_eq_lintegral_ofReal (hint_shift (μ a)) (ae_of_all _ hf_shift_nn)
    rw [← hlhs, ← hrhs] at hl
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf_shift_nn)
      (integral_nonneg fun _ ↦ integral_nonneg hf_shift_nn)).mp hl
  have hf_int_bind : Integrable f (m.bind μ) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have hf_int_a : ∀ a, [IsProbabilityMeasure (μ a)] → Integrable f (μ a) := fun _ _ ↦
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  rw [integral_add hf_int_bind (integrable_const C), integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hshift_eq
  have hcongr : (fun a ↦ ∫ x, (f x + C) ∂(μ a)) =ᵐ[m] fun a ↦ (∫ x, f x ∂(μ a)) + C :=
    hμ_prob.mono fun a ha ↦ by
      have : IsProbabilityMeasure (μ a) := ha
      dsimp only
      rw [integral_add (hf_int_a a) (integrable_const C), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
  rw [integral_congr_ae hcongr,
    integral_add (hint_outer.sub (integrable_const C) |>.congr (hcongr.mono fun a ha ↦ by
      dsimp at ha ⊢; linarith))
    (integrable_const C), integral_const, probReal_univ, smul_eq_mul, one_mul] at hshift_eq
  linarith

/-- **Individual conditional error lower bound**:
averaged over `v ~ condUniformSeq b` (all binary sequences extending prefix `b : Fin k → Bool`),
the stage-`k` conditional error of a deterministic `(α, {n_k})`-test is at least
`(1 / 4) * exp(- Δ k * n k / (1 - α))`. -/
theorem indiv_cond_err_lb {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : (ℕ → Bool) → Measure 𝒳} (hprob : ∀ v : ℕ → Bool, IsProbabilityMeasure (P v))
    (hP_meas : Measurable P) {α : ℝ} (hα1 : α < 1) {n : ℕ → ℕ} (hn : Monotone n)
    {V : (k : ℕ) → (Fin (n k) → 𝒳) → Bool} (hV : IsDetTimeUniformTest P α n V)
    {Δ : ℕ → ℝ} (hΔ_nonneg : ∀ k : ℕ, 0 ≤ Δ k) (hΔ : HasDistributionCloseness P Δ)
    (k : ℕ) (b : Fin k → Bool) :
    (1 / 4 : ℝ) * Real.exp (-(Δ k * (n k : ℝ) / (1 - α))) ≤
      ∫ v, condErr P n V v k ∂condUniformSeq b := by
  obtain ⟨hV_meas, hV_cov⟩ := isDetTimeUniformTest_iff.mp hV
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  let S : Set (Fin (n k) → 𝒳) := prefixAcceptSet n hn V k b
  have hS_meas : MeasurableSet S := measurableSet_prefixAcceptSet n hn hV_meas k b
  let E0 : Set (Fin (n k) → 𝒳) := {x | V k x ≠ false}
  let E1 : Set (Fin (n k) → 𝒳) := {x | V k x ≠ true}
  have hE0_meas : MeasurableSet E0 := (hV_meas k (measurableSet_singleton false)).compl
  have hE1_meas : MeasurableSet E1 := (hV_meas k (measurableSet_singleton true)).compl
  have hE_compl : E0ᶜ = E1 := by
    ext x; simp only [E0, E1, Set.mem_compl_iff, Set.mem_ofPred_eq, ne_eq, not_not]
    cases V k x <;> decide
  let κ : (ℕ → Bool) → Measure (Fin (n k) → 𝒳) := fun v ↦
    (Measure.pi fun _ : Fin (n k) ↦ P v)[|S]
  have hκ_meas : Measurable κ := measurable_cond_pi hprob hP_meas (n k) hS_meas
  have hS_lb : ∀ v : ℕ → Bool, v ∈ prefixSet b →
      1 - α ≤ (Measure.pi fun _ : Fin (n k) ↦ P v).real S := by
    intro v hv
    have : IsProbabilityMeasure (P v) := hprob v
    have hsub : {ω : ℕ → 𝒳 | ∀ m : ℕ, V m (prefixSample (n m) ω) = v m} ⊆
        testPrefixEvent V k b := by
      intro ω hω j
      exact (hω j.1).trans (mem_prefixSet_iff.mp hv j)
    have hcov := (hV_cov v).trans (measureReal_mono hsub (measure_ne_top _ _))
    have hpre := preimage_prefixAcceptSet n hn V k b
    simp only [Measure.real] at hcov ⊢
    rwa [← iidLaw_map_prefixSample (P v) (n k),
      Measure.map_apply (measurable_prefixSample (n k)) hS_meas, hpre]
  have hκ_prob : ∀ v : ℕ → Bool, v ∈ prefixSet b → IsProbabilityMeasure (κ v) := by
    intro v hv
    have : IsProbabilityMeasure (P v) := hprob v
    refine cond_isProbabilityMeasure fun h0 ↦ ?_
    have hreal0 : (Measure.pi fun _ : Fin (n k) ↦ P v).real S = 0 := by simp [Measure.real, h0]
    linarith [hS_lb v hv]
  have hae_κ_prob (c : Bool) : ∀ᵐ v ∂condUniformSeq (Fin.snoc b c),
      IsProbabilityMeasure (κ v) := by
    rw [condUniformSeq_def]
    filter_upwards [ae_cond_mem (measurableSet_prefixSet (Fin.snoc b c))] with v hv
    refine hκ_prob v (mem_prefixSet_iff.mpr fun j ↦ ?_)
    simpa [Fin.snoc_castSucc] using mem_prefixSet_iff.mp hv j.castSucc
  have hcondErr_eq (v : ℕ → Bool) (hv : v ∈ prefixSet b) :
      condErr P n V v k = (κ v).real {x | V k x ≠ v k} := by
    have : IsProbabilityMeasure (P v) := hprob v
    have hvb : (fun j : Fin k ↦ v j) = b := funext fun j ↦ mem_prefixSet_iff.mp hv j
    have hEv : MeasurableSet {x : Fin (n k) → 𝒳 | V k x ≠ v k} :=
      (hV_meas k (measurableSet_singleton (v k))).compl
    have hpreEv : prefixSample (n k) ⁻¹' {x : Fin (n k) → 𝒳 | V k x ≠ v k} =
        {ω : ℕ → 𝒳 | V k (prefixSample (n k) ω) ≠ v k} := rfl
    simp only [condErr_def, κ, Measure.real,
      ProbabilityTheory.cond_apply (measurableSet_testPrefixEvent hV_meas k _),
      ProbabilityTheory.cond_apply hS_meas]
    congr 1
    rw [hvb, ← preimage_prefixAcceptSet n hn V k b, ← hpreEv, ← Set.preimage_inter,
      ← Measure.map_apply (measurable_prefixSample (n k)) hS_meas,
      ← Measure.map_apply (measurable_prefixSample (n k)) (hS_meas.inter hEv),
      iidLaw_map_prefixSample (P v) (n k)]
  have hsplit := integral_condUniformSeq_split b
    (integrable_condErr hprob hP_meas hn hV_meas k (Fin.snoc b false))
    (integrable_condErr hprob hP_meas hn hV_meas k (Fin.snoc b true))
  let Q0 : Measure (Fin (n k) → 𝒳) := (condUniformSeq (Fin.snoc b false)).bind κ
  let Q1 : Measure (Fin (n k) → 𝒳) := (condUniformSeq (Fin.snoc b true)).bind κ
  have hQ0_prob : IsProbabilityMeasure Q0 := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hκ_meas.aemeasurable]
    have h1 : (fun v ↦ κ v Set.univ) =ᵐ[condUniformSeq (Fin.snoc b false)] fun _ ↦ (1 : ℝ≥0∞) :=
      (hae_κ_prob false).mono fun v _ ↦ measure_univ
    rw [lintegral_congr_ae h1]; simp⟩
  have hQ1_prob : IsProbabilityMeasure Q1 := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hκ_meas.aemeasurable]
    have h1 : (fun v ↦ κ v Set.univ) =ᵐ[condUniformSeq (Fin.snoc b true)] fun _ ↦ (1 : ℝ≥0∞) :=
      (hae_κ_prob true).mono fun v _ ↦ measure_univ
    rw [lintegral_congr_ae h1]; simp⟩
  have hQ0_E0 : Q0.real E0 = ∫ v, condErr P n V v k ∂condUniformSeq (Fin.snoc b false) := by
    have hmeas_ind : Measurable (E0.indicator (fun _ ↦ (1 : ℝ))) :=
      measurable_const.indicator hE0_meas
    have hbind := integral_bind_bounded (condUniformSeq (Fin.snoc b false)) κ hκ_meas
      (hae_κ_prob false) hmeas_ind (C := 1) (fun x ↦ by by_cases hx : x ∈ E0 <;> simp [hx])
    simp only [integral_indicator_const _ hE0_meas, smul_eq_mul, mul_one] at hbind
    rw [hbind]
    refine integral_congr_ae ?_
    rw [condUniformSeq_def]
    filter_upwards [ae_cond_mem (measurableSet_prefixSet (Fin.snoc b false))] with v hv
    have hvb : v ∈ prefixSet b := mem_prefixSet_iff.mpr fun j ↦ by
      simpa [Fin.snoc_castSucc] using mem_prefixSet_iff.mp hv j.castSucc
    have hvk : v k = false := by
      simpa [Fin.snoc_last] using mem_prefixSet_iff.mp hv (Fin.last k)
    rw [hcondErr_eq v hvb, hvk]
  have hQ1_E1 : Q1.real E1 = ∫ v, condErr P n V v k ∂condUniformSeq (Fin.snoc b true) := by
    have hmeas_ind : Measurable (E1.indicator (fun _ ↦ (1 : ℝ))) :=
      measurable_const.indicator hE1_meas
    have hbind := integral_bind_bounded (condUniformSeq (Fin.snoc b true)) κ hκ_meas
      (hae_κ_prob true) hmeas_ind (C := 1) (fun x ↦ by by_cases hx : x ∈ E1 <;> simp [hx])
    simp only [integral_indicator_const _ hE1_meas, smul_eq_mul, mul_one] at hbind
    rw [hbind]
    refine integral_congr_ae ?_
    rw [condUniformSeq_def]
    filter_upwards [ae_cond_mem (measurableSet_prefixSet (Fin.snoc b true))] with v hv
    have hvb : v ∈ prefixSet b := mem_prefixSet_iff.mpr fun j ↦ by
      simpa [Fin.snoc_castSucc] using mem_prefixSet_iff.mp hv j.castSucc
    have hvk : v k = true := by
      simpa [Fin.snoc_last] using mem_prefixSet_iff.mp hv (Fin.last k)
    rw [hcondErr_eq v hvb, hvk]
  set B : ℝ := Δ k * (n k : ℝ) / (1 - α)
  have hB_nonneg : 0 ≤ B := div_nonneg (mul_nonneg (hΔ_nonneg k) (Nat.cast_nonneg _)) h1α_pos.le
  have hpair_kl : ∀ v v' : ℕ → Bool, v ∈ prefixSet b → v' ∈ prefixSet b →
      klDiv (κ v) (κ v') ≤ ENNReal.ofReal B := by
    intro v v' hv hv'
    have : IsProbabilityMeasure (P v) := hprob v
    have : IsProbabilityMeasure (P v') := hprob v'
    have hagree : ∀ j : Fin k, v j = v' j := fun j ↦
      (mem_prefixSet_iff.mp hv j).trans (mem_prefixSet_iff.mp hv' j).symm
    have hkl_pi : klDiv (Measure.pi fun _ : Fin (n k) ↦ P v)
        (Measure.pi fun _ : Fin (n k) ↦ P v') ≤ ENNReal.ofReal ((n k : ℝ) * Δ k) := by
      rw [klDiv_pi_const]
      refine (mul_le_mul_right ((hasDistributionCloseness_iff.mp hΔ) k v v' hagree) _).trans_eq ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hpiS_ne : (Measure.pi fun _ : Fin (n k) ↦ P v) S ≠ 0 := by
      intro h0
      have hreal0 : (Measure.pi fun _ : Fin (n k) ↦ P v).real S = 0 := by simp [Measure.real, h0]
      linarith [hS_lb v hv]
    refine (klDiv_cond_cond_le _ _ hS_meas hpiS_ne hkl_pi).trans (ENNReal.ofReal_le_ofReal ?_)
    have hinv_le : ((Measure.pi fun _ : Fin (n k) ↦ P v).real S)⁻¹ ≤ (1 - α)⁻¹ :=
      inv_anti₀ h1α_pos (hS_lb v hv)
    calc ((Measure.pi fun _ : Fin (n k) ↦ P v).real S)⁻¹ * ((n k : ℝ) * Δ k)
        ≤ (1 - α)⁻¹ * ((n k : ℝ) * Δ k) :=
          mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (Nat.cast_nonneg _) (hΔ_nonneg k))
      _ = B := by dsimp [B]; ring
  have hQ_kl : klDiv Q0 Q1 ≤ ENNReal.ofReal B := by
    rw [TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
    refine iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦ ENNReal.ofReal_le_ofReal ?_
    have hf_Q0 : ∫ x, f x ∂Q0 = ∫ v, (∫ x, f x ∂(κ v)) ∂condUniformSeq (Fin.snoc b false) :=
      integral_bind_bounded (condUniformSeq (Fin.snoc b false)) κ hκ_meas
        (hae_κ_prob false) hf hC
    have hexp_bdd : ∀ x, |Real.exp (f x)| ≤ Real.exp C := fun x ↦ by
      rw [Real.abs_exp]; exact Real.exp_le_exp.mpr (le_of_abs_le (hC x))
    have hexp_Q1 : ∫ x, Real.exp (f x) ∂Q1 =
        ∫ v', (∫ x, Real.exp (f x) ∂(κ v')) ∂condUniformSeq (Fin.snoc b true) :=
      integral_bind_bounded (condUniformSeq (Fin.snoc b true)) κ hκ_meas
        (hae_κ_prob true) hf.exp hexp_bdd
    have hf_int (v : ℕ → Bool) : Integrable f (κ v) :=
      Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
    have hexp_int (v : ℕ → Bool) : Integrable (fun x ↦ Real.exp (f x)) (κ v) :=
      Integrable.of_bound hf.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ hexp_bdd)
    have h_inner_le : ∀ v' ∈ prefixSet b,
        ∫ x, f x ∂Q0 ≤ B + Real.log (∫ x, Real.exp (f x) ∂(κ v')) := by
      intro v' hv'
      rw [hf_Q0]
      have hae : ∀ᵐ v ∂condUniformSeq (Fin.snoc b false),
          ∫ x, f x ∂(κ v) ≤ B + Real.log (∫ x, Real.exp (f x) ∂(κ v')) := by
        rw [condUniformSeq_def]
        filter_upwards [ae_cond_mem (measurableSet_prefixSet (Fin.snoc b false))] with v hv
        have hvb : v ∈ prefixSet b := mem_prefixSet_iff.mpr fun j ↦ by
          simpa [Fin.snoc_castSucc] using mem_prefixSet_iff.mp hv j.castSucc
        have : IsProbabilityMeasure (κ v) := hκ_prob v hvb
        have : IsProbabilityMeasure (κ v') := hκ_prob v' hv'
        have hdv := (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp <|
          (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (hf_int v) (hexp_int v')).trans
            (hpair_kl v v' hvb hv')
        rw [ENNReal.toReal_ofReal hB_nonneg] at hdv
        linarith
      have hint_lhs : Integrable (fun v ↦ ∫ x, f x ∂(κ v)) (condUniformSeq (Fin.snoc b false)) := by
        have hmeas_lhs :
            Measurable (fun v ↦ (∫⁻ x, ENNReal.ofReal (f x + C) ∂(κ v)).toReal - C) :=
          (((Measure.measurable_lintegral ((hf.add measurable_const).ennreal_ofReal)).comp
            hκ_meas).ennreal_toReal).sub measurable_const
        have heq_f : (fun v ↦ ∫ x, f x ∂(κ v)) =ᵐ[condUniformSeq (Fin.snoc b false)]
            fun v ↦ (∫⁻ x, ENNReal.ofReal (f x + C) ∂(κ v)).toReal - C :=
          (hae_κ_prob false).mono fun v hv ↦ by
            have : IsProbabilityMeasure (κ v) := hv
            have hshift_int : Integrable (fun x ↦ f x + C) (κ v) :=
              (hf_int v).add (integrable_const C)
            have hnn : ∀ x, 0 ≤ f x + C := fun x ↦ by linarith [(abs_le.mp (hC x)).1]
            dsimp only
            rw [← ofReal_integral_eq_lintegral_ofReal hshift_int (ae_of_all _ hnn),
              ENNReal.toReal_ofReal (integral_nonneg hnn),
              integral_add (hf_int v) (integrable_const C), integral_const, probReal_univ,
              smul_eq_mul, one_mul, add_sub_cancel_right]
        refine Integrable.of_bound (hmeas_lhs.aestronglyMeasurable.congr heq_f.symm) C
          ((hae_κ_prob false).mono fun v hv ↦ ?_)
        have : IsProbabilityMeasure (κ v) := hv
        calc ‖∫ x, f x ∂(κ v)‖ ≤ ∫ x, ‖f x‖ ∂(κ v) := norm_integral_le_integral_norm _
          _ ≤ ∫ _, C ∂(κ v) :=
              integral_mono (hf_int v).norm (integrable_const C) (fun x ↦ hC x)
          _ = C := by simp
      calc ∫ v, (∫ x, f x ∂(κ v)) ∂condUniformSeq (Fin.snoc b false)
          ≤ ∫ _, (B + Real.log (∫ x, Real.exp (f x) ∂(κ v'))) ∂condUniformSeq (Fin.snoc b false) :=
            integral_mono_ae hint_lhs (integrable_const _) hae
        _ = B + Real.log (∫ x, Real.exp (f x) ∂(κ v')) := by simp
    have hexp_outer : Real.exp ((∫ x, f x ∂Q0) - B) ≤ ∫ x, Real.exp (f x) ∂Q1 := by
      rw [hexp_Q1]
      have hae : ∀ᵐ v' ∂condUniformSeq (Fin.snoc b true),
          Real.exp ((∫ x, f x ∂Q0) - B) ≤ ∫ x, Real.exp (f x) ∂(κ v') := by
        rw [condUniformSeq_def]
        filter_upwards [ae_cond_mem (measurableSet_prefixSet (Fin.snoc b true))] with v' hv'
        have hv'b : v' ∈ prefixSet b := mem_prefixSet_iff.mpr fun j ↦ by
          simpa [Fin.snoc_castSucc] using mem_prefixSet_iff.mp hv' j.castSucc
        have : IsProbabilityMeasure (κ v') := hκ_prob v' hv'b
        have hpos : 0 < ∫ x, Real.exp (f x) ∂(κ v') := integral_exp_pos (hexp_int v')
        exact (Real.le_log_iff_exp_le hpos).mp (by linarith [h_inner_le v' hv'b])
      have hint_rhs : Integrable (fun v' ↦ ∫ x, Real.exp (f x) ∂(κ v'))
          (condUniformSeq (Fin.snoc b true)) := by
        have hmeas_rhs :
            Measurable (fun v' ↦ (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂(κ v')).toReal) :=
          ((Measure.measurable_lintegral hf.exp.ennreal_ofReal).comp hκ_meas).ennreal_toReal
        have heq_r : (fun v' ↦ ∫ x, Real.exp (f x) ∂(κ v')) =
            fun v' ↦ (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂(κ v')).toReal := funext fun v' ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hexp_int v')
              (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
        refine Integrable.of_bound (heq_r ▸ hmeas_rhs.aestronglyMeasurable) (Real.exp C)
          ((hae_κ_prob true).mono fun v' hv' ↦ ?_)
        have : IsProbabilityMeasure (κ v') := hv'
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
        calc ∫ x, Real.exp (f x) ∂(κ v') ≤ ∫ _, Real.exp C ∂(κ v') :=
              integral_mono (hexp_int v') (integrable_const _)
                (fun x ↦ Real.exp_le_exp.mpr (le_of_abs_le (hC x)))
          _ = Real.exp C := by simp
      calc Real.exp ((∫ x, f x ∂Q0) - B)
          = ∫ _, Real.exp ((∫ x, f x ∂Q0) - B) ∂condUniformSeq (Fin.snoc b true) := by simp
        _ ≤ ∫ v', (∫ x, Real.exp (f x) ∂(κ v')) ∂condUniformSeq (Fin.snoc b true) :=
            integral_mono_ae (integrable_const _) hint_rhs hae
    have hlog := (Real.le_log_iff_exp_le (integral_exp_pos
      (Integrable.of_bound hf.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ hexp_bdd)))).mpr
      hexp_outer
    linarith
  have hQ_fin : klDiv Q0 Q1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQ_kl
  have hbh := le_cam_bretagnolle_huber Q0 Q1 hQ_fin hE0_meas
  rw [hE_compl, hQ0_E0, hQ1_E1] at hbh
  have hexp_mono : Real.exp (-B) ≤ Real.exp (-(klDiv Q0 Q1).toReal) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hD' : ENNReal.ofReal (klDiv Q0 Q1).toReal ≤ ENNReal.ofReal B := by
      rwa [ENNReal.ofReal_toReal hQ_fin]
    exact (ENNReal.ofReal_le_ofReal_iff hB_nonneg).mp hD'
  linarith

/-- **Cumulative conditional error lower bound**: for every `ℓ : ℕ`,
there exists a binary prefix `b : Fin ℓ → Bool` such that the expected sum of the first `ℓ`
conditional errors under `condUniformSeq b` is at least
`(1 / 4) * ∑ k ∈ Finset.range ℓ, exp(- Δ k * n k / (1 - α))`. -/
theorem cond_err_lb {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : (ℕ → Bool) → Measure 𝒳} (hprob : ∀ v : ℕ → Bool, IsProbabilityMeasure (P v))
    (hP_meas : Measurable P) {α : ℝ} (hα1 : α < 1) {n : ℕ → ℕ} (hn : Monotone n)
    {V : (k : ℕ) → (Fin (n k) → 𝒳) → Bool} (hV : IsDetTimeUniformTest P α n V)
    {Δ : ℕ → ℝ} (hΔ_nonneg : ∀ k : ℕ, 0 ≤ Δ k) (hΔ : HasDistributionCloseness P Δ) :
    ∀ ℓ : ℕ, ∃ b : Fin ℓ → Bool,
      (1 / 4 : ℝ) * ∑ k ∈ Finset.range ℓ, Real.exp (-(Δ k * (n k : ℝ) / (1 - α))) ≤
        ∫ v, ∑ k ∈ Finset.range ℓ, condErr P n V v k ∂condUniformSeq b
  | 0 => ⟨Fin.elim0, by simp⟩
  | ℓ + 1 => by
    obtain ⟨hV_meas, _⟩ := isDetTimeUniformTest_iff.mp hV
    obtain ⟨b', hb'⟩ := cond_err_lb hprob hP_meas hα1 hn hV hΔ_nonneg hΔ ℓ
    have hstep := indiv_cond_err_lb hprob hP_meas hα1 hn hV hΔ_nonneg hΔ ℓ b'
    have hint_prev := integrable_sum_condErr hprob hP_meas hn hV_meas ℓ b'
    have hint_cur := integrable_condErr hprob hP_meas hn hV_meas ℓ b'
    have hb'_sum :
        (1 / 4 : ℝ) * ∑ k ∈ Finset.range (ℓ + 1), Real.exp (-(Δ k * (n k : ℝ) / (1 - α))) ≤
          ∫ v, ∑ k ∈ Finset.range (ℓ + 1), condErr P n V v k ∂condUniformSeq b' := by
      simp_rw [Finset.sum_range_succ]
      rw [mul_add, integral_add hint_prev hint_cur]
      linarith
    have hint_succ (c : Bool) :=
      integrable_sum_condErr hprob hP_meas hn hV_meas (ℓ + 1) (Fin.snoc b' c)
    have hsplit := integral_condUniformSeq_split b' (hint_succ false) (hint_succ true)
    set I0 := ∫ v, ∑ k ∈ Finset.range (ℓ + 1), condErr P n V v k ∂condUniformSeq (Fin.snoc b' false)
    set I1 := ∫ v, ∑ k ∈ Finset.range (ℓ + 1), condErr P n V v k ∂condUniformSeq (Fin.snoc b' true)
    rcases le_total I0 I1 with hle | hle
    · exact ⟨Fin.snoc b' true, by linarith⟩
    · exact ⟨Fin.snoc b' false, by linarith⟩

/-- **Finite-horizon conditional error upper bound**: for any
deterministic `(α, {n_k})`-test with `α < 1`, every `v : ℕ → Bool`, and every `ℓ : ℕ`,
`∑ k ∈ Finset.range ℓ, condErr P n V v k ≤ α / (1 - α)`. -/
theorem cond_err_sum_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : (ℕ → Bool) → Measure 𝒳} (hprob : ∀ v : ℕ → Bool, IsProbabilityMeasure (P v))
    {α : ℝ} (hα1 : α < 1) {n : ℕ → ℕ}
    {V : (k : ℕ) → (Fin (n k) → 𝒳) → Bool} (hV : IsDetTimeUniformTest P α n V)
    (v : ℕ → Bool) (ℓ : ℕ) :
    ∑ k ∈ Finset.range ℓ, condErr P n V v k ≤ α / (1 - α) := by
  obtain ⟨hV_meas, hV_cov⟩ := isDetTimeUniformTest_iff.mp hV
  have : IsProbabilityMeasure (P v) := hprob v
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let A : ℕ → Set (ℕ → 𝒳) := fun k ↦ testPrefixEvent V k (fun j : Fin k ↦ v j)
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ measurableSet_testPrefixEvent hV_meas k _
  have hA_lb : ∀ k, 1 - α ≤ (iidLaw (P v)).real (A k) := by
    intro k
    refine (hV_cov v).trans (measureReal_mono ?_ (measure_ne_top _ _))
    intro ω hω j
    exact hω j.1
  have hA_step : ∀ k, (iidLaw (P v)).real (A (k + 1)) ≤
      (iidLaw (P v)).real (A k) - (1 - α) * condErr P n V v k := by
    intro k
    let B_k : Set (ℕ → 𝒳) := {ω : ℕ → 𝒳 | V k (prefixSample (n k) ω) = v k}
    have hB_meas : MeasurableSet B_k :=
      ((hV_meas k).comp (measurable_prefixSample (n k))) (measurableSet_singleton (v k))
    have hA_succ : A (k + 1) = A k ∩ B_k := by
      ext ω
      simp only [A, B_k, testPrefixEvent_def, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun j ↦ h j.castSucc, h (Fin.last k)⟩,
        fun ⟨h1, h2⟩ ↦ Fin.lastCases h2 h1⟩
    have hsplit : (iidLaw (P v)).real (A k ∩ B_k) + (iidLaw (P v)).real (A k \ B_k) =
        (iidLaw (P v)).real (A k) :=
      measureReal_inter_add_sdiff (s := A k) hB_meas
    have hdiff_eq : (iidLaw (P v)).real (A k \ B_k) =
        (iidLaw (P v)).real (A k) * condErr P n V v k := by
      have hAk_pos : 0 < ((iidLaw (P v)) (A k)).toReal := lt_of_lt_of_le h1α (hA_lb k)
      have hAk_ne : iidLaw (P v) (A k) ≠ 0 := by
        intro h0
        simp [h0] at hAk_pos
      simp only [condErr_def, A, B_k, Measure.real,
        ProbabilityTheory.cond_apply (hA_meas k), ENNReal.toReal_mul, ENNReal.toReal_inv]
      have hinter_eq : testPrefixEvent V k (fun j : Fin k ↦ v j) ∩
          {ω : ℕ → 𝒳 | V k (prefixSample (n k) ω) ≠ v k} =
          testPrefixEvent V k (fun j : Fin k ↦ v j) \
            {ω : ℕ → 𝒳 | V k (prefixSample (n k) ω) = v k} := by
        ext ω; simp [Set.sdiff_eq]
      rw [hinter_eq, ← mul_assoc, mul_inv_cancel₀ hAk_pos.ne', one_mul]
    have hmul_le : (1 - α) * condErr P n V v k ≤ (iidLaw (P v)).real (A k \ B_k) := by
      rw [hdiff_eq]
      exact mul_le_mul_of_nonneg_right (hA_lb k) (condErr_nonneg P n V v k)
    rw [hA_succ]
    linarith
  have hind : ∀ m : ℕ, (iidLaw (P v)).real (A m) ≤
      1 - (1 - α) * ∑ k ∈ Finset.range m, condErr P n V v k := by
    intro m
    induction m with
    | zero =>
      have hA0 : A 0 = Set.univ := by ext ω; simp [A, testPrefixEvent]
      simp [hA0]
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [hA_step m]
  have hle_α : (1 - α) * ∑ k ∈ Finset.range ℓ, condErr P n V v k ≤ α := by
    linarith [hA_lb ℓ, hind ℓ]
  exact (le_div_iff₀' h1α).mpr hle_α

/-- **Conditional error series upper bound**: for any deterministic
`(α, {n_k})`-test with `α < 1` and every `v : ℕ → Bool`, the conditional error series is summable
with `∑' k : ℕ, condErr P n V v k ≤ α / (1 - α)`. -/
theorem cond_err_ub {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : (ℕ → Bool) → Measure 𝒳} (hprob : ∀ v : ℕ → Bool, IsProbabilityMeasure (P v))
    {α : ℝ} (hα1 : α < 1) {n : ℕ → ℕ}
    {V : (k : ℕ) → (Fin (n k) → 𝒳) → Bool} (hV : IsDetTimeUniformTest P α n V)
    (v : ℕ → Bool) :
    Summable (fun k : ℕ ↦ condErr P n V v k) ∧
      ∑' k : ℕ, condErr P n V v k ≤ α / (1 - α) :=
  ⟨summable_of_sum_range_le (condErr_nonneg P n V v) (cond_err_sum_le hprob hα1 hV v),
    Real.tsum_le_of_sum_range_le (condErr_nonneg P n V v) (cond_err_sum_le hprob hα1 hV v)⟩

end SequentialCondErrBounds

section MainLowerBounds

private lemma not_summable_nat_add_one_inv :
    ¬ Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) := by
  intro hsum
  have hshift : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one] using hsum
  have hpow : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (1 : ℕ))⁻¹) := by simpa using hshift
  exact (Real.summable_nat_pow_inv (p := 1)).not.mpr (lt_irrefl 1) hpow

/-- **Theorem 1 (`sections/testing-lb.tex`, deterministic form)**: if there exists a deterministic
`(α, {n_k})`-test sequence for a binary-indexed family `P` with distribution closeness `Δ`, then
`n k > (1 - α) * (Δ k)⁻¹ * Real.log (k + 1)` for infinitely many `k : ℕ`. -/
theorem det_testing_lower_bound {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : (ℕ → Bool) → Measure 𝒳} (hprob : ∀ v : ℕ → Bool, IsProbabilityMeasure (P v))
    (hP_meas : Measurable P) {α : ℝ} (hα1 : α < 1)
    {n : ℕ → ℕ} (hn_mono : Monotone n)
    {V : (k : ℕ) → (Fin (n k) → 𝒳) → Bool} (hV : IsDetTimeUniformTest P α n V)
    {Δ : ℕ → ℝ} (hΔ_nonneg : ∀ k : ℕ, 0 ≤ Δ k) (hΔ : HasDistributionCloseness P Δ) :
    ∃ᶠ k in Filter.atTop, (1 - α) * (Δ k)⁻¹ * Real.log (k + 1) < (n k : ℝ) := by
  obtain ⟨hV_meas, _⟩ := isDetTimeUniformTest_iff.mp hV
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hpart : ∀ ℓ : ℕ,
      ∑ k ∈ Finset.range ℓ, Real.exp (-(Δ k * (n k : ℝ) / (1 - α))) ≤ 4 * (α / (1 - α)) := by
    intro ℓ
    obtain ⟨b, hb⟩ := cond_err_lb hprob hP_meas hα1 hn_mono hV hΔ_nonneg hΔ ℓ
    have hub : ∫ v, ∑ k ∈ Finset.range ℓ, condErr P n V v k ∂condUniformSeq b ≤ α / (1 - α) := by
      have hint := integrable_sum_condErr hprob hP_meas hn_mono hV_meas ℓ b
      calc ∫ v, ∑ k ∈ Finset.range ℓ, condErr P n V v k ∂condUniformSeq b
          ≤ ∫ _, (α / (1 - α)) ∂condUniformSeq b :=
            integral_mono hint (integrable_const _) (fun v ↦ cond_err_sum_le hprob hα1 hV v ℓ)
        _ = α / (1 - α) := by simp
    linarith
  have hsum : Summable (fun k : ℕ ↦ Real.exp (-(Δ k * (n k : ℝ) / (1 - α)))) :=
    summable_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) hpart
  by_contra hnot
  rw [Filter.not_frequently, Filter.eventually_atTop] at hnot
  obtain ⟨N, hN⟩ := hnot
  have hdom : ∀ k : ℕ, ((k + N : ℕ) + 1 : ℝ)⁻¹ ≤
      Real.exp (-(Δ (k + N) * (n (k + N) : ℝ) / (1 - α))) := by
    intro k
    have hk_le : (n (k + N) : ℝ) ≤
        (1 - α) * (Δ (k + N))⁻¹ * Real.log ((k + N : ℕ) + 1) := by
      simpa using hN (k + N) (Nat.le_add_left N k)
    have hlog_nn : 0 ≤ Real.log ((k + N : ℕ) + 1) :=
      Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 (k + N))
    have hprod_le : Δ (k + N) * (n (k + N) : ℝ) / (1 - α) ≤ Real.log ((k + N : ℕ) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hk_le
        (div_nonneg (hΔ_nonneg (k + N)) h1α.le)
      have hsimp : Δ (k + N) / (1 - α) * ((1 - α) * (Δ (k + N))⁻¹ * Real.log ((k + N : ℕ) + 1)) =
          (Δ (k + N) * (Δ (k + N))⁻¹) * Real.log ((k + N : ℕ) + 1) := by
        field_simp [h1α.ne']
      rw [hsimp] at hmul
      have hdiv_le : Δ (k + N) * (Δ (k + N))⁻¹ ≤ 1 := by
        rcases (hΔ_nonneg (k + N)).eq_or_lt with h0 | hpos
        · simp [← h0]
        · rw [mul_inv_cancel₀ hpos.ne']
      have hlhs_eq : Δ (k + N) / (1 - α) * (n (k + N) : ℝ) =
          Δ (k + N) * (n (k + N) : ℝ) / (1 - α) := by ring
      rw [hlhs_eq] at hmul
      exact hmul.trans (mul_le_of_le_one_left hlog_nn hdiv_le)
    have hpos_arg : (0 : ℝ) < (k + N : ℕ) + 1 := by positivity
    calc (((k + N : ℕ) + 1 : ℝ))⁻¹
        = Real.exp (-Real.log ((k + N : ℕ) + 1)) := by
          rw [Real.exp_neg, Real.exp_log hpos_arg]
      _ ≤ Real.exp (-(Δ (k + N) * (n (k + N) : ℝ) / (1 - α))) :=
          Real.exp_le_exp.mpr (neg_le_neg hprod_le)
  have hshift_sum : Summable (fun k : ℕ ↦ Real.exp (-(Δ (k + N) * (n (k + N) : ℝ) / (1 - α)))) :=
    (summable_nat_add_iff N).mpr hsum
  have hharm_shift : Summable (fun k : ℕ ↦ (((k + N : ℕ) + 1 : ℝ))⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ inv_nonneg.mpr (by positivity)) hdom hshift_sum
  exact not_summable_nat_add_one_inv ((summable_nat_add_iff N).mp hharm_shift)

/-- **Theorem 1 (`sections/testing-lb.tex`, randomized form)**: if there exists a randomized
`(α, {n_k})`-test sequence for a binary-indexed family `P` with distribution closeness `Δ`, then
`n k > (1 - α) * (Δ k)⁻¹ * Real.log (k + 1)` for infinitely many `k : ℕ`. -/
theorem testing_lower_bound {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : (ℕ → Bool) → Measure 𝒳} (hprob : ∀ v : ℕ → Bool, IsProbabilityMeasure (P v))
    (hP_meas : Measurable P) {α : ℝ} (hα1 : α < 1)
    {n : ℕ → ℕ} (hn_pos : ∀ k : ℕ, 1 ≤ n k) (hn_mono : Monotone n)
    {V : (k : ℕ) → (Fin (n k) → 𝒳) → (ℕ → ℝ) → Bool} (hV : IsTimeUniformTest P α n V)
    {Δ : ℕ → ℝ} (hΔ_nonneg : ∀ k : ℕ, 0 ≤ Δ k) (hΔ : HasDistributionCloseness P Δ) :
    ∃ᶠ k in Filter.atTop, (1 - α) * (Δ k)⁻¹ * Real.log (k + 1) < (n k : ℝ) := by
  obtain ⟨hV_meas, hV_cov⟩ := isTimeUniformTest_iff.mp hV
  let Ptilde : (ℕ → Bool) → Measure (𝒳 × (ℕ → ℝ)) := fun v ↦ (P v).prod auxUniformLaw
  have hPtilde_prob : ∀ v : ℕ → Bool, IsProbabilityMeasure (Ptilde v) := fun v ↦ by
    have : IsProbabilityMeasure (P v) := hprob v
    dsimp [Ptilde]; infer_instance
  have hPtilde_meas : Measurable Ptilde := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_prod.symm isPiSystem_prod ?_
    rintro _ ⟨s, hs, t, ht, rfl⟩
    simp_rw [Ptilde, Measure.prod_prod]
    exact ((Measure.measurable_coe hs).comp hP_meas).mul measurable_const
  have hPtilde_close : HasDistributionCloseness Ptilde Δ := by
    refine hasDistributionCloseness_iff.mpr fun k v v' hagree ↦ ?_
    have : IsProbabilityMeasure (P v) := hprob v
    have : IsProbabilityMeasure (P v') := hprob v'
    dsimp [Ptilde]
    rw [TauCeti.klDiv_prod_prod, klDiv_self, add_zero]
    exact (hasDistributionCloseness_iff.mp hΔ) k v v' hagree
  let Vtilde : (k : ℕ) → (Fin (n k) → 𝒳 × (ℕ → ℝ)) → Bool := fun k z ↦
    V k (fun i ↦ (z i).1) ((z ⟨0, hn_pos k⟩).2)
  have hVtilde : IsDetTimeUniformTest Ptilde α n Vtilde := by
    refine isDetTimeUniformTest_iff.mpr ⟨fun k ↦ ?_, fun v ↦ ?_⟩
    · refine (hV_meas k).comp (Measurable.prodMk ?_ ?_)
      · exact Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)
      · exact measurable_snd.comp (measurable_pi_apply (⟨0, hn_pos k⟩ : Fin (n k)))
    · have : IsProbabilityMeasure (P v) := hprob v
      have : IsProbabilityMeasure (Ptilde v) := hPtilde_prob v
      let proj : (ℕ → 𝒳 × (ℕ → ℝ)) → (ℕ → 𝒳) × (ℕ → ℝ) := fun ω ↦ (fun i ↦ (ω i).1, (ω 0).2)
      have hproj_meas : Measurable proj :=
        (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_snd.comp (measurable_pi_apply 0))
      have hproj_map : (iidLaw (Ptilde v)).map proj = (iidLaw (P v)).prod auxUniformLaw := by
        refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
        have hcyl : ∀ (I : Finset ℕ) (s : ℕ → Set 𝒳), (∀ i ∈ I, MeasurableSet (s i)) →
            (iidLaw (Ptilde v)) (proj ⁻¹' (Set.pi (I : Set ℕ) s ×ˢ B)) =
              (iidLaw (P v)) (Set.pi (I : Set ℕ) s) * auxUniformLaw B := by
          intro I s hs
          let J : Finset ℕ := insert 0 I
          let t : ℕ → Set 𝒳 := fun i ↦ if i ∈ I then s i else Set.univ
          have ht_meas : ∀ i ∈ J, MeasurableSet (t i) := by
            intro i _
            dsimp [t]; split_ifs with hi
            · exact hs i hi
            · exact MeasurableSet.univ
          have hpi_eq : Set.pi (I : Set ℕ) s = Set.pi (J : Set ℕ) t := by
            ext x
            simp only [Set.mem_pi, Finset.mem_coe, J, Finset.mem_insert, t]
            constructor
            · intro hx i hi
              split_ifs with hiI
              · exact hx i hiI
              · trivial
            · intro hx i hiI
              have := hx i (Or.inr hiI)
              simpa [hiI] using this
          have hpre_eq : proj ⁻¹' (Set.pi (I : Set ℕ) s ×ˢ B) =
              Set.pi (J : Set ℕ) (fun i ↦ t i ×ˢ (if i = 0 then B else Set.univ)) := by
            rw [hpi_eq]
            ext ω
            simp only [proj, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_coe, J,
              Finset.mem_insert]
            constructor
            · rintro ⟨hx, h0_mem⟩ i (rfl | hiI)
              · exact ⟨hx 0 (Or.inl rfl), by simpa using h0_mem⟩
              · refine ⟨hx i (Or.inr hiI), ?_⟩
                split_ifs with h0
                · exact h0 ▸ h0_mem
                · trivial
            · intro h
              refine ⟨fun i hi ↦ (h i hi).1, ?_⟩
              have := (h 0 (Or.inl rfl)).2
              simpa using this
          rw [hpre_eq, hpi_eq, iidLaw_def, iidLaw_def, Measure.infinitePi_pi,
            Measure.infinitePi_pi]
          · simp_rw [Ptilde, Measure.prod_prod]
            calc ∏ i ∈ J, (P v) (t i) * auxUniformLaw (if i = 0 then B else Set.univ)
                = (∏ i ∈ J, (P v) (t i)) *
                    ∏ i ∈ J, auxUniformLaw (if i = 0 then B else Set.univ) :=
                  Finset.prod_mul_distrib
              _ = (∏ i ∈ J, (P v) (t i)) * auxUniformLaw B := by
                  congr 1
                  rw [← Finset.mul_prod_erase J _ (Finset.mem_insert_self 0 I)]
                  have herase : ∀ i ∈ J.erase 0,
                      auxUniformLaw (if i = 0 then B else Set.univ) = 1 := by
                    intro i hi
                    simp [Finset.ne_of_mem_erase hi]
                  rw [Finset.prod_eq_one herase, mul_one]
                  simp
          · intro i hi
            exact ht_meas i hi
          · intro i hi
            split_ifs with h0
            · exact (ht_meas i hi).prod hB
            · exact (ht_meas i hi).prod MeasurableSet.univ
        by_cases hB0 : auxUniformLaw B = 0
        · have hA0 : (iidLaw (Ptilde v)) (proj ⁻¹' (A ×ˢ B)) = 0 := by
            have hle : (iidLaw (Ptilde v)) (proj ⁻¹' (A ×ˢ B)) ≤
                (iidLaw (Ptilde v))
                  (proj ⁻¹' (Set.pi ((∅ : Finset ℕ) : Set ℕ) (fun _ ↦ Set.univ) ×ˢ B)) :=
              measure_mono fun _ h ↦ ⟨fun _ h0 ↦ absurd h0 (Finset.notMem_empty _), h.2⟩
            rw [hcyl ∅ (fun _ ↦ Set.univ) (by simp), hB0, mul_zero] at hle
            exact le_antisymm hle zero_le
          rw [Measure.map_apply hproj_meas (hA.prod hB), hA0, hB0, mul_zero]
        · let μL : Measure (ℕ → 𝒳) := Measure.ofMeasurable
            (fun A _ ↦ (iidLaw (Ptilde v)) (proj ⁻¹' (A ×ˢ B)))
            (by simp)
            (fun f hf hdisj ↦ by
              have hpre_iUnion : proj ⁻¹' ((⋃ i, f i) ×ˢ B) = ⋃ i, proj ⁻¹' (f i ×ˢ B) := by
                ext ω; simp
              rw [hpre_iUnion, measure_iUnion]
              · intro i j hij
                exact Disjoint.preimage proj ((hdisj hij).set_prod_left B B)
              · intro i
                exact hproj_meas ((hf i).prod hB))
          have hμL_eq : (auxUniformLaw B)⁻¹ • μL = iidLaw (P v) := by
            rw [iidLaw_def]
            refine Measure.eq_infinitePi _ fun I s hs ↦ ?_
            have hIs : MeasurableSet (Set.pi (I : Set ℕ) s) :=
              MeasurableSet.pi I.countable_toSet fun i _ ↦ hs i
            rw [smul_apply, smul_eq_mul, Measure.ofMeasurable_apply _ hIs,
              hcyl I s fun i _ ↦ hs i, mul_comm ((iidLaw (P v)) _), ← mul_assoc,
              ENNReal.inv_mul_cancel hB0 (measure_ne_top _ _),
              one_mul, iidLaw_def, Measure.infinitePi_pi (fun _ ↦ P v) fun i _ ↦ hs i]
          have happly := congrArg (fun m ↦ auxUniformLaw B * m A) hμL_eq
          rw [smul_apply, smul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel hB0 (measure_ne_top _ _), one_mul,
            Measure.ofMeasurable_apply _ hA,
            ← Measure.map_apply hproj_meas (hA.prod hB)] at happly
          rwa [mul_comm]
      have hE_meas : MeasurableSet
          {p : (ℕ → 𝒳) × (ℕ → ℝ) | ∀ k : ℕ, V k (fun i : Fin (n k) ↦ p.1 i) p.2 = v k} := by
        have hrew : {p : (ℕ → 𝒳) × (ℕ → ℝ) |
            ∀ k : ℕ, V k (fun i : Fin (n k) ↦ p.1 i) p.2 = v k} =
            ⋂ k : ℕ, (fun p : (ℕ → 𝒳) × (ℕ → ℝ) ↦
              Function.uncurry (V k) (fun i : Fin (n k) ↦ p.1 i, p.2)) ⁻¹' {v k} := by
          ext p; simp
        rw [hrew]
        refine MeasurableSet.iInter fun k ↦ ?_
        have hm1 : Measurable (fun p : (ℕ → 𝒳) × (ℕ → ℝ) ↦ fun i : Fin (n k) ↦ p.1 i) :=
          Measurable.of_eval fun i ↦ (measurable_pi_apply (i : ℕ)).comp measurable_fst
        exact ((hV_meas k).comp (hm1.prodMk measurable_snd)) (measurableSet_singleton _)
      have hpre : proj ⁻¹' {p : (ℕ → 𝒳) × (ℕ → ℝ) |
          ∀ k : ℕ, V k (fun i : Fin (n k) ↦ p.1 i) p.2 = v k} =
          {ω : ℕ → 𝒳 × (ℕ → ℝ) | ∀ k : ℕ, Vtilde k (fun i : Fin (n k) ↦ ω i) = v k} := by
        ext ω; simp [proj, Vtilde]
      have hcov := hV_cov v
      simp only [Measure.real] at hcov ⊢
      rw [← hproj_map, Measure.map_apply hproj_meas hE_meas, hpre] at hcov
      exact hcov
  exact det_testing_lower_bound hPtilde_prob hPtilde_meas hα1 hn_mono hVtilde
    hΔ_nonneg hPtilde_close

/-- **Corollary 2.1 (`sections/testing-lb.tex`, integer-grid form)**: if a model `model` contains a
binary-indexed subfamily `P` with parameter separation `δ` (antitone) and distribution closeness
`Δ`, then any `(α, t)` time-uniform estimator satisfies `t m ≥ δ k / 2` for every integer
`1 ≤ m ≤ (1 - α) * (Δ k)⁻¹ * Real.log (k + 1)` at infinitely many `k : ℕ`. -/
theorem estimation_lower_bound {𝒳 : Type*} [MeasurableSpace 𝒳] {model : Set (Measure 𝒳)}
    {θ : Measure 𝒳 → ℝ} {α : ℝ} (hα1 : α < 1) {t δ Δ : ℕ → ℝ}
    {P : (ℕ → Bool) → Measure 𝒳} {θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ}
    (hP : ∀ v : ℕ → Bool, P v ∈ model)
    (hprob : ∀ v : ℕ → Bool, IsProbabilityMeasure (P v))
    (hP_meas : Measurable P)
    (hsep : HasParameterSeparation P θ δ)
    (hδ_anti : Antitone δ)
    (hΔ_nonneg : ∀ k : ℕ, 0 ≤ Δ k)
    (hΔ : HasDistributionCloseness P Δ)
    (hest : IsTimeUniformEstimator model θ α t θHat) :
    ∃ᶠ k in Filter.atTop, ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ≤ (1 - α) * (Δ k)⁻¹ * Real.log (k + 1) → δ k / 2 ≤ t m := by
  by_cases hδ_ex : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ t n < δ k / 2
  · obtain ⟨V, hV⟩ := reduction_to_det_test hP hprob hsep hest hδ_ex
    have hn_mono : Monotone (reductionSampleSize t δ) :=
      monotone_reductionSampleSize hδ_anti hδ_ex
    refine (det_testing_lower_bound hprob hP_meas hα1 hn_mono hV hΔ_nonneg hΔ).mono ?_
    intro k hk m hm1 hm_le
    have hmk : m < reductionSampleSize t δ k := by
      exact_mod_cast lt_of_le_of_lt hm_le hk
    exact le_apply_of_lt_reductionSampleSize hm1 hmk
  · push Not at hδ_ex
    obtain ⟨k₀, hk₀⟩ := hδ_ex
    refine (Filter.eventually_ge_atTop k₀).frequently.mono ?_
    intro k hk m hm1 _
    exact (div_le_div_of_nonneg_right (hδ_anti hk) zero_le_two).trans (hk₀ m hm1)

/-- **Corollary 2.1 (`sections/testing-lb.tex`, floor evaluation)**: when `Δ` is strictly
positive and antitone, `t ⌊(1 - α) * (Δ k)⁻¹ * Real.log (k + 1)⌋₊ ≥ δ k / 2` for infinitely many
`k : ℕ`. -/
theorem estimation_lower_bound_floor {𝒳 : Type*} [MeasurableSpace 𝒳] {model : Set (Measure 𝒳)}
    {θ : Measure 𝒳 → ℝ} {α : ℝ} (hα1 : α < 1) {t δ Δ : ℕ → ℝ}
    {P : (ℕ → Bool) → Measure 𝒳} {θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ}
    (hP : ∀ v : ℕ → Bool, P v ∈ model)
    (hprob : ∀ v : ℕ → Bool, IsProbabilityMeasure (P v))
    (hP_meas : Measurable P)
    (hsep : HasParameterSeparation P θ δ)
    (hδ_anti : Antitone δ)
    (hΔ_pos : ∀ k : ℕ, 0 < Δ k)
    (hΔ_anti : Antitone Δ)
    (hΔ : HasDistributionCloseness P Δ)
    (hest : IsTimeUniformEstimator model θ α t θHat) :
    ∃ᶠ k in Filter.atTop,
      δ k / 2 ≤ t ⌊(1 - α) * (Δ k)⁻¹ * Real.log (k + 1)⌋₊ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hΔ0 : 0 < Δ 0 := hΔ_pos 0
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      1 ≤ (1 - α) * (Δ k)⁻¹ * Real.log (k + 1) := by
    have htend : Filter.Tendsto (fun k : ℕ ↦ (1 - α) * (Δ 0)⁻¹ * Real.log ((k : ℝ) + 1))
        Filter.atTop Filter.atTop := by
      refine Filter.Tendsto.const_mul_atTop (mul_pos h1α (inv_pos.mpr hΔ0)) ?_
      exact Real.tendsto_log_atTop.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
    refine (htend.eventually (Filter.eventually_ge_atTop (1 : ℝ))).mono fun k hk ↦ hk.trans ?_
    have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hinv : (Δ 0)⁻¹ ≤ (Δ k)⁻¹ := inv_anti₀ (hΔ_pos k) (hΔ_anti (Nat.zero_le k))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv h1α.le) hlog_nn
  refine ((estimation_lower_bound hα1 hP hprob hP_meas hsep hδ_anti
    (fun k ↦ (hΔ_pos k).le) hΔ hest).and_eventually hev).mono ?_
  rintro k ⟨hk, hge1⟩
  have hm1 : 1 ≤ ⌊(1 - α) * (Δ k)⁻¹ * Real.log (k + 1)⌋₊ :=
    Nat.le_floor (by exact_mod_cast hge1)
  have hm_le : (⌊(1 - α) * (Δ k)⁻¹ * Real.log (k + 1)⌋₊ : ℝ) ≤
      (1 - α) * (Δ k)⁻¹ * Real.log (k + 1) :=
    Nat.floor_le (zero_le_one.trans hge1)
  exact hk _ hm1 hm_le

end MainLowerBounds

end Papers.arxiv_2402_08794
