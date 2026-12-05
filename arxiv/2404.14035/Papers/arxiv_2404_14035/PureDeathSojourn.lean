module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Barril, Àngel Calsina, József Z.
   Farkas, "A stochastic population model with hierarchic size-structure", arXiv:2404.14035,
   https://arxiv.org/abs/2404.14035, DOI: https://doi.org/10.1007/s12190-024-02187-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2404_14035.PureDeathOrderStats

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Density
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Expected Sojourn Lapses and Expected Size at Age in the Pure-Death Cohort Model

This module formalizes the expected competitor-count sojourn lapses $l_m^k(\tau)$ via
`ProbabilityTheory.cond` on `Papers.«arxiv-2404.14035».pureDeathMeasure`, establishes their
binomial survival-time integral, order-statistic density integral, and interval partition
identities, evaluates the boundary convention $Y_0^0 = 0$ vs $Y_0^0 = \infty$, evaluates the
Poisson-weighted series $\sum_{k=0}^\infty p_k l_m^k(\tau)$ via `Real.upperIncompleteGamma`
(Proposition 5), and proves the incomplete-gamma series representation of expected individual size
at age for Barril, Calsina, and Farkas (`arXiv:2404.14035`).

## Main declarations

- `Papers.«arxiv-2404.14035».sojournLapse`, `Papers.«arxiv-2404.14035».sojournLapseInfZeroZero`:
  expected duration $l_m^k(\tau)$ of the sojourn with $m$ living older individuals on $[0, \tau]$
  defined via `ProbabilityTheory.cond`, its binomial survival integral and order-statistic density
  integral representations, interval partition identity, and boundary-convention comparison at
  $(k, j) = (0, 0)$.
- `Papers.«arxiv-2404.14035».tsum_stationaryPopPMF_mul_sojournLapse`: Poisson-weighted
  sojourn-lapse series evaluated via `Real.upperIncompleteGamma` for all $m \in \mathbb{N}$ under
  $\lambda > 0$.
- `Papers.«arxiv-2404.14035».cohortExpectedSize`, `Papers.«arxiv-2404.14035».stochExpectedSize`,
  `Papers.«arxiv-2404.14035».stochExpectedSize_eq_tsum_upperIncompleteGamma`: expected size at age
  conditioned on cohort size $k$, unconditionally averaged over $p_k$, and its upper incomplete
  gamma series representation.

## Source correspondence

All labels below refer to `new-arxive-BCF-stochastic.tex`
(`arXiv:2404.14035`):

- `\label{lapse}`: `Papers.«arxiv-2404.14035».sojournLapse`,
  `Papers.«arxiv-2404.14035».sojournLapse_eq_integral_binomial`,
  `Papers.«arxiv-2404.14035».sojournLapse_zero_zero`,
  `Papers.«arxiv-2404.14035».sojournLapse_self`,
  `Papers.«arxiv-2404.14035».sojournLapse_zero_right`,
  `Papers.«arxiv-2404.14035».sojournLapse_eq_integral_pdf`,
  `Papers.«arxiv-2404.14035».sum_sojournLapse_eq`,
  `Papers.«arxiv-2404.14035».sojournLapseInfZeroZero`,
  `Papers.«arxiv-2404.14035».sojournLapseInfZeroZero_eq_zero`,
  `Papers.«arxiv-2404.14035».sojournLapseInfZeroZero_ne_sojournLapse`.
- `\label{apSumPkL}`, `\label{propAplToGam}`:
  `Papers.«arxiv-2404.14035».summable_stationaryPopPMF_mul_sojournLapse`,
  `Papers.«arxiv-2404.14035».tsum_stationaryPopPMF_mul_sojournLapse`,
  `Papers.«arxiv-2404.14035».tsum_shift_stationaryPopPMF_mul_sojournLapse`.
- `\label{sAgek}`, `\label{sumSAgek}`, `\label{eqSizeAtAge1}`:
  `Papers.«arxiv-2404.14035».cohortExpectedSize`,
  `Papers.«arxiv-2404.14035».cohortExpectedSize_zero`,
  `Papers.«arxiv-2404.14035».stochExpectedSize`,
  `Papers.«arxiv-2404.14035».summable_stochExpectedSize_term`,
  `Papers.«arxiv-2404.14035».stochExpectedSize_eq_tsum_upperIncompleteGamma`.

## Formalization notes

- **Boundary convention for $Y_0^0$ (`\label{YjkDef}`, `\label{lapse}`, `\label{propAplToGam}`)**:
  Section 2.1 writes $Y_0^0 \equiv \infty$ alongside $Y_0^k \equiv 0$ for $k > 0$ and
  $Y_j^k \equiv \infty$ for $j > k$, whereas Section 2.1 and Appendix S1 use $s_0(\tau) = g_0 \tau$
  and $l_0^0(\tau) = \tau$. Substituting $Y_0^0 = \infty$ literally into `\eqref{lapse}` at
  $(k, j) = (0, 0)$ makes both conditioning events $\{Y_1^0 < \tau\}$ and
  $\{Y_0^0 < \tau < Y_1^0\}$ empty and yields $0$ instead of $\tau$ for every $\tau > 0$
  (`Papers.«arxiv-2404.14035».sojournLapseInfZeroZero_eq_zero` and
  `Papers.«arxiv-2404.14035».sojournLapseInfZeroZero_ne_sojournLapse`). Setting $Y_0^k = 0$
  uniformly for all $k \ge 0$ in `Papers.«arxiv-2404.14035».deathTime` yields
  `sojournLapse mu 0 0 tau = tau` directly; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2404_14035

/-! ### Expected sojourn lapses $l_m^k(\tau)$ via `ProbabilityTheory.cond` -/

section SojournLapse

/-- Expected duration $l_m^k(\tau)$ within $[0, \tau]$ during which a pure-death cohort starting
with $k$ individuals at time $0$ has $m$ remaining living individuals ($j := k - m$ deaths have
occurred, not $j + 1$), defined directly via `ProbabilityTheory.cond` on
`Papers.«arxiv-2404.14035».pureDeathMeasure`. -/
def sojournLapse (mu : ℝ) (k m : ℕ) (tau : ℝ) : ℝ :=
  if m ≤ k then
    let j := k - m
    (∫ ω, (pureDeathOrderStat k (j + 1) ω - pureDeathOrderStat k j ω)
      ∂((pureDeathMeasure mu k)[|{ω | deathTime k (j + 1) ω < (tau : EReal)}])) *
      (pureDeathMeasure mu k).real {ω | deathTime k (j + 1) ω < (tau : EReal)} +
    (∫ ω, (tau - pureDeathOrderStat k j ω)
      ∂((pureDeathMeasure mu k)[|{ω | deathTime k j ω < (tau : EReal) ∧
        (tau : EReal) < deathTime k (j + 1) ω}])) *
      (pureDeathMeasure mu k).real {ω | deathTime k j ω < (tau : EReal) ∧
        (tau : EReal) < deathTime k (j + 1) ω}
  else 0

/-- Unfolding equation for `Papers.«arxiv-2404.14035».sojournLapse`. -/
theorem sojournLapse_def (mu : ℝ) (k m : ℕ) (tau : ℝ) :
    sojournLapse mu k m tau =
      if m ≤ k then
        let j := k - m
        (∫ ω, (pureDeathOrderStat k (j + 1) ω - pureDeathOrderStat k j ω)
          ∂((pureDeathMeasure mu k)[|{ω | deathTime k (j + 1) ω < (tau : EReal)}])) *
          (pureDeathMeasure mu k).real {ω | deathTime k (j + 1) ω < (tau : EReal)} +
        (∫ ω, (tau - pureDeathOrderStat k j ω)
          ∂((pureDeathMeasure mu k)[|{ω | deathTime k j ω < (tau : EReal) ∧
            (tau : EReal) < deathTime k (j + 1) ω}])) *
          (pureDeathMeasure mu k).real {ω | deathTime k j ω < (tau : EReal) ∧
            (tau : EReal) < deathTime k (j + 1) ω}
      else 0 := by rfl

@[simp, grind =]
theorem sojournLapse_apply (mu : ℝ) (k m : ℕ) (tau : ℝ) :
    sojournLapse mu k m tau =
      if m ≤ k then
        let j := k - m
        (∫ ω, (pureDeathOrderStat k (j + 1) ω - pureDeathOrderStat k j ω)
          ∂((pureDeathMeasure mu k)[|{ω | deathTime k (j + 1) ω < (tau : EReal)}])) *
          (pureDeathMeasure mu k).real {ω | deathTime k (j + 1) ω < (tau : EReal)} +
        (∫ ω, (tau - pureDeathOrderStat k j ω)
          ∂((pureDeathMeasure mu k)[|{ω | deathTime k j ω < (tau : EReal) ∧
            (tau : EReal) < deathTime k (j + 1) ω}])) *
          (pureDeathMeasure mu k).real {ω | deathTime k j ω < (tau : EReal) ∧
            (tau : EReal) < deathTime k (j + 1) ω}
      else 0 := by rfl

/-- Alternative evaluation of the conditional-expectation lapse formula at $(k, j) = (0, 0)$ under
the boundary convention $Y_0^0 \equiv \infty$ (`⊤ : EReal`), while $Y_1^0 \equiv \infty$. -/
def sojournLapseInfZeroZero (mu tau : ℝ) : ℝ :=
  (∫ ω : Fin 0 → ℝ, (pureDeathOrderStat 0 1 ω - 0)
    ∂((pureDeathMeasure mu 0)[|{ω | deathTime 0 1 ω < (tau : EReal)}])) *
    (pureDeathMeasure mu 0).real {ω | deathTime 0 1 ω < (tau : EReal)} +
  (∫ _ω : Fin 0 → ℝ, (tau - 0)
    ∂((pureDeathMeasure mu 0)[|{ω | (⊤ : EReal) < (tau : EReal) ∧
      (tau : EReal) < deathTime 0 1 ω}])) *
    (pureDeathMeasure mu 0).real {ω | (⊤ : EReal) < (tau : EReal) ∧
      (tau : EReal) < deathTime 0 1 ω}

/-- Unfolding equation for `Papers.«arxiv-2404.14035».sojournLapseInfZeroZero`. -/
theorem sojournLapseInfZeroZero_def (mu tau : ℝ) :
    sojournLapseInfZeroZero mu tau =
      (∫ ω : Fin 0 → ℝ, (pureDeathOrderStat 0 1 ω - 0)
        ∂((pureDeathMeasure mu 0)[|{ω | deathTime 0 1 ω < (tau : EReal)}])) *
        (pureDeathMeasure mu 0).real {ω | deathTime 0 1 ω < (tau : EReal)} +
      (∫ _ω : Fin 0 → ℝ, (tau - 0)
        ∂((pureDeathMeasure mu 0)[|{ω | (⊤ : EReal) < (tau : EReal) ∧
          (tau : EReal) < deathTime 0 1 ω}])) *
        (pureDeathMeasure mu 0).real {ω | (⊤ : EReal) < (tau : EReal) ∧
          (tau : EReal) < deathTime 0 1 ω} := by rfl

@[simp, grind =]
theorem sojournLapseInfZeroZero_apply (mu tau : ℝ) :
    sojournLapseInfZeroZero mu tau =
      (∫ ω : Fin 0 → ℝ, (pureDeathOrderStat 0 1 ω - 0)
        ∂((pureDeathMeasure mu 0)[|{ω | deathTime 0 1 ω < (tau : EReal)}])) *
        (pureDeathMeasure mu 0).real {ω | deathTime 0 1 ω < (tau : EReal)} +
      (∫ _ω : Fin 0 → ℝ, (tau - 0)
        ∂((pureDeathMeasure mu 0)[|{ω | (⊤ : EReal) < (tau : EReal) ∧
          (tau : EReal) < deathTime 0 1 ω}])) *
        (pureDeathMeasure mu 0).real {ω | (⊤ : EReal) < (tau : EReal) ∧
          (tau : EReal) < deathTime 0 1 ω} := by rfl

/-- Under $Y_0^0 \equiv \infty$, both conditioning events in `sojournLapseInfZeroZero` are empty,
so `sojournLapseInfZeroZero mu tau = 0` for all `mu, tau : ℝ`. -/
theorem sojournLapseInfZeroZero_eq_zero (mu tau : ℝ) : sojournLapseInfZeroZero mu tau = 0 := by
  have h1 : {ω : Fin 0 → ℝ | deathTime 0 1 ω < (tau : EReal)} = ∅ := by ext ω; simp
  have h2 : {ω : Fin 0 → ℝ | (⊤ : EReal) < (tau : EReal) ∧
      (tau : EReal) < deathTime 0 1 ω} = ∅ := by ext ω; simp [not_top_lt]
  rw [sojournLapseInfZeroZero_def, h1, h2]; simp

private lemma cond_integral_mul_measureReal {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (s : Set Ω) (f : Ω → ℝ) :
    (∫ ω, f ω ∂(ν[|s])) * ν.real s = ∫ ω in s, f ω ∂ν := by
  by_cases h0 : ν s = 0
  · rw [cond_eq_zero_of_meas_eq_zero h0, integral_zero_measure, zero_mul,
      Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
  · have htop : ν s ≠ ⊤ := measure_ne_top ν s
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, measureReal_def,
      smul_eq_mul, mul_comm (ν s).toReal⁻¹, mul_assoc,
      inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨h0, htop⟩), mul_one]

private lemma integrable_pdf_smul_iff_real {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (X : Ω → ℝ) [HasPDF X ν volume] (f : ℝ → ℝ)
    (hf : AEStronglyMeasurable f volume) :
    Integrable (fun x ↦ (pdf X ν volume x).toReal • f x) volume ↔
      Integrable (fun ω ↦ f (X ω)) ν :=
  MeasureTheory.pdf.integrable_pdf_smul_iff hf

private lemma integral_pdf_smul_real {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (X : Ω → ℝ) [HasPDF X ν volume] (f : ℝ → ℝ)
    (hf : AEStronglyMeasurable f volume) :
    ∫ x, (pdf X ν volume x).toReal • f x ∂volume = ∫ ω, f (X ω) ∂ν :=
  MeasureTheory.pdf.integral_pdf_smul hf

private lemma isFiniteMeasure_pureDeathMeasure {mu : ℝ} (hmu : 0 < mu) (k : ℕ) :
    IsFiniteMeasure (pureDeathMeasure mu k) := by
  let _ : IsProbabilityMeasure (pureDeathMeasure mu k) :=
    isProbabilityMeasure_pureDeathMeasure hmu k
  exact inferInstance

private lemma integrable_pureDeathOrderStat {mu : ℝ} (hmu : 0 < mu) (k j : ℕ) :
    Integrable (pureDeathOrderStat k j) (pureDeathMeasure mu k) := by
  by_cases h : 1 ≤ j ∧ j ≤ k
  · have hm : HasPDF (pureDeathOrderStat k j) (pureDeathMeasure mu k) volume :=
      hasPDF_pureDeathOrderStat hmu h.1 h.2
    have hfin : IsFiniteMeasure (pureDeathMeasure mu k) :=
      isFiniteMeasure_pureDeathMeasure hmu k
    have hiff := @integrable_pdf_smul_iff_real (Fin k → ℝ) _ (pureDeathMeasure mu k) hfin
      (pureDeathOrderStat k j) hm id continuous_id.aestronglyMeasurable
    rw [show (fun ω ↦ id (pureDeathOrderStat k j ω)) = pureDeathOrderStat k j from rfl] at hiff
    rw [← hiff]
    have hae : (fun y : ℝ ↦ (pdf (pureDeathOrderStat k j) (pureDeathMeasure mu k) volume y).toReal
        • id y) =ᵐ[volume] fun y : ℝ ↦ pureDeathOrderStatPDF mu k j y * y := by
      filter_upwards [pdf_pureDeathOrderStat_ae_eq hmu h.1 h.2] with y hy
      rw [hy, ENNReal.toReal_ofReal (pureDeathOrderStatPDF_nonneg hmu.le k j y), smul_eq_mul, id]
    rw [integrable_congr hae]
    let C : ℝ := (1 / ((j - 1).factorial : ℝ)) * ((k.factorial : ℝ) / ((k - j).factorial : ℝ)) * mu
    let F : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator fun y ↦ C * (y * Real.exp (-(mu * y)))
    have hF_int : Integrable F volume := by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioi
      have hgam :=
        (integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (2 : ℝ)) zero_lt_two hmu
          le_rfl).const_mul C
      refine IntegrableOn.congr_fun hgam (fun y _ ↦ ?_) measurableSet_Ioi
      change C * (y ^ ((2 : ℝ) - 1) * Real.exp (-(mu * y))) = C * (y * Real.exp (-(mu * y)))
      rw [show (2 : ℝ) - 1 = (1 : ℝ) by norm_num, Real.rpow_one]
    refine hF_int.mono (by fun_prop) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hy : 0 < y
    · have hksub : 1 ≤ k - (j - 1) := by omega
      have hexp : Real.exp (-(((k - (j - 1) : ℕ) : ℝ) * mu * y)) ≤ Real.exp (-(mu * y)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : (1 : ℝ) ≤ ((k - (j - 1) : ℕ) : ℝ) := by exact_mod_cast hksub
        nlinarith [mul_pos hmu hy]
      have hpow : (1 - Real.exp (-(mu * y))) ^ (j - 1) ≤ 1 :=
        pow_le_one₀
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hmu.le hy.le))))
          (by linarith [Real.exp_pos (-(mu * y))])
      have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
      have hy_mem : y ∈ Set.Ioi (0 : ℝ) := hy
      have hF_eq : F y = C * (y * Real.exp (-(mu * y))) := Set.indicator_of_mem hy_mem _
      rw [abs_of_nonneg (mul_nonneg (pureDeathOrderStatPDF_nonneg hmu.le k j y) hy.le),
        hF_eq, abs_of_nonneg (mul_nonneg hC_nn (mul_nonneg hy.le (Real.exp_nonneg _))),
        pureDeathOrderStatPDF_def, ite_eq_left hy.le]
      calc (1 / ((j - 1).factorial : ℝ)) * ((k.factorial : ℝ) / ((k - j).factorial : ℝ)) *
            mu * Real.exp (-(((k - (j - 1) : ℕ) : ℝ) * mu * y)) *
            (1 - Real.exp (-(mu * y))) ^ (j - 1) * y
        _ ≤ C * Real.exp (-(mu * y)) * (1 - Real.exp (-(mu * y))) ^ (j - 1) * y := by
            gcongr
            exact pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (mul_nonneg hmu.le hy.le)))) _
        _ ≤ C * Real.exp (-(mu * y)) * 1 * y := by gcongr
        _ = C * (y * Real.exp (-(mu * y))) := by ring
    · rcases eq_or_lt_of_le (not_lt.mp hy) with rfl | hy_lt
      · simp [F]
      · have hy_nmem : y ∉ Set.Ioi (0 : ℝ) := hy
        have hF_zero : F y = 0 := Set.indicator_of_notMem hy_nmem _
        rw [hF_zero, pureDeathOrderStatPDF_def, ite_eq_right (not_le.mpr hy_lt), zero_mul, abs_zero]
  · refine (integrable_zero _ _ _).congr (Eventually.of_forall fun ω ↦ ?_); simp [h]

private lemma setIntegral_pureDeathOrderStat_eq_Icc {mu : ℝ} (hmu : 0 < mu) {k j : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) {tau : ℝ} (htau : 0 ≤ tau) :
    (∫ ω in {ω : Fin k → ℝ | deathTime k j ω < (tau : EReal)},
        (tau - pureDeathOrderStat k j ω) ∂(pureDeathMeasure mu k)) =
      ∫ y in (0 : ℝ)..tau, (tau - y) * pureDeathOrderStatPDF mu k j y := by
  have hj0 : j ≠ 0 := by omega
  let S : Set (Fin k → ℝ) := {ω | deathTime k j ω < (tau : EReal)}
  have hS_pre : S = pureDeathOrderStat k j ⁻¹' Set.Iio tau := by
    ext ω; simp [S, hj0, hjk, EReal.coe_lt_coe_iff]
  have hmeas_S : MeasurableSet S := by
    rw [hS_pre]; exact measurableSet_Iio.preimage (measurable_pureDeathOrderStat k j)
  have hfin : IsFiniteMeasure (pureDeathMeasure mu k) :=
    isFiniteMeasure_pureDeathMeasure hmu k
  have hm : HasPDF (pureDeathOrderStat k j) (pureDeathMeasure mu k) volume :=
    hasPDF_pureDeathOrderStat hmu hj1 hjk
  let ψ : ℝ → ℝ := (Set.Iio tau).indicator fun y ↦ tau - y
  have hψ_meas : AEStronglyMeasurable ψ volume :=
    ((continuous_const.sub continuous_id).measurable.indicator
      measurableSet_Iio).aestronglyMeasurable
  rw [← integral_indicator hmeas_S]
  have hcomp : (fun ω : Fin k → ℝ ↦ S.indicator (fun ω ↦ tau - pureDeathOrderStat k j ω) ω) =
      fun ω ↦ ψ (pureDeathOrderStat k j ω) := by
    ext ω
    by_cases hω : ω ∈ S
    · have hy : pureDeathOrderStat k j ω ∈ Set.Iio tau := by rwa [← Set.mem_preimage, ← hS_pre]
      dsimp only [ψ]; rw [Set.indicator_of_mem hω, Set.indicator_of_mem hy]
    · have hy : pureDeathOrderStat k j ω ∉ Set.Iio tau := by rwa [← Set.mem_preimage, ← hS_pre]
      dsimp only [ψ]; rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hy]
  rw [hcomp, ← @integral_pdf_smul_real (Fin k → ℝ) _ (pureDeathMeasure mu k) hfin
    (pureDeathOrderStat k j) hm ψ hψ_meas]
  have hae : (fun y : ℝ ↦ (pdf (pureDeathOrderStat k j) (pureDeathMeasure mu k) volume y).toReal •
      ψ y) =ᵐ[volume]
      (Set.Ico 0 tau).indicator fun y ↦ (tau - y) * pureDeathOrderStatPDF mu k j y := by
    filter_upwards [pdf_pureDeathOrderStat_ae_eq hmu hj1 hjk] with y hy
    rw [hy, ENNReal.toReal_ofReal (pureDeathOrderStatPDF_nonneg hmu.le k j y), smul_eq_mul]
    by_cases hy_mem : y ∈ Set.Ico 0 tau
    · dsimp only [ψ]
      rw [Set.indicator_of_mem hy_mem.2, Set.indicator_of_mem hy_mem, mul_comm]
    · rw [Set.indicator_of_notMem hy_mem]
      by_cases hlt : y < tau
      · rw [pureDeathOrderStatPDF_def, ite_eq_right (fun h0 ↦ hy_mem ⟨h0, hlt⟩), zero_mul]
      · simp [ψ, hlt]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ico,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le htau]

private lemma interval_sojourn_indicator_integral_Ioo {a b tau : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ y in Set.Ioc 0 tau, (if a < y ∧ y < b then (1 : ℝ) else 0)) =
      (if b < tau then b - a else 0) + (if a < tau ∧ tau ≤ b then tau - a else 0) := by
  have hset : (fun y : ℝ ↦ if a < y ∧ y < b then (1 : ℝ) else 0) =
      (Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y; by_cases hy : a < y ∧ y < b <;> simp [Set.indicator, hy]
  rw [hset, setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def]
  have hvol_eq : volume (Set.Ioc 0 tau ∩ Set.Ioo a b) = volume (Set.Ioo a (min b tau)) := by
    have hsub1 : Set.Ioo a (min b tau) ⊆ Set.Ioc 0 tau ∩ Set.Ioo a b := fun y ⟨hay, hy⟩ ↦
      ⟨⟨ha.trans_lt hay, (lt_min_iff.mp hy).2.le⟩, hay, (lt_min_iff.mp hy).1⟩
    have hsub2 : Set.Ioc 0 tau ∩ Set.Ioo a b ⊆ Set.Ioo a (min b tau) ∪ {tau} := by
      rintro y ⟨⟨_, hyt⟩, hay, hyb⟩
      rcases eq_or_lt_of_le hyt with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hay, lt_min hyb hlt⟩
    refine le_antisymm ?_ (measure_mono hsub1)
    calc volume (Set.Ioc 0 tau ∩ Set.Ioo a b)
      _ ≤ volume (Set.Ioo a (min b tau) ∪ {tau}) := measure_mono hsub2
      _ ≤ volume (Set.Ioo a (min b tau)) + volume ({tau} : Set ℝ) := measure_union_le _ _
      _ = volume (Set.Ioo a (min b tau)) := by simp
  rw [hvol_eq, Real.volume_Ioo]
  rcases lt_or_ge b tau with hbt | htb
  · have hnot : ¬ (a < tau ∧ tau ≤ b) := fun h ↦ by linarith
    rw [min_eq_left hbt.le, ite_eq_left hbt, ite_eq_right hnot, add_zero,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  · have hnot : ¬ b < tau := not_lt.mpr htb
    rw [min_eq_right htb, ite_eq_right hnot, zero_add]
    by_cases hat : a < tau
    · rw [ite_eq_left (⟨hat, htb⟩ : a < tau ∧ tau ≤ b),
        ENNReal.toReal_ofReal (sub_nonneg.mpr hat.le)]
    · have hnot2 : ¬ (a < tau ∧ tau ≤ b) := fun h ↦ hat h.1
      rw [ite_eq_right hnot2, ENNReal.ofReal_of_nonpos (by linarith), ENNReal.toReal_zero]

private lemma interval_sojourn_indicator_top {a tau : ℝ} (ha : 0 ≤ a) :
    (∫ y in Set.Ioc 0 tau, (if a < y then (1 : ℝ) else 0)) =
      (if a < tau then tau - a else 0) := by
  have hset : (fun y : ℝ ↦ if a < y then (1 : ℝ) else 0) =
      (Set.Ioi a).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y; by_cases hy : a < y <;> simp [Set.indicator, hy]
  rw [hset, setIntegral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def]
  have hinter : Set.Ioc 0 tau ∩ Set.Ioi a = Set.Ioc (max 0 a) tau := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, max_lt_iff]
    exact ⟨fun ⟨⟨hy0, hyt⟩, hay⟩ ↦ ⟨⟨hy0, hay⟩, hyt⟩,
      fun ⟨⟨hy0, hay⟩, hyt⟩ ↦ ⟨⟨hy0, hyt⟩, hay⟩⟩
  rw [hinter, Real.volume_Ioc, max_eq_right ha]
  by_cases hat : a < tau
  · rw [ite_eq_left hat, ENNReal.toReal_ofReal (sub_nonneg.mpr hat.le)]
  · rw [ite_eq_right hat, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (not_lt.mp hat)),
      ENNReal.toReal_zero]

private lemma ae_deathTime_ne_real {mu : ℝ} (hmu : 0 < mu) (k j : ℕ) {tau : ℝ} (htau : 0 < tau) :
    ∀ᵐ ω ∂(pureDeathMeasure mu k), deathTime k j ω ≠ (tau : EReal) := by
  by_cases hj0 : j = 0
  · filter_upwards with ω
    rw [deathTime_def, ite_eq_left hj0]
    exact Ne.symm (EReal.coe_ne_zero.mpr htau.ne')
  · by_cases hjk : j ≤ k
    · have hnull : pureDeathMeasure mu k {ω | deathTime k j ω = (tau : EReal)} = 0 := by
        have hs : {ω : Fin k → ℝ | deathTime k j ω = (tau : EReal)} =
            pureDeathOrderStat k j ⁻¹' {tau} := by
          ext ω; simp [hj0, hjk, EReal.coe_eq_coe_iff]
        rw [hs,
          ← Measure.map_apply (measurable_pureDeathOrderStat k j) (measurableSet_singleton tau),
          map_pureDeathOrderStat_eq_withDensity hmu (Nat.pos_of_ne_zero hj0) hjk,
          withDensity_apply _ (measurableSet_singleton tau)]
        simp
      exact ae_iff.mpr (by simpa using hnull)
    · filter_upwards with ω
      simp [hj0, hjk]

private lemma sojournLapse_eq_Fubini_real {mu : ℝ} (hmu : 0 < mu) {k m : ℕ} (hmk : m ≤ k)
    {tau : ℝ} (htau : 0 ≤ tau) :
    sojournLapse mu k m tau =
      ∫ y in (0 : ℝ)..tau,
        (pureDeathMeasure mu k).real {ω | deathTime k (k - m) ω < (y : EReal) ∧
          (y : EReal) < deathTime k (k - m + 1) ω} := by
  have hfin : IsFiniteMeasure (pureDeathMeasure mu k) :=
    isFiniteMeasure_pureDeathMeasure hmu k
  set j := k - m
  rcases eq_or_lt_of_le htau with rfl | htau_pos
  · rw [intervalIntegral.integral_same, sojournLapse_def, ite_eq_left hmk]
    dsimp only
    rw [cond_integral_mul_measureReal (pureDeathMeasure mu k) _ _,
      cond_integral_mul_measureReal (pureDeathMeasure mu k) _ _]
    have hnull1 : pureDeathMeasure mu k {ω | deathTime k (j + 1) ω < (0 : EReal)} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (ae_pos_pureDeathMeasure hmu k))
      intro hpos
      have h0 : (0 : EReal) ≤ deathTime k (j + 1) ω := by
        rw [deathTime_def, ite_eq_right (Nat.succ_ne_zero j)]
        split_ifs
        · exact EReal.coe_nonneg.mpr (pureDeathOrderStat_nonneg fun i ↦ (hpos i).le)
        · exact le_top
      exact not_lt_of_ge h0 hω
    have hnull2 : pureDeathMeasure mu k
        {ω | deathTime k j ω < (0 : EReal) ∧ (0 : EReal) < deathTime k (j + 1) ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (ae_pos_pureDeathMeasure hmu k))
      intro hpos
      have h0 : (0 : EReal) ≤ deathTime k j ω := by
        by_cases hj0 : j = 0
        · rw [deathTime_def, ite_eq_left hj0]
        · rw [deathTime_def, ite_eq_right hj0]
          split_ifs
          · exact EReal.coe_nonneg.mpr (pureDeathOrderStat_nonneg fun i ↦ (hpos i).le)
          · exact le_top
      exact not_lt_of_ge h0 hω.1
    change (∫ ω in {ω | deathTime k (j + 1) ω < (0 : EReal)},
          pureDeathOrderStat k (j + 1) ω - pureDeathOrderStat k j ω ∂pureDeathMeasure mu k) +
        (∫ ω in {ω | deathTime k j ω < (0 : EReal) ∧ (0 : EReal) < deathTime k (j + 1) ω},
          0 - pureDeathOrderStat k j ω ∂pureDeathMeasure mu k) = 0
    rw [Measure.restrict_eq_zero.mpr hnull1, integral_zero_measure,
      Measure.restrict_eq_zero.mpr hnull2, integral_zero_measure, add_zero]
  · have hdiff_int : Integrable (fun ω ↦ pureDeathOrderStat k (j + 1) ω - pureDeathOrderStat k j ω)
        (pureDeathMeasure mu k) :=
      (integrable_pureDeathOrderStat hmu k (j + 1)).sub (integrable_pureDeathOrderStat hmu k j)
    have htau_int : Integrable (fun ω ↦ tau - pureDeathOrderStat k j ω)
        (pureDeathMeasure mu k) :=
      (integrable_const tau).sub (integrable_pureDeathOrderStat hmu k j)
    rw [sojournLapse_def, ite_eq_left hmk]
    dsimp only
    rw [cond_integral_mul_measureReal (pureDeathMeasure mu k) _ _,
      cond_integral_mul_measureReal (pureDeathMeasure mu k) _ _]
    let ν : Measure ℝ := volume.restrict (Set.Ioc 0 tau)
    have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
    let Φ : (Fin k → ℝ) → ℝ → ℝ := fun ω y ↦
      if deathTime k j ω < (y : EReal) ∧ (y : EReal) < deathTime k (j + 1) ω then 1 else 0
    have hΦ_meas : Measurable (Function.uncurry Φ) := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurableSet_lt ((measurable_deathTime k j).comp measurable_fst)
          (measurable_snd.coe_real_ereal)).inter
        (measurableSet_lt (measurable_snd.coe_real_ereal)
          ((measurable_deathTime k (j + 1)).comp measurable_fst))
    have hΦ_int : Integrable (Function.uncurry Φ) ((pureDeathMeasure mu k).prod ν) :=
      Integrable.mono' (integrable_const (1 : ℝ)) hΦ_meas.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by dsimp only [Function.uncurry, Φ]; split_ifs <;> simp)
    have hrhs_eq : (∫ y in (0 : ℝ)..tau,
          (pureDeathMeasure mu k).real {ω | deathTime k j ω < (y : EReal) ∧
            (y : EReal) < deathTime k (j + 1) ω}) =
        ∫ y, (∫ ω, Φ ω y ∂(pureDeathMeasure mu k)) ∂ν := by
      rw [intervalIntegral.integral_of_le htau]
      refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
      have hset_m : MeasurableSet {ω : Fin k → ℝ | deathTime k j ω < (y : EReal) ∧
          (y : EReal) < deathTime k (j + 1) ω} :=
        (measurableSet_lt (measurable_deathTime k j) measurable_const).inter
          (measurableSet_lt measurable_const (measurable_deathTime k (j + 1)))
      rw [← @integral_indicator_one _ _ (pureDeathMeasure mu k) _ hset_m]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Φ]
      by_cases hω : deathTime k j ω < (y : EReal) ∧ (y : EReal) < deathTime k (j + 1) ω
      · rw [Set.indicator_of_mem hω, ite_eq_left hω]; rfl
      · rw [Set.indicator_of_notMem hω, ite_eq_right hω]
    rw [hrhs_eq, ← integral_integral_swap hΦ_int]
    let A₁ : Set (Fin k → ℝ) := {ω | deathTime k (j + 1) ω < (tau : EReal)}
    let A₂ : Set (Fin k → ℝ) := {ω | deathTime k j ω < (tau : EReal) ∧
      (tau : EReal) < deathTime k (j + 1) ω}
    have hA₁ : MeasurableSet A₁ :=
      measurableSet_lt (measurable_deathTime k (j + 1)) measurable_const
    have hA₂ : MeasurableSet A₂ :=
      (measurableSet_lt (measurable_deathTime k j) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_deathTime k (j + 1)))
    rw [← integral_indicator hA₁, ← integral_indicator hA₂,
      ← integral_add (hdiff_int.indicator hA₁) (htau_int.indicator hA₂)]
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_pureDeathMeasure hmu k, ae_deathTime_ne_real hmu k (j + 1) htau_pos]
      with ω hω hne_j1
    have hnn : ∀ i, 0 ≤ ω i := fun i ↦ (hω i).le
    have ha_nn : 0 ≤ pureDeathOrderStat k j ω := pureDeathOrderStat_nonneg hnn
    have hdj : deathTime k j ω = (pureDeathOrderStat k j ω : EReal) := by
      by_cases hj0 : j = 0
      · simp [hj0]
      · simp [hj0, show j ≤ k by omega]
    by_cases hj1_le : j + 1 ≤ k
    · have hd1 : deathTime k (j + 1) ω = (pureDeathOrderStat k (j + 1) ω : EReal) := by
        simp [hj1_le]
      have hab : pureDeathOrderStat k j ω ≤ pureDeathOrderStat k (j + 1) ω :=
        pureDeathOrderStat_mono hj1_le hnn (Nat.le_succ j)
      have hinner : ∫ y, Φ ω y ∂ν =
          (if pureDeathOrderStat k (j + 1) ω < tau then
              pureDeathOrderStat k (j + 1) ω - pureDeathOrderStat k j ω else 0) +
            (if pureDeathOrderStat k j ω < tau ∧ tau ≤ pureDeathOrderStat k (j + 1) ω then
              tau - pureDeathOrderStat k j ω else 0) := by
        dsimp only [ν, Φ]
        simp_rw [hdj, hd1, EReal.coe_lt_coe_iff]
        exact interval_sojourn_indicator_integral_Ioo ha_nn hab
      rw [hinner]
      have hne_real : pureDeathOrderStat k (j + 1) ω ≠ tau := by
        intro hEq; exact hne_j1 (by rw [hd1, hEq])
      have hc1 : ω ∈ A₁ ↔ pureDeathOrderStat k (j + 1) ω < tau := by
        rw [mem_ofPred, hd1, EReal.coe_lt_coe_iff]
      have hc2 : ω ∈ A₂ ↔ pureDeathOrderStat k j ω < tau ∧
          tau ≤ pureDeathOrderStat k (j + 1) ω := by
        rw [mem_ofPred, hdj, hd1, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hne_real.symm⟩⟩
      simp only [Set.indicator_apply, hc1, hc2]
    · have hd1 : deathTime k (j + 1) ω = ⊤ := by simp [hj1_le]
      have hinner : ∫ y, Φ ω y ∂ν =
          (if pureDeathOrderStat k j ω < tau then tau - pureDeathOrderStat k j ω else 0) := by
        dsimp only [ν, Φ]
        have heq : (fun y : ℝ ↦
            if (pureDeathOrderStat k j ω : EReal) < (y : EReal) ∧ (y : EReal) < (⊤ : EReal) then
              (1 : ℝ) else 0) =
            fun y : ℝ ↦ if pureDeathOrderStat k j ω < y then (1 : ℝ) else 0 := by
          ext y; simp [EReal.coe_lt_top, EReal.coe_lt_coe_iff]
        simp_rw [hdj, hd1]
        rw [heq]
        exact interval_sojourn_indicator_top ha_nn
      rw [hinner]
      have hc1 : ω ∉ A₁ := by rw [mem_ofPred, hd1]; exact not_top_lt
      have hc2 : ω ∈ A₂ ↔ pureDeathOrderStat k j ω < tau := by
        rw [mem_ofPred, hdj, hd1, EReal.coe_lt_coe_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, EReal.coe_lt_top tau⟩⟩
      rw [Set.indicator_of_notMem hc1, zero_add, Set.indicator_apply]
      by_cases h1 : ω ∈ A₂
      · rw [ite_eq_left h1, ite_eq_left (hc2.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hc2.mpr h))]

private lemma card_lt_eq_binomial_prob {mu : ℝ} (hmu : 0 < mu) (k m : ℕ) (hmk : m ≤ k)
    {y : ℝ} (hy : 0 < y) :
    (pureDeathMeasure mu k).real {ω | deathTime k (k - m) ω < (y : EReal) ∧
        (y : EReal) < deathTime k (k - m + 1) ω} =
      (k.choose m : ℝ) * Real.exp (-((m : ℝ) * mu * y)) * (1 - Real.exp (-(mu * y))) ^ (k - m) := by
  set j := k - m
  have hae_distinct : ∀ ω : Fin k → ℝ,
      deathTime k j ω < (y : EReal) ∧ (y : EReal) < deathTime k (j + 1) ω →
      (∀ i : Fin k, 0 ≤ ω i) →
      #{i : Fin k | ω i ≤ y} = j := by
    intro ω ⟨h1, h2⟩ _
    have hlt1 : j ≤ #{i : Fin k | ω i ≤ y} := by
      by_cases hj0 : j = 0
      · rw [hj0]; exact Nat.zero_le _
      · have hj_le : j ≤ k := by omega
        have hlt : pureDeathOrderStat k j ω < y := by
          simpa [deathTime_def, hj0, hj_le, EReal.coe_lt_coe_iff] using h1
        have hmem : 1 ≤ j ∧ j ≤ k := ⟨Nat.pos_of_ne_zero hj0, hj_le⟩
        have hord := hlt.le
        rw [pureDeathOrderStat_def, dite_eq_left hmem, TauCeti.orderStatistic_le_iff] at hord
        have hval : (⟨j - 1, by omega⟩ : Fin k).val = j - 1 := rfl
        rw [hval] at hord
        omega
    have hlt2 : #{i : Fin k | ω i ≤ y} ≤ j := by
      by_cases hj1_le : j + 1 ≤ k
      · have hgt : y < pureDeathOrderStat k (j + 1) ω := by
          simpa [deathTime_def, hj1_le, EReal.coe_lt_coe_iff] using h2
        have hnotle : ¬ pureDeathOrderStat k (j + 1) ω ≤ y := not_le.mpr hgt
        have hmem : 1 ≤ j + 1 ∧ j + 1 ≤ k := ⟨Nat.succ_pos j, hj1_le⟩
        rw [pureDeathOrderStat_def, dite_eq_left hmem, TauCeti.orderStatistic_le_iff] at hnotle
        simp only [not_lt] at hnotle
        omega
      · have hj_eq : j = k := by omega
        rw [hj_eq]
        simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin k ↦ ω i ≤ y)
    omega
  have hconv : {ω : Fin k → ℝ | deathTime k j ω < (y : EReal) ∧
      (y : EReal) < deathTime k (j + 1) ω} =ᵐ[pureDeathMeasure mu k]
      {ω : Fin k → ℝ | #{i : Fin k | ω i ≤ y} = j} := by
    have hae_neq : ∀ᵐ ω ∂(pureDeathMeasure mu k), ∀ i : Fin k, ω i ≠ y := by
      rw [ae_all_iff]
      intro i
      have hae_x : ∀ᵐ x ∂(expMeasure mu), x ≠ y := by
        rw [ae_iff]
        have hset : {a : ℝ | ¬ a ≠ y} = {y} := by ext a; simp
        rw [hset, expMeasure, gammaMeasure, withDensity_apply _ (measurableSet_singleton y)]
        simp
      exact (qmp_eval_pureDeathMeasure hmu i).ae hae_x
    filter_upwards [ae_pos_pureDeathMeasure hmu k, hae_neq] with ω hω_pos hω_neq
    constructor
    · intro hcond; exact hae_distinct ω hcond fun i ↦ (hω_pos i).le
    · intro hcard
      have h1 : deathTime k j ω < (y : EReal) := by
        by_cases hj0 : j = 0
        · simpa [deathTime_def, hj0, EReal.coe_lt_coe_iff] using hy
        · have hj_le : j ≤ k := by omega
          rw [deathTime_def, ite_eq_right hj0, ite_eq_left hj_le, EReal.coe_lt_coe_iff]
          have hmem : 1 ≤ j ∧ j ≤ k := ⟨Nat.pos_of_ne_zero hj0, hj_le⟩
          rw [pureDeathOrderStat_def, dite_eq_left hmem, TauCeti.orderStatistic_lt_iff]
          have heq_f : #{i : Fin k | ω i < y} = #{i : Fin k | ω i ≤ y} := by
            congr 1; ext i; simp [lt_iff_le_and_ne, hω_neq i]
          rw [heq_f, hcard]
          change (⟨j - 1, by omega⟩ : Fin k).val < j
          dsimp
          omega
      have h2 : (y : EReal) < deathTime k (j + 1) ω := by
        by_cases hj1_le : j + 1 ≤ k
        · rw [deathTime_def, ite_eq_right (Nat.succ_ne_zero j), ite_eq_left hj1_le,
            EReal.coe_lt_coe_iff, ← not_le]
          have hmem : 1 ≤ j + 1 ∧ j + 1 ≤ k := ⟨Nat.succ_pos j, hj1_le⟩
          rw [pureDeathOrderStat_def, dite_eq_left hmem, TauCeti.orderStatistic_le_iff]
          simp [hcard]
        · rw [deathTime_def, ite_eq_right (Nat.succ_ne_zero j), ite_eq_right hj1_le]
          exact EReal.coe_lt_top y
      exact ⟨h1, h2⟩
  rw [measureReal_def, measure_congr hconv,
    pureDeathMeasure_card_le_eq hmu hy.le k j]
  have hexp_le : Real.exp (-(mu * y)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hmu.le hy.le))
  have hnn : 0 ≤ (k.choose j : ℝ) * (1 - Real.exp (-(mu * y))) ^ j *
      (Real.exp (-(mu * y))) ^ (k - j) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hexp_le) _))
      (pow_nonneg (Real.exp_nonneg _) _)
  rw [ENNReal.toReal_ofReal hnn, Nat.choose_symm hmk, show k - j = m from by omega,
    ← Real.exp_nat_mul]
  rw [mul_comm (m : ℝ) (-(mu * y)), mul_comm (m : ℝ) mu]
  ring_nf

/-- Binomial survival-time integral representation of `Papers.«arxiv-2404.14035».sojournLapse`:
for $\mu > 0$, $m \le k$, and $\tau \ge 0$,
$l_m^k(\tau) = \int_0^\tau \binom{k}{m} e^{-m\mu t}(1 - e^{-\mu t})^{k - m}\,dt$. -/
theorem sojournLapse_eq_integral_binomial {mu : ℝ} (hmu : 0 < mu) {k m : ℕ} (hmk : m ≤ k)
    {tau : ℝ} (htau : 0 ≤ tau) :
    sojournLapse mu k m tau =
      ∫ t in (0 : ℝ)..tau, (k.choose m : ℝ) * Real.exp (-((m : ℝ) * mu * t)) *
        (1 - Real.exp (-(mu * t))) ^ (k - m) := by
  rw [sojournLapse_eq_Fubini_real hmu hmk htau,
    intervalIntegral.integral_of_le htau, intervalIntegral.integral_of_le htau,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ card_lt_eq_binomial_prob hmu k m hmk hy.1

/-- Empty-cohort boundary case $l_0^0(\tau) = \tau$ for $\mu > 0$ and $\tau \ge 0$. -/
theorem sojournLapse_zero_zero {mu : ℝ} (hmu : 0 < mu) {tau : ℝ} (htau : 0 ≤ tau) :
    sojournLapse mu 0 0 tau = tau := by
  rw [sojournLapse_eq_integral_binomial hmu le_rfl htau]
  simp

/-- Witness showing that replacing $Y_0^0$ by $\infty$ (`⊤ : EReal`) in the conditional
sojourn-lapse formula gives $0 \ne l_0^0(\tau)$ for every $\mu > 0$ and $\tau > 0$. -/
theorem sojournLapseInfZeroZero_ne_sojournLapse {mu tau : ℝ} (hmu : 0 < mu) (htau : 0 < tau) :
    sojournLapseInfZeroZero mu tau ≠ sojournLapse mu 0 0 tau := by
  rw [sojournLapseInfZeroZero_eq_zero, sojournLapse_zero_zero hmu htau.le]
  exact htau.ne

private lemma hasDerivAt_exp_neg_mul (r x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-(r * s))) (-(r * Real.exp (-(r * x)))) x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(r * s)) (-r) x := by
    have h := ((hasDerivAt_id x).const_mul (-r)).congr_deriv (mul_one (-r))
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp; ring)
  exact hlin.exp.congr_deriv (by ring)

private lemma hasDerivAt_one_sub_exp_neg_mul (r x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-(r * s))) (r * Real.exp (-(r * x))) x := by
  have h := (hasDerivAt_exp_neg_mul r x).neg.const_add 1
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv
    (by ring)

/-- Diagonal boundary case $l_m^m(\tau) = \frac{1}{m\mu}(1 - e^{-m\mu\tau})$ for $\mu > 0$,
$m > 0$, and $\tau \ge 0$. -/
theorem sojournLapse_self {mu : ℝ} (hmu : 0 < mu) {m : ℕ} (hm : 0 < m) {tau : ℝ}
    (htau : 0 ≤ tau) :
    sojournLapse mu m m tau = (1 / ((m : ℝ) * mu)) * (1 - Real.exp (-((m : ℝ) * mu * tau))) := by
  rw [sojournLapse_eq_integral_binomial hmu le_rfl htau]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
  let r : ℝ := (m : ℝ) * mu
  have hr_ne : r ≠ 0 := (mul_pos (Nat.cast_pos.mpr hm) hmu).ne'
  let F : ℝ → ℝ := fun t ↦ -(1 / r) * Real.exp (-(r * t))
  have hderiv : ∀ t ∈ Set.uIcc 0 tau, HasDerivAt F (Real.exp (-(r * t))) t := by
    intro t _
    have h1 := (hasDerivAt_exp_neg_mul r t).const_mul (-(1 / r))
    refine h1.congr_deriv ?_
    field_simp [hr_ne]
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-(r * t))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 tau)]
  dsimp only [F, r]
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
  ring

/-- Zero-remaining-competitor case $l_0^k(\tau) = \int_0^\tau (\tau - y) f_{Y_k^k}(y)\,dy$ for
$\mu > 0$, $k \ge 1$, and $\tau \ge 0$. -/
theorem sojournLapse_zero_right {mu : ℝ} (hmu : 0 < mu) {k : ℕ} (hk : 1 ≤ k) {tau : ℝ}
    (htau : 0 ≤ tau) :
    sojournLapse mu k 0 tau = ∫ y in (0 : ℝ)..tau, (tau - y) * pureDeathOrderStatPDF mu k k y := by
  have hfin : IsFiniteMeasure (pureDeathMeasure mu k) :=
    isFiniteMeasure_pureDeathMeasure hmu k
  rw [sojournLapse_def, ite_eq_left (Nat.zero_le k)]
  dsimp only
  rw [Nat.sub_zero, cond_integral_mul_measureReal (pureDeathMeasure mu k) _ _,
    cond_integral_mul_measureReal (pureDeathMeasure mu k) _ _]
  have hnull1 : pureDeathMeasure mu k {ω | deathTime k (k + 1) ω < (tau : EReal)} = 0 := by
    have hset : {ω : Fin k → ℝ | deathTime k (k + 1) ω < (tau : EReal)} = ∅ := by
      ext ω; simp [not_top_lt]
    rw [hset, measure_empty]
  have heq2 : {ω : Fin k → ℝ | deathTime k k ω < (tau : EReal) ∧
      (tau : EReal) < deathTime k (k + 1) ω} =
      {ω : Fin k → ℝ | deathTime k k ω < (tau : EReal)} := by
    ext ω; simp [EReal.coe_lt_top]
  rw [Measure.restrict_eq_zero.mpr hnull1, integral_zero_measure, zero_add, heq2]
  exact setIntegral_pureDeathOrderStat_eq_Icc hmu hk le_rfl htau

/-- Order-statistic density integral representation of `Papers.«arxiv-2404.14035».sojournLapse`:
for $\mu > 0$, $0 < m < k$, and $\tau \ge 0$,
$l_m^k(\tau) = \frac{1}{m\mu}\int_0^\tau (1 - e^{-m\mu(\tau - y)}) f_{Y_{k-m}^k}(y)\,dy$. -/
theorem sojournLapse_eq_integral_pdf {mu : ℝ} (hmu : 0 < mu) {k m : ℕ} (hm : 0 < m)
    (hmk : m < k) {tau : ℝ} (htau : 0 ≤ tau) :
    sojournLapse mu k m tau =
      (1 / ((m : ℝ) * mu)) *
        ∫ y in (0 : ℝ)..tau, (1 - Real.exp (-((m : ℝ) * mu * (tau - y)))) *
          pureDeathOrderStatPDF mu k (k - m) y := by
  have hmk_le : m ≤ k := hmk.le
  rw [sojournLapse_eq_integral_binomial hmu hmk_le htau]
  set j := k - m
  have hj1 : 1 ≤ j := by omega
  have hjk : j ≤ k := Nat.sub_le k m
  let g : ℝ → ℝ := fun y ↦
    (j : ℝ) * (k.choose j : ℝ) * mu *
      Real.exp (-(((k - (j - 1) : ℕ) : ℝ) * mu * y)) * (1 - Real.exp (-(mu * y))) ^ (j - 1)
  have hcongr_pdf : ∫ y in (0 : ℝ)..tau, (1 - Real.exp (-((m : ℝ) * mu * (tau - y)))) *
      pureDeathOrderStatPDF mu k j y =
      ∫ y in (0 : ℝ)..tau, (1 - Real.exp (-((m : ℝ) * mu * (tau - y)))) * g y := by
    rw [intervalIntegral.integral_of_le htau, intervalIntegral.integral_of_le htau]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    dsimp only [g]
    rw [pureDeathOrderStatPDF_of_nonneg_choose hj1 hjk hy.1.le]
  rw [hcongr_pdf]
  let w : ℝ → ℝ := fun y ↦ (1 - Real.exp (-((m : ℝ) * mu * (tau - y)))) / ((m : ℝ) * mu)
  let w' : ℝ → ℝ := fun y ↦ -(Real.exp (-((m : ℝ) * mu * (tau - y))))
  let P : ℝ → ℝ := fun y ↦
    (k.choose m : ℝ) * Real.exp (-((m : ℝ) * mu * y)) * (1 - Real.exp (-(mu * y))) ^ j
  let P' : ℝ → ℝ := fun y ↦
    (k.choose m : ℝ) * (-((m : ℝ) * mu * Real.exp (-((m : ℝ) * mu * y))) *
        (1 - Real.exp (-(mu * y))) ^ j +
      Real.exp (-((m : ℝ) * mu * y)) *
        ((j : ℝ) * (1 - Real.exp (-(mu * y))) ^ (j - 1) * (mu * Real.exp (-(mu * y)))))
  have hw_deriv : ∀ y ∈ Set.uIcc 0 tau, HasDerivAt w (w' y) y := by
    intro y _
    have hm_ne : ((m : ℝ) * mu) ≠ 0 := (mul_pos (Nat.cast_pos.mpr hm) hmu).ne'
    have hlin : HasDerivAt (fun s : ℝ ↦ -((m : ℝ) * mu * (tau - s))) ((m : ℝ) * mu) y := by
      have hsub : HasDerivAt (fun s : ℝ ↦ tau - s) (-1) y := by
        have h := (hasDerivAt_id y).neg.const_add tau
        exact h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp; ring)
      have hmul := hsub.const_mul (-((m : ℝ) * mu))
      exact (hmul.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv
        (by ring)
    have hexp : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-((m : ℝ) * mu * (tau - s))))
        (-((m : ℝ) * mu * Real.exp (-((m : ℝ) * mu * (tau - y))))) y := by
      have h1 := hlin.exp.neg.const_add 1
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv
        (by ring)
    refine (hexp.div_const ((m : ℝ) * mu)).congr_deriv ?_
    dsimp only [w']
    field_simp [hm_ne]
  have hP_deriv : ∀ y ∈ Set.uIcc 0 tau, HasDerivAt P (P' y) y := by
    intro y _
    let f1 : ℝ → ℝ := fun s ↦ Real.exp (-((m : ℝ) * mu * s))
    let f2 : ℝ → ℝ := fun s ↦ (1 - Real.exp (-(mu * s))) ^ j
    have h1 : HasDerivAt f1 (-((m : ℝ) * mu * f1 y)) y := hasDerivAt_exp_neg_mul ((m : ℝ) * mu) y
    have h2 : HasDerivAt f2
        ((j : ℝ) * (1 - Real.exp (-(mu * y))) ^ (j - 1) * (mu * Real.exp (-(mu * y)))) y :=
      (hasDerivAt_one_sub_exp_neg_mul mu y).pow j
    have hmul : HasDerivAt (fun s ↦ (k.choose m : ℝ) * (f1 s * f2 s))
        ((k.choose m : ℝ) * (-((m : ℝ) * mu * f1 y) * f2 y +
          f1 y * ((j : ℝ) * (1 - Real.exp (-(mu * y))) ^ (j - 1) * (mu * Real.exp (-(mu * y))))))
        y := (h1.mul h2).const_mul (k.choose m : ℝ)
    have hP_eq : P = fun s ↦ (k.choose m : ℝ) * (f1 s * f2 s) := by
      ext s; dsimp only [P, f1, f2]; ring
    rw [hP_eq]
    convert hmul using 1
  have hg_split : ∀ y : ℝ, g y = P' y + (m : ℝ) * mu * P y := by
    intro y
    have hkm_eq : k - (j - 1) = m + 1 := by omega
    have hexp_eq : Real.exp (-(((k - (j - 1) : ℕ) : ℝ) * mu * y)) =
        Real.exp (-((m : ℝ) * mu * y)) * Real.exp (-(mu * y)) := by
      rw [hkm_eq, ← Real.exp_add]; congr 1; push_cast; ring
    dsimp only [g, P, P']
    rw [Nat.choose_symm hmk_le, hexp_eq]
    ring
  have hintegrand : ∀ y : ℝ, (1 / ((m : ℝ) * mu)) *
      ((1 - Real.exp (-((m : ℝ) * mu * (tau - y)))) * g y) =
      w y * P' y + ((1 - Real.exp (-((m : ℝ) * mu * (tau - y)))) * P y) := by
    intro y
    rw [hg_split y]
    dsimp only [w]
    have hm_ne : ((m : ℝ) * mu) ≠ 0 := (mul_pos (Nat.cast_pos.mpr hm) hmu).ne'
    field_simp [hm_ne]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hw_deriv hP_deriv
    ((by fun_prop : Continuous w').intervalIntegrable 0 tau)
    ((by fun_prop : Continuous P').intervalIntegrable 0 tau)
  have hw_tau : w tau = 0 := by simp [w]
  have hP_0 : P 0 = 0 := by
    have hj_ne : j ≠ 0 := by omega
    simp [P, hj_ne]
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [hintegrand]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun y ↦ w y * P' y).intervalIntegrable 0 tau)
    ((by fun_prop : Continuous fun y ↦
      (1 - Real.exp (-((m : ℝ) * mu * (tau - y)))) * P y).intervalIntegrable 0 tau),
    hibp, hw_tau, hP_0, zero_mul, mul_zero, sub_self, zero_sub,
    ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun y ↦ -(w' y * P y)).intervalIntegrable 0 tau)
      ((by fun_prop : Continuous fun y ↦
        (1 - Real.exp (-((m : ℝ) * mu * (tau - y)))) * P y).intervalIntegrable 0 tau)]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  dsimp only [w', P]
  ring

/-- Partition of $[0, \tau]$ across all remaining-competitor counts:
for $\mu > 0$, $k \in \mathbb{N}$, and $\tau \ge 0$, $\sum_{j=0}^k l_{k-j}^k(\tau) = \tau$. -/
theorem sum_sojournLapse_eq {mu : ℝ} (hmu : 0 < mu) (k : ℕ) {tau : ℝ} (htau : 0 ≤ tau) :
    (∑ j ∈ Finset.range (k + 1), sojournLapse mu k (k - j) tau) = tau := by
  have hsum : (∑ j ∈ Finset.range (k + 1), sojournLapse mu k (k - j) tau) =
      ∑ j ∈ Finset.range (k + 1),
        ∫ t in (0 : ℝ)..tau, (k.choose (k - j) : ℝ) * Real.exp (-(((k - j : ℕ) : ℝ) * mu * t)) *
          (1 - Real.exp (-(mu * t))) ^ (k - (k - j)) :=
    Finset.sum_congr rfl fun j _ ↦ sojournLapse_eq_integral_binomial hmu (Nat.sub_le k j) htau
  rw [hsum, ← intervalIntegral.integral_finsetSum]
  · have hid : ∀ t : ℝ,
        (∑ j ∈ Finset.range (k + 1), (k.choose (k - j) : ℝ) *
          Real.exp (-(((k - j : ℕ) : ℝ) * mu * t)) *
          (1 - Real.exp (-(mu * t))) ^ (k - (k - j))) = 1 := by
      intro t
      have heq : (∑ j ∈ Finset.range (k + 1), (k.choose (k - j) : ℝ) *
            Real.exp (-(((k - j : ℕ) : ℝ) * mu * t)) *
            (1 - Real.exp (-(mu * t))) ^ (k - (k - j))) =
          ∑ r ∈ Finset.range (k + 1), (1 - Real.exp (-(mu * t))) ^ r *
            (Real.exp (-(mu * t))) ^ (k - r) * (k.choose r : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Nat.sub_sub_self hjk, Nat.choose_symm hjk, ← Real.exp_nat_mul]
        ring_nf
      rw [heq, ← add_pow, sub_add_cancel, one_pow]
    simp_rw [hid]; simp
  · intro j _
    exact (by fun_prop : Continuous fun t : ℝ ↦ (k.choose (k - j) : ℝ) *
      Real.exp (-(((k - j : ℕ) : ℝ) * mu * t)) *
      (1 - Real.exp (-(mu * t))) ^ (k - (k - j))).intervalIntegrable 0 tau

end SojournLapse

/-! ### Poisson-weighted sojourn-lapse series and upper incomplete gamma evaluation -/

section SojournPoissonSeries

private lemma sojournLapse_nonneg {mu : ℝ} (hmu : 0 < mu) (k m : ℕ) {tau : ℝ} (htau : 0 ≤ tau) :
    0 ≤ sojournLapse mu k m tau := by
  by_cases hmk : m ≤ k
  · rw [sojournLapse_eq_integral_binomial hmu hmk htau]
    refine intervalIntegral.integral_nonneg htau fun t ht ↦ ?_
    have hexp_le : Real.exp (-(mu * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hmu.le ht.1))
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))
      (pow_nonneg (sub_nonneg.mpr hexp_le) _)
  · rw [sojournLapse_def, ite_eq_right hmk]

private lemma sojournLapse_le_tau {mu : ℝ} (hmu : 0 < mu) (k m : ℕ) {tau : ℝ} (htau : 0 ≤ tau) :
    sojournLapse mu k m tau ≤ tau := by
  by_cases hmk : m ≤ k
  · have hmem : k - m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    calc sojournLapse mu k m tau
      _ = sojournLapse mu k (k - (k - m)) tau := by rw [Nat.sub_sub_self hmk]
      _ ≤ ∑ j ∈ Finset.range (k + 1), sojournLapse mu k (k - j) tau :=
          Finset.single_le_sum (fun j _ ↦ sojournLapse_nonneg hmu k (k - j) htau) hmem
      _ = tau := sum_sojournLapse_eq hmu k htau
  · rw [sojournLapse_def, ite_eq_right hmk]; exact htau

/-- Summability of the Poisson-weighted sojourn-lapse series $k \mapsto p_k l_m^k(\tau)$ for
$\lambda \ge 0$, $\mu > 0$, $m \in \mathbb{N}$, and $\tau \ge 0$. -/
theorem summable_stationaryPopPMF_mul_sojournLapse {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (m : ℕ) {tau : ℝ} (htau : 0 ≤ tau) :
    Summable fun k : ℕ ↦ stationaryPopPMF lam mu k * sojournLapse mu k m tau := by
  refine ((summable_stationaryPopPMF lam mu).mul_left tau).of_nonneg_of_le
    (fun k ↦ mul_nonneg (stationaryPopPMF_nonneg hlam hmu k) (sojournLapse_nonneg hmu k m htau))
    fun k ↦ ?_
  rw [mul_comm tau]
  exact mul_le_mul_of_nonneg_left (sojournLapse_le_tau hmu k m htau)
    (stationaryPopPMF_nonneg hlam hmu k)

private lemma upperIncompleteGamma_diff_eq_integral {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (m : ℕ) {tau : ℝ} (htau : 0 ≤ tau) :
    (1 / mu) * (1 / (m.factorial : ℝ)) *
        (Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * tau))) -
          Real.upperIncompleteGamma (m : ℝ) (lam / mu)) =
      (lam / mu) ^ m * (1 / (m.factorial : ℝ)) *
        ∫ t in (0 : ℝ)..tau, Real.exp (-((m : ℝ) * mu * t)) *
          Real.exp (-((lam / mu) * Real.exp (-(mu * t)))) := by
  let a : ℝ := (lam / mu) * Real.exp (-(mu * tau))
  let b : ℝ := lam / mu
  have ha_pos : 0 < a := mul_pos (div_pos hlam hmu) (Real.exp_pos _)
  have hab : a ≤ b := mul_le_of_le_one_right (div_pos hlam hmu).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hmu.le htau)))
  have hgam_diff : Real.upperIncompleteGamma (m : ℝ) a - Real.upperIncompleteGamma (m : ℝ) b =
      ∫ z in a..b, z ^ ((m : ℝ) - 1) * Real.exp (-z) := by
    have hcont : ContinuousOn (fun z : ℝ ↦ z ^ ((m : ℝ) - 1) * Real.exp (-z)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine fun z hz ↦ ((continuousAt_rpow_const z ((m : ℝ) - 1)
        (Or.inl (ha_pos.trans_le hz.1).ne')).mul
        (continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt
    have hderiv : ∀ z ∈ Set.uIcc a b,
        HasDerivAt (fun x ↦ -Real.upperIncompleteGamma (m : ℝ) x)
          (z ^ ((m : ℝ) - 1) * Real.exp (-z)) z := by
      intro z hz
      rw [Set.uIcc_of_le hab] at hz
      have h1 := (Real.hasDerivAt_upperIncompleteGamma (m : ℝ) (ha_pos.trans_le hz.1)).neg
      exact h1.congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    linarith
  rw [hgam_diff]
  let f : ℝ → ℝ := fun t ↦ (lam / mu) * Real.exp (-(mu * t))
  let f' : ℝ → ℝ := fun t ↦ -((lam / mu) * mu * Real.exp (-(mu * t)))
  have hf_deriv : ∀ t ∈ Set.uIcc 0 tau, HasDerivAt f (f' t) t := fun t _ ↦
    ((hasDerivAt_exp_neg_mul mu t).const_mul (lam / mu)).congr_deriv (by dsimp only [f']; ring)
  let g : ℝ → ℝ := fun z ↦ z ^ ((m : ℝ) - 1) * Real.exp (-z)
  have hg_cont : ContinuousOn g (f '' Set.uIcc 0 tau) := by
    rintro z ⟨t, _, rfl⟩
    exact ((continuousAt_rpow_const (f t) ((m : ℝ) - 1)
      (Or.inl (mul_pos (div_pos hlam hmu) (Real.exp_pos _)).ne')).mul
      (continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt
  have hsub := intervalIntegral.integral_comp_mul_deriv' hf_deriv
    (by fun_prop : Continuous f').continuousOn hg_cont
  have hf0 : f 0 = b := by simp [f, b]
  have hftau : f tau = a := by simp [f, a]
  rw [hf0, hftau, intervalIntegral.integral_symm a b] at hsub
  have hsub' : ∫ z in a..b, g z = -∫ t in (0 : ℝ)..tau, g (f t) * f' t := by
    have hsub'' : (∫ t in (0 : ℝ)..tau, g (f t) * f' t) = -∫ z in a..b, g z := hsub
    linarith [hsub'']
  rw [hsub', ← intervalIntegral.integral_neg,
    ← @intervalIntegral.integral_const_mul ℝ _ _ _ _ _ ((1 / mu) * (1 / (m.factorial : ℝ)))
      (fun t ↦ -(g (f t) * f' t)),
    ← @intervalIntegral.integral_const_mul ℝ _ _ _ _ _ ((lam / mu) ^ m * (1 / (m.factorial : ℝ)))
      (fun t ↦ Real.exp (-((m : ℝ) * mu * t)) * Real.exp (-((lam / mu) * Real.exp (-(mu * t)))))]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [g, f, f']
  have hexp_pos : 0 < Real.exp (-(mu * t)) := Real.exp_pos _
  have hm_rpow : ((lam / mu) * Real.exp (-(mu * t))) ^ ((m : ℝ) - 1) *
      ((lam / mu) * mu * Real.exp (-(mu * t))) =
      mu * (lam / mu) ^ m * Real.exp (-((m : ℝ) * mu * t)) := by
    calc ((lam / mu) * Real.exp (-(mu * t))) ^ ((m : ℝ) - 1) *
          ((lam / mu) * mu * Real.exp (-(mu * t)))
      _ = mu * ((lam / mu * Real.exp (-(mu * t))) ^ ((m : ℝ) - 1) *
            (lam / mu * Real.exp (-(mu * t))) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = mu * (lam / mu * Real.exp (-(mu * t))) ^ (m : ℝ) := by
          rw [← Real.rpow_add (mul_pos (div_pos hlam hmu) hexp_pos), sub_add_cancel]
      _ = mu * (lam / mu) ^ m * Real.exp (-((m : ℝ) * mu * t)) := by
          rw [Real.mul_rpow (div_pos hlam hmu).le hexp_pos.le, Real.rpow_natCast,
            Real.rpow_natCast, ← Real.exp_nat_mul, ← mul_assoc]
          congr 2; ring
  have hmu_ne : mu ≠ 0 := hmu.ne'
  calc (1 / mu) * (1 / (m.factorial : ℝ)) *
        -(((lam / mu) * Real.exp (-(mu * t))) ^ ((m : ℝ) - 1) *
          Real.exp (-((lam / mu) * Real.exp (-(mu * t)))) *
          -((lam / mu) * mu * Real.exp (-(mu * t))))
    _ = (1 / mu) * (1 / (m.factorial : ℝ)) *
          (((lam / mu) * Real.exp (-(mu * t))) ^ ((m : ℝ) - 1) *
            ((lam / mu) * mu * Real.exp (-(mu * t)))) *
          Real.exp (-((lam / mu) * Real.exp (-(mu * t)))) := by ring
    _ = (1 / mu) * (1 / (m.factorial : ℝ)) *
          (mu * (lam / mu) ^ m * Real.exp (-((m : ℝ) * mu * t))) *
          Real.exp (-((lam / mu) * Real.exp (-(mu * t)))) := by rw [hm_rpow]
    _ = (lam / mu) ^ m * (1 / (m.factorial : ℝ)) *
          (Real.exp (-((m : ℝ) * mu * t)) * Real.exp (-((lam / mu) * Real.exp (-(mu * t))))) := by
        field_simp [hmu_ne]

/-- Poisson-weighted sojourn-lapse summation identity: for $\mu > 0$, $\lambda > 0$,
$\tau \ge 0$, and every $m \in \mathbb{N}$,
$\sum_{k=0}^\infty p_k l_m^k(\tau) = \frac{1}{\mu m!}
\bigl(\Gamma(m, \frac{\lambda}{\mu} e^{-\mu\tau}) - \Gamma(m, \frac{\lambda}{\mu})\bigr)$. -/
theorem tsum_stationaryPopPMF_mul_sojournLapse {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (m : ℕ) {tau : ℝ} (htau : 0 ≤ tau) :
    (∑' k : ℕ, stationaryPopPMF lam mu k * sojournLapse mu k m tau) =
      (1 / mu) * (1 / (m.factorial : ℝ)) *
        (Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * tau))) -
          Real.upperIncompleteGamma (m : ℝ) (lam / mu)) := by
  rw [upperIncompleteGamma_diff_eq_integral hlam hmu m htau]
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 tau)
  let F : ℕ → ℝ → ℝ := fun k t ↦
    if m ≤ k then
      stationaryPopPMF lam mu k * ((k.choose m : ℝ) * Real.exp (-((m : ℝ) * mu * t)) *
        (1 - Real.exp (-(mu * t))) ^ (k - m))
    else 0
  have hterm : ∀ k : ℕ, stationaryPopPMF lam mu k * sojournLapse mu k m tau =
      ∫ t in (0 : ℝ)..tau, F k t := fun k ↦ by
    by_cases hmk : m ≤ k
    · simp only [F, ite_eq_left hmk, sojournLapse_eq_integral_binomial hmu hmk htau,
        intervalIntegral.integral_const_mul]
    · simp [F, hmk]
  simp_rw [hterm]
  have hF_int : ∀ k : ℕ, Integrable (F k) ν := fun k ↦ by
    by_cases hmk : m ≤ k
    · have hc : Continuous fun t : ℝ ↦ stationaryPopPMF lam mu k *
          ((k.choose m : ℝ) * Real.exp (-((m : ℝ) * mu * t)) *
            (1 - Real.exp (-(mu * t))) ^ (k - m)) := by fun_prop
      have hint : IntegrableOn (fun t : ℝ ↦ stationaryPopPMF lam mu k *
          ((k.choose m : ℝ) * Real.exp (-((m : ℝ) * mu * t)) *
            (1 - Real.exp (-(mu * t))) ^ (k - m))) (Set.Ioc 0 tau) volume :=
        hc.integrableOn_Ioc
      have hEq : F k = fun t : ℝ ↦ stationaryPopPMF lam mu k *
          ((k.choose m : ℝ) * Real.exp (-((m : ℝ) * mu * t)) *
            (1 - Real.exp (-(mu * t))) ^ (k - m)) := by
        ext t; simp [F, hmk]
      rwa [hEq]
    · simp [F, hmk]
  have hnorm_sum : Summable fun k : ℕ ↦ ∫ t, ‖F k t‖ ∂ν := by
    have hbound : ∀ k : ℕ, ∫ t, ‖F k t‖ ∂ν ≤ stationaryPopPMF lam mu k * tau := by
      intro k
      by_cases hmk : m ≤ k
      · have hnn : ∀ t ∈ Set.Ioc 0 tau, 0 ≤ F k t := fun t ht ↦ by
          dsimp only [F]; rw [ite_eq_left hmk]
          have hexp_le : Real.exp (-(mu * t)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hmu.le ht.1.le))
          exact mul_nonneg (stationaryPopPMF_nonneg hlam.le hmu k)
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))
              (pow_nonneg (sub_nonneg.mpr hexp_le) _))
        have hint_nn : ∫ t, ‖F k t‖ ∂ν = ∫ t in (0 : ℝ)..tau, F k t := by
          rw [intervalIntegral.integral_of_le htau]
          exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
            by rw [Real.norm_eq_abs, abs_of_nonneg (hnn t ht)]
        rw [hint_nn, ← hterm k]
        exact mul_le_mul_of_nonneg_left (sojournLapse_le_tau hmu k m htau)
          (stationaryPopPMF_nonneg hlam.le hmu k)
      · have hF0 : F k = 0 := by ext t; simp [F, hmk]
        rw [hF0]
        simp only [Pi.zero_apply, norm_zero, integral_zero]
        exact mul_nonneg (stationaryPopPMF_nonneg hlam.le hmu k) htau
    exact ((summable_stationaryPopPMF lam mu).mul_right tau).of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbound
  have htsum_eq := (integral_tsum_of_summable_integral_norm hF_int hnorm_sum).symm
  have hlhs_swap : (∑' k : ℕ, ∫ t in (0 : ℝ)..tau, F k t) =
      ∫ t in (0 : ℝ)..tau, ∑' k : ℕ, F k t := by
    simp_rw [intervalIntegral.integral_of_le htau]; exact htsum_eq.symm
  rw [hlhs_swap, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hshift : HasSum (fun k : ℕ ↦ F k t)
      ((lam / mu) ^ m * (1 / (m.factorial : ℝ)) *
        (Real.exp (-((m : ℝ) * mu * t)) * Real.exp (-((lam / mu) * Real.exp (-(mu * t)))))) := by
    rw [← hasSum_nat_add_iff' m]
    have h0 : (∑ i ∈ Finset.range m, F i t) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [F, not_le.mpr (Finset.mem_range.mp hi)]
    rw [h0, sub_zero]
    let z : ℝ := (lam / mu) * (1 - Real.exp (-(mu * t)))
    let C : ℝ := (lam / mu) ^ m * (1 / (m.factorial : ℝ)) *
      Real.exp (-((m : ℝ) * mu * t)) * Real.exp (-(lam / mu))
    have hexp := (NormedSpace.expSeries_div_hasSum_exp z).mul_left C
    rw [← Real.exp_eq_exp_ℝ] at hexp
    have hval : C * Real.exp z = (lam / mu) ^ m * (1 / (m.factorial : ℝ)) *
        (Real.exp (-((m : ℝ) * mu * t)) * Real.exp (-((lam / mu) * Real.exp (-(mu * t))))) := by
      dsimp only [C, z]; rw [mul_assoc _ (Real.exp (-(lam / mu))), ← Real.exp_add]; ring_nf
    rw [hval] at hexp
    refine hexp.congr_fun fun r ↦ ?_
    have hmk : m ≤ r + m := Nat.le_add_left m r
    dsimp only [F]
    rw [ite_eq_left hmk, Nat.add_sub_cancel r m, stationaryPopPMF_def]
    have hchoose : ((r + m).choose m : ℝ) =
        ((r + m).factorial : ℝ) / ((m.factorial : ℝ) * (r.factorial : ℝ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hmk
      rw [Nat.add_sub_cancel r m] at hnat
      have hf1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hcast : ((r + m).choose m : ℝ) * (m.factorial : ℝ) * (r.factorial : ℝ) =
          ((r + m).factorial : ℝ) := by exact_mod_cast hnat
      field_simp [hf1, hf2]; linarith
    have hfac1 : ((r + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcancel : (1 / ((r + m).factorial : ℝ)) *
        (((r + m).factorial : ℝ) / ((m.factorial : ℝ) * (r.factorial : ℝ))) =
        (1 / (m.factorial : ℝ)) * (1 / (r.factorial : ℝ)) := by
      field_simp [hfac1]
    dsimp only [C, z]
    rw [hchoose, mul_pow, pow_add, div_eq_mul_one_div _ (r.factorial : ℝ)]
    linear_combination (lam / mu) ^ r * (lam / mu) ^ m * Real.exp (-(lam / mu)) *
      Real.exp (-((m : ℝ) * mu * t)) * (1 - Real.exp (-(mu * t))) ^ r * hcancel
  exact hshift.tsum_eq

/-- Shifted-index form $\sum_{r=0}^\infty p_{m+r} l_m^{m+r}(\tau)$ of the Poisson-weighted
sojourn-lapse upper incomplete gamma summation identity. -/
theorem tsum_shift_stationaryPopPMF_mul_sojournLapse {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (m : ℕ) {tau : ℝ} (htau : 0 ≤ tau) :
    (∑' r : ℕ, stationaryPopPMF lam mu (m + r) * sojournLapse mu (m + r) m tau) =
      (1 / mu) * (1 / (m.factorial : ℝ)) *
        (Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * tau))) -
          Real.upperIncompleteGamma (m : ℝ) (lam / mu)) := by
  have hs := summable_stationaryPopPMF_mul_sojournLapse hlam.le hmu m htau
  have hsum : (∑' k : ℕ, stationaryPopPMF lam mu k * sojournLapse mu k m tau) =
      (∑ i ∈ Finset.range m, stationaryPopPMF lam mu i * sojournLapse mu i m tau) +
        ∑' r : ℕ, stationaryPopPMF lam mu (r + m) * sojournLapse mu (r + m) m tau :=
    (hs.sum_add_tsum_nat_add m).symm
  have h0 : (∑ i ∈ Finset.range m, stationaryPopPMF lam mu i * sojournLapse mu i m tau) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [not_le.mpr (Finset.mem_range.mp hi)]
  rw [h0, zero_add] at hsum
  have hcomm : (∑' r : ℕ, stationaryPopPMF lam mu (m + r) * sojournLapse mu (m + r) m tau) =
      ∑' r : ℕ, stationaryPopPMF lam mu (r + m) * sojournLapse mu (r + m) m tau :=
    tsum_congr fun r ↦ by rw [add_comm m r]
  rw [hcomm, ← hsum]
  exact tsum_stationaryPopPMF_mul_sojournLapse hlam hmu m htau

end SojournPoissonSeries

/-! ### Expected size at age conditioned on cohort size and unconditionally -/

section ExpectedSizeAtAge

/-- Conditional expected size $s_k(\tau) = \sum_{j=0}^k g_{k-j} l_{k-j}^k(\tau)$ at age $\tau$
of a newborn entering a cohort of $k$ older individuals. -/
def cohortExpectedSize (gSeq : ℕ → ℝ) (mu : ℝ) (k : ℕ) (tau : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), gSeq (k - j) * sojournLapse mu k (k - j) tau

/-- Unfolding equation for `Papers.«arxiv-2404.14035».cohortExpectedSize`. -/
theorem cohortExpectedSize_def (gSeq : ℕ → ℝ) (mu : ℝ) (k : ℕ) (tau : ℝ) :
    cohortExpectedSize gSeq mu k tau =
      ∑ j ∈ Finset.range (k + 1), gSeq (k - j) * sojournLapse mu k (k - j) tau := by rfl

@[simp, grind =]
theorem cohortExpectedSize_apply (gSeq : ℕ → ℝ) (mu : ℝ) (k : ℕ) (tau : ℝ) :
    cohortExpectedSize gSeq mu k tau =
      ∑ j ∈ Finset.range (k + 1), gSeq (k - j) * sojournLapse mu k (k - j) tau := by rfl

/-- Empty-cohort expected size $s_0(\tau) = g_0 \tau$ for $\mu > 0$ and $\tau \ge 0$. -/
theorem cohortExpectedSize_zero (gSeq : ℕ → ℝ) {mu : ℝ} (hmu : 0 < mu) {tau : ℝ} (htau : 0 ≤ tau) :
    cohortExpectedSize gSeq mu 0 tau = gSeq 0 * tau := by
  rw [cohortExpectedSize_def, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    sojournLapse_zero_zero hmu htau]

/-- Unconditional expected size $\bar{s}(a) = \sum_{k=0}^\infty p_k s_k(a)$ at age $a$
under the stationary Poisson population distribution. -/
def stochExpectedSize (gSeq : ℕ → ℝ) (lam mu a : ℝ) : ℝ :=
  ∑' k : ℕ, stationaryPopPMF lam mu k * cohortExpectedSize gSeq mu k a

/-- Unfolding equation for `Papers.«arxiv-2404.14035».stochExpectedSize`. -/
theorem stochExpectedSize_def (gSeq : ℕ → ℝ) (lam mu a : ℝ) :
    stochExpectedSize gSeq lam mu a =
      ∑' k : ℕ, stationaryPopPMF lam mu k * cohortExpectedSize gSeq mu k a := by rfl

@[simp, grind =]
theorem stochExpectedSize_apply (gSeq : ℕ → ℝ) (lam mu a : ℝ) :
    stochExpectedSize gSeq lam mu a =
      ∑' k : ℕ, stationaryPopPMF lam mu k * cohortExpectedSize gSeq mu k a := by rfl

private lemma summable_prod_stationaryPopPMF_mul_sojournLapse {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) {a : ℝ} (ha : 0 ≤ a) :
    Summable fun p : ℕ × ℕ ↦ stationaryPopPMF lam mu p.1 * sojournLapse mu p.1 p.2 a := by
  rw [summable_prod_of_nonneg (fun p ↦
    mul_nonneg (stationaryPopPMF_nonneg hlam hmu p.1) (sojournLapse_nonneg hmu p.1 p.2 ha))]
  refine ⟨fun k ↦ ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun m hm ↦ ?_
    have hlt : ¬ m ≤ k := fun hle ↦ hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    rw [sojournLapse_def, ite_eq_right hlt, mul_zero]
  · refine ((summable_stationaryPopPMF lam mu).mul_right a).of_nonneg_of_le (fun k ↦ ?_)
      fun k ↦ ?_
    · exact tsum_nonneg fun m ↦
        mul_nonneg (stationaryPopPMF_nonneg hlam hmu k) (sojournLapse_nonneg hmu k m ha)
    · have hfin : (∑' m : ℕ, stationaryPopPMF lam mu k * sojournLapse mu k m a) =
          ∑ m ∈ Finset.range (k + 1), stationaryPopPMF lam mu k * sojournLapse mu k m a := by
        refine tsum_eq_sum fun m hm ↦ ?_
        have hlt : ¬ m ≤ k := fun hle ↦ hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        rw [sojournLapse_def, ite_eq_right hlt, mul_zero]
      rw [hfin, ← Finset.mul_sum]
      have hrev : (∑ m ∈ Finset.range (k + 1), sojournLapse mu k m a) =
          ∑ j ∈ Finset.range (k + 1), sojournLapse mu k (k - j) a := by
        rw [← Finset.sum_range_reflect (fun m ↦ sojournLapse mu k m a) (k + 1)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show k + 1 - 1 - j = k - j by omega]
      rw [hrev, sum_sojournLapse_eq hmu k ha]

/-- Summability of the upper incomplete gamma series terms in the expected-size-at-age formula
for bounded growth-rate sequences `gSeq`. -/
theorem summable_stochExpectedSize_term (gSeq : ℕ → ℝ) (hg : ∃ C : ℝ, ∀ m, |gSeq m| ≤ C)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) {a : ℝ} (ha : 0 ≤ a) :
    Summable fun m : ℕ ↦
      gSeq m * (1 / (m.factorial : ℝ)) *
        (Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
          Real.upperIncompleteGamma (m : ℝ) (lam / mu)) := by
  rcases hg with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hC' : ∀ m, |gSeq m| ≤ C' := fun m ↦ (hC m).trans (le_max_left C 0)
  have hsum_soj : Summable fun m : ℕ ↦
      ∑' k : ℕ, stationaryPopPMF lam mu k * sojournLapse mu k m a :=
    (summable_prod_stationaryPopPMF_mul_sojournLapse hlam.le hmu ha).prod_symm.prod
  have hsum_gam : Summable fun m : ℕ ↦ (1 / mu) * (1 / (m.factorial : ℝ)) *
      (Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
        Real.upperIncompleteGamma (m : ℝ) (lam / mu)) :=
    hsum_soj.congr fun m ↦ tsum_stationaryPopPMF_mul_sojournLapse hlam hmu m ha
  have hgam_nn : ∀ m : ℕ, 0 ≤ (1 / mu) * (1 / (m.factorial : ℝ)) *
      (Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
        Real.upperIncompleteGamma (m : ℝ) (lam / mu)) := by
    intro m
    rw [← tsum_stationaryPopPMF_mul_sojournLapse hlam hmu m ha]
    exact tsum_nonneg fun k ↦
      mul_nonneg (stationaryPopPMF_nonneg hlam.le hmu k) (sojournLapse_nonneg hmu k m ha)
  have hsum_norm : Summable fun m : ℕ ↦ ‖gSeq m * (1 / (m.factorial : ℝ)) *
      (Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
        Real.upperIncompleteGamma (m : ℝ) (lam / mu))‖ := by
    refine ((hsum_gam.mul_left (C' * mu))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hsub_nn : 0 ≤ (1 / (m.factorial : ℝ)) *
        (Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
          Real.upperIncompleteGamma (m : ℝ) (lam / mu)) := by
      have hm_nn := hgam_nn m
      rw [mul_assoc] at hm_nn
      exact nonneg_of_mul_nonneg_right hm_nn (one_div_pos.mpr hmu)
    have hsub_eq : |1 / (m.factorial : ℝ)| *
        |Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
          Real.upperIncompleteGamma (m : ℝ) (lam / mu)| =
        (1 / (m.factorial : ℝ)) *
          (Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
            Real.upperIncompleteGamma (m : ℝ) (lam / mu)) := by
      rw [← abs_mul, abs_of_nonneg hsub_nn]
    rw [mul_assoc, hsub_eq]
    have hrhs : C' * mu * ((1 / mu) * (1 / (m.factorial : ℝ)) *
        (Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
          Real.upperIncompleteGamma (m : ℝ) (lam / mu))) =
        C' * ((1 / (m.factorial : ℝ)) *
          (Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
            Real.upperIncompleteGamma (m : ℝ) (lam / mu))) := by
      field_simp [hmu.ne']
    rw [hrhs]
    exact mul_le_mul_of_nonneg_right (hC' m) hsub_nn
  exact hsum_norm.of_norm

/-- Expected-size-at-age series representation: for $\mu > 0$, $\lambda > 0$, $a \ge 0$, and a
bounded growth-rate sequence `gSeq`,
$\bar{s}(a) = \frac{1}{\mu} \sum_{m=0}^\infty \frac{g_m}{m!}
\bigl(\Gamma(m, \frac{\lambda}{\mu} e^{-\mu a}) - \Gamma(m, \frac{\lambda}{\mu})\bigr)$. -/
theorem stochExpectedSize_eq_tsum_upperIncompleteGamma (gSeq : ℕ → ℝ)
    (hg : ∃ C : ℝ, ∀ m, |gSeq m| ≤ C) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {a : ℝ} (ha : 0 ≤ a) :
    stochExpectedSize gSeq lam mu a =
      (1 / mu) * ∑' m : ℕ, gSeq m * (1 / (m.factorial : ℝ)) *
        (Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
          Real.upperIncompleteGamma (m : ℝ) (lam / mu)) := by
  rcases hg with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hC' : ∀ m, |gSeq m| ≤ C' := fun m ↦ (hC m).trans (le_max_left C 0)
  let F : ℕ × ℕ → ℝ := fun p ↦
    stationaryPopPMF lam mu p.1 * gSeq p.2 * sojournLapse mu p.1 p.2 a
  have hF_summable : Summable F := by
    have hnonneg := (summable_prod_stationaryPopPMF_mul_sojournLapse hlam.le hmu ha).mul_left C'
    refine hnonneg.of_norm_bounded fun p ↦ ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (stationaryPopPMF_nonneg hlam.le hmu p.1),
      abs_of_nonneg (sojournLapse_nonneg hmu p.1 p.2 ha)]
    have hbd : stationaryPopPMF lam mu p.1 * |gSeq p.2| * sojournLapse mu p.1 p.2 a ≤
        stationaryPopPMF lam mu p.1 * C' * sojournLapse mu p.1 p.2 a := by
      refine mul_le_mul_of_nonneg_right ?_ (sojournLapse_nonneg hmu p.1 p.2 ha)
      exact mul_le_mul_of_nonneg_left (hC' p.2) (stationaryPopPMF_nonneg hlam.le hmu p.1)
    exact hbd.trans_eq (by ring)
  have hcomm : ∑' k : ℕ, ∑' m : ℕ, F (k, m) = ∑' m : ℕ, ∑' k : ℕ, F (k, m) :=
    (hF_summable.tsum_comm' hF_summable.prod_factor hF_summable.prod_symm.prod_factor).symm
  have hlhs : stochExpectedSize gSeq lam mu a =
      ∑' k : ℕ, ∑' m : ℕ, F (k, m) := by
    rw [stochExpectedSize_def]
    refine tsum_congr fun k ↦ ?_
    rw [cohortExpectedSize_def, Finset.mul_sum]
    have hrev : (∑ j ∈ Finset.range (k + 1),
          stationaryPopPMF lam mu k * (gSeq (k - j) * sojournLapse mu k (k - j) a)) =
        ∑ m ∈ Finset.range (k + 1), F (k, m) := by
      rw [← Finset.sum_range_reflect (fun m ↦ F (k, m)) (k + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [F]
      rw [show k + 1 - 1 - j = k - j by omega]
      ring
    rw [hrev]
    symm
    refine tsum_eq_sum fun m hm ↦ ?_
    have hlt : ¬ m ≤ k := fun hle ↦ hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    dsimp only [F]
    rw [sojournLapse_def, ite_eq_right hlt, mul_zero]
  have hrhs : (∑' m : ℕ, ∑' k : ℕ, F (k, m)) =
      (1 / mu) * ∑' m : ℕ, gSeq m * (1 / (m.factorial : ℝ)) *
        (Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
          Real.upperIncompleteGamma (m : ℝ) (lam / mu)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have heq_m : (fun k : ℕ ↦ F (k, m)) =
        fun k ↦ gSeq m * (stationaryPopPMF lam mu k * sojournLapse mu k m a) := by
      ext k; dsimp only [F]; ring
    rw [heq_m, tsum_mul_left, tsum_stationaryPopPMF_mul_sojournLapse hlam hmu m ha]
    ring
  rw [hlhs, hcomm, hrhs]

end ExpectedSizeAtAge

end Papers.arxiv_2404_14035

end
