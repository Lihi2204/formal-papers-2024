module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie J. Su, "A Statistical Viewpoint on
   Differential Privacy: Hypothesis Testing, Representation and Blackwell's Theorem",
   arXiv:2409.09558 (v2), https://arxiv.org/abs/2409.09558. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2409_09558.TradeOff
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.Probability.ConvexOrder.MartingaleStrassen
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Deterministic
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Blackwell's Dichotomy Theorem and the Differential Privacy Representation Theorem

This module formalizes the axiomatic hypothesis testing framework for differential privacy,
Blackwell's dichotomy theorem for binary statistical experiments, concrete divergence instances
and the Wasserstein scaling counterexample to post-processing, and the universal representation
theorem reducing post-processing-invariant differential privacy definitions to $f$-differential
privacy under standard Lean axioms:

1. **Blackwell's dichotomy theorem (`tradeOff_le_iff_exists_markovKernel`,
   `tradeOff_eq_iff_exists_markovKernel_both`)**: for probability distributions $P, Q$ on any
   measurable space $X$ and $P', Q'$ on a standard Borel space $Y$, pointwise dominance
   $T(P, Q) \le T(P', Q')$ holds if and only if there exists a Markov kernel
   $\mathrm{Proc} : \mathrm{Kernel}\;X\;Y$ satisfying $\mathrm{Proc} \circ P = P'$ and
   $\mathrm{Proc} \circ Q = Q'$, proved via posterior likelihood statistics, call-option convex
   order, Strassen's one-dimensional martingale coupling theorem, and regular conditional kernel
   disintegration.
2. **Distribution-metric differential privacy and post-processing invariance
   (`IsMetricDiffPrivate`, `IsPostProcessingInvariant`)**: formalization of the two differential
   privacy axioms over preordered privacy parameter spaces $\Xi$, Markov-kernel post-processing
   stability, concrete instantiations for total variation distance (`tvDist_comp_le`,
   `isPostProcessingInvariant_tvDist`), extended-order Rényi divergence
   (`isPostProcessingInvariant_renyiDiv`), max-divergence (`isPostProcessingInvariant_maxDiv`),
   Kullback–Leibler divergence (`isPostProcessingInvariant_klDiv`), and dual trade-off functions
   (`isPostProcessingInvariant_tradeOff_dual`), paired with the affine scaling counterexample
   showing that $1$-Wasserstein distance violates post-processing
   (`wassersteinEDist_affine_gt_of_one_lt`, `wassersteinEDist_scale_gt_of_one_lt`,
   `not_wassersteinEDist_postProcessing`).
3. **The representation theorem and reduction to $f$-differential privacy (`canonicalDPLink`,
   `representation_theorem`, `IsFDiffPrivate.isMetricDiffPrivate`)**: order reversal and
   invariance of post-processing-monotone divergences under `tradeOff`, explicit canonical link
   construction via `ULift ℝ` pushforwards of `unitUniform` and `canonicalAltMeasure`, uniqueness
   on `IsTradeOffFun`, and reduction of every metric differential privacy guarantee to
   $f$-differential privacy.

## Main declarations

- `Papers.«arxiv-2409.09558».tradeOff_le_iff_exists_markovKernel`,
  `Papers.«arxiv-2409.09558».tradeOff_eq_iff_exists_markovKernel_both`: Blackwell's dichotomy
  theorem and two-way Markov-kernel equivalence on standard Borel spaces.
- `Papers.«arxiv-2409.09558».IsMetricDiffPrivate`,
  `Papers.«arxiv-2409.09558».IsPostProcessingInvariant`,
  `Papers.«arxiv-2409.09558».IsMetricDiffPrivate.comp_markovKernel`: metric-based differential
  privacy and post-processing invariance.
- `Papers.«arxiv-2409.09558».tvDist_comp_le`,
  `Papers.«arxiv-2409.09558».isPostProcessingInvariant_tvDist`,
  `Papers.«arxiv-2409.09558».isPostProcessingInvariant_renyiDiv`,
  `Papers.«arxiv-2409.09558».isPostProcessingInvariant_maxDiv`,
  `Papers.«arxiv-2409.09558».isPostProcessingInvariant_klDiv`,
  `Papers.«arxiv-2409.09558».isPostProcessingInvariant_tradeOff_dual`: concrete divergence
  instances of post-processing invariance.
- `Papers.«arxiv-2409.09558».wassersteinEDist_affine_gt_of_one_lt`,
  `Papers.«arxiv-2409.09558».wassersteinEDist_scale_gt_of_one_lt`,
  `Papers.«arxiv-2409.09558».not_wassersteinEDist_postProcessing`: affine scaling counterexample
  refuting post-processing for $1$-Wasserstein distance.
- `Papers.«arxiv-2409.09558».le_of_isPostProcessingInvariant_of_tradeOff_le`,
  `Papers.«arxiv-2409.09558».eq_of_isPostProcessingInvariant_of_tradeOff_eq`,
  `Papers.«arxiv-2409.09558».canonicalDPLink`,
  `Papers.«arxiv-2409.09558».eq_canonicalDPLink_tradeOff`,
  `Papers.«arxiv-2409.09558».canonicalDPLink_le_of_le`,
  `Papers.«arxiv-2409.09558».link_eq_canonicalDPLink_of_isTradeOffFun`,
  `Papers.«arxiv-2409.09558».representation_theorem`,
  `Papers.«arxiv-2409.09558».IsFDiffPrivate.isMetricDiffPrivate`,
  `Papers.«arxiv-2409.09558».isMetricDiffPrivate_const`: universal link-function representation
  and reduction of metric differential privacy to $f$-differential privacy.

## Source correspondence

Corresponds to `arXiv:2409.09558v2` (`ht.tex`):
- `\label{axiom:ht}` (`ht.tex:40–50`) — `IsMetricDiffPrivate`, `IsMetricDiffPrivate.mono`,
  `isMetricDiffPrivate_const`.
- `\label{axim}` (`ht.tex:57–68`) — `IsPostProcessingInvariant`,
  `IsMetricDiffPrivate.comp_markovKernel`, `IsMetricDiffPrivate.map`, `tvDist_comp_le`,
  `isPostProcessingInvariant_tvDist`, `isPostProcessingInvariant_renyiDiv`,
  `isPostProcessingInvariant_maxDiv`, `isPostProcessingInvariant_klDiv`,
  `isPostProcessingInvariant_tradeOff_dual`.
- `ht.tex:69` (Wasserstein affine-scaling counterexample) —
  `wassersteinEDist_affine_gt_of_one_lt`, `wassersteinEDist_scale_gt_of_one_lt`,
  `not_wassersteinEDist_postProcessing`.
- `\label{thm:blackwell}` (`ht.tex:173–179`) — `tradeOff_le_iff_exists_markovKernel`,
  `tradeOff_eq_iff_exists_markovKernel_both`.
- `\label{thm:full}` and `\label{eq:represent}` (`ht.tex:84–100, 186–198`) —
  `le_of_isPostProcessingInvariant_of_tradeOff_le`,
  `eq_of_isPostProcessingInvariant_of_tradeOff_eq`, `canonicalDPLink`,
  `eq_canonicalDPLink_tradeOff`, `canonicalDPLink_le_of_le`,
  `link_eq_canonicalDPLink_of_isTradeOffFun`, `representation_theorem`,
  `IsFDiffPrivate.isMetricDiffPrivate`.
-/

public section

namespace Papers.arxiv_2409_09558

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Blackwell's Dichotomy Theorem -/

section BlackwellHelpers

private lemma nonempty_of_isProbabilityMeasure {Y : Type*} [MeasurableSpace Y]
    (P : Measure Y) [IsProbabilityMeasure P] : Nonempty Y := by
  by_contra h
  have hemp : (Set.univ : Set Y) = ∅ := Set.eq_empty_of_forall_notMem fun y _ ↦ h ⟨y⟩
  have h1 : P Set.univ = 1 := measure_univ
  rw [hemp, measure_empty] at h1
  exact zero_ne_one h1

private noncomputable def avgMeasure {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) : Measure Z :=
  (2⁻¹ : ℝ≥0∞) • (P + Q)

private lemma isProbabilityMeasure_avgMeasure {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (avgMeasure P Q) where
  measure_univ := by
    rw [avgMeasure, smul_apply, FunLike.coe_add, Pi.add_apply, measure_univ, measure_univ,
      smul_eq_mul, show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private noncomputable def posteriorStat {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) (z : Z) : ℝ :=
  unitClamp ((P.rnDeriv (P + Q) z).toReal)

private lemma measurable_posteriorStat {Z : Type*} [MeasurableSpace Z] (P Q : Measure Z) :
    Measurable (posteriorStat P Q) :=
  continuous_unitClamp.measurable.comp (Measure.measurable_rnDeriv P (P + Q)).ennreal_toReal

private lemma posteriorStat_mem_Icc {Z : Type*} [MeasurableSpace Z] (P Q : Measure Z) (z : Z) :
    posteriorStat P Q z ∈ Set.Icc 0 1 :=
  unitClamp_mem_Icc _

private lemma posteriorStat_ae_eq {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ∀ᵐ z ∂(P + Q),
      posteriorStat P Q z = (P.rnDeriv (P + Q) z).toReal ∧
        1 - posteriorStat P Q z = (Q.rnDeriv (P + Q) z).toReal := by
  filter_upwards [Measure.rnDeriv_add' P Q (P + Q), Measure.rnDeriv_self (P + Q),
    P.rnDeriv_lt_top (P + Q), Q.rnDeriv_lt_top (P + Q)] with z hadd hself hp_lt hq_lt
  have hsum_enn : P.rnDeriv (P + Q) z + Q.rnDeriv (P + Q) z = 1 := by
    simpa only [Pi.add_apply, Pi.one_apply] using hadd.symm.trans hself
  have hsum : (P.rnDeriv (P + Q) z).toReal + (Q.rnDeriv (P + Q) z).toReal = 1 := by
    rw [← ENNReal.toReal_add hp_lt.ne hq_lt.ne, hsum_enn, ENNReal.toReal_one]
  have hp_mem : (P.rnDeriv (P + Q) z).toReal ∈ Set.Icc 0 1 :=
    ⟨ENNReal.toReal_nonneg, by linarith [ENNReal.toReal_nonneg (a := Q.rnDeriv (P + Q) z)]⟩
  have hs : posteriorStat P Q z = (P.rnDeriv (P + Q) z).toReal :=
    unitClamp_of_mem_Icc hp_mem
  exact ⟨hs, by linarith⟩

private lemma withDensity_avgMeasure_left {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    (avgMeasure P Q).withDensity (fun z ↦ ENNReal.ofReal (2 * posteriorStat P Q z)) = P := by
  have hacP : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  refine Measure.ext fun E hE ↦ ?_
  rw [withDensity_apply _ hE, avgMeasure, Measure.restrict_smul, lintegral_smul_measure,
    smul_eq_mul]
  have hae : ∀ᵐ z ∂(P + Q).restrict E,
      ENNReal.ofReal (2 * posteriorStat P Q z) = 2 * P.rnDeriv (P + Q) z := by
    filter_upwards [ae_restrict_of_ae (posteriorStat_ae_eq P Q),
      ae_restrict_of_ae (P.rnDeriv_lt_top (P + Q))] with z hz hp_lt
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, hz.1, ENNReal.ofReal_toReal hp_lt.ne]
  rw [lintegral_congr_ae hae, lintegral_const_mul _ (Measure.measurable_rnDeriv P (P + Q)),
    ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul,
    ← withDensity_apply _ hE, Measure.withDensity_rnDeriv_eq P (P + Q) hacP]

private lemma withDensity_avgMeasure_right {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    (avgMeasure P Q).withDensity (fun z ↦ ENNReal.ofReal (2 * (1 - posteriorStat P Q z))) = Q := by
  have hacQ : Q ≪ P + Q := by rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P
  refine Measure.ext fun E hE ↦ ?_
  rw [withDensity_apply _ hE, avgMeasure, Measure.restrict_smul, lintegral_smul_measure,
    smul_eq_mul]
  have hae : ∀ᵐ z ∂(P + Q).restrict E,
      ENNReal.ofReal (2 * (1 - posteriorStat P Q z)) = 2 * Q.rnDeriv (P + Q) z := by
    filter_upwards [ae_restrict_of_ae (posteriorStat_ae_eq P Q),
      ae_restrict_of_ae (Q.rnDeriv_lt_top (P + Q))] with z hz hq_lt
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, hz.2, ENNReal.ofReal_toReal hq_lt.ne]
  rw [lintegral_congr_ae hae, lintegral_const_mul _ (Measure.measurable_rnDeriv Q (P + Q)),
    ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul,
    ← withDensity_apply _ hE, Measure.withDensity_rnDeriv_eq Q (P + Q) hacQ]

private noncomputable def posteriorLaw {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) : Measure ℝ :=
  (avgMeasure P Q).map (posteriorStat P Q)

private lemma isProbabilityMeasure_posteriorLaw {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (posteriorLaw P Q) := by
  have := isProbabilityMeasure_avgMeasure P Q
  exact (Measure.isProbabilityMeasure_map_iff (measurable_posteriorStat P Q).aemeasurable).mpr
    inferInstance

private lemma ae_posteriorLaw_mem_Icc {Z : Type*} [MeasurableSpace Z] (P Q : Measure Z) :
    ∀ᵐ u ∂posteriorLaw P Q, u ∈ Set.Icc (0 : ℝ) 1 :=
  (ae_map_iff (measurable_posteriorStat P Q).aemeasurable measurableSet_Icc).mpr
    (ae_of_all _ (posteriorStat_mem_Icc P Q))

private lemma integrable_id_posteriorLaw {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    Integrable (id : ℝ → ℝ) (posteriorLaw P Q) := by
  have := isProbabilityMeasure_posteriorLaw P Q
  exact Integrable.of_mem_Icc 0 1 aemeasurable_id (ae_posteriorLaw_mem_Icc P Q)

private lemma map_posteriorStat_left {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    P.map (posteriorStat P Q) =
      (posteriorLaw P Q).withDensity (fun u ↦ ENNReal.ofReal (2 * u)) := by
  have hs := measurable_posteriorStat P Q
  have hg : Measurable (fun u : ℝ ↦ ENNReal.ofReal (2 * u)) := by fun_prop
  nth_rw 2 [← withDensity_avgMeasure_left P Q]
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply hs hB, withDensity_apply _ (hs hB), ← lintegral_indicator (hs hB),
    posteriorLaw, withDensity_apply _ hB, ← lintegral_indicator hB,
    lintegral_map (hg.indicator hB) hs]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : posteriorStat P Q z ∈ B <;> simp [hz]

private lemma map_posteriorStat_right {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    Q.map (posteriorStat P Q) =
      (posteriorLaw P Q).withDensity (fun u ↦ ENNReal.ofReal (2 * (1 - u))) := by
  have hs := measurable_posteriorStat P Q
  have hg : Measurable (fun u : ℝ ↦ ENNReal.ofReal (2 * (1 - u))) := by fun_prop
  nth_rw 2 [← withDensity_avgMeasure_right P Q]
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply hs hB, withDensity_apply _ (hs hB), ← lintegral_indicator (hs hB),
    posteriorLaw, withDensity_apply _ hB, ← lintegral_indicator hB,
    lintegral_map (hg.indicator hB) hs]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : posteriorStat P Q z ∈ B <;> simp [hz]

private lemma integral_id_posteriorLaw {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∫ u, u ∂posteriorLaw P Q = 1 / 2 := by
  have hacP : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  rw [posteriorLaw,
    integral_map (measurable_posteriorStat P Q).aemeasurable continuous_id'.aestronglyMeasurable,
    avgMeasure, integral_smul_measure,
    integral_congr_ae ((posteriorStat_ae_eq P Q).mono fun z hz ↦ hz.1),
    Measure.integral_toReal_rnDeriv hacP, probReal_univ]
  norm_num

private lemma callPriceMeasure_posteriorLaw_of_nonpos {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {c : ℝ} (hc : c ≤ 0) :
    callPriceMeasure (posteriorLaw P Q) c = 1 / 2 - c := by
  have := isProbabilityMeasure_posteriorLaw P Q
  have hint : Integrable (fun u : ℝ ↦ u) (posteriorLaw P Q) := integrable_id_posteriorLaw P Q
  rw [callPriceMeasure_apply]
  have hae : (fun u ↦ callPayoff c u) =ᵐ[posteriorLaw P Q] fun u ↦ u - c := by
    filter_upwards [ae_posteriorLaw_mem_Icc P Q] with u hu
    exact callPayoff_of_ge (hc.trans hu.1)
  rw [integral_congr_ae hae, integral_sub hint (integrable_const c), integral_id_posteriorLaw P Q,
    integral_const, probReal_univ, one_smul]

private lemma callPriceMeasure_posteriorLaw_of_one_le {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) {c : ℝ} (hc : 1 ≤ c) :
    callPriceMeasure (posteriorLaw P Q) c = 0 := by
  rw [callPriceMeasure_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_posteriorLaw_mem_Icc P Q] with u hu
  exact callPayoff_of_le (hu.2.trans hc)

private lemma two_mul_callPriceMeasure_posteriorLaw_eq {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (c : ℝ) :
    2 * callPriceMeasure (posteriorLaw P Q) c =
      ∫ z, max ((1 - c) * (P.rnDeriv (P + Q) z).toReal - c * (Q.rnDeriv (P + Q) z).toReal) 0
        ∂(P + Q) := by
  have hc_meas : Measurable (callPayoff c) :=
    (lipschitzWith_one_callPayoff_right c).continuous.measurable
  rw [callPriceMeasure_apply, posteriorLaw,
    integral_map (measurable_posteriorStat P Q).aemeasurable hc_meas.aestronglyMeasurable,
    avgMeasure, integral_smul_measure, smul_eq_mul]
  have h2 : (2 : ℝ) * ((2⁻¹ : ℝ≥0∞).toReal * ∫ x, callPayoff c (posteriorStat P Q x) ∂(P + Q)) =
      ∫ x, callPayoff c (posteriorStat P Q x) ∂(P + Q) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← mul_assoc]; norm_num
  rw [h2]
  refine integral_congr_ae ?_
  filter_upwards [posteriorStat_ae_eq P Q] with z ⟨hz0, hz1⟩
  rw [callPayoff_apply, ← hz0, ← hz1]
  congr 1; ring

private lemma test_linear_comb_eq_integral {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {φ : Z → ℝ} (hφ : IsRandomizedTest φ) (c : ℝ) :
    (1 - c) * testPower φ P - c * testPower φ Q =
      ∫ z, φ z * ((1 - c) * (P.rnDeriv (P + Q) z).toReal - c * (Q.rnDeriv (P + Q) z).toReal)
        ∂(P + Q) := by
  have hacP : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hacQ : Q ≪ P + Q := by rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P
  have hiP : Integrable (fun z ↦ (P.rnDeriv (P + Q) z).toReal * φ z) (P + Q) :=
    (integrable_toReal_rnDeriv_mul_iff hacP).2 (hφ.integrable P)
  have hiQ : Integrable (fun z ↦ (Q.rnDeriv (P + Q) z).toReal * φ z) (P + Q) :=
    (integrable_toReal_rnDeriv_mul_iff hacQ).2 (hφ.integrable Q)
  calc (1 - c) * testPower φ P - c * testPower φ Q
      = (1 - c) * (∫ z, (P.rnDeriv (P + Q) z).toReal * φ z ∂(P + Q)) -
          c * ∫ z, (Q.rnDeriv (P + Q) z).toReal * φ z ∂(P + Q) := by
        rw [testPower_def, testPower_def, integral_toReal_rnDeriv_mul hacP,
          integral_toReal_rnDeriv_mul hacQ]
    _ = ∫ z, ((1 - c) * ((P.rnDeriv (P + Q) z).toReal * φ z) -
          c * ((Q.rnDeriv (P + Q) z).toReal * φ z)) ∂(P + Q) := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_sub (hiP.const_mul (1 - c)) (hiQ.const_mul c)]
    _ = ∫ z, φ z * ((1 - c) * (P.rnDeriv (P + Q) z).toReal - c * (Q.rnDeriv (P + Q) z).toReal)
          ∂(P + Q) := by
        congr 1 with z; ring

private lemma le_two_mul_callPriceMeasure_posteriorLaw {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {φ : Z → ℝ} (hφ : IsRandomizedTest φ) (c : ℝ) :
    (1 - c) * testPower φ P - c * testPower φ Q ≤
      2 * callPriceMeasure (posteriorLaw P Q) c := by
  have hacP : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hacQ : Q ≪ P + Q := by rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P
  have hiP : Integrable (fun z ↦ (P.rnDeriv (P + Q) z).toReal) (P + Q) :=
    Measure.integrable_toReal_rnDeriv
  have hiQ : Integrable (fun z ↦ (Q.rnDeriv (P + Q) z).toReal) (P + Q) :=
    Measure.integrable_toReal_rnDeriv
  let δ : Z → ℝ := fun z ↦
    (1 - c) * (P.rnDeriv (P + Q) z).toReal - c * (Q.rnDeriv (P + Q) z).toReal
  have hδ_int : Integrable δ (P + Q) := (hiP.const_mul (1 - c)).sub (hiQ.const_mul c)
  have hφδ_int : Integrable (fun z ↦ φ z * δ z) (P + Q) := by
    have hp0 : Integrable (fun z ↦ (P.rnDeriv (P + Q) z).toReal * φ z) (P + Q) :=
      (integrable_toReal_rnDeriv_mul_iff hacP).2 (hφ.integrable P)
    have hp1 : Integrable (fun z ↦ (Q.rnDeriv (P + Q) z).toReal * φ z) (P + Q) :=
      (integrable_toReal_rnDeriv_mul_iff hacQ).2 (hφ.integrable Q)
    exact ((hp0.const_mul (1 - c)).sub (hp1.const_mul c)).congr
      (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply, δ]; ring)
  rw [test_linear_comb_eq_integral P Q hφ c, two_mul_callPriceMeasure_posteriorLaw_eq P Q c]
  refine integral_mono hφδ_int (hδ_int.sup (integrable_const 0)) fun z ↦ ?_
  change φ z * δ z ≤ max (δ z) 0
  rcases le_total (δ z) 0 with hle | hge
  · exact (mul_nonpos_of_nonneg_of_nonpos (hφ.nonneg z) hle).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_left hge (hφ.le_one z)).trans (le_max_left _ _)

private lemma exists_test_eq_two_mul_callPriceMeasure_posteriorLaw {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (c : ℝ) :
    ∃ φ : Z → ℝ, IsRandomizedTest φ ∧
      2 * callPriceMeasure (posteriorLaw P Q) c =
        (1 - c) * testPower φ P - c * testPower φ Q := by
  let p₀ : Z → ℝ := fun z ↦ (P.rnDeriv (P + Q) z).toReal
  let p₁ : Z → ℝ := fun z ↦ (Q.rnDeriv (P + Q) z).toReal
  let A : Set Z := {z | c * p₁ z < (1 - c) * p₀ z}
  have hA : MeasurableSet A :=
    measurableSet_lt (measurable_const.mul (Measure.measurable_rnDeriv Q (P + Q)).ennreal_toReal)
      (measurable_const.mul (Measure.measurable_rnDeriv P (P + Q)).ennreal_toReal)
  have hφ : IsRandomizedTest (A.indicator 1) := isRandomizedTest_indicator_one hA
  refine ⟨A.indicator 1, hφ, ?_⟩
  rw [two_mul_callPriceMeasure_posteriorLaw_eq P Q c, test_linear_comb_eq_integral P Q hφ c]
  congr 1 with z
  by_cases hz : z ∈ A
  · have hpos : 0 ≤ (1 - c) * p₀ z - c * p₁ z := sub_nonneg.mpr (le_of_lt hz)
    rw [indicator_of_mem hz, Pi.one_apply, one_mul, max_eq_left hpos]
  · have hnp : (1 - c) * p₀ z - c * p₁ z ≤ 0 := sub_nonpos.mpr (not_lt.mp hz)
    rw [indicator_of_notMem hz, zero_mul, max_eq_right hnp]

private lemma isCallConvexOrder_posteriorLaw_of_tradeOff_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (P' Q' : Measure Y) [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (hle : tradeOff P Q ≤ tradeOff P' Q') :
    IsCallConvexOrder (posteriorLaw P' Q') (posteriorLaw P Q) := by
  have := isProbabilityMeasure_posteriorLaw P Q
  have := isProbabilityMeasure_posteriorLaw P' Q'
  refine isCallConvexOrder_iff.mpr ⟨integrable_id_posteriorLaw P' Q',
    integrable_id_posteriorLaw P Q,
    (integral_id_posteriorLaw P' Q').trans (integral_id_posteriorLaw P Q).symm, fun c ↦ ?_⟩
  rcases le_or_gt c 0 with hc0 | hc0
  · rw [callPriceMeasure_posteriorLaw_of_nonpos P' Q' hc0,
      callPriceMeasure_posteriorLaw_of_nonpos P Q hc0]
  rcases le_or_gt 1 c with hc1 | hc1
  · rw [callPriceMeasure_posteriorLaw_of_one_le P' Q' hc1,
      callPriceMeasure_posteriorLaw_of_one_le P Q hc1]
  obtain ⟨φ', hφ', hEq'⟩ := exists_test_eq_two_mul_callPriceMeasure_posteriorLaw P' Q' c
  have hα : testPower φ' Q' ∈ Set.Icc (0 : ℝ) 1 := hφ'.testPower_mem_Icc Q'
  have hswap : tradeOff Q P ≤ tradeOff Q' P' := by
    have hinv := tradeOffInv_mono_of_le (isTradeOffFun_tradeOff P Q)
      (isTradeOffFun_tradeOff P' Q') hle
    rwa [tradeOffInv_tradeOff, tradeOffInv_tradeOff] at hinv
  have hQ'P' : tradeOff Q' P' (testPower φ' Q') ≤ 1 - testPower φ' P' :=
    tradeOff_le_one_sub_testPower Q' P' hφ' le_rfl
  obtain ⟨φ, hMP, hQ_eq, hQP_eq⟩ := exists_isMostPowerfulTest_attains_tradeOff Q P hα
  have hφ : IsRandomizedTest φ := (isMostPowerfulTest_iff.mp hMP).1
  have hP_le : testPower φ' P' ≤ testPower φ P := by
    have hstep := (hswap (testPower φ' Q')).trans hQ'P'
    linarith [hQP_eq]
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hlow := le_two_mul_callPriceMeasure_posteriorLaw P Q hφ c
  have hcomb : (1 - c) * testPower φ' P' - c * testPower φ' Q' ≤
      (1 - c) * testPower φ P - c * testPower φ Q := by
    rw [hQ_eq]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hP_le h1c.le) _
  linarith

private lemma comp_withDensity_eq_of_setIntegral_eq {μ μ' : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (K₂ : Kernel ℝ ℝ) [IsMarkovKernel K₂]
    (hμ_Icc : ∀ᵐ u ∂μ, u ∈ Set.Icc (0 : ℝ) 1)
    (hμ'_Icc : ∀ᵐ v ∂μ', v ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x)
    (hf_eq : ∀ B : Set ℝ, MeasurableSet B → ∫ u, f u * (K₂ u).real B ∂μ = ∫ v in B, f v ∂μ') :
    K₂ ∘ₘ (μ.withDensity (fun u ↦ ENNReal.ofReal (f u))) =
      μ'.withDensity (fun v ↦ ENNReal.ofReal (f v)) := by
  have hf_meas : Measurable (fun x ↦ ENNReal.ofReal (f x)) :=
    ENNReal.measurable_ofReal.comp hf_cont.measurable
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
  have hf_int_μ : Integrable f μ := by
    refine Integrable.of_bound hf_cont.aestronglyMeasurable (max C 0) ?_
    filter_upwards [hμ_Icc] with u hu
    exact (hC u hu).trans (le_max_left _ _)
  have hf_int_μ' : Integrable f μ' := by
    refine Integrable.of_bound hf_cont.aestronglyMeasurable (max C 0) ?_
    filter_upwards [hμ'_Icc] with v hv
    exact (hC v hv).trans (le_max_left _ _)
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.bind_apply hB K₂.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ hf_meas.aemeasurable
      (Kernel.measurable_coe K₂ hB).aemeasurable,
    withDensity_apply _ hB]
  have hmul_int : Integrable (fun u ↦ f u * (K₂ u).real B) μ := by
    refine hf_int_μ.norm.mono'
      (hf_cont.measurable.mul (Kernel.measurable_coe K₂ hB).ennreal_toReal).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    change ‖f u * (K₂ u).real B‖ ≤ ‖f u‖
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    have hle1 : (K₂ u).real B ≤ 1 :=
      (measureReal_mono (subset_univ B)).trans_eq probReal_univ
    exact mul_le_of_le_one_right (abs_nonneg _) hle1
  have hlhs_ofReal : ∫⁻ u, ENNReal.ofReal (f u) * K₂ u B ∂μ =
      ENNReal.ofReal (∫ u, f u * (K₂ u).real B ∂μ) := by
    have hae_eq : (fun u ↦ ENNReal.ofReal (f u) * K₂ u B) =ᵐ[μ]
        fun u ↦ ENNReal.ofReal (f u * (K₂ u).real B) := by
      filter_upwards [hμ_Icc] with u hu
      rw [ENNReal.ofReal_mul (hf_nn u hu), measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top (K₂ u) B)]
    rw [lintegral_congr_ae hae_eq, ← ofReal_integral_eq_lintegral_ofReal hmul_int]
    filter_upwards [hμ_Icc] with u hu
    exact mul_nonneg (hf_nn u hu) measureReal_nonneg
  have hrhs_ofReal : ∫⁻ v in B, ENNReal.ofReal (f v) ∂μ' =
      ENNReal.ofReal (∫ v in B, f v ∂μ') := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int_μ'.integrableOn]
    filter_upwards [ae_restrict_of_ae hμ'_Icc] with v hv
    exact hf_nn v hv
  simp only [Pi.mul_apply]
  rw [hlhs_ofReal, hrhs_ofReal, hf_eq B hB]

private lemma exists_markovKernel_real_of_isCallConvexOrder {μ μ' : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ_Icc : ∀ᵐ u ∂μ, u ∈ Set.Icc (0 : ℝ) 1)
    (hμ'_Icc : ∀ᵐ v ∂μ', v ∈ Set.Icc (0 : ℝ) 1)
    (hcx : IsCallConvexOrder μ' μ) :
    ∃ K₂ : Kernel ℝ ℝ, IsMarkovKernel K₂ ∧
      K₂ ∘ₘ (μ.withDensity (fun u ↦ ENNReal.ofReal (2 * u))) =
        μ'.withDensity (fun v ↦ ENNReal.ofReal (2 * v)) ∧
      K₂ ∘ₘ (μ.withDensity (fun u ↦ ENNReal.ofReal (2 * (1 - u)))) =
        μ'.withDensity (fun v ↦ ENNReal.ofReal (2 * (1 - v))) := by
  obtain ⟨π, hπ⟩ := exists_isMartingaleCouplingMeasure_of_isCallConvexOrder hcx
  have : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
  let γ : Measure (ℝ × ℝ) := π.map Prod.swap
  have hγ : TauCeti.IsCoupling γ μ μ' := TauCeti.isCoupling_map_swap_iff.mpr hπ.isCoupling
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  let K₂ : Kernel ℝ ℝ := γ.condKernel
  have hcomp_eq : μ ⊗ₘ K₂ = γ := hγ.compProd_condKernel
  have hK₂_μ : K₂ ∘ₘ μ = μ' := hγ.condKernel_comp
  have hmart_set : ∀ B : Set ℝ, MeasurableSet B →
      ∫ u, u * (K₂ u).real B ∂μ = ∫ v in B, v ∂μ' := fun B hB ↦ by
    have hμ_id : Integrable (id : ℝ → ℝ) μ := hcx.integrable_right
    have hF_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 * B.indicator (1 : ℝ → ℝ) p.2) :=
      measurable_fst.mul ((measurable_const.indicator hB).comp measurable_snd)
    have hF_int_γ : Integrable (fun p : ℝ × ℝ ↦ p.1 * B.indicator (1 : ℝ → ℝ) p.2) γ := by
      refine (hγ.integrable_comp_fst hμ_id).norm.mono' hF_meas.aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      change ‖p.1 * B.indicator (1 : ℝ → ℝ) p.2‖ ≤ ‖p.1‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      by_cases hp : p.2 ∈ B <;> simp [hp]
    have hF_int_cp : Integrable (fun p : ℝ × ℝ ↦ p.1 * B.indicator (1 : ℝ → ℝ) p.2) (μ ⊗ₘ K₂) :=
      hcomp_eq.symm ▸ hF_int_γ
    have hlhs : ∫ p, p.1 * B.indicator (1 : ℝ → ℝ) p.2 ∂(μ ⊗ₘ K₂) =
        ∫ u, u * (K₂ u).real B ∂μ := by
      rw [Measure.integral_compProd hF_int_cp]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [integral_const_mul, integral_indicator_one hB]
    have hrhs : ∫ p, p.1 * B.indicator (1 : ℝ → ℝ) p.2 ∂γ = ∫ v in B, v ∂μ' := by
      rw [show γ = π.map Prod.swap from rfl,
        integral_map measurable_swap.aemeasurable hF_meas.aestronglyMeasurable]
      have hswap_eq : (fun q : ℝ × ℝ ↦ q.2 * B.indicator (1 : ℝ → ℝ) q.1) =
          (B ×ˢ (Set.univ : Set ℝ)).indicator Prod.snd := by
        ext q; by_cases hq : q.1 ∈ B <;> simp [hq]
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [hswap_eq, integral_indicator (hB.prod MeasurableSet.univ)]
      exact (isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mp hπ).2.2.2.2 B hB
    rw [← hlhs, hcomp_eq, hrhs]
  have hbase_set : ∀ B : Set ℝ, MeasurableSet B →
      ∫ u, (K₂ u).real B ∂μ = μ'.real B := fun B hB ↦ by
    have hG_meas : Measurable (fun p : ℝ × ℝ ↦ B.indicator (1 : ℝ → ℝ) p.2) :=
      (measurable_const.indicator hB).comp measurable_snd
    have hG_int : Integrable (fun p : ℝ × ℝ ↦ B.indicator (1 : ℝ → ℝ) p.2) (μ ⊗ₘ K₂) :=
      Integrable.of_mem_Icc 0 1 hG_meas.aemeasurable
        (ae_of_all _ fun p ↦ by by_cases hp : p.2 ∈ B <;> simp [hp])
    calc ∫ u, (K₂ u).real B ∂μ
        = ∫ u, (∫ v, B.indicator (1 : ℝ → ℝ) v ∂(K₂ u)) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          dsimp only; rw [integral_indicator_one hB]
      _ = ∫ p, B.indicator (1 : ℝ → ℝ) p.2 ∂(μ ⊗ₘ K₂) := (Measure.integral_compProd hG_int).symm
      _ = ∫ v, B.indicator (1 : ℝ → ℝ) v ∂((μ ⊗ₘ K₂).snd) := by
          rw [Measure.snd]
          exact (integral_map measurable_snd.aemeasurable
            (measurable_const.indicator hB).aestronglyMeasurable).symm
      _ = μ'.real B := by
          rw [Measure.snd_compProd, hK₂_μ, integral_indicator_one hB]
  refine ⟨K₂, inferInstance, ?_, ?_⟩
  · refine comp_withDensity_eq_of_setIntegral_eq K₂ hμ_Icc hμ'_Icc
      (by fun_prop) (fun u hu ↦ by linarith [hu.1]) fun B hB ↦ ?_
    have h1 : (fun u ↦ 2 * u * (K₂ u).real B) = fun u ↦ 2 * (u * (K₂ u).real B) := by
      ext u; ring
    rw [h1, integral_const_mul, hmart_set B hB, ← integral_const_mul]
  · refine comp_withDensity_eq_of_setIntegral_eq K₂ hμ_Icc hμ'_Icc
      (by fun_prop) (fun u hu ↦ by linarith [hu.2]) fun B hB ↦ ?_
    have hμ_id : Integrable (fun u : ℝ ↦ u) μ := hcx.integrable_right
    have hμ'_id : Integrable (fun v : ℝ ↦ v) μ' := hcx.integrable_left
    have hK_meas : ∀ C : Set ℝ, MeasurableSet C → Measurable (fun u ↦ (K₂ u).real C) :=
      fun C hC ↦ (Kernel.measurable_coe K₂ hC).ennreal_toReal
    have hint1 : Integrable (fun u ↦ (K₂ u).real B) μ :=
      Integrable.of_mem_Icc 0 1 (hK_meas B hB).aemeasurable
        (ae_of_all _ fun u ↦ ⟨measureReal_nonneg,
          (measureReal_mono (subset_univ B)).trans_eq probReal_univ⟩)
    have hint2 : Integrable (fun u ↦ u * (K₂ u).real B) μ := by
      refine hμ_id.norm.mono' (measurable_id.mul (hK_meas B hB)).aestronglyMeasurable
        (ae_of_all _ fun u ↦ ?_)
      change ‖u * (K₂ u).real B‖ ≤ ‖u‖
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact mul_le_of_le_one_right (abs_nonneg _)
        ((measureReal_mono (subset_univ B)).trans_eq probReal_univ)
    have hsplit : (fun u ↦ 2 * (1 - u) * (K₂ u).real B) =
        fun u ↦ 2 * (K₂ u).real B - 2 * (u * (K₂ u).real B) := by ext u; ring
    have hsplit' : (fun v : ℝ ↦ 2 * (1 - v)) = fun v ↦ (2 : ℝ) - 2 * v := by ext v; ring
    rw [hsplit, integral_sub (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul,
      integral_const_mul, hbase_set B hB, hmart_set B hB, hsplit',
      integral_sub integrableOn_const (hμ'_id.const_mul 2).integrableOn,
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm]

private lemma exists_markovKernel_lift_posteriorLaw
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (P' Q' : Measure Y) [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] :
    ∃ K₃ : Kernel ℝ Y, IsMarkovKernel K₃ ∧
      K₃ ∘ₘ ((posteriorLaw P' Q').withDensity (fun v ↦ ENNReal.ofReal (2 * v))) = P' ∧
      K₃ ∘ₘ ((posteriorLaw P' Q').withDensity (fun v ↦ ENNReal.ofReal (2 * (1 - v)))) = Q' := by
  have : Nonempty Y := nonempty_of_isProbabilityMeasure P'
  have : IsProbabilityMeasure (avgMeasure P' Q') := isProbabilityMeasure_avgMeasure P' Q'
  have : IsProbabilityMeasure (posteriorLaw P' Q') := isProbabilityMeasure_posteriorLaw P' Q'
  have hs' : Measurable (posteriorStat P' Q') := measurable_posteriorStat P' Q'
  let η : Measure (ℝ × Y) := (avgMeasure P' Q').map (fun y ↦ (posteriorStat P' Q' y, y))
  have hη : TauCeti.IsCoupling η (posteriorLaw P' Q') (avgMeasure P' Q') :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hs'.aemeasurable aemeasurable_id rfl
      Measure.map_id
  have : IsProbabilityMeasure η := hη.isProbabilityMeasure
  let K₃ : Kernel ℝ Y := η.condKernel
  have hcomp_eq : posteriorLaw P' Q' ⊗ₘ K₃ = η := hη.compProd_condKernel
  have hlift : ∀ (g : ℝ → ℝ≥0∞), Measurable g →
      K₃ ∘ₘ ((posteriorLaw P' Q').withDensity g) =
        (avgMeasure P' Q').withDensity (fun y ↦ g (posteriorStat P' Q' y)) := by
    intro g hg
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.bind_apply hE K₃.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul₀ hg.aemeasurable
        (Kernel.measurable_coe K₃ hE).aemeasurable,
      withDensity_apply _ hE, ← lintegral_indicator hE]
    simp only [Pi.mul_apply]
    have hprod_meas : Measurable (fun z : ℝ × Y ↦
        g z.1 * (Prod.snd ⁻¹' E).indicator (1 : ℝ × Y → ℝ≥0∞) z) :=
      (hg.comp measurable_fst).mul (measurable_one.indicator (measurable_snd hE))
    calc ∫⁻ v, g v * K₃ v E ∂posteriorLaw P' Q'
        = ∫⁻ v, (∫⁻ y, g v * E.indicator (1 : Y → ℝ≥0∞) y ∂K₃ v) ∂posteriorLaw P' Q' := by
          refine lintegral_congr fun v ↦ ?_
          rw [lintegral_const_mul _ (measurable_one.indicator hE), lintegral_indicator_one hE]
      _ = ∫⁻ z, g z.1 * (Prod.snd ⁻¹' E).indicator (1 : ℝ × Y → ℝ≥0∞) z
            ∂(posteriorLaw P' Q' ⊗ₘ K₃) := by
          rw [Measure.lintegral_compProd hprod_meas]
          refine lintegral_congr fun v ↦ lintegral_congr fun y ↦ ?_
          by_cases hy : y ∈ E <;> simp [hy]
      _ = ∫⁻ y, E.indicator (fun y ↦ g (posteriorStat P' Q' y)) y ∂avgMeasure P' Q' := by
          have hpair : Measurable (fun y : Y ↦ (posteriorStat P' Q' y, y)) :=
            hs'.prodMk fun _ s ↦ s
          rw [hcomp_eq,
            show η = (avgMeasure P' Q').map (fun y ↦ (posteriorStat P' Q' y, y)) from rfl,
            lintegral_map hprod_meas hpair]
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : y ∈ E <;> simp [hy]
  refine ⟨K₃, inferInstance, ?_, ?_⟩
  · rw [hlift (fun v ↦ ENNReal.ofReal (2 * v)) (by fun_prop), withDensity_avgMeasure_left]
  · rw [hlift (fun v ↦ ENNReal.ofReal (2 * (1 - v))) (by fun_prop), withDensity_avgMeasure_right]

end BlackwellHelpers

/-- **Blackwell's Dichotomy Theorem**: for probability distributions $P, Q$ on a measurable space
$X$ and probability distributions $P', Q'$ on a standard Borel space $Y$, the trade-off function
dominance $T(P, Q) \le T(P', Q')$ holds if and only if there exists a Markov kernel
`Proc : Kernel X Y` such that $\mathrm{Proc} \circ P = P'$ and $\mathrm{Proc} \circ Q = Q'$. -/
theorem tradeOff_le_iff_exists_markovKernel
    {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] (P' Q' : Measure Y)
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] :
    tradeOff P Q ≤ tradeOff P' Q' ↔
      ∃ Proc : ProbabilityTheory.Kernel X Y,
        ProbabilityTheory.IsMarkovKernel Proc ∧ Proc ∘ₘ P = P' ∧ Proc ∘ₘ Q = Q' := by
  refine ⟨fun hle ↦ ?_, fun ⟨Proc, hMark, hP', hQ'⟩ ↦ ?_⟩
  · have : IsProbabilityMeasure (posteriorLaw P Q) := isProbabilityMeasure_posteriorLaw P Q
    have : IsProbabilityMeasure (posteriorLaw P' Q') := isProbabilityMeasure_posteriorLaw P' Q'
    have hcx := isCallConvexOrder_posteriorLaw_of_tradeOff_le P Q P' Q' hle
    obtain ⟨K₂, hK₂_mark, hK₂_P, hK₂_Q⟩ := exists_markovKernel_real_of_isCallConvexOrder
      (ae_posteriorLaw_mem_Icc P Q) (ae_posteriorLaw_mem_Icc P' Q') hcx
    obtain ⟨K₃, hK₃_mark, hK₃_P', hK₃_Q'⟩ := exists_markovKernel_lift_posteriorLaw P' Q'
    let K₁ : Kernel X ℝ := Kernel.deterministic (posteriorStat P Q) (measurable_posteriorStat P Q)
    refine ⟨K₃ ∘ₖ (K₂ ∘ₖ K₁), inferInstance, ?_, ?_⟩
    · rw [← Measure.comp_assoc, ← Measure.comp_assoc, Measure.deterministic_comp_eq_map,
        map_posteriorStat_left P Q, hK₂_P, hK₃_P']
    · rw [← Measure.comp_assoc, ← Measure.comp_assoc, Measure.deterministic_comp_eq_map,
        map_posteriorStat_right P Q, hK₂_Q, hK₃_Q']
  · rw [← hP', ← hQ']
    exact tradeOff_comp_ge P Q Proc

/-- **Two-Way Blackwell Equivalence**: on standard Borel spaces $X$ and $Y$, two binary testing
problems $(P, Q)$ and $(P', Q')$ have identical trade-off functions $T(P, Q) = T(P', Q')$ if and
only if each pair of distributions can be transformed into the other by a Markov kernel. -/
theorem tradeOff_eq_iff_exists_markovKernel_both
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] (P' Q' : Measure Y)
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] :
    tradeOff P Q = tradeOff P' Q' ↔
      (∃ Proc₁ : ProbabilityTheory.Kernel X Y,
        ProbabilityTheory.IsMarkovKernel Proc₁ ∧ Proc₁ ∘ₘ P = P' ∧ Proc₁ ∘ₘ Q = Q') ∧
      (∃ Proc₂ : ProbabilityTheory.Kernel Y X,
        ProbabilityTheory.IsMarkovKernel Proc₂ ∧ Proc₂ ∘ₘ P' = P ∧ Proc₂ ∘ₘ Q' = Q) :=
  le_antisymm_iff.trans (and_congr (tradeOff_le_iff_exists_markovKernel P Q P' Q')
    (tradeOff_le_iff_exists_markovKernel P' Q' P Q))

/-! ### Distribution-Metric Differential Privacy, Post-Processing, and Divergences -/

section AxiomsAndDivergences

universe u

/-- **Metric-Based Differential Privacy**: given a family of distribution divergences $D$ on
standard Borel spaces in `Type u` taking values in a preordered privacy parameter space $\Xi$, a
mechanism $M : S \to \mathrm{Measure}\;X$ satisfies $\xi$-differential privacy with respect to
neighboring relation `Adj` if $D(M(s), M(s')) \le \xi$ holds for all `Adj s s'`. -/
def IsMetricDiffPrivate {S : Type*} {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {Ξ : Type*} [Preorder Ξ]
    (D : ∀ {Z : Type u} [MeasurableSpace Z] [StandardBorelSpace Z], Measure Z → Measure Z → Ξ)
    (Adj : S → S → Prop) (M : S → Measure X) (ξ : Ξ) : Prop :=
  ∀ ⦃s s'⦄, Adj s s' → D (M s) (M s') ≤ ξ

/-- Definitional unfolding of `IsMetricDiffPrivate`. -/
lemma isMetricDiffPrivate_def {S : Type*} {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {Ξ : Type*} [Preorder Ξ]
    (D : ∀ {Z : Type u} [MeasurableSpace Z] [StandardBorelSpace Z], Measure Z → Measure Z → Ξ)
    (Adj : S → S → Prop) (M : S → Measure X) (ξ : Ξ) :
    IsMetricDiffPrivate D Adj M ξ = ∀ ⦃s s'⦄, Adj s s' → D (M s) (M s') ≤ ξ := by rfl

/-- Equivalence characterization of `IsMetricDiffPrivate`. -/
@[simp, grind =]
lemma isMetricDiffPrivate_iff {S : Type*} {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {Ξ : Type*} [Preorder Ξ]
    {D : ∀ {Z : Type u} [MeasurableSpace Z] [StandardBorelSpace Z], Measure Z → Measure Z → Ξ}
    {Adj : S → S → Prop} {M : S → Measure X} {ξ : Ξ} :
    IsMetricDiffPrivate D Adj M ξ ↔ ∀ ⦃s s'⦄, Adj s s' → D (M s) (M s') ≤ ξ := by rfl

/-- Relaxing the privacy parameter bound from $\xi_1$ to $\xi_2 \ge \xi_1$ preserves
`IsMetricDiffPrivate`. -/
theorem IsMetricDiffPrivate.mono {S : Type*} {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] {Ξ : Type*} [Preorder Ξ]
    {D : ∀ {Z : Type u} [MeasurableSpace Z] [StandardBorelSpace Z], Measure Z → Measure Z → Ξ}
    {Adj : S → S → Prop} {M : S → Measure X} {ξ₁ ξ₂ : Ξ}
    (hM : IsMetricDiffPrivate D Adj M ξ₁) (hξ : ξ₁ ≤ ξ₂) :
    IsMetricDiffPrivate D Adj M ξ₂ :=
  fun _ _ hadj ↦ (hM hadj).trans hξ

/-- **Post-Processing Invariance**: a family of distribution divergences $D$ on standard Borel
spaces in `Type u` satisfies the post-processing property if $D(\mathrm{Proc} \circ P,
\mathrm{Proc} \circ Q) \le D(P, Q)$ for all probability measures $P, Q$ on $X$ and every Markov
kernel `Proc : Kernel X Y`. -/
def IsPostProcessingInvariant {Ξ : Type*} [Preorder Ξ]
    (D : ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X], Measure X → Measure X → Ξ) :
    Prop :=
  ∀ {X Y : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Proc : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel Proc],
    D (Proc ∘ₘ P) (Proc ∘ₘ Q) ≤ D P Q

/-- Definitional unfolding of `IsPostProcessingInvariant`. -/
lemma isPostProcessingInvariant_def {Ξ : Type*} [Preorder Ξ]
    (D : ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X], Measure X → Measure X → Ξ) :
    IsPostProcessingInvariant.{u} D =
      ∀ {X Y : Type u} [MeasurableSpace X] [StandardBorelSpace X]
        [MeasurableSpace Y] [StandardBorelSpace Y]
        (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (Proc : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel Proc],
        D (Proc ∘ₘ P) (Proc ∘ₘ Q) ≤ D P Q := by rfl

/-- Equivalence characterization of `IsPostProcessingInvariant`. -/
lemma isPostProcessingInvariant_iff {Ξ : Type*} [Preorder Ξ]
    {D : ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X], Measure X → Measure X → Ξ} :
    IsPostProcessingInvariant.{u} D ↔
      ∀ {X Y : Type u} [MeasurableSpace X] [StandardBorelSpace X]
        [MeasurableSpace Y] [StandardBorelSpace Y]
        (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (Proc : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel Proc],
        D (Proc ∘ₘ P) (Proc ∘ₘ Q) ≤ D P Q := by rfl

/-- **Post-Processing Stability of Metric Differential Privacy**: if $D$ satisfies
`IsPostProcessingInvariant D`, then composing any $\xi$-differentially private probability
mechanism $M$ with a Markov kernel `Proc` preserves $\xi$-differential privacy. -/
theorem IsMetricDiffPrivate.comp_markovKernel {S : Type*} {X Y : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    {Ξ : Type*} [Preorder Ξ]
    {D : ∀ {Z : Type u} [MeasurableSpace Z] [StandardBorelSpace Z], Measure Z → Measure Z → Ξ}
    (hD : IsPostProcessingInvariant.{u} D)
    {Adj : S → S → Prop} {M : S → Measure X} [∀ s, IsProbabilityMeasure (M s)] {ξ : Ξ}
    (hM : IsMetricDiffPrivate D Adj M ξ)
    (Proc : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel Proc] :
    IsMetricDiffPrivate D Adj (fun s ↦ Proc ∘ₘ M s) ξ :=
  fun s s' hadj ↦ (hD (M s) (M s') Proc).trans (hM hadj)

/-- Deterministic measurable post-processing preserves `IsMetricDiffPrivate` under any
post-processing-invariant divergence family $D$. -/
theorem IsMetricDiffPrivate.map {S : Type*} {X Y : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    {Ξ : Type*} [Preorder Ξ]
    {D : ∀ {Z : Type u} [MeasurableSpace Z] [StandardBorelSpace Z], Measure Z → Measure Z → Ξ}
    (hD : IsPostProcessingInvariant.{u} D)
    {Adj : S → S → Prop} {M : S → Measure X} [∀ s, IsProbabilityMeasure (M s)] {ξ : Ξ}
    (hM : IsMetricDiffPrivate D Adj M ξ) {g : X → Y} (hg : Measurable g) :
    IsMetricDiffPrivate D Adj (fun s ↦ (M s).map g) ξ := by
  rw [isMetricDiffPrivate_iff]
  intro s s' hadj
  rw [← Measure.deterministic_comp_eq_map (f := g) (hf := hg),
    ← Measure.deterministic_comp_eq_map (f := g) (hf := hg)]
  exact isMetricDiffPrivate_iff.mp (hM.comp_markovKernel hD (Kernel.deterministic g hg)) hadj

/-- **Markov-Kernel Contraction of Total Variation Distance**: for probability distributions
$P, Q$ on any measurable space $X$ and any Markov kernel `Proc : Kernel X Y`,
$\mathrm{tvDist}(\mathrm{Proc} \circ P, \mathrm{Proc} \circ Q) \le \mathrm{tvDist}(P, Q)$. -/
theorem tvDist_comp_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Proc : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel Proc] :
    MeasureTheory.tvDist (Proc ∘ₘ P) (Proc ∘ₘ Q) ≤ MeasureTheory.tvDist P Q := by
  let φY := npTest (Proc ∘ₘ P) (Proc ∘ₘ Q) 1 0
  have hφY : IsRandomizedTest φY :=
    isRandomizedTest_npTest (Proc ∘ₘ P) (Proc ∘ₘ Q) 1 ⟨le_rfl, zero_le_one⟩
  let α' : ℝ := testPower φY (Proc ∘ₘ P)
  have hα' : α' ∈ Set.Icc (0 : ℝ) 1 := hφY.testPower_mem_Icc (Proc ∘ₘ P)
  have hY_sum : α' + tradeOff (Proc ∘ₘ P) (Proc ∘ₘ Q) α' =
      1 - (1 / 2) * MeasureTheory.tvDist (Proc ∘ₘ P) (Proc ∘ₘ Q) := by
    rw [tradeOff_npTest (Proc ∘ₘ P) (Proc ∘ₘ Q) zero_le_one ⟨le_rfl, zero_le_one⟩]
    exact errorSum_npTest_one_zero_eq_one_sub_half_tvDist (Proc ∘ₘ P) (Proc ∘ₘ Q)
  obtain ⟨φX, hMPX, hPX, hQX⟩ := exists_isMostPowerfulTest_attains_tradeOff P Q hα'
  have hX_le : 1 - (1 / 2) * MeasureTheory.tvDist P Q ≤ α' + tradeOff P Q α' := by
    rw [← errorSum_npTest_one_zero_eq_one_sub_half_tvDist P Q, hQX, ← hPX]
    exact errorSum_npTest_one_zero_le P Q (isMostPowerfulTest_iff.mp hMPX).1
  have hproc_le : tradeOff P Q α' ≤ tradeOff (Proc ∘ₘ P) (Proc ∘ₘ Q) α' :=
    tradeOff_comp_ge P Q Proc α'
  linarith

/-- Total variation distance `MeasureTheory.tvDist` satisfies `IsPostProcessingInvariant`. -/
theorem isPostProcessingInvariant_tvDist :
    IsPostProcessingInvariant.{u} (fun P Q ↦ MeasureTheory.tvDist P Q) := by
  intro X Y _ _ _ _ P Q _ _ Proc _
  exact tvDist_comp_le P Q Proc

/-- Extended-order Rényi divergence `InformationTheory.renyiDiv α` satisfies
`IsPostProcessingInvariant` for every $\alpha \in [0, \infty]$. -/
theorem isPostProcessingInvariant_renyiDiv (α : ℝ≥0∞) :
    IsPostProcessingInvariant.{u} (fun P Q ↦ InformationTheory.renyiDiv α P Q) := by
  intro X Y _ _ _ _ P Q _ _ Proc _
  exact InformationTheory.renyiDiv_comp_right_le α Proc

/-- Max-divergence `InformationTheory.maxDiv` (pure differential privacy) satisfies
`IsPostProcessingInvariant`. -/
theorem isPostProcessingInvariant_maxDiv :
    IsPostProcessingInvariant.{u} (fun P Q ↦ InformationTheory.maxDiv P Q) := by
  intro X Y _ _ _ _ P Q _ _ Proc _
  simpa only [InformationTheory.renyiDiv_top] using InformationTheory.renyiDiv_comp_right_le ∞ Proc

/-- Kullback–Leibler divergence `InformationTheory.klDiv` satisfies `IsPostProcessingInvariant`. -/
theorem isPostProcessingInvariant_klDiv :
    IsPostProcessingInvariant.{u} (fun P Q ↦ InformationTheory.klDiv P Q) := by
  intro X Y _ _ _ _ P Q _ _ Proc _
  simpa only [InformationTheory.renyiDiv_one] using InformationTheory.renyiDiv_comp_right_le 1 Proc

/-- The order-dual trade-off function `(P, Q) ↦ OrderDual.toDual (tradeOff P Q)` ($f$-differential
privacy) satisfies `IsPostProcessingInvariant`. -/
theorem isPostProcessingInvariant_tradeOff_dual :
    IsPostProcessingInvariant.{u} (fun P Q ↦ OrderDual.toDual (tradeOff P Q)) := by
  intro X Y _ _ _ _ P Q _ _ Proc _
  exact OrderDual.toDual_le_toDual.mpr (tradeOff_comp_ge P Q Proc)

end AxiomsAndDivergences

/-! ### Wasserstein Affine-Scaling Counterexample to Post-Processing -/

section WassersteinCounterexample

/-- **Wasserstein Affine-Scaling Counterexample**: for any scale factor $c > 1$ and shift
$b \in \mathbb{R}$, the affine post-processing map $g(x) = c x + b$ strictly increases the
$1$-Wasserstein distance between $P = \delta_0$ and $Q = \delta_1$ from $1$ to $c$. -/
theorem wassersteinEDist_affine_gt_of_one_lt {c : ℝ} (hc : 1 < c) (b : ℝ) :
    TauCeti.wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = 1 ∧
      TauCeti.wassersteinEDist 1 ((Measure.dirac (0 : ℝ)).map (fun x ↦ c * x + b))
        ((Measure.dirac (1 : ℝ)).map (fun x ↦ c * x + b)) = ENNReal.ofReal c ∧
      TauCeti.wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) <
        TauCeti.wassersteinEDist 1 ((Measure.dirac (0 : ℝ)).map (fun x ↦ c * x + b))
          ((Measure.dirac (1 : ℝ)).map (fun x ↦ c * x + b)) := by
  have hg : Measurable (fun x : ℝ ↦ c * x + b) := by fun_prop
  have hw0 : TauCeti.wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = 1 := by
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq]
    norm_num
  have hw1 : TauCeti.wassersteinEDist 1 ((Measure.dirac (0 : ℝ)).map (fun x ↦ c * x + b))
      ((Measure.dirac (1 : ℝ)).map (fun x ↦ c * x + b)) = ENNReal.ofReal c := by
    rw [Measure.map_dirac' hg, Measure.map_dirac' hg,
      TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq,
      show c * 0 + b - (c * 1 + b) = -c by ring, abs_neg, abs_of_pos (zero_lt_one.trans hc)]
  refine ⟨hw0, hw1, ?_⟩
  rw [hw0, hw1, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hc)).mpr hc

/-- Linear scaling $g(x) = c x$ with $c > 1$ strictly increases $1$-Wasserstein distance between
$\delta_0$ and $\delta_1$. -/
theorem wassersteinEDist_scale_gt_of_one_lt {c : ℝ} (hc : 1 < c) :
    TauCeti.wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) <
      TauCeti.wassersteinEDist 1 ((Measure.dirac (0 : ℝ)).map (fun x ↦ c * x))
        ((Measure.dirac (1 : ℝ)).map (fun x ↦ c * x)) := by
  simpa only [add_zero] using (wassersteinEDist_affine_gt_of_one_lt hc 0).2.2

/-- The $1$-Wasserstein distance on $\mathbb{R}$ violates Markov-kernel post-processing
monotonicity. -/
theorem not_wassersteinEDist_postProcessing :
    ¬ (∀ (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (Proc : ProbabilityTheory.Kernel ℝ ℝ) [ProbabilityTheory.IsMarkovKernel Proc],
        TauCeti.wassersteinEDist 1 (Proc ∘ₘ P) (Proc ∘ₘ Q) ≤ TauCeti.wassersteinEDist 1 P Q) := by
  intro h
  have hg : Measurable (fun x : ℝ ↦ (2 : ℝ) * x) := by fun_prop
  have hle := h (Measure.dirac 0) (Measure.dirac 1) (Kernel.deterministic (fun x : ℝ ↦ 2 * x) hg)
  rw [Measure.deterministic_comp_eq_map, Measure.deterministic_comp_eq_map] at hle
  exact (not_le_of_gt (wassersteinEDist_scale_gt_of_one_lt (by norm_num : (1 : ℝ) < 2))) hle

end WassersteinCounterexample

/-! ### The Representation Theorem and Reduction to $f$-Differential Privacy -/

section RepresentationTheorem

universe u

/-- **Post-Processing Order Reversal**: under any post-processing-invariant divergence family $D$
valued in a preordered space $\Xi$, trade-off dominance $T(P, Q) \le T(P', Q')$ between probability
measures on standard Borel spaces implies $D(P', Q') \le D(P, Q)$. -/
theorem le_of_isPostProcessingInvariant_of_tradeOff_le {Ξ : Type*} [Preorder Ξ]
    {D : ∀ {Z : Type u} [MeasurableSpace Z] [StandardBorelSpace Z], Measure Z → Measure Z → Ξ}
    (hD : IsPostProcessingInvariant.{u} D)
    {X Y : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {P' Q' : Measure Y} [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (hle : tradeOff P Q ≤ tradeOff P' Q') :
    D P' Q' ≤ D P Q := by
  obtain ⟨Proc, _, hP', hQ'⟩ := (tradeOff_le_iff_exists_markovKernel P Q P' Q').mp hle
  rw [← hP', ← hQ']
  exact hD P Q Proc

/-- **Invariance under Equal Trade-Off Functions**: under any post-processing-invariant divergence
family $D$ valued in a partially ordered space $\Xi$, equal trade-off functions
$T(P_1, Q_1) = T(P_2, Q_2)$ imply $D(P_1, Q_1) = D(P_2, Q_2)$. -/
theorem eq_of_isPostProcessingInvariant_of_tradeOff_eq {Ξ : Type*} [PartialOrder Ξ]
    {D : ∀ {Z : Type u} [MeasurableSpace Z] [StandardBorelSpace Z], Measure Z → Measure Z → Ξ}
    (hD : IsPostProcessingInvariant.{u} D)
    {X₁ X₂ : Type u} [MeasurableSpace X₁] [StandardBorelSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₂]
    {P₁ Q₁ : Measure X₁} [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    {P₂ Q₂ : Measure X₂} [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂]
    (heq : tradeOff P₁ Q₁ = tradeOff P₂ Q₂) :
    D P₁ Q₁ = D P₂ Q₂ :=
  le_antisymm (le_of_isPostProcessingInvariant_of_tradeOff_le hD heq.symm.le)
    (le_of_isPostProcessingInvariant_of_tradeOff_le hD heq.le)

/-- **Canonical Differential Privacy Link Function**: maps a function $f : \mathbb{R} \to
\mathbb{R}$ to $\Xi$ by evaluating $D$ on the `ULift.{u} ℝ` pushforwards of `unitUniform` and
`canonicalAltMeasure f hf` when `IsTradeOffFun f` holds (and `unitUniform` otherwise). -/
noncomputable def canonicalDPLink {Ξ : Type*}
    (D : ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X], Measure X → Measure X → Ξ)
    (f : ℝ → ℝ) : Ξ :=
  have : PolishSpace (ULift.{u} ℝ) := Homeomorph.ulift.isClosedEmbedding.polishSpace
  let Q : Measure ℝ :=
    @dite (Measure ℝ) (IsTradeOffFun f) (Classical.propDecidable _)
      (fun hf ↦ canonicalAltMeasure f hf) (fun _ ↦ unitUniform)
  D (unitUniform.map MeasurableEquiv.ulift.symm) (Q.map MeasurableEquiv.ulift.symm)

/-- Definitional unfolding of `canonicalDPLink`. -/
lemma canonicalDPLink_def {Ξ : Type*}
    (D : ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X], Measure X → Measure X → Ξ)
    (f : ℝ → ℝ) :
    canonicalDPLink.{u} D f =
      (have : PolishSpace (ULift.{u} ℝ) := Homeomorph.ulift.isClosedEmbedding.polishSpace
       let Q : Measure ℝ :=
         @dite (Measure ℝ) (IsTradeOffFun f) (Classical.propDecidable _)
           (fun hf ↦ canonicalAltMeasure f hf) (fun _ ↦ unitUniform)
       D (unitUniform.map MeasurableEquiv.ulift.symm) (Q.map MeasurableEquiv.ulift.symm)) := by
  rfl

/-- On any trade-off function $f$, `canonicalDPLink D f` evaluates $D$ at the `ULift.{u} ℝ`
pushforwards of `unitUniform` and `canonicalAltMeasure f hf`. -/
lemma canonicalDPLink_of_isTradeOffFun {Ξ : Type*}
    (D : ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X], Measure X → Measure X → Ξ)
    {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    canonicalDPLink.{u} D f =
      (have : PolishSpace (ULift.{u} ℝ) := Homeomorph.ulift.isClosedEmbedding.polishSpace
       D (unitUniform.map MeasurableEquiv.ulift.symm)
         ((canonicalAltMeasure f hf).map MeasurableEquiv.ulift.symm)) := by
  rw [canonicalDPLink_def]
  dsimp only
  rw [dite_eq_left]

private noncomputable def uliftUniform : Measure (ULift.{u} ℝ) :=
  unitUniform.map MeasurableEquiv.ulift.symm

private noncomputable def uliftCanonicalAlt (f : ℝ → ℝ) (hf : IsTradeOffFun f) :
    Measure (ULift.{u} ℝ) :=
  (canonicalAltMeasure f hf).map MeasurableEquiv.ulift.symm

private lemma isProbabilityMeasure_uliftUniform : IsProbabilityMeasure uliftUniform.{u} :=
  (Measure.isProbabilityMeasure_map_iff MeasurableEquiv.ulift.symm.measurable.aemeasurable).mpr
    inferInstance

private lemma isProbabilityMeasure_uliftCanonicalAlt {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    IsProbabilityMeasure (uliftCanonicalAlt.{u} f hf) :=
  (Measure.isProbabilityMeasure_map_iff MeasurableEquiv.ulift.symm.measurable.aemeasurable).mpr
    inferInstance

private lemma tradeOff_uliftUniform_uliftCanonicalAlt {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    tradeOff uliftUniform.{u} (uliftCanonicalAlt.{u} f hf) = f := by
  rw [uliftUniform, uliftCanonicalAlt,
    tradeOff_map_measurableEquiv unitUniform (canonicalAltMeasure f hf) MeasurableEquiv.ulift.symm,
    tradeOff_unitUniform_canonicalAltMeasure hf]

/-- **Explicit Link-Function Representation**: under any post-processing-invariant divergence
family $D$ valued in a partially ordered space $\Xi$, $D(P, Q) =
\mathrm{canonicalDPLink}\;D\;(T(P, Q))$ holds for all probability measures $P, Q$ on any standard
Borel space $X$ in `Type u`. -/
theorem eq_canonicalDPLink_tradeOff {Ξ : Type*} [PartialOrder Ξ]
    {D : ∀ {Z : Type u} [MeasurableSpace Z] [StandardBorelSpace Z], Measure Z → Measure Z → Ξ}
    (hD : IsPostProcessingInvariant.{u} D)
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    D P Q = canonicalDPLink.{u} D (tradeOff P Q) := by
  have hf : IsTradeOffFun (tradeOff P Q) := isTradeOffFun_tradeOff P Q
  have : PolishSpace (ULift.{u} ℝ) := Homeomorph.ulift.isClosedEmbedding.polishSpace
  have := isProbabilityMeasure_uliftUniform.{u}
  have := isProbabilityMeasure_uliftCanonicalAlt.{u} hf
  rw [canonicalDPLink_of_isTradeOffFun D hf]
  exact eq_of_isPostProcessingInvariant_of_tradeOff_eq hD
    (tradeOff_uliftUniform_uliftCanonicalAlt.{u} hf).symm

/-- **Antitonicity of the Canonical Link Function**: if $D$ satisfies
`IsPostProcessingInvariant D` over a preordered space $\Xi$, then `canonicalDPLink D` reverses
pointwise order on trade-off functions: $f_1 \le f_2 \implies d(f_2) \le d(f_1)$. -/
theorem canonicalDPLink_le_of_le {Ξ : Type*} [Preorder Ξ]
    {D : ∀ {Z : Type u} [MeasurableSpace Z] [StandardBorelSpace Z], Measure Z → Measure Z → Ξ}
    (hD : IsPostProcessingInvariant.{u} D)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsTradeOffFun f₁) (hf₂ : IsTradeOffFun f₂) (hle : f₁ ≤ f₂) :
    canonicalDPLink.{u} D f₂ ≤ canonicalDPLink.{u} D f₁ := by
  have : PolishSpace (ULift.{u} ℝ) := Homeomorph.ulift.isClosedEmbedding.polishSpace
  have := isProbabilityMeasure_uliftUniform.{u}
  have := isProbabilityMeasure_uliftCanonicalAlt.{u} hf₁
  have := isProbabilityMeasure_uliftCanonicalAlt.{u} hf₂
  rw [canonicalDPLink_of_isTradeOffFun D hf₁, canonicalDPLink_of_isTradeOffFun D hf₂]
  refine le_of_isPostProcessingInvariant_of_tradeOff_le hD ?_
  change tradeOff uliftUniform.{u} (uliftCanonicalAlt.{u} f₁ hf₁) ≤
    tradeOff uliftUniform.{u} (uliftCanonicalAlt.{u} f₂ hf₂)
  rwa [tradeOff_uliftUniform_uliftCanonicalAlt, tradeOff_uliftUniform_uliftCanonicalAlt]

/-- **Uniqueness of the Link Function on Trade-Off Functions**: any function $d : (\mathbb{R} \to
\mathbb{R}) \to \Xi$ representing $D(P, Q) = d(T(P, Q))$ across standard Borel probability spaces
in `Type u` coincides with `canonicalDPLink D` on every trade-off function $f$. -/
theorem link_eq_canonicalDPLink_of_isTradeOffFun {Ξ : Type*}
    {D : ∀ {Z : Type u} [MeasurableSpace Z] [StandardBorelSpace Z], Measure Z → Measure Z → Ξ}
    {d : (ℝ → ℝ) → Ξ}
    (hd : ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
      (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      D P Q = d (tradeOff P Q))
    {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    d f = canonicalDPLink.{u} D f := by
  have : PolishSpace (ULift.{u} ℝ) := Homeomorph.ulift.isClosedEmbedding.polishSpace
  have := isProbabilityMeasure_uliftUniform.{u}
  have := isProbabilityMeasure_uliftCanonicalAlt.{u} hf
  rw [canonicalDPLink_of_isTradeOffFun D hf]
  change d f = D uliftUniform.{u} (uliftCanonicalAlt.{u} f hf)
  rw [hd uliftUniform.{u} (uliftCanonicalAlt.{u} f hf),
    tradeOff_uliftUniform_uliftCanonicalAlt.{u} hf]

/-- **Differential Privacy Representation Theorem**: for any post-processing-invariant family of
distribution divergences $D$ on standard Borel spaces in `Type u` taking values in a partially
ordered privacy parameter space $\Xi$, there exists a link function $d : (\mathbb{R} \to
\mathbb{R}) \to \Xi$ (antitone on `IsTradeOffFun`) such that $D(P, Q) = d(T(P, Q))$ holds for all
probability distributions $P, Q$. -/
theorem representation_theorem {Ξ : Type*} [PartialOrder Ξ]
    (D : ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X], Measure X → Measure X → Ξ)
    (hD : IsPostProcessingInvariant.{u} D) :
    ∃ d : (ℝ → ℝ) → Ξ,
      (∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
        (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
        D P Q = d (tradeOff P Q)) ∧
      (∀ ⦃f₁ f₂ : ℝ → ℝ⦄, IsTradeOffFun f₁ → IsTradeOffFun f₂ → f₁ ≤ f₂ → d f₂ ≤ d f₁) := by
  refine ⟨canonicalDPLink.{u} D, ?_, fun _ _ hf₁ hf₂ hle ↦ canonicalDPLink_le_of_le hD hf₁ hf₂ hle⟩
  intro X _ _ P Q _ _
  exact eq_canonicalDPLink_tradeOff hD P Q

/-- **Reduction of Metric Differential Privacy to $f$-Differential Privacy**: if $D$ satisfies
`IsPostProcessingInvariant D` over a preordered space $\Xi$ and a probability mechanism $M$ is
$f$-differentially private for a trade-off function $f$, then $M$ satisfies
$(\mathrm{canonicalDPLink}\;D\;f)$-differential privacy under $D$. -/
theorem IsFDiffPrivate.isMetricDiffPrivate {S : Type*} {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] {Ξ : Type*} [Preorder Ξ]
    {D : ∀ {Z : Type u} [MeasurableSpace Z] [StandardBorelSpace Z], Measure Z → Measure Z → Ξ}
    (hD : IsPostProcessingInvariant.{u} D)
    {Adj : S → S → Prop} {M : S → Measure X} [∀ s, IsProbabilityMeasure (M s)]
    {f : ℝ → ℝ} (hM : IsFDiffPrivate Adj M f) (hf : IsTradeOffFun f) :
    IsMetricDiffPrivate D Adj M (canonicalDPLink.{u} D f) := by
  have : PolishSpace (ULift.{u} ℝ) := Homeomorph.ulift.isClosedEmbedding.polishSpace
  have := isProbabilityMeasure_uliftUniform.{u}
  have := isProbabilityMeasure_uliftCanonicalAlt.{u} hf
  rw [isMetricDiffPrivate_iff]
  intro s s' hadj
  rw [canonicalDPLink_of_isTradeOffFun D hf]
  refine le_of_isPostProcessingInvariant_of_tradeOff_le hD ?_
  change tradeOff uliftUniform.{u} (uliftCanonicalAlt.{u} f hf) ≤ tradeOff (M s) (M s')
  rw [tradeOff_uliftUniform_uliftCanonicalAlt.{u} hf]
  exact isFDiffPrivate_iff.mp hM hadj

/-- Any dataset-independent probability mechanism outputting $P$ satisfies metric differential
privacy at parameter `canonicalDPLink D idTradeOff`. -/
theorem isMetricDiffPrivate_const {S : Type*} {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] {Ξ : Type*} [Preorder Ξ]
    {D : ∀ {Z : Type u} [MeasurableSpace Z] [StandardBorelSpace Z], Measure Z → Measure Z → Ξ}
    (hD : IsPostProcessingInvariant.{u} D)
    (Adj : S → S → Prop) (P : Measure X) [IsProbabilityMeasure P] :
    IsMetricDiffPrivate D Adj (fun _ ↦ P) (canonicalDPLink.{u} D idTradeOff) :=
  (isFDiffPrivate_const Adj P).isMetricDiffPrivate hD isTradeOffFun_idTradeOff

end RepresentationTheorem

end Papers.arxiv_2409_09558
