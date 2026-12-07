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

public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import Papers.arxiv_2409_09558.ApproxDPLink
public import Papers.arxiv_2409_09558.Composition
public import TauCeti.Probability.Distributions.DiscreteGaussian.Basic

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Mixture Trade-Off Inequality, Shuffled Mechanisms, and U.S. Census Discrete Gaussian DAS

This module formalizes Sections 4.3 and 4.4 of Weijie J. Su (2024), *A Statistical Viewpoint on
Differential Privacy: Hypothesis Testing, Representation and Blackwell's Theorem*
(`arXiv:2409.09558v2`), under standard Lean axioms:

1. **Finite mixture distributions and the mixture trade-off inequality (Section 4.3, Eq. (4.1))**:
   - Convex mixture `mixtureMeasure w P = ∑_{i=1}^k w_i P_i` of probability distributions.
   - Component-wise Neyman–Pearson Type I error
     $\alpha_i(r, c) = P_i(dQ_i / dP_i > r) + c P_i(dQ_i / dP_i = r)$ and mixture level
     $\alpha(r, c) = \sum_{i=1}^k w_i \alpha_i(r, c)$.
   - Proof of the mixture trade-off lower bound
     $$T\Big(\sum_{i=1}^k w_i P_i, \sum_{i=1}^k w_i Q_i\Big)(\alpha(r, c)) \ge
       \sum_{i=1}^k w_i T(P_i, Q_i)(\alpha_i(r, c))$$
     for all $r \ge 0$ and $c \in [0, 1]$, point-mass invariance in $c$, tightness both for
     homogeneous mixtures and for disjoint-support (orbit-decomposed shuffled) mixtures.
2. **U.S. Census Disclosure Avoidance System and discrete Gaussian composition (Section 4.4)**:
   - Exact probability mass function $p_{\mu, \sigma}(x) = e^{-(x-\mu)^2/(2\sigma^2)} /
     \sum_{i \in \mathbb{Z}} e^{-(i-\mu)^2/(2\sigma^2)}$ via
     `TauCeti.Probability.discreteGaussianMeasure`.
   - Exact Radon–Nikodym derivative $d\mathcal{N}_{\mathbb{Z}}(1, \sigma^2) /
     d\mathcal{N}_{\mathbb{Z}}(0, \sigma^2)(x) = \exp((2x - 1) / (2\sigma^2))$ and log-likelihood
     ratio $(2x - 1) / (2\sigma^2)$.
   - Exact $m$-fold product trade-off identity
     $T(\bigotimes_{i=1}^m \mathcal{N}_{\mathbb{Z}}(0, \sigma_i^2),
        \bigotimes_{i=1}^m \mathcal{N}_{\mathbb{Z}}(1, \sigma_i^2)) =
      \bigotimes_{i=1}^m T(\mathcal{N}_{\mathbb{Z}}(0, \sigma_i^2),
        \mathcal{N}_{\mathbb{Z}}(1, \sigma_i^2))$,
     $m$-query and $72$-query ($8 \times 9$) U.S. Census DAS $f$-differential privacy, and the
     homogeneous vs. heterogeneous variance lattice support contrast.
3. **Joint intended-domain non-vacuity witness**: concrete simultaneous instantiation on
   non-degenerate Gaussian and $72$-query discrete Gaussian mechanisms.

## Main declarations

- `Papers.«arxiv-2409.09558».mixtureMeasure`,
  `Papers.«arxiv-2409.09558».mixtureComponentTypeIError`,
  `Papers.«arxiv-2409.09558».mixtureTypeIError`,
  `Papers.«arxiv-2409.09558».mixture_tradeOff_ge`,
  `Papers.«arxiv-2409.09558».mixture_tradeOff_eq_of_identical`,
  `Papers.«arxiv-2409.09558».mixture_tradeOff_eq_of_disjoint_support`.
- `Papers.«arxiv-2409.09558».rnDeriv_discreteGaussianMeasure_one_zero`,
  `Papers.«arxiv-2409.09558».llr_discreteGaussianMeasure_one_zero`,
  `Papers.«arxiv-2409.09558».tradeOff_pi_discreteGaussianMeasure`,
  `Papers.«arxiv-2409.09558».isFDiffPrivate_discreteGaussianDAS`,
  `Papers.«arxiv-2409.09558».usCensusQueryCount`,
  `Papers.«arxiv-2409.09558».isFDiffPrivate_usCensusDAS_72`.
- `Papers.«arxiv-2409.09558».joint_f_dp_intended_domain_witness`.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_09558

public section

/-! ### Section 4.3: Finite Mixture Distributions and the Mixture Trade-Off Inequality -/

section MixtureTradeOff

variable {k : ℕ} {X : Type*} [MeasurableSpace X]

/-- Finite convex mixture measure $\sum_{i=1}^k w_i P_i$. -/
noncomputable def mixtureMeasure (w : Fin k → ℝ) (P : Fin k → Measure X) : Measure X :=
  Measure.sum fun i : Fin k ↦ ENNReal.ofReal (w i) • P i

/-- Definitional unfolding of `mixtureMeasure`. -/
lemma mixtureMeasure_def (w : Fin k → ℝ) (P : Fin k → Measure X) :
    mixtureMeasure w P = Measure.sum fun i : Fin k ↦ ENNReal.ofReal (w i) • P i := by rfl

/-- Evaluation of `mixtureMeasure` on a measurable set. -/
@[simp] lemma mixtureMeasure_apply (w : Fin k → ℝ) (P : Fin k → Measure X)
    {s : Set X} (hs : MeasurableSet s) :
    mixtureMeasure w P s = ∑ i : Fin k, ENNReal.ofReal (w i) * P i s := by
  rw [mixtureMeasure_def, Measure.sum_apply _ hs, tsum_fintype]
  simp [smul_eq_mul]

/-- Real-valued measure of a measurable set under `mixtureMeasure` when weights are nonnegative
and components are probability measures. -/
lemma mixtureMeasure_real_apply {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    (P : Fin k → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    {s : Set X} (hs : MeasurableSet s) :
    (mixtureMeasure w P).real s = ∑ i : Fin k, w i * (P i).real s := by
  simp only [Measure.real, mixtureMeasure_apply w P hs]
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw i)]
  · intro i _
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (P i) s)

/-- A convex combination of probability measures with nonnegative weights summing to $1$ is a
probability measure. -/
theorem isProbabilityMeasure_mixtureMeasure {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i : Fin k, w i = 1) (P : Fin k → Measure X) [∀ i, IsProbabilityMeasure (P i)] :
    IsProbabilityMeasure (mixtureMeasure w P) where
  measure_univ := by
    have h1 := mixtureMeasure_apply w P MeasurableSet.univ
    simp only [measure_univ, mul_one] at h1
    rw [h1, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i), hw1, ENNReal.ofReal_one]

/-- Linearity of `testPower` with respect to `mixtureMeasure`. -/
lemma testPower_mixtureMeasure {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    (P : Fin k → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    testPower φ (mixtureMeasure w P) = ∑ i : Fin k, w i * testPower φ (P i) := by
  have hint : ∀ i : Fin k, Integrable φ (ENNReal.ofReal (w i) • P i) := fun i ↦
    (hφ.integrable (P i)).smul_measure ENNReal.ofReal_ne_top
  have hint_sum : ∀ s : Finset (Fin k),
      Integrable φ (∑ i ∈ s, ENNReal.ofReal (w i) • P i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hint a).add_measure ih
  suffices hgen : ∀ s : Finset (Fin k),
      ∫ x, φ x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • P i) = ∑ i ∈ s, w i * testPower φ (P i) by
    rw [testPower_def, mixtureMeasure_def, Measure.sum_fintype]
    exact hgen Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        integral_add_measure (hint a) (hint_sum s), ih, integral_smul_measure,
        ENNReal.toReal_ofReal (hw a), smul_eq_mul, testPower_def]

/-- Component Neyman–Pearson Type I error
$\alpha_i(r, c) = P_i(dQ_i / dP_i > r) + c P_i(dQ_i / dP_i = r)$ at threshold $r \ge 0$ and
tie-breaking weight $c \in [0, 1]$. -/
noncomputable def mixtureComponentTypeIError (P Q : Measure X) (r c : ℝ) : ℝ :=
  P.real {x | r < (Q.rnDeriv P x).toReal} + c * P.real {x | (Q.rnDeriv P x).toReal = r}

/-- Definitional unfolding of `mixtureComponentTypeIError`. -/
lemma mixtureComponentTypeIError_def (P Q : Measure X) (r c : ℝ) :
    mixtureComponentTypeIError P Q r c =
      P.real {x | r < (Q.rnDeriv P x).toReal} +
        c * P.real {x | (Q.rnDeriv P x).toReal = r} := by rfl

/-- Mixture Type I error $\alpha(r, c) = \sum_{i=1}^k w_i \alpha_i(r, c)$. -/
noncomputable def mixtureTypeIError (w : Fin k → ℝ) (P Q : Fin k → Measure X) (r c : ℝ) : ℝ :=
  ∑ i : Fin k, w i * mixtureComponentTypeIError (P i) (Q i) r c

/-- Definitional unfolding of `mixtureTypeIError`. -/
lemma mixtureTypeIError_def (w : Fin k → ℝ) (P Q : Fin k → Measure X) (r c : ℝ) :
    mixtureTypeIError w P Q r c =
      ∑ i : Fin k, w i * mixtureComponentTypeIError (P i) (Q i) r c := by rfl

/-- When the likelihood ratio $dQ_i / dP_i$ has zero point mass at $r$ under $P_i$, the
tie-breaking parameter $c$ is redundant in $\alpha_i(r, c)$. -/
theorem mixtureComponentTypeIError_eq_of_measureReal_eq_zero {P Q : Measure X} {r : ℝ}
    (hzero : P.real {x | (Q.rnDeriv P x).toReal = r} = 0) (c : ℝ) :
    mixtureComponentTypeIError P Q r c = P.real {x | r < (Q.rnDeriv P x).toReal} := by
  rw [mixtureComponentTypeIError_def, hzero, mul_zero, add_zero]

private noncomputable def lrThresholdTest (P Q : Measure X) (r c : ℝ) : X → ℝ :=
  fun x ↦ {x | r < (Q.rnDeriv P x).toReal}.indicator (1 : X → ℝ) x +
    c * {x | (Q.rnDeriv P x).toReal = r}.indicator (1 : X → ℝ) x

private lemma measurable_rnDeriv_toReal (P Q : Measure X) :
    Measurable fun x ↦ (Q.rnDeriv P x).toReal :=
  (Q.measurable_rnDeriv P).ennreal_toReal

private lemma isRandomizedTest_lrThresholdTest (P Q : Measure X) (r : ℝ) {c : ℝ}
    (hc : c ∈ Set.Icc 0 1) :
    IsRandomizedTest (lrThresholdTest P Q r c) := by
  have hm := measurable_rnDeriv_toReal P Q
  have hs1 : MeasurableSet {x | r < (Q.rnDeriv P x).toReal} :=
    measurableSet_lt measurable_const hm
  have hs2 : MeasurableSet {x | (Q.rnDeriv P x).toReal = r} :=
    measurableSet_eq_fun hm measurable_const
  refine isRandomizedTest_iff.mpr ⟨?_, fun x ↦ ?_⟩
  · exact (measurable_const.indicator hs1).add
      (measurable_const.mul (measurable_const.indicator hs2))
  · dsimp only [lrThresholdTest]
    by_cases h1 : r < (Q.rnDeriv P x).toReal
    · have h2 : x ∉ {x | (Q.rnDeriv P x).toReal = r} := by simp [ne_of_gt h1]
      rw [Set.indicator_of_mem (show x ∈ {x | r < (Q.rnDeriv P x).toReal} from h1),
        Set.indicator_of_notMem h2]
      simp
    · by_cases h2 : (Q.rnDeriv P x).toReal = r
      · rw [Set.indicator_of_notMem (show x ∉ {x | r < (Q.rnDeriv P x).toReal} from h1),
          Set.indicator_of_mem (show x ∈ {x | (Q.rnDeriv P x).toReal = r} from h2)]
        simpa using hc
      · rw [Set.indicator_of_notMem (show x ∉ {x | r < (Q.rnDeriv P x).toReal} from h1),
          Set.indicator_of_notMem (show x ∉ {x | (Q.rnDeriv P x).toReal = r} from h2)]
        simp

private lemma testPower_lrThresholdTest_left (P Q : Measure X) [IsProbabilityMeasure P]
    (r : ℝ) {c : ℝ} (_hc : c ∈ Set.Icc 0 1) :
    testPower (lrThresholdTest P Q r c) P = mixtureComponentTypeIError P Q r c := by
  have hm := measurable_rnDeriv_toReal P Q
  have hs1 : MeasurableSet {x | r < (Q.rnDeriv P x).toReal} :=
    measurableSet_lt measurable_const hm
  have hs2 : MeasurableSet {x | (Q.rnDeriv P x).toReal = r} :=
    measurableSet_eq_fun hm measurable_const
  have h1 : IsRandomizedTest ({x | r < (Q.rnDeriv P x).toReal}.indicator (1 : X → ℝ)) :=
    isRandomizedTest_indicator_one hs1
  have h2 : IsRandomizedTest ({x | (Q.rnDeriv P x).toReal = r}.indicator (1 : X → ℝ)) :=
    isRandomizedTest_indicator_one hs2
  rw [testPower_def]
  dsimp only [lrThresholdTest]
  rw [integral_add (h1.integrable P) ((h2.integrable P).const_mul c),
    integral_const_mul, ← testPower_def, ← testPower_def, testPower_indicator_one hs1,
    testPower_indicator_one hs2, mixtureComponentTypeIError_def]

private lemma tradeOff_eq_one_sub_testPower_lrThresholdTest (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    {r c : ℝ} (hr : 0 ≤ r) (hc : c ∈ Set.Icc 0 1) :
    tradeOff P Q (mixtureComponentTypeIError P Q r c) =
      1 - testPower (lrThresholdTest P Q r c) Q := by
  have hφ := isRandomizedTest_lrThresholdTest P Q r hc
  have hPφ := testPower_lrThresholdTest_left P Q r hc
  have hα : mixtureComponentTypeIError P Q r c ∈ Set.Icc 0 1 := by
    rw [← hPφ]; exact ⟨hφ.testPower_nonneg P, hφ.testPower_le_one P⟩
  refine le_antisymm ?_ ?_
  · rw [← hPφ]; exact tradeOff_le_one_sub_testPower P Q hφ le_rfl
  · refine (le_tradeOff_iff P Q hα).mpr fun ψ hψ hPψ ↦ ?_
    rw [← hPφ] at hPψ
    have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hPψ) hr
    rw [mul_zero] at hmul
    suffices hdiff : r * (testPower (lrThresholdTest P Q r c) P - testPower ψ P) ≤
        testPower (lrThresholdTest P Q r c) Q - testPower ψ Q by linarith
    have hint1 : Integrable
        (fun x ↦ (lrThresholdTest P Q r c x - ψ x) * (Q.rnDeriv P x).toReal) P := by
      refine Integrable.mono' (g := fun x ↦ 2 * (Q.rnDeriv P x).toReal)
        ((Q.integrable_toReal_rnDeriv).const_mul 2) ?_ ?_
      · exact ((hφ.measurable.sub hψ.measurable).mul
          (measurable_rnDeriv_toReal P Q)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        have habs : |lrThresholdTest P Q r c x - ψ x| ≤ 2 := by
          rw [abs_le]; constructor <;> linarith [hφ.nonneg x, hφ.le_one x, hψ.nonneg x, hψ.le_one x]
        exact mul_le_mul_of_nonneg_right habs ENNReal.toReal_nonneg
    have hint2 : Integrable (fun x ↦ r * (lrThresholdTest P Q r c x - ψ x)) P :=
      ((hφ.integrable P).sub (hψ.integrable P)).const_mul r
    have hpt : ∀ x, r * (lrThresholdTest P Q r c x - ψ x) ≤
        (lrThresholdTest P Q r c x - ψ x) * (Q.rnDeriv P x).toReal := fun x ↦ by
      dsimp only [lrThresholdTest]
      by_cases h1 : r < (Q.rnDeriv P x).toReal
      · have h2 : x ∉ {x | (Q.rnDeriv P x).toReal = r} := by simp [ne_of_gt h1]
        rw [Set.indicator_of_mem (show x ∈ {x | r < (Q.rnDeriv P x).toReal} from h1),
          Set.indicator_of_notMem h2]
        simp only [Pi.one_apply, mul_zero, add_zero]
        nlinarith [hψ.le_one x]
      · by_cases h2 : (Q.rnDeriv P x).toReal = r
        · rw [h2]; ring_nf; exact le_rfl
        · have hlt : (Q.rnDeriv P x).toReal < r := lt_of_le_of_ne (not_lt.mp h1) h2
          rw [Set.indicator_of_notMem (show x ∉ {x | r < (Q.rnDeriv P x).toReal} from h1),
            Set.indicator_of_notMem (show x ∉ {x | (Q.rnDeriv P x).toReal = r} from h2)]
          simp only [mul_zero, add_zero]
          nlinarith [hψ.nonneg x]
    have hint_le := integral_mono hint2 hint1 hpt
    rw [integral_const_mul, integral_sub (hφ.integrable P) (hψ.integrable P),
      ← testPower_def, ← testPower_def] at hint_le
    have hQ_eq : ∫ x, (lrThresholdTest P Q r c x - ψ x) * (Q.rnDeriv P x).toReal ∂P =
        testPower (lrThresholdTest P Q r c) Q - testPower ψ Q := by
      have hsub : (fun x ↦ (lrThresholdTest P Q r c x - ψ x) * (Q.rnDeriv P x).toReal) =
          fun x ↦ lrThresholdTest P Q r c x * (Q.rnDeriv P x).toReal -
            ψ x * (Q.rnDeriv P x).toReal := by ext x; ring
      have hint_a : Integrable (fun x ↦ lrThresholdTest P Q r c x * (Q.rnDeriv P x).toReal) P :=
        (Q.integrable_toReal_rnDeriv).bdd_mul (hφ.measurable.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg x)]; exact hφ.le_one x)
      have hint_b : Integrable (fun x ↦ ψ x * (Q.rnDeriv P x).toReal) P :=
        (Q.integrable_toReal_rnDeriv).bdd_mul (hψ.measurable.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hψ.nonneg x)]; exact hψ.le_one x)
      rw [hsub, integral_sub hint_a hint_b]
      have ha_eq : ∫ x, lrThresholdTest P Q r c x * (Q.rnDeriv P x).toReal ∂P =
          testPower (lrThresholdTest P Q r c) Q := by
        simpa [smul_eq_mul, mul_comm, testPower_def] using
          integral_rnDeriv_smul hQP (f := lrThresholdTest P Q r c)
      have hb_eq : ∫ x, ψ x * (Q.rnDeriv P x).toReal ∂P = testPower ψ Q := by
        simpa [smul_eq_mul, mul_comm, testPower_def] using integral_rnDeriv_smul hQP (f := ψ)
      rw [ha_eq, hb_eq]
    linarith

/-- **Mixture Trade-Off Inequality (Section 4.3, Eq. (4.1))**: for convex mixtures
$P = \sum_{i=1}^k w_i P_i$ and $Q = \sum_{i=1}^k w_i Q_i$ with $Q_i \ll P_i$, every $r \ge 0$,
and every $c \in [0, 1]$,
$$T(P, Q)(\alpha(r, c)) \ge \sum_{i=1}^k w_i T(P_i, Q_i)(\alpha_i(r, c)).$$ -/
theorem mixture_tradeOff_ge {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i : Fin k, w i = 1)
    (P Q : Fin k → Measure X) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (hQP : ∀ i, Q i ≪ P i) {r c : ℝ} (hr : 0 ≤ r) (hc : c ∈ Set.Icc 0 1) :
    ∑ i : Fin k, w i * tradeOff (P i) (Q i) (mixtureComponentTypeIError (P i) (Q i) r c) ≤
      tradeOff (mixtureMeasure w P) (mixtureMeasure w Q) (mixtureTypeIError w P Q r c) := by
  have : IsProbabilityMeasure (mixtureMeasure w P) := isProbabilityMeasure_mixtureMeasure hw hw1 P
  have : IsProbabilityMeasure (mixtureMeasure w Q) := isProbabilityMeasure_mixtureMeasure hw hw1 Q
  have hα : mixtureTypeIError w P Q r c ∈ Set.Icc 0 1 := by
    rw [mixtureTypeIError_def]
    constructor
    · refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) ?_
      rw [← testPower_lrThresholdTest_left (P i) (Q i) r hc]
      exact (isRandomizedTest_lrThresholdTest (P i) (Q i) r hc).testPower_nonneg (P i)
    · calc ∑ i : Fin k, w i * mixtureComponentTypeIError (P i) (Q i) r c
        _ ≤ ∑ i : Fin k, w i * 1 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
            rw [← testPower_lrThresholdTest_left (P i) (Q i) r hc]
            exact (isRandomizedTest_lrThresholdTest (P i) (Q i) r hc).testPower_le_one (P i)
        _ = 1 := by simp [hw1]
  refine (le_tradeOff_iff (mixtureMeasure w P) (mixtureMeasure w Q) hα).mpr fun ψ hψ hPψ ↦ ?_
  rw [testPower_mixtureMeasure hw P hψ, mixtureTypeIError_def] at hPψ
  have hcomp : ∀ i : Fin k,
      w i * tradeOff (P i) (Q i) (mixtureComponentTypeIError (P i) (Q i) r c) ≤
        w i * (1 - testPower ψ (Q i)) -
          w i * r * (mixtureComponentTypeIError (P i) (Q i) r c - testPower ψ (P i)) := fun i ↦ by
    have htr_i := tradeOff_eq_one_sub_testPower_lrThresholdTest (P i) (Q i) (hQP i) hr hc
    have hφ_i := isRandomizedTest_lrThresholdTest (P i) (Q i) r hc
    have hPφ_i := testPower_lrThresholdTest_left (P i) (Q i) r hc
    have hint1 : Integrable
        (fun x ↦ (lrThresholdTest (P i) (Q i) r c x - ψ x) * ((Q i).rnDeriv (P i) x).toReal)
        (P i) := by
      refine Integrable.mono' (g := fun x ↦ 2 * ((Q i).rnDeriv (P i) x).toReal)
        (((Q i).integrable_toReal_rnDeriv).const_mul 2) ?_ ?_
      · exact ((hφ_i.measurable.sub hψ.measurable).mul
          (measurable_rnDeriv_toReal (P i) (Q i))).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        have habs : |lrThresholdTest (P i) (Q i) r c x - ψ x| ≤ 2 := by
          rw [abs_le]; constructor <;>
            linarith [hφ_i.nonneg x, hφ_i.le_one x, hψ.nonneg x, hψ.le_one x]
        exact mul_le_mul_of_nonneg_right habs ENNReal.toReal_nonneg
    have hint2 : Integrable (fun x ↦ r * (lrThresholdTest (P i) (Q i) r c x - ψ x)) (P i) :=
      ((hφ_i.integrable (P i)).sub (hψ.integrable (P i))).const_mul r
    have hpt : ∀ x, r * (lrThresholdTest (P i) (Q i) r c x - ψ x) ≤
        (lrThresholdTest (P i) (Q i) r c x - ψ x) * ((Q i).rnDeriv (P i) x).toReal := fun x ↦ by
      dsimp only [lrThresholdTest]
      by_cases h1 : r < ((Q i).rnDeriv (P i) x).toReal
      · have h2 : x ∉ {x | ((Q i).rnDeriv (P i) x).toReal = r} := by simp [ne_of_gt h1]
        rw [Set.indicator_of_mem (show x ∈ {x | r < ((Q i).rnDeriv (P i) x).toReal} from h1),
          Set.indicator_of_notMem h2]
        simp only [Pi.one_apply, mul_zero, add_zero]
        nlinarith [hψ.le_one x]
      · by_cases h2 : ((Q i).rnDeriv (P i) x).toReal = r
        · rw [h2]; ring_nf; exact le_rfl
        · have hlt : ((Q i).rnDeriv (P i) x).toReal < r := lt_of_le_of_ne (not_lt.mp h1) h2
          rw [Set.indicator_of_notMem (show x ∉ {x | r < ((Q i).rnDeriv (P i) x).toReal} from h1),
            Set.indicator_of_notMem (show x ∉ {x | ((Q i).rnDeriv (P i) x).toReal = r} from h2)]
          simp only [mul_zero, add_zero]
          nlinarith [hψ.nonneg x]
    have hint_le := integral_mono hint2 hint1 hpt
    rw [integral_const_mul, integral_sub (hφ_i.integrable (P i)) (hψ.integrable (P i)),
      ← testPower_def, ← testPower_def, hPφ_i] at hint_le
    have hQ_eq : ∫ x, (lrThresholdTest (P i) (Q i) r c x - ψ x) *
        ((Q i).rnDeriv (P i) x).toReal ∂(P i) =
        testPower (lrThresholdTest (P i) (Q i) r c) (Q i) - testPower ψ (Q i) := by
      have hsub : (fun x ↦ (lrThresholdTest (P i) (Q i) r c x - ψ x) *
          ((Q i).rnDeriv (P i) x).toReal) =
          fun x ↦ lrThresholdTest (P i) (Q i) r c x * ((Q i).rnDeriv (P i) x).toReal -
            ψ x * ((Q i).rnDeriv (P i) x).toReal := by ext x; ring
      have hint_a :
          Integrable (fun x ↦ lrThresholdTest (P i) (Q i) r c x * ((Q i).rnDeriv (P i) x).toReal)
            (P i) :=
        ((Q i).integrable_toReal_rnDeriv).bdd_mul (hφ_i.measurable.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hφ_i.nonneg x)]; exact hφ_i.le_one x)
      have hint_b :
          Integrable (fun x ↦ ψ x * ((Q i).rnDeriv (P i) x).toReal) (P i) :=
        ((Q i).integrable_toReal_rnDeriv).bdd_mul (hψ.measurable.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hψ.nonneg x)]; exact hψ.le_one x)
      rw [hsub, integral_sub hint_a hint_b]
      have ha_eq : ∫ x, lrThresholdTest (P i) (Q i) r c x * ((Q i).rnDeriv (P i) x).toReal ∂(P i) =
          testPower (lrThresholdTest (P i) (Q i) r c) (Q i) := by
        simpa [smul_eq_mul, mul_comm, testPower_def] using
          integral_rnDeriv_smul (hQP i) (f := lrThresholdTest (P i) (Q i) r c)
      have hb_eq : ∫ x, ψ x * ((Q i).rnDeriv (P i) x).toReal ∂(P i) = testPower ψ (Q i) := by
        simpa [smul_eq_mul, mul_comm, testPower_def] using integral_rnDeriv_smul (hQP i) (f := ψ)
      rw [ha_eq, hb_eq]
    have h_inner : tradeOff (P i) (Q i) (mixtureComponentTypeIError (P i) (Q i) r c) ≤
        (1 - testPower ψ (Q i)) -
          r * (mixtureComponentTypeIError (P i) (Q i) r c - testPower ψ (P i)) := by
      rw [htr_i]; linarith
    calc w i * tradeOff (P i) (Q i) (mixtureComponentTypeIError (P i) (Q i) r c)
      _ ≤ w i * ((1 - testPower ψ (Q i)) -
            r * (mixtureComponentTypeIError (P i) (Q i) r c - testPower ψ (P i))) :=
          mul_le_mul_of_nonneg_left h_inner (hw i)
      _ = w i * (1 - testPower ψ (Q i)) -
            w i * r * (mixtureComponentTypeIError (P i) (Q i) r c - testPower ψ (P i)) := by ring
  have hsum :
      (∑ i : Fin k, w i * tradeOff (P i) (Q i) (mixtureComponentTypeIError (P i) (Q i) r c)) ≤
      ∑ i : Fin k, (w i * (1 - testPower ψ (Q i)) -
        w i * r * (mixtureComponentTypeIError (P i) (Q i) r c - testPower ψ (P i))) :=
    Finset.sum_le_sum fun i _ ↦ hcomp i
  have hsum_rhs : (∑ i : Fin k, (w i * (1 - testPower ψ (Q i)) -
      w i * r * (mixtureComponentTypeIError (P i) (Q i) r c - testPower ψ (P i)))) =
      (1 - testPower ψ (mixtureMeasure w Q)) -
        r * (∑ i : Fin k, w i * mixtureComponentTypeIError (P i) (Q i) r c -
          ∑ i : Fin k, w i * testPower ψ (P i)) := by
    simp only [Finset.sum_sub_distrib, testPower_mixtureMeasure hw Q hψ]
    have h1 : ∑ i : Fin k, w i * (1 - testPower ψ (Q i)) =
        1 - ∑ i : Fin k, w i * testPower ψ (Q i) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
    rw [h1]
    have h2 :
        ∑ i : Fin k, w i * r * (mixtureComponentTypeIError (P i) (Q i) r c - testPower ψ (P i)) =
        r * (∑ i : Fin k, w i * mixtureComponentTypeIError (P i) (Q i) r c -
          ∑ i : Fin k, w i * testPower ψ (P i)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h2]
  have hnonneg : 0 ≤ r * (∑ i : Fin k, w i * mixtureComponentTypeIError (P i) (Q i) r c -
      ∑ i : Fin k, w i * testPower ψ (P i)) := mul_nonneg hr (sub_nonneg.mpr hPψ)
  linarith

/-- **Tightness of the Mixture Trade-Off Bound (Identical Components)**: when all mixture
components equal $(P_0, Q_0)$, Eq. (4.1) holds with exact equality. -/
theorem mixture_tradeOff_eq_of_identical {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i : Fin k, w i = 1) (P₀ Q₀ : Measure X) (r c : ℝ) :
    tradeOff (mixtureMeasure w (fun _ ↦ P₀)) (mixtureMeasure w (fun _ ↦ Q₀))
        (mixtureTypeIError w (fun _ ↦ P₀) (fun _ ↦ Q₀) r c) =
      ∑ i : Fin k, w i * tradeOff P₀ Q₀ (mixtureComponentTypeIError P₀ Q₀ r c) := by
  have hmix : ∀ R : Measure X, mixtureMeasure w (fun _ : Fin k ↦ R) = R := fun R ↦ by
    ext s hs
    rw [mixtureMeasure_apply w (fun _ ↦ R) hs, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i), hw1, ENNReal.ofReal_one, one_mul]
  rw [hmix P₀, hmix Q₀, mixtureTypeIError_def, ← Finset.sum_mul, hw1, one_mul,
    ← Finset.sum_mul, hw1, one_mul]

/-- **Tightness of the Mixture Trade-Off Bound (Disjoint-Support / Shuffled Orbit Components)**:
when components $(P_i, Q_i)$ are supported on pairwise disjoint measurable sets $E_i$ (as in the
orbit decomposition of a shuffled mechanism), Eq. (4.1) holds with exact equality. -/
theorem mixture_tradeOff_eq_of_disjoint_support {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i : Fin k, w i = 1) (P Q : Fin k → Measure X)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (hQP : ∀ i, Q i ≪ P i) {E : Fin k → Set X} (hEm : ∀ i, MeasurableSet (E i))
    (hEdisj : Pairwise fun i j ↦ Disjoint (E i) (E j))
    (hEP : ∀ i, P i (E i)ᶜ = 0) (hEQ : ∀ i, Q i (E i)ᶜ = 0)
    {r c : ℝ} (hr : 0 ≤ r) (hc : c ∈ Set.Icc 0 1) :
    tradeOff (mixtureMeasure w P) (mixtureMeasure w Q) (mixtureTypeIError w P Q r c) =
      ∑ i : Fin k, w i * tradeOff (P i) (Q i) (mixtureComponentTypeIError (P i) (Q i) r c) := by
  have : IsProbabilityMeasure (mixtureMeasure w P) := isProbabilityMeasure_mixtureMeasure hw hw1 P
  have : IsProbabilityMeasure (mixtureMeasure w Q) := isProbabilityMeasure_mixtureMeasure hw hw1 Q
  refine le_antisymm ?_ (mixture_tradeOff_ge hw hw1 P Q hQP hr hc)
  let ψ : X → ℝ := fun x ↦ ∑ i : Fin k, (E i).indicator (lrThresholdTest (P i) (Q i) r c) x
  have hφ : ∀ i, IsRandomizedTest (lrThresholdTest (P i) (Q i) r c) := fun i ↦
    isRandomizedTest_lrThresholdTest (P i) (Q i) r hc
  have hψ : IsRandomizedTest ψ := by
    refine isRandomizedTest_iff.mpr ⟨?_, fun x ↦ ?_⟩
    · exact Finset.measurable_sum _ fun i _ ↦ (hφ i).measurable.indicator (hEm i)
    · dsimp only [ψ]
      refine ⟨Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun y _ ↦ (hφ i).nonneg y) x, ?_⟩
      by_cases hex : ∃ i, x ∈ E i
      · obtain ⟨i₀, hi₀⟩ := hex
        rw [Finset.sum_eq_single i₀]
        · rw [Set.indicator_of_mem hi₀]; exact (hφ i₀).le_one x
        · intro j _ hj
          have hnot : x ∉ E j := fun hmem ↦ Set.disjoint_left.mp (hEdisj hj) hmem hi₀
          rw [Set.indicator_of_notMem hnot]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      · push Not at hex
        simp [hex]
  have hae : ∀ (R : Fin k → Measure X) (hER : ∀ i, R i (E i)ᶜ = 0) (i : Fin k),
      ψ =ᵐ[R i] lrThresholdTest (P i) (Q i) r c := fun R hER i ↦ by
    filter_upwards [ae_iff.mpr (hER i)] with x hx
    dsimp only [ψ]
    rw [Finset.sum_eq_single i]
    · exact Set.indicator_of_mem hx _
    · intro j _ hj
      have hnot : x ∉ E j := fun hmem ↦ Set.disjoint_left.mp (hEdisj hj) hmem hx
      exact Set.indicator_of_notMem hnot _
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  have hPψ : testPower ψ (mixtureMeasure w P) = mixtureTypeIError w P Q r c := by
    rw [testPower_mixtureMeasure hw P hψ, mixtureTypeIError_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [testPower_def, integral_congr_ae (hae P hEP i), ← testPower_def,
      testPower_lrThresholdTest_left (P i) (Q i) r hc]
  have hQψ : testPower ψ (mixtureMeasure w Q) =
      ∑ i : Fin k, w i * testPower (lrThresholdTest (P i) (Q i) r c) (Q i) := by
    rw [testPower_mixtureMeasure hw Q hψ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [testPower_def, integral_congr_ae (hae Q hEQ i), ← testPower_def]
  calc tradeOff (mixtureMeasure w P) (mixtureMeasure w Q) (mixtureTypeIError w P Q r c)
    _ ≤ 1 - testPower ψ (mixtureMeasure w Q) :=
        tradeOff_le_one_sub_testPower (mixtureMeasure w P) (mixtureMeasure w Q) hψ hPψ.le
    _ = ∑ i : Fin k, w i * (1 - testPower (lrThresholdTest (P i) (Q i) r c) (Q i)) := by
        rw [hQψ]; simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
    _ = ∑ i : Fin k, w i * tradeOff (P i) (Q i) (mixtureComponentTypeIError (P i) (Q i) r c) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [tradeOff_eq_one_sub_testPower_lrThresholdTest (P i) (Q i) (hQP i) hr hc]

end MixtureTradeOff

/-! ### Section 4.4: U.S. Census Disclosure Avoidance System and Discrete Gaussian Composition -/

section USCensusDiscreteGaussian

/-- Exact probability mass function formula $p_{\mu, \sigma}(x) =
e^{-(x - \mu)^2 / (2 \sigma^2)} / \sum_{i \in \mathbb{Z}} e^{-(i - \mu)^2 / (2 \sigma^2)}$ for
`TauCeti.Probability.discreteGaussianMeasure` (Section 4.4). -/
theorem discreteGaussianMeasure_real_singleton_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℤ) :
    (discreteGaussianMeasure μ σ).real {x} =
      Real.exp (-((x : ℝ) - μ) ^ 2 / (2 * σ ^ 2)) /
        ∑' i : ℤ, Real.exp (-((i : ℝ) - μ) ^ 2 / (2 * σ ^ 2)) := by
  rw [discreteGaussianMeasure_real_singleton μ hσ x, discreteGaussianWeightReal_def,
    Real.gaussianLatticeSum_def]

private lemma gaussianLatticeSum_one_eq_zero (σ : ℝ) :
    Real.gaussianLatticeSum 1 σ = Real.gaussianLatticeSum 0 σ := by
  simpa using Real.gaussianLatticeSum_add_intCast (0 : ℝ) (1 : ℤ) σ

/-- Mutual absolute continuity of discrete Gaussian measures with the same scale $\sigma > 0$. -/
theorem absolutelyContinuous_discreteGaussianMeasure (μ₁ μ₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    discreteGaussianMeasure μ₁ σ ≪ discreteGaussianMeasure μ₂ σ := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
  have hemp : s = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hle : discreteGaussianMeasure μ₂ σ {x} ≤ discreteGaussianMeasure μ₂ σ s :=
      measure_mono (Set.singleton_subset_iff.mpr hx)
    rw [hs0, nonpos_iff_eq_zero] at hle
    exact (discreteGaussianMeasure_singleton_pos μ₂ hσ x).ne' hle
  rw [hemp, measure_empty]

/-- Exact Radon–Nikodym derivative of $\mathcal{N}_{\mathbb{Z}}(1, \sigma^2)$ with respect to
$\mathcal{N}_{\mathbb{Z}}(0, \sigma^2)$:
$$\frac{d\mathcal{N}_{\mathbb{Z}}(1, \sigma^2)}{d\mathcal{N}_{\mathbb{Z}}(0, \sigma^2)}(x) =
  \exp\!\left(\frac{2x - 1}{2\sigma^2}\right).$$ -/
theorem rnDeriv_discreteGaussianMeasure_one_zero {σ : ℝ} (hσ : 0 < σ) (x : ℤ) :
    ((discreteGaussianMeasure 1 σ).rnDeriv (discreteGaussianMeasure 0 σ) x).toReal =
      Real.exp ((2 * (x : ℝ) - 1) / (2 * σ ^ 2)) := by
  let P := discreteGaussianMeasure 0 σ
  let Q := discreteGaussianMeasure 1 σ
  have : IsProbabilityMeasure P := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  have : IsProbabilityMeasure Q := isProbabilityMeasure_discreteGaussianMeasure 1 hσ
  have hQP : Q ≪ P := absolutelyContinuous_discreteGaussianMeasure 1 0 hσ
  have hlint := Measure.setLIntegral_rnDeriv hQP {x}
  rw [Measure.restrict_singleton (μ := P) (a := x), lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul] at hlint
  have hint := congrArg ENNReal.toReal hlint
  rw [ENNReal.toReal_mul] at hint
  change P.real {x} * (Q.rnDeriv P x).toReal = Q.real {x} at hint
  rw [discreteGaussianMeasure_real_singleton 0 hσ x,
    discreteGaussianMeasure_real_singleton 1 hσ x] at hint
  have hw0_pos : 0 < discreteGaussianWeightReal 0 σ x :=
    discreteGaussianWeightReal_pos 0 hσ.ne' x
  have hratio : discreteGaussianWeightReal 1 σ x / discreteGaussianWeightReal 0 σ x =
      Real.exp ((2 * (x : ℝ) - 1) / (2 * σ ^ 2)) := by
    rw [discreteGaussianWeightReal_def 1 σ x, discreteGaussianWeightReal_def 0 σ x,
      gaussianLatticeSum_one_eq_zero σ]
    have hZ_ne : Real.gaussianLatticeSum 0 σ ≠ 0 :=
      (Real.gaussianLatticeSum_pos 0 hσ.ne').ne'
    rw [div_div_div_cancel_right₀ hZ_ne, ← Real.exp_sub]
    congr 1
    have hσ_ne : σ ≠ 0 := hσ.ne'
    field_simp [hσ_ne]
    ring
  calc ((Q.rnDeriv P x)).toReal
    _ = (discreteGaussianWeightReal 0 σ x * ((Q.rnDeriv P x)).toReal) /
          discreteGaussianWeightReal 0 σ x := by
        rw [mul_div_cancel_left₀ _ hw0_pos.ne']
    _ = discreteGaussianWeightReal 1 σ x / discreteGaussianWeightReal 0 σ x := by rw [hint]
    _ = Real.exp ((2 * (x : ℝ) - 1) / (2 * σ ^ 2)) := hratio

/-- Exact log-likelihood ratio between $\mathcal{N}_{\mathbb{Z}}(1, \sigma^2)$ and
$\mathcal{N}_{\mathbb{Z}}(0, \sigma^2)$:
$$\log \frac{d\mathcal{N}_{\mathbb{Z}}(1, \sigma^2)}{d\mathcal{N}_{\mathbb{Z}}(0, \sigma^2)}(x) =
  \frac{2x - 1}{2\sigma^2}.$$ -/
theorem llr_discreteGaussianMeasure_one_zero {σ : ℝ} (hσ : 0 < σ) (x : ℤ) :
    MeasureTheory.llr (discreteGaussianMeasure 1 σ) (discreteGaussianMeasure 0 σ) x =
      (2 * (x : ℝ) - 1) / (2 * σ ^ 2) := by
  rw [MeasureTheory.llr_def]
  dsimp only
  rw [rnDeriv_discreteGaussianMeasure_one_zero hσ x, Real.log_exp]

/-- Exact $m$-fold product trade-off identity for U.S. Census discrete Gaussian hypothesis testing
$H_0 : \bigotimes_{i=1}^m \mathcal{N}_{\mathbb{Z}}(0, \sigma_i^2)$ vs.
$H_1 : \bigotimes_{i=1}^m \mathcal{N}_{\mathbb{Z}}(1, \sigma_i^2)$ (Section 4.4). -/
theorem tradeOff_pi_discreteGaussianMeasure {m : ℕ} (σ : Fin m → ℝ) (hσ : ∀ i, 0 < σ i) :
    tradeOff (Measure.pi fun i : Fin m ↦ discreteGaussianMeasure 0 (σ i))
        (Measure.pi fun i : Fin m ↦ discreteGaussianMeasure 1 (σ i)) =
      tradeOffTensorFin fun i : Fin m ↦
        tradeOff (discreteGaussianMeasure 0 (σ i)) (discreteGaussianMeasure 1 (σ i)) := by
  have : ∀ i, IsProbabilityMeasure (discreteGaussianMeasure 0 (σ i)) :=
    fun i ↦ isProbabilityMeasure_discreteGaussianMeasure 0 (hσ i)
  have : ∀ i, IsProbabilityMeasure (discreteGaussianMeasure 1 (σ i)) :=
    fun i ↦ isProbabilityMeasure_discreteGaussianMeasure 1 (hσ i)
  exact tradeOff_pi_eq_tradeOffTensorFin
    (fun i ↦ discreteGaussianMeasure 0 (σ i)) (fun i ↦ discreteGaussianMeasure 1 (σ i))

/-- Joint log-likelihood ratio for the $m$-fold discrete Gaussian product distributions
$\bigotimes_{i=1}^m \mathcal{N}_{\mathbb{Z}}(0, \sigma_i^2)$ vs.
$\bigotimes_{i=1}^m \mathcal{N}_{\mathbb{Z}}(1, \sigma_i^2)$ at $x \in \mathbb{Z}^m$. -/
theorem llr_pi_discreteGaussianMeasure {m : ℕ} (σ : Fin m → ℝ) (hσ : ∀ i, 0 < σ i)
    (x : Fin m → ℤ) :
    (∑ i : Fin m, MeasureTheory.llr (discreteGaussianMeasure 1 (σ i))
      (discreteGaussianMeasure 0 (σ i)) (x i)) =
      ∑ i : Fin m, (2 * (x i : ℝ) - 1) / (2 * (σ i) ^ 2) := by
  refine Finset.sum_congr rfl fun i _ ↦ llr_discreteGaussianMeasure_one_zero (hσ i) (x i)

private lemma tradeOff_discreteGaussianMeasure_int_shift_one {σ : ℝ} (hσ : 0 < σ) (n : ℤ) :
    tradeOff (discreteGaussianMeasure (n : ℝ) σ)
        (discreteGaussianMeasure ((n + 1 : ℤ) : ℝ) σ) =
      tradeOff (discreteGaussianMeasure 0 σ) (discreteGaussianMeasure 1 σ) := by
  have h1 : discreteGaussianMeasure (n : ℝ) σ =
      (discreteGaussianMeasure 0 σ).map (MeasurableEquiv.addRight n) := by
    change _ = (discreteGaussianMeasure 0 σ).map (· + n)
    rw [map_add_const_discreteGaussianMeasure, zero_add]
  have h2 : discreteGaussianMeasure ((n + 1 : ℤ) : ℝ) σ =
      (discreteGaussianMeasure 1 σ).map (MeasurableEquiv.addRight n) := by
    change _ = (discreteGaussianMeasure 1 σ).map (· + n)
    rw [map_add_const_discreteGaussianMeasure]
    push_cast
    ring_nf
  have : IsProbabilityMeasure (discreteGaussianMeasure 0 σ) :=
    isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  have : IsProbabilityMeasure (discreteGaussianMeasure 1 σ) :=
    isProbabilityMeasure_discreteGaussianMeasure 1 hσ
  rw [h1, h2, tradeOff_map_measurableEquiv _ _ (MeasurableEquiv.addRight n)]

private lemma tradeOff_discreteGaussianMeasure_int_shift_neg_one {σ : ℝ} (hσ : 0 < σ) (n : ℤ) :
    tradeOff (discreteGaussianMeasure ((n + 1 : ℤ) : ℝ) σ)
        (discreteGaussianMeasure (n : ℝ) σ) =
      tradeOff (discreteGaussianMeasure 0 σ) (discreteGaussianMeasure 1 σ) := by
  have : IsProbabilityMeasure (discreteGaussianMeasure 0 σ) :=
    isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  have : IsProbabilityMeasure (discreteGaussianMeasure 1 σ) :=
    isProbabilityMeasure_discreteGaussianMeasure 1 hσ
  have : IsProbabilityMeasure (discreteGaussianMeasure (n : ℝ) σ) :=
    isProbabilityMeasure_discreteGaussianMeasure _ hσ
  have : IsProbabilityMeasure (discreteGaussianMeasure ((n + 1 : ℤ) : ℝ) σ) :=
    isProbabilityMeasure_discreteGaussianMeasure _ hσ
  have h1 : discreteGaussianMeasure 1 σ =
      ((discreteGaussianMeasure 0 σ).map (MeasurableEquiv.subRight (1 : ℤ))).map
        (MeasurableEquiv.neg ℤ) := by
    change _ = ((discreteGaussianMeasure 0 σ).map (· + (-1 : ℤ))).map Neg.neg
    rw [map_add_const_discreteGaussianMeasure, map_neg_discreteGaussianMeasure]
    push_cast
    ring_nf
  have h0 : discreteGaussianMeasure 0 σ =
      ((discreteGaussianMeasure 1 σ).map (MeasurableEquiv.subRight (1 : ℤ))).map
        (MeasurableEquiv.neg ℤ) := by
    change _ = ((discreteGaussianMeasure 1 σ).map (· + (-1 : ℤ))).map Neg.neg
    rw [map_add_const_discreteGaussianMeasure, map_neg_discreteGaussianMeasure]
    push_cast
    ring_nf
  have hsymm : tradeOff (discreteGaussianMeasure 1 σ) (discreteGaussianMeasure 0 σ) =
      tradeOff (discreteGaussianMeasure 0 σ) (discreteGaussianMeasure 1 σ) := by
    conv_lhs => arg 1; rw [h1]
    conv_lhs => arg 2; rw [h0]
    rw [tradeOff_map_measurableEquiv _ _ (MeasurableEquiv.neg ℤ),
      tradeOff_map_measurableEquiv _ _ (MeasurableEquiv.subRight (1 : ℤ))]
  rw [← tradeOffInv_tradeOff, tradeOff_discreteGaussianMeasure_int_shift_one hσ n,
    tradeOffInv_tradeOff, hsymm]

/-- **$m$-Query Discrete Gaussian Disclosure Avoidance System ($f$-DP)**: if each integer-valued
counting query $\overline{M}_i : S \to \mathbb{Z}$ ($i = 1, \dots, m$) has sensitivity at most $1$
under dataset adjacency `Adj`, then releasing
$M_i(S) = \overline{M}_i(S) + \mathcal{N}_{\mathbb{Z}}(0, \sigma_i^2)$ jointly across
$i = 1, \dots, m$ satisfies
$\bigotimes_{i=1}^m T(\mathcal{N}_{\mathbb{Z}}(0, \sigma_i^2),
\mathcal{N}_{\mathbb{Z}}(1, \sigma_i^2))$-differential privacy. -/
theorem isFDiffPrivate_discreteGaussianDAS {S : Type*} {Adj : S → S → Prop} {m : ℕ}
    (Mbar : S → Fin m → ℤ) (σ : Fin m → ℝ) (hσ : ∀ i, 0 < σ i)
    (hsens : ∀ {s s' : S}, Adj s s' → ∀ i : Fin m, |Mbar s i - Mbar s' i| ≤ 1) :
    IsFDiffPrivate Adj
      (fun s ↦ Measure.pi fun i : Fin m ↦ discreteGaussianMeasure (Mbar s i : ℝ) (σ i))
      (tradeOffTensorFin fun i : Fin m ↦
        tradeOff (discreteGaussianMeasure 0 (σ i)) (discreteGaussianMeasure 1 (σ i))) := by
  have : ∀ (s : S) (i : Fin m),
      IsProbabilityMeasure (discreteGaussianMeasure (Mbar s i : ℝ) (σ i)) :=
    fun s i ↦ isProbabilityMeasure_discreteGaussianMeasure _ (hσ i)
  have : ∀ i : Fin m, IsProbabilityMeasure (discreteGaussianMeasure 0 (σ i)) :=
    fun i ↦ isProbabilityMeasure_discreteGaussianMeasure 0 (hσ i)
  have : ∀ i : Fin m, IsProbabilityMeasure (discreteGaussianMeasure 1 (σ i)) :=
    fun i ↦ isProbabilityMeasure_discreteGaussianMeasure 1 (hσ i)
  refine isFDiffPrivate_iff.mpr fun s s' hadj α ↦ ?_
  rw [tradeOff_pi_eq_tradeOffTensorFin]
  refine tradeOffTensorFin_mono
    (fun i ↦ isTradeOffFun_tradeOff _ _) (fun i ↦ isTradeOffFun_tradeOff _ _) (fun i β ↦ ?_) α
  have hle := abs_le.mp (hsens hadj i)
  have hcases : Mbar s i = Mbar s' i ∨ Mbar s i = Mbar s' i + 1 ∨ Mbar s' i = Mbar s i + 1 := by
    omega
  rcases hcases with heq | hpos | hneg
  · rw [heq, tradeOff_self]
    by_cases hβ : β ∈ Set.Icc 0 1
    · rw [unitClamp_of_mem_Icc hβ]
      exact (isTradeOffFun_tradeOff _ _).le_one_sub hβ
    · rw [← (isTradeOffFun_tradeOff _ _).apply_unitClamp]
      exact (isTradeOffFun_tradeOff _ _).le_one_sub (unitClamp_mem_Icc β)
  · rw [hpos, tradeOff_discreteGaussianMeasure_int_shift_neg_one (hσ i) (Mbar s' i)]
  · rw [hneg, tradeOff_discreteGaussianMeasure_int_shift_one (hσ i) (Mbar s i)]

/-- Number of counting queries ($8$ geographic levels $\times$ $9$ queries per level $= 72$) in the
2020 U.S. Census Disclosure Avoidance System privacy allocation file (Section 4.4). -/
def usCensusQueryCount : ℕ := 8 * 9

/-- Specialization of `isFDiffPrivate_discreteGaussianDAS` to the $m = 72$ counting queries of the
2020 U.S. Census Disclosure Avoidance System (Section 4.4). -/
theorem isFDiffPrivate_usCensusDAS_72 {S : Type*} {Adj : S → S → Prop}
    (Mbar : S → Fin usCensusQueryCount → ℤ) (σ : Fin usCensusQueryCount → ℝ)
    (hσ : ∀ i, 0 < σ i)
    (hsens : ∀ {s s' : S}, Adj s s' → ∀ i : Fin usCensusQueryCount, |Mbar s i - Mbar s' i| ≤ 1) :
    IsFDiffPrivate Adj
      (fun s ↦ Measure.pi fun i : Fin usCensusQueryCount ↦
        discreteGaussianMeasure (Mbar s i : ℝ) (σ i))
      (tradeOffTensorFin fun i : Fin usCensusQueryCount ↦
        tradeOff (discreteGaussianMeasure 0 (σ i)) (discreteGaussianMeasure 1 (σ i))) :=
  isFDiffPrivate_discreteGaussianDAS Mbar σ hσ hsens

/-- **Homogeneous-Variance Sufficient Statistic (Section 4.4)**: when $\sigma_i \equiv \sigma > 0$,
the joint discrete Gaussian log-likelihood ratio factors through the integer sum
$\sum_{i=1}^m x_i \in \mathbb{Z}$. -/
theorem llr_pi_discreteGaussianMeasure_homogeneous {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x : Fin m → ℤ) :
    (∑ i : Fin m, MeasureTheory.llr (discreteGaussianMeasure 1 σ)
      (discreteGaussianMeasure 0 σ) (x i)) =
      (2 * ((∑ i : Fin m, x i : ℤ) : ℝ) - (m : ℝ)) / (2 * σ ^ 2) := by
  rw [llr_pi_discreteGaussianMeasure (fun _ ↦ σ) (fun _ ↦ hσ) x]
  simp only [Int.cast_sum, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **Heterogeneous-Variance Grid Separation (Section 4.4)**: for $m = 2$ with heterogeneous
scales $\sigma_1 = 1$ and $\sigma_2 = \sqrt{2}$, the joint discrete Gaussian log-likelihood ratio
takes values outside $\mathbb{Z} \cdot (1 / (2 \sigma_1^2))$, showing that the sufficient
statistic is supported on a non-uniform grid rather than a single integer lattice. -/
theorem exists_heterogeneous_discreteGaussian_llr_not_int_multiple :
    let σ : Fin 2 → ℝ := ![1, √2]
    (∀ i, 0 < σ i) ∧
      ∀ k : ℤ,
        (∑ i : Fin 2, MeasureTheory.llr (discreteGaussianMeasure 1 (σ i))
          (discreteGaussianMeasure 0 (σ i)) (![0, 1] i)) ≠
          (k : ℝ) * (1 / (2 * (σ 0) ^ 2)) := by
  dsimp only
  have hσ : ∀ i : Fin 2, 0 < (![1, √2] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i
    · exact zero_lt_one
    · exact Real.sqrt_pos.mpr zero_lt_two
  refine ⟨hσ, fun k hk ↦ ?_⟩
  rw [llr_pi_discreteGaussianMeasure _ hσ] at hk
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero,
    Int.cast_one, one_pow, mul_one, Real.sq_sqrt zero_le_two] at hk
  have hk' : (k : ℝ) = -(1 / 2 : ℝ) := by linarith
  have hlt : (-1 : ℤ) < k := by
    exact_mod_cast (show ((-1 : ℤ) : ℝ) < (k : ℝ) by rw [hk']; norm_num)
  have hgt : k < (0 : ℤ) := by
    exact_mod_cast (show (k : ℝ) < ((0 : ℤ) : ℝ) by rw [hk']; norm_num)
  omega

end USCensusDiscreteGaussian

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- **Joint Intended-Domain Non-Vacuity Witness**: simultaneously instantiates $f$-differential
privacy (`IsFDiffPrivate`), $\mu$-Gaussian differential privacy (`IsGaussianDiffPrivate`),
canonical noise (`IsCanonicalNoise`), $m$-fold composition (`tradeOffTensorFin`), and the
$72$-query discrete Gaussian U.S. Census DAS (`isFDiffPrivate_usCensusDAS_72`) on concrete
non-degenerate distributions. -/
theorem joint_f_dp_intended_domain_witness :
    IsCanonicalNoise (gaussianReal 0 1) (gaussianTradeOff 1) ∧
    IsGaussianDiffPrivate (fun a b : ℝ ↦ |a - b| ≤ 1)
      (fun a : ℝ ↦ gaussianReal a 1) 1 ∧
    IsFDiffPrivate (fun a b : ℝ ↦ |a - b| ≤ 1)
      (fun a : ℝ ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal a 1)
      (gaussianTradeOff √2) ∧
    (0 < tradeOff (gaussianReal 0 1) (gaussianReal 1 1) (1 / 2) ∧
      tradeOff (gaussianReal 0 1) (gaussianReal 1 1) (1 / 2) < 1 / 2) ∧
    IsFDiffPrivate (fun a b : ℤ ↦ |a - b| ≤ 1)
      (fun a : ℤ ↦ Measure.pi fun _ : Fin usCensusQueryCount ↦
        discreteGaussianMeasure (a : ℝ) 1)
      (tradeOffTensorFin fun _ : Fin usCensusQueryCount ↦
        tradeOff (discreteGaussianMeasure 0 1) (discreteGaussianMeasure 1 1)) := by
  have hbase_g : IsGaussianDiffPrivate (fun a b : ℝ ↦ |a - b| ≤ 1)
      (fun a : ℝ ↦ gaussianReal a 1) 1 := by
    have h0 := isGaussianDiffPrivate_scalar_add_gaussianReal
      (Adj := fun a b : ℝ ↦ |a - b| ≤ 1) (Mbar := id) (Δ := 1) (σ := 1)
      zero_le_one zero_lt_one (fun _ _ h ↦ h)
    convert h0 using 2
    · congr 1; ext; norm_num; rfl
    · norm_num
  refine ⟨isCanonicalNoise_gaussianReal_zero_one, hbase_g, ?_, ?_, ?_⟩
  · have h1 : IsFDiffPrivate (fun a b : ℝ ↦ |a - b| ≤ 1)
        (fun a : ℝ ↦ gaussianReal a 1) (gaussianTradeOff 1) := by
      rwa [isGaussianDiffPrivate_def] at hbase_g
    have hpi := IsFDiffPrivate.pi
      (fun _ : Fin 2 ↦ isTradeOffFun_gaussianTradeOff 1) (fun _ : Fin 2 ↦ h1)
    have hcomp := tradeOffTensorFin_gaussianTradeOff (fun _ : Fin 2 ↦ (1 : ℝ))
    simp only [Fin.sum_univ_two, one_pow, one_add_one_eq_two] at hcomp
    rwa [hcomp] at hpi
  · rw [← gaussianTradeOff_def 1,
      gaussianTradeOff_apply_of_mem_Ioo zero_le_one ⟨by norm_num, by norm_num⟩]
    have hq : (gaussianReal 0 1).quantile (1 - 1 / 2) = 0 := by
      rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num,
        quantile_gaussianReal_zero_one ⟨by norm_num, by norm_num⟩]
      simp
    rw [hq, zero_sub]
    refine ⟨cdf_gaussianReal_pos 0 one_ne_zero (-1), ?_⟩
    rw [← cdf_gaussianReal_self 0 one_ne_zero]
    exact (strictMono_cdf_gaussianReal 0 one_ne_zero) (by norm_num)
  · exact isFDiffPrivate_usCensusDAS_72 (fun a _ ↦ a) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      (fun h _ ↦ h)

end NonVacuity

end

end Papers.arxiv_2409_09558
