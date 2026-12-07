module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshman Mahto, "Introduction to
   probability and statistics: a computational framework of randomness", arXiv:2401.08622 (v2),
   https://arxiv.org/abs/2401.08622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Sample Statistics and Concentration Inequalities

Formalization of sample statistics, estimation examples, and non-asymptotic concentration
inequalities (Markov, Chebyshev, Chernoff, and Chernoff--Hoeffding bounds and confidence
intervals) under standard Lean axioms, including counterexamples and sharp repairs for source
discrepancies in the `X_i^2` variance formula, binomial symmetry step, and variance-only Chernoff.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2401_08622

private lemma measureReal_lt_le_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (f : Ω → ℝ) (ε : ℝ) : P.real {ω | ε < f ω} ≤ P.real {ω | ε ≤ f ω} :=
  measureReal_mono fun ω h ↦ Set.mem_ofPred_eq.mpr (Set.mem_ofPred_eq.mp h).le

private lemma measureReal_mem_Icc_of_abs_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℝ} (hM : AEMeasurable M P) {μ r δ : ℝ}
    (htail : P.real {ω | r < |M ω - μ|} ≤ δ) :
    1 - δ ≤ P.real {ω | M ω ∈ Set.Icc (μ - r) (μ + r)} := by
  have hcompl : {ω | M ω ∈ Set.Icc (μ - r) (μ + r)} = {ω | r < |M ω - μ|}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_compl_iff, not_lt, abs_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hnull : NullMeasurableSet {ω | r < |M ω - μ|} P :=
    (continuous_abs.measurable.comp_aemeasurable (hM.sub_const μ)).nullMeasurable measurableSet_Ioi
  rw [hcompl, measureReal_compl₀ hnull]; simp only [measureReal_def, measure_univ,
    ENNReal.toReal_one] at *; linarith

private lemma hasLaw_binomial_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {n : ℕ} {p : I} (hX : HasLaw X Bin(ℝ, n, p) P) : ∀ᵐ ω ∂P, 0 ≤ X ω := by
  have h1 : ∀ᵐ x ∂Bin(ℝ, n, p), x ∈ Set.Ici (0 : ℝ) :=
    (ae_map_iff Measurable.of_discrete.aemeasurable measurableSet_Ici).mpr
      (ae_of_all _ fun k ↦ Nat.cast_nonneg k)
  rw [← hX.map_eq] at h1; exact (ae_map_iff hX.aemeasurable measurableSet_Ici).mp h1

/-! ### 1. Sample Statistics -/
section SampleStatistics
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]

/-- Estimation bias $\mathbb{E}[T] - \theta$ of an estimator $T$ for a parameter $\theta$. -/
noncomputable def sampleEstimatorBias (T : Ω → ℝ) (P : Measure Ω) (θ : ℝ) : ℝ :=
  (∫ ω, T ω ∂P) - θ
/-- Definitional unfolding of `sampleEstimatorBias`. -/
theorem sampleEstimatorBias_def : (sampleEstimatorBias : (Ω → ℝ) → Measure Ω → ℝ → ℝ) =
    fun T P θ ↦ (∫ ω, T ω ∂P) - θ := by rfl
/-- Pointwise evaluation of `sampleEstimatorBias`. -/
@[simp] theorem sampleEstimatorBias_apply (T : Ω → ℝ) (P : Measure Ω) (θ : ℝ) :
    sampleEstimatorBias T P θ = (∫ ω, T ω ∂P) - θ := by rfl

/-- The sample mean of integrable random variables is integrable. -/
theorem integrable_sampleMean {X : ι → Ω → ℝ} (hX : ∀ i, Integrable (X i) P) :
    Integrable (fun ω ↦ sampleMean (fun i ↦ X i ω)) P := by
  simp_rw [sampleMean_apply]; exact (integrable_finsetSum Finset.univ fun i _ ↦ hX i).div_const _
/-- Expectation of the sample mean equals the average of component expectations. -/
theorem integral_sampleMean_eq {X : ι → Ω → ℝ} (hX : ∀ i, Integrable (X i) P) :
    ∫ ω, sampleMean (fun i ↦ X i ω) ∂P = (∑ i : ι, ∫ ω, X i ω ∂P) / (Fintype.card ι : ℝ) := by
  simp_rw [sampleMean_apply]; rw [integral_div, integral_finsetSum Finset.univ fun i _ ↦ hX i]
/-- For identically distributed integrable variables, the sample mean has the common mean. -/
theorem integral_sampleMean_of_identDistrib [Nonempty ι] {X : ι → Ω → ℝ} (i₀ : ι)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hX : Integrable (X i₀) P) :
    ∫ ω, sampleMean (fun i ↦ X i ω) ∂P = ∫ ω, X i₀ ω ∂P := by
  rw [integral_sampleMean_eq fun i ↦ (h_ident i).symm.integrable_snd hX]
  simp_rw [fun i ↦ (h_ident i).integral_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [(Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card ι : ℝ) ≠ 0)]
/-- The sample mean of identically distributed integrable variables has zero bias. -/
theorem sampleMean_bias_eq_zero [Nonempty ι] {X : ι → Ω → ℝ} (i₀ : ι)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hX : Integrable (X i₀) P) :
    sampleEstimatorBias (fun ω ↦ sampleMean (fun i ↦ X i ω)) P (∫ ω, X i₀ ω ∂P) = 0 := by
  rw [sampleEstimatorBias_apply, integral_sampleMean_of_identDistrib i₀ h_ident hX, sub_self]
/-- The sample mean of $L^2$ random variables belongs to $L^2$. -/
theorem memLp_sampleMean_two {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) :
    MemLp (fun ω ↦ sampleMean (fun i ↦ X i ω)) 2 P := by
  simp_rw [sampleMean_apply, div_eq_inv_mul]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hX i).const_mul _
/-- Variance of a finite sum of independent $L^2$ random variables equals the sum of variances. -/
theorem variance_sum_of_iIndepFun {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, MemLp (X i) 2 P) : Var[fun ω ↦ ∑ i : ι, X i ω; P] = ∑ i : ι, Var[X i; P] := by
  rw [show (fun ω ↦ ∑ i : ι, X i ω) = ∑ i ∈ Finset.univ, X i by funext ω; simp]
  exact IndepFun.variance_sum (fun i _ ↦ hX i) fun i _ j _ hij ↦ h_indep.indepFun hij
/-- For i.i.d. $L^2$ random variables, $\mathrm{Var}(\bar{X}) = \sigma^2 / |\iota|$. -/
theorem variance_sampleMean_eq_div [Nonempty ι] {X : ι → Ω → ℝ} (i₀ : ι)
    (h_indep : iIndepFun X P) (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P)
    (hL2 : MemLp (X i₀) 2 P) :
    Var[fun ω ↦ sampleMean (fun i ↦ X i ω); P] = Var[X i₀; P] / (Fintype.card ι : ℝ) := by
  rw [show (fun ω ↦ sampleMean (fun i ↦ X i ω)) = fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, X i ω
      by funext ω; simp [sampleMean_apply, div_eq_inv_mul],
    variance_const_mul, variance_sum_of_iIndepFun h_indep fun i ↦ (h_ident i).symm.memLp_snd hL2]
  simp_rw [fun i ↦ (h_ident i).variance_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [(Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card ι : ℝ) ≠ 0)]
/-- Centered sum-of-squares expansion $\sum (x_i - \bar{x})^2 = \sum x_i^2 - |\iota| \bar{x}^2$. -/
theorem sum_sq_sub_sampleMean (x : ι → ℝ) : ∑ i : ι, (x i - sampleMean x) ^ 2 =
    (∑ i : ι, x i ^ 2) - (Fintype.card ι : ℝ) * sampleMean x ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hsum : ∑ i : ι, x i = (Fintype.card ι : ℝ) * sampleMean x := by
      rw [sampleMean_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum]; ring
/-- Computational formula for `unbiasedSampleVariance` via sum of squares. -/
theorem unbiasedSampleVariance_eq_sub_sq (x : ι → ℝ) :
    unbiasedSampleVariance x = ((∑ i : ι, x i ^ 2) - (Fintype.card ι : ℝ) * sampleMean x ^ 2) /
      ((Fintype.card ι : ℝ) - 1) := by rw [unbiasedSampleVariance_def, sum_sq_sub_sampleMean]
/-- Population-normalized `sampleVariance` equals $\overline{x^2} - \bar{x}^2$. -/
theorem sampleVariance_eq_sampleMean_sq_sub (x : ι → ℝ) :
    sampleVariance x = sampleMean (fun i ↦ x i ^ 2) - sampleMean x ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · rw [sampleVariance_def, sampleCentralMoment_def, sum_sq_sub_sampleMean]
    simp_rw [sampleMean_apply]; field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
/-- Computational formula for `sampleVariance` via sum of squares. -/
theorem sampleVariance_eq_sub_sq (x : ι → ℝ) : sampleVariance x =
    ((∑ i : ι, x i ^ 2) - (Fintype.card ι : ℝ) * sampleMean x ^ 2) / (Fintype.card ι : ℝ) := by
  rw [sampleVariance_def, sampleCentralMoment_def, sum_sq_sub_sampleMean]
/-- For $|\iota| \ge 2$ and i.i.d. $L^2$ samples, `unbiasedSampleVariance` has zero bias. -/
theorem unbiasedSampleVariance_bias_eq_zero [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (h_indep : iIndepFun X P)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL2 : MemLp (X i₀) 2 P) :
    sampleEstimatorBias (fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω)) P Var[X i₀; P] = 0 := by
  rw [sampleEstimatorBias_apply, integral_unbiasedSampleVariance_eq_variance hcard i₀ h_indep
    h_ident hL2, sub_self]

/-- Counterexample refuting the erroneous `X_i^2 - X̄` sample variance formula on `![2, 2]`. -/
theorem sampleVariance_sq_formula_counterexample :
    let x : Fin 2 → ℝ := ![2, 2]
    sampleMean x = 2 ∧
      (∑ i : Fin 2, (x i ^ 2 - sampleMean x) ^ 2) / (Fintype.card (Fin 2) : ℝ) = 4 ∧
      (∑ i : Fin 2, (x i ^ 2 - sampleMean x) ^ 2) / ((Fintype.card (Fin 2) : ℝ) - 1) = 8 ∧
      sampleVariance x = 0 ∧ unbiasedSampleVariance x = 0 := by
  dsimp only; refine ⟨by simp [sampleMean_apply, Fin.sum_univ_two], ?_, ?_,
    by simp [sampleVariance_def, sampleCentralMoment_def, sampleMean_apply, Fin.sum_univ_two],
    by simp [unbiasedSampleVariance_def, sampleMean_apply, Fin.sum_univ_two]⟩ <;>
    simp [Fin.sum_univ_two, sampleMean_apply] <;> norm_num

/-- Cauchy--Schwarz / Jensen moment inequality: $(\mathbb{E}[f])^2 \le \mathbb{E}[f^2]$. -/
theorem sq_integral_le_integral_sq [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Integrable f P) (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  have hvar := variance_nonneg f P
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hf2)] at hvar
  exact sub_nonneg.mp hvar
/-- The unbiased sample standard deviation of $L^2$ random variables is in $L^2$. -/
theorem memLp_unbiasedSampleStdDev {X : ι → Ω → ℝ} (hcard : 2 ≤ Fintype.card ι)
    (hX : ∀ i, MemLp (X i) 2 P) : MemLp (fun ω ↦ unbiasedSampleStdDev (fun i ↦ X i ω)) 2 P := by
  have hae : AEStronglyMeasurable (fun ω ↦ unbiasedSampleStdDev (fun i ↦ X i ω)) P :=
    (measurable_unbiasedSampleStdDev.comp_aemeasurable (aemeasurable_pi_iff.mpr fun i ↦
      (hX i).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hae]
  simp_rw [unbiasedSampleStdDev_sq, unbiasedSampleVariance_eq_sum_pairs hcard]
  exact (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ((hX i).sub (hX j)).integrable_sq).div_const _
/-- Variance identity for the unbiased sample standard deviation. -/
theorem variance_unbiasedSampleStdDev_eq [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (h_indep : iIndepFun X P)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL2 : MemLp (X i₀) 2 P) :
    Var[fun ω ↦ unbiasedSampleStdDev (fun i ↦ X i ω); P] =
      Var[X i₀; P] - (∫ ω, unbiasedSampleStdDev (fun i ↦ X i ω) ∂P) ^ 2 := by
  rw [variance_eq_sub (memLp_unbiasedSampleStdDev hcard fun i ↦ (h_ident i).symm.memLp_snd hL2)]
  have hsq : ∫ ω, (fun ω ↦ unbiasedSampleStdDev (fun i ↦ X i ω)) ω ^ 2 ∂P = Var[X i₀; P] := by
    simp_rw [unbiasedSampleStdDev_sq]
    exact integral_unbiasedSampleVariance_eq_variance hcard i₀ h_indep h_ident hL2
  simpa only [Pi.pow_apply] using
    congrArg (· - (∫ ω, unbiasedSampleStdDev (fun i ↦ X i ω) ∂P) ^ 2) hsq
/-- Non-strict downward bias of the sample standard deviation: $\mathbb{E}[S] \le \sigma$. -/
theorem integral_unbiasedSampleStdDev_le_sqrt_variance [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (h_indep : iIndepFun X P)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL2 : MemLp (X i₀) 2 P) :
    ∫ ω, unbiasedSampleStdDev (fun i ↦ X i ω) ∂P ≤ √(Var[X i₀; P]) := by
  have hS := memLp_unbiasedSampleStdDev hcard fun i ↦ (h_ident i).symm.memLp_snd hL2
  have hcs := sq_integral_le_integral_sq (hS.integrable one_le_two) hS.integrable_sq
  simp_rw [unbiasedSampleStdDev_sq,
    integral_unbiasedSampleVariance_eq_variance hcard i₀ h_indep h_ident hL2] at hcs
  exact Real.le_sqrt_of_sq_le hcs
/-- Strict Jensen inequality: $0 < \mathrm{Var}(S) \implies \mathbb{E}[S] < \sigma$. -/
theorem integral_unbiasedSampleStdDev_lt_sqrt_variance [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (h_indep : iIndepFun X P)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL2 : MemLp (X i₀) 2 P)
    (hvar : 0 < Var[fun ω ↦ unbiasedSampleStdDev (fun i ↦ X i ω); P]) :
    ∫ ω, unbiasedSampleStdDev (fun i ↦ X i ω) ∂P < √(Var[X i₀; P]) ∧
      sampleEstimatorBias (fun ω ↦ unbiasedSampleStdDev (fun i ↦ X i ω)) P
        √(Var[X i₀; P]) < 0 := by
  have heq := variance_unbiasedSampleStdDev_eq hcard i₀ h_indep h_ident hL2
  have hE := Real.lt_sqrt_of_sq_lt
    (by linarith : (∫ ω, unbiasedSampleStdDev (fun i ↦ X i ω) ∂P) ^ 2 < Var[X i₀; P])
  exact ⟨hE, by rw [sampleEstimatorBias_apply]; linarith⟩

/-- MA201 course marks example: the sample mean of five component marks is unbiased. -/
theorem ma201_course_marks_sampleMean_unbiased {X : Fin 5 → Ω → ℝ}
    (h_ident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : Integrable (X 0) P) :
    sampleEstimatorBias (fun ω ↦ sampleMean (fun i ↦ X i ω)) P (∫ ω, X 0 ω ∂P) = 0 :=
  sampleMean_bias_eq_zero 0 h_ident hX

/-- Factory task times example: sample mean $58/3$, variance $26/3$, and std dev $\sqrt{26/3}$. -/
theorem factory_task_times_example :
    let t : Fin 6 → ℝ := ![18, 21, 17, 16, 24, 20]
    sampleMean t = 58 / 3 ∧ unbiasedSampleVariance t = 26 / 3 ∧
      unbiasedSampleStdDev t = √(26 / 3) ∧ (19.33 : ℝ) < sampleMean t ∧ sampleMean t < 19.34 ∧
      (8.66 : ℝ) < unbiasedSampleVariance t ∧ unbiasedSampleVariance t < 8.67 ∧
      (2.94 : ℝ) < unbiasedSampleStdDev t ∧ unbiasedSampleStdDev t < 2.95 := by
  dsimp only
  have hm : sampleMean (![18, 21, 17, 16, 24, 20] : Fin 6 → ℝ) = 58 / 3 := by
    simp [sampleMean_apply, Fin.sum_univ_six]; norm_num
  have hv : unbiasedSampleVariance (![18, 21, 17, 16, 24, 20] : Fin 6 → ℝ) = 26 / 3 := by
    rw [unbiasedSampleVariance_def, hm]; simp [Fin.sum_univ_six]; norm_num
  have hs : unbiasedSampleStdDev (![18, 21, 17, 16, 24, 20] : Fin 6 → ℝ) = √(26 / 3) := by
    rw [unbiasedSampleStdDev_def, hv]
  refine ⟨hm, hv, hs, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    [(Real.lt_sqrt (by norm_num)).mpr (by norm_num : (2.94 : ℝ) ^ 2 < 26 / 3),
     (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (26 / 3 : ℝ) < 2.95 ^ 2)]
end SampleStatistics

/-! ### 2. Markov and Chebyshev Inequalities -/
section MarkovAndChebyshev

/-- Unit moments and tail comparison at $3$ for $\mathcal{N}(0, 1)$ and Laplace. -/
theorem gaussian_laplace_unit_moments_and_tail_comparison :
    let b : ℝ := 1 / √2
    (∫ x, x ∂gaussianReal 0 1 = 0 ∧ Var[id; gaussianReal 0 1] = 1) ∧
      (∫ y, y ∂TauCeti.Probability.laplaceMeasure 0 b = 0 ∧
        Var[id; TauCeti.Probability.laplaceMeasure 0 b] = 1) ∧
      (gaussianReal 0 1).real {x : ℝ | 3 < |x|} = 2 * gaussianQ 3 ∧
      (TauCeti.Probability.laplaceMeasure 0 b).real {y : ℝ | 3 < |y|} = Real.exp (-3 * √2) ∧
      (gaussianReal 0 1).real {x : ℝ | 3 < |x|} <
        (TauCeti.Probability.laplaceMeasure 0 b).real {y : ℝ | 3 < |y|} ∧
      (TauCeti.Probability.laplaceMeasure 0 b).real {y : ℝ | 3 < |y|} < 1 / 9 := by
  dsimp only; have hb : (0 : ℝ) < 1 / √2 := by positivity
  set L := TauCeti.Probability.laplaceMeasure 0 (1 / √2)
  have hl_var : Var[id; L] = 1 := by
    rw [TauCeti.Probability.variance_id_laplaceMeasure hb 0]; norm_num [div_pow]
  have hset : {x : ℝ | (3 : ℝ) < |x|} = Ioi 3 ∪ Iio (-3) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    exact ⟨fun h ↦ h.imp id (fun h' ↦ by linarith), fun h ↦ h.imp id (fun h' ↦ by linarith)⟩
  have hdisj : Disjoint (Ioi (3 : ℝ)) (Iio (-3)) :=
    Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ by linarith [hx1.out, hx2.out]
  have hg_tail : (gaussianReal 0 1).real {x : ℝ | 3 < |x|} = 2 * gaussianQ 3 := by
    rw [hset, measureReal_union hdisj measurableSet_Iio, ← gaussianQ_eq_measureReal_Ioi 3]
    have hneg : (gaussianReal 0 1).real (Iio (-3)) = gaussianQ 3 := by
      conv_lhs => rw [← show (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 by
        simpa using gaussianReal_map_neg (μ := 0) (v := 1),
        map_measureReal_apply measurable_neg measurableSet_Iio]
      rw [show (fun x : ℝ ↦ -x) ⁻¹' Iio (-3) = Ioi 3 by ext x; simp, ← gaussianQ_eq_measureReal_Ioi]
    rw [hneg]; ring
  have hl_tail : L.real {y : ℝ | 3 < |y|} = Real.exp (-3 * √2) := by
    have : IsProbabilityMeasure L := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
    rw [hset, measureReal_union hdisj measurableSet_Iio]
    have hpos : L.real (Ioi 3) = Real.exp (-3 * √2) / 2 := by
      rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb (by norm_num)]
      ring_nf; rw [inv_inv]
    have hu := measureReal_union (μ := L) (by simp [Set.disjoint_singleton_right] :
      Disjoint (Iio (-3 : ℝ)) {(-3 : ℝ)}) (measurableSet_singleton (-3))
    rw [show Iio (-3 : ℝ) ∪ {(-3 : ℝ)} = Iic (-3) by ext y; simp [le_iff_lt_or_eq],
      measureReal_def (s := {(-3 : ℝ)}), show L {(-3 : ℝ)} = 0 by
        rw [show L = TauCeti.Probability.laplaceMeasure 0 (1 / √2) from rfl,
          TauCeti.Probability.laplaceMeasure_eq_withDensity,
          withDensity_apply _ (measurableSet_singleton (-3)),
          Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure],
      ENNReal.toReal_zero, add_zero] at hu
    rw [← hu, TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hb (by norm_num), hpos]
    ring_nf; rw [inv_inv]; ring
  have hg_lt_hl : 2 * gaussianQ 3 < Real.exp (-3 * √2) := by
    have hq := gaussianQ_lt_half_mul_exp_neg_sq_div_two (x := 3) (by norm_num)
    have hsq : √2 < (3 / 2 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith [Real.exp_lt_exp.mpr (by linarith : -(3 : ℝ) ^ 2 / 2 < -3 * √2)]
  have hl_lt : Real.exp (-3 * √2) < 1 / 9 := by
    have hlo : (7 / 5 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hpoly : (9 : ℝ) < Real.exp (21 / 5) := by
      have h := Real.sum_le_exp_of_nonneg (x := (21 / 5 : ℝ)) (by norm_num) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have hexp := Real.exp_lt_exp.mpr (by linarith : -3 * √2 < -(21 / 5 : ℝ))
    rw [Real.exp_neg, inv_eq_one_div] at hexp
    exact hexp.trans (one_div_lt_one_div_of_lt (by positivity) hpoly)
  exact ⟨⟨integral_id_gaussianReal, by simp [variance_id_gaussianReal]⟩,
    ⟨TauCeti.Probability.integral_id_laplaceMeasure hb 0, hl_var⟩, hg_tail, hl_tail,
    by rw [hg_tail, hl_tail]; exact hg_lt_hl, by rw [hl_tail]; exact hl_lt⟩

section Inequalities
variable {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Markov's inequality** for a non-negative integrable random variable. -/
theorem markov_inequality_nonneg [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX_nonneg : 0 ≤ᵐ[P] X) (hX_int : Integrable X P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ X ω} ≤ (∫ ω, X ω ∂P) / ε ∧ P.real {ω | ε < X ω} ≤ (∫ ω, X ω ∂P) / ε := by
  have h1 : P.real {ω | ε ≤ X ω} ≤ (∫ ω, X ω ∂P) / ε :=
    (le_div_iff₀' hε).mpr (mul_meas_ge_le_integral_of_nonneg hX_nonneg hX_int ε)
  exact ⟨h1, (measureReal_lt_le_of_le X ε).trans h1⟩
/-- **Markov's inequality** applied to a non-negative composition $g \circ X$. -/
theorem markov_inequality_comp_nonneg [IsFiniteMeasure P] (g : α → ℝ) (X : Ω → α)
    (hg_nonneg : 0 ≤ᵐ[P] fun ω ↦ g (X ω)) (hg_int : Integrable (fun ω ↦ g (X ω)) P)
    {ε : ℝ} (hε : 0 < ε) : P.real {ω | ε ≤ g (X ω)} ≤ (∫ ω, g (X ω) ∂P) / ε ∧
      P.real {ω | ε < g (X ω)} ≤ (∫ ω, g (X ω) ∂P) / ε :=
  markov_inequality_nonneg hg_nonneg hg_int hε
/-- QuickSort Markov bound: $P(X > 20 n \ln n) \le 1/10$ when $\mathbb{E}[X] = 2n \ln n$. -/
theorem quicksort_markov_bound [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    {X : Ω → ℝ} (hX_nonneg : 0 ≤ᵐ[P] X) (hX_int : Integrable X P)
    (hmean : ∫ ω, X ω ∂P = 2 * (n : ℝ) * Real.log n) :
    P.real {ω | 20 * (n : ℝ) * Real.log n < X ω} ≤ 1 / 10 := by
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  refine (markov_inequality_nonneg hX_nonneg hX_int
    (by positivity : 0 < 20 * (n : ℝ) * Real.log n)).2.trans_eq ?_
  rw [hmean]; have hne : (n : ℝ) * Real.log n ≠ 0 := by positivity
  field_simp [hne]; norm_num

/-- Weighted-coin Markov example ($n = 20, p = 0.2$): $P(X \ge 16) \le 1/4$ and exact tail. -/
theorem coin_toss_markov_bound [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasLaw X Bin(ℝ, 20, ⟨1 / 5, by norm_num, by norm_num⟩) P) :
    ∫ ω, X ω ∂P = 4 ∧ P.real {ω | 16 ≤ X ω} ≤ 1 / 4 ∧
      P.real {ω | 16 ≤ X ω} = ∑ k ∈ Finset.Icc 16 20,
        ((20 : ℕ).choose k : ℝ) * (1 / 5 : ℝ) ^ k * (4 / 5 : ℝ) ^ (20 - k) := by
  have hmean : ∫ ω, X ω ∂P = 4 := by rw [integral_of_hasLaw_binomial hX]; norm_num
  refine ⟨hmean, by linarith [(markov_inequality_nonneg (hasLaw_binomial_nonneg hX)
    (hX.integrable (integrable_map_cast_binomial _)) (ε := 16) (by norm_num)).1, hmean], ?_⟩
  rw [hX.measureReal_eq (p := fun x : ℝ ↦ 16 ≤ x) measurableSet_Ici,
    show {x : ℝ | 16 ≤ x} = Set.Ici 16 from rfl,
    ← integral_indicator_one measurableSet_Ici, integral_map_cast_binomial]
  simp only [smul_eq_mul, Set.indicator_apply, Set.mem_Ici, Pi.one_apply, mul_ite, mul_one,
    mul_zero, show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num,
    show ∀ k : ℕ, ((16 : ℝ) ≤ (k : ℝ)) ↔ 16 ≤ k from fun k ↦ by exact_mod_cast Iff.rfl]
  rw [← Finset.sum_filter]; congr 1

/-- **Chebyshev's inequality** deduced from Markov's inequality on $(X - \mathbb{E}[X])^2$. -/
theorem chebyshev_from_markov [IsFiniteMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |X ω - ∫ ω', X ω' ∂P|} ≤ Var[X; P] / ε ^ 2 ∧
      P.real {ω | ε < |X ω - ∫ ω', X ω' ∂P|} ≤ Var[X; P] / ε ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ (x - ∫ ω', X ω' ∂P) ^ 2
  have hm := markov_inequality_comp_nonneg g X (ae_of_all _ fun _ ↦ sq_nonneg _)
    ((hX.sub (memLp_const _)).integrable_sq) (sq_pos_of_pos hε)
  have h1 : {ω | ε ≤ |X ω - ∫ ω', X ω' ∂P|} = {ω | ε ^ 2 ≤ g (X ω)} := Set.ext fun ω ↦ by
    simp only [Set.mem_ofPred_eq, g, ← sq_abs (X ω - ∫ ω', X ω' ∂P)]
    exact (sq_le_sq₀ hε.le (abs_nonneg _)).symm
  have h2 : {ω | ε < |X ω - ∫ ω', X ω' ∂P|} = {ω | ε ^ 2 < g (X ω)} := Set.ext fun ω ↦ by
    simp only [Set.mem_ofPred_eq, g, ← sq_abs (X ω - ∫ ω', X ω' ∂P)]
    exact (sq_lt_sq₀ hε.le (abs_nonneg _)).symm
  rwa [← h1, ← h2, (variance_eq_integral hX.aestronglyMeasurable.aemeasurable).symm] at hm
/-- **Chebyshev's inequality** via `ProbabilityTheory.meas_ge_le_variance_div_sq`. -/
theorem chebyshev_inequality [IsFiniteMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |X ω - ∫ ω', X ω' ∂P|} ≤ Var[X; P] / ε ^ 2 ∧
      P.real {ω | ε < |X ω - ∫ ω', X ω' ∂P|} ≤ Var[X; P] / ε ^ 2 := by
  have h1 : P.real {ω | ε ≤ |X ω - ∫ ω', X ω' ∂P|} ≤ Var[X; P] / ε ^ 2 := by
    rw [measureReal_def]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hX hε)
    rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg X P) (sq_nonneg ε))] at hto
  exact ⟨h1, (measureReal_lt_le_of_le (fun ω ↦ |X ω - ∫ ω', X ω' ∂P|) ε).trans h1⟩
/-- Chebyshev's inequality for the sum of independent $L^2$ random variables. -/
theorem chebyshev_sum_of_iIndepFun [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, MemLp (X i) 2 P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε < |∑ i : ι, X i ω - ∑ i : ι, ∫ ω', X i ω' ∂P|} ≤
      (∑ i : ι, Var[X i; P]) / ε ^ 2 := by
  have hc := (chebyshev_inequality (memLp_finsetSum Finset.univ fun i _ ↦ hX i) hε).2
  rwa [integral_finsetSum Finset.univ fun i _ ↦ (hX i).integrable one_le_two,
    variance_sum_of_iIndepFun h_indep hX] at hc
/-- Chebyshev's inequality for the sample mean of i.i.d. $L^2$ random variables. -/
theorem chebyshev_sampleMean [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} (i₀ : ι) (h_indep : iIndepFun X P)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL2 : MemLp (X i₀) 2 P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |sampleMean (fun i ↦ X i ω) - ∫ ω', X i₀ ω' ∂P|} ≤
        Var[X i₀; P] / ((Fintype.card ι : ℝ) * ε ^ 2) ∧
      P.real {ω | ε < |sampleMean (fun i ↦ X i ω) - ∫ ω', X i₀ ω' ∂P|} ≤
        Var[X i₀; P] / ((Fintype.card ι : ℝ) * ε ^ 2) := by
  have hc := chebyshev_inequality (memLp_sampleMean_two fun i ↦ (h_ident i).symm.memLp_snd hL2) hε
  rwa [integral_sampleMean_of_identDistrib i₀ h_ident (hL2.integrable one_le_two),
    variance_sampleMean_eq_div i₀ h_indep h_ident hL2, div_div] at hc
/-- Chebyshev $(1 - \delta)$ confidence interval for the sample mean of i.i.d. $L^2$ samples. -/
theorem chebyshev_confidence_interval [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    [Nonempty ι] {X : ι → Ω → ℝ} (i₀ : ι) (h_indep : iIndepFun X P)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL2 : MemLp (X i₀) 2 P) {δ : ℝ} (hδ : 0 < δ) :
    let μ := ∫ ω, X i₀ ω ∂P; let r := √(Var[X i₀; P]) / √((Fintype.card ι : ℝ) * δ)
    P.real {ω | r < |sampleMean (fun i ↦ X i ω) - μ|} ≤ δ ∧
      1 - δ ≤ P.real {ω | sampleMean (fun i ↦ X i ω) ∈ Set.Icc (μ - r) (μ + r)} := by
  dsimp only; set μ := ∫ ω, X i₀ ω ∂P; set r := √(Var[X i₀; P]) / √((Fintype.card ι : ℝ) * δ)
  have hXi : ∀ i, MemLp (X i) 2 P := fun i ↦ (h_ident i).symm.memLp_snd hL2
  have htail : P.real {ω | r < |sampleMean (fun i ↦ X i ω) - μ|} ≤ δ := by
    by_cases hv : Var[X i₀; P] = 0
    · have hae : ∀ i, ∀ᵐ ω ∂P, X i ω = μ := fun i ↦ by
        simpa only [(h_ident i).integral_eq] using
          ae_eq_integral_of_variance_eq_zero (hXi i) (by rw [(h_ident i).variance_eq, hv])
      have hM_ae : ∀ᵐ ω ∂P, sampleMean (fun i ↦ X i ω) = μ := by
        filter_upwards [ae_all_iff.mpr hae] with ω hω; simp_rw [hω, sampleMean_const]
      have hnull : P {ω | r < |sampleMean (fun i ↦ X i ω) - μ|} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hM_ae)
        rw [show r = 0 by simp [r, hv]] at hω; exact sub_ne_zero.mp (abs_pos.mp hω)
      rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact hδ.le
    · have hv_pos : 0 < Var[X i₀; P] := lt_of_le_of_ne (variance_nonneg (X i₀) P) (Ne.symm hv)
      have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      refine (chebyshev_sampleMean i₀ h_indep h_ident hL2 (by positivity : 0 < r)).2.trans_eq ?_
      rw [show r ^ 2 = Var[X i₀; P] / ((Fintype.card ι : ℝ) * δ) by
        simp only [r, div_pow, Real.sq_sqrt hv_pos.le, Real.sq_sqrt (mul_nonneg hn_pos.le hδ.le)]]
      field_simp [hn_pos.ne', hδ.ne']
  exact ⟨htail, measureReal_mem_Icc_of_abs_gt_le
    (memLp_sampleMean_two hXi).aestronglyMeasurable.aemeasurable htail⟩

/-- Weighted-coin Chebyshev example ($n = 20, p = 0.2$): $P(X \ge 16) \le 1/45$. -/
theorem coin_toss_chebyshev_bound [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasLaw X Bin(ℝ, 20, ⟨1 / 5, by norm_num, by norm_num⟩) P) :
    ∫ ω, X ω ∂P = 4 ∧ Var[X; P] = 16 / 5 ∧ P.real {ω | 16 ≤ X ω} ≤ 1 / 45 := by
  have hmean : ∫ ω, X ω ∂P = 4 := by rw [integral_of_hasLaw_binomial hX]; norm_num
  have hvar : Var[X; P] = 16 / 5 := by
    rw [TauCeti.Probability.variance_of_hasLaw_binomial hX]; norm_num
  have hc := (chebyshev_inequality (hX.memLp
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (integrable_map_cast_binomial _)))
    (ε := 12) (by norm_num)).1
  rw [hmean, hvar] at hc
  have hmono : P.real {ω | 16 ≤ X ω} ≤ P.real {ω | 12 ≤ |X ω - 4|} := measureReal_mono
    fun ω (hω : 16 ≤ X ω) ↦ (by linarith : (12 : ℝ) ≤ X ω - 4).trans (le_abs_self _)
  exact ⟨hmean, hvar, (hmono.trans hc).trans_eq (by norm_num)⟩

/-- Disproof of the $(1/2) P(|X - 4| \ge 12)$ symmetry step for $\mathrm{Bin}(20, 0.2)$. -/
theorem coin_toss_symmetry_step_counterexample [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasLaw X Bin(ℝ, 20, ⟨1 / 5, by norm_num, by norm_num⟩) P) :
    P.real {ω | 16 ≤ X ω} = P.real {ω | 12 ≤ |X ω - 4|} ∧ 0 < P.real {ω | 16 ≤ X ω} ∧
      (1 / 2 : ℝ) * P.real {ω | 12 ≤ |X ω - 4|} < P.real {ω | 16 ≤ X ω} := by
  have heq : P.real {ω | 16 ≤ X ω} = P.real {ω | 12 ≤ |X ω - 4|} := by
    refine le_antisymm (measureReal_mono fun ω (hω : 16 ≤ X ω) ↦
      (by linarith : (12 : ℝ) ≤ X ω - 4).trans (le_abs_self _)) ?_
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hasLaw_binomial_nonneg hX] with ω hω h12
    (rcases le_or_gt 0 (X ω - 4) with h0 | h0 <;>
      [rw [abs_of_nonneg h0] at h12; rw [abs_of_neg h0] at h12]) <;> linarith
  have hpos : 0 < P.real {ω | 16 ≤ X ω} := by
    have h20 : P.real {ω | X ω = 20} = (1 / 5 : ℝ) ^ 20 := by
      rw [hX.measureReal_eq (p := fun x : ℝ ↦ x = 20) (measurableSet_singleton 20)]
      simpa using map_cast_binomial_real_self (R := ℝ) 20 ⟨1 / 5, by norm_num, by norm_num⟩
    exact (by positivity : (0 : ℝ) < (1 / 5 : ℝ) ^ 20).trans_le (h20.symm ▸ measureReal_mono
      fun ω (hω : X ω = 20) ↦ by change (16 : ℝ) ≤ X ω; rw [hω]; norm_num)
  refine ⟨heq, hpos, ?_⟩; rw [← heq]; linarith
end Inequalities
end MarkovAndChebyshev

/-! ### 3. Chernoff Inequality and Sub-Gaussian Repair -/
section Chernoff

/-- $\mathrm{Ber}(1/100)$ counterexample at $\varepsilon = 1/2$ refuting variance-only Chernoff. -/
theorem chernoff_bernoulli_counterexample :
    let P : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 ⟨1 / 100, by norm_num, by norm_num⟩
    ∫ x, x ∂P = 1 / 100 ∧ Var[id; P] = 99 / 10000 ∧
      P.real {x : ℝ | 1 / 2 < |x - ∫ x', x' ∂P|} = 1 / 100 ∧
      2 * Real.exp (-(1 / 2 : ℝ) ^ 2 / (2 * Var[id; P])) <
        P.real {x : ℝ | 1 / 2 < |x - ∫ x', x' ∂P|} := by
  dsimp only; let P : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 ⟨1 / 100, by norm_num, by norm_num⟩
  have hm : ∫ x, x ∂P = 1 / 100 := by rw [integral_bernoulliMeasure]; norm_num
  have hmem : MemLp (id : ℝ → ℝ) 2 P :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (integrable_bernoulliMeasure _ _ _ _)
  have hv : Var[id; P] = 99 / 10000 := by
    rw [variance_eq_sub hmem, show ∫ x, (id ^ 2) x ∂P = 1 / 100 by
      rw [integral_bernoulliMeasure]; norm_num]
    simp only [id_eq] at hm ⊢; rw [hm]; norm_num
  have htail : P.real {x : ℝ | 1 / 2 < |x - ∫ x', x' ∂P|} = 1 / 100 := by
    rw [hm]; exact bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 100, by norm_num, by norm_num⟩
      (measurableSet_lt measurable_const (by fun_prop)) (by norm_num) (by norm_num)
  refine ⟨hm, hv, htail, ?_⟩; rw [hv, htail]
  have hpoly : (200 : ℝ) < Real.exp 12 := by
    have h := Real.sum_le_exp_of_nonneg (x := (12 : ℝ)) (by norm_num) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hexp1 := Real.exp_lt_exp.mpr (by norm_num : -(1 / 2 : ℝ) ^ 2 / (2 * (99 / 10000)) < -12)
  rw [Real.exp_neg, inv_eq_one_div] at hexp1
  linarith [hexp1.trans (one_div_lt_one_div_of_lt (by positivity) hpoly)]

/-- Disproof of the unguarded variance-only Chernoff inequality for arbitrary $L^2$ variables. -/
theorem not_chernoff_arbitrary_rv :
    ¬ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → ℝ) (_ : MemLp X 2 P) (ε : ℝ) (_ : 0 < ε),
      P.real {ω | ε < |X ω - ∫ ω', X ω' ∂P|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * Var[X; P])) := by
  intro h; let P : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 ⟨1 / 100, by norm_num, by norm_num⟩
  have hbad := h ℝ P id ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
    (integrable_bernoulliMeasure _ _ _ _)) (1 / 2) (by norm_num)
  simp only [id_eq] at hbad; linarith [chernoff_bernoulli_counterexample.2.2.2]

/-- Disproof of the unguarded $\mathrm{Ber}(p)$ sample-mean variance-only Chernoff bound. -/
theorem not_chernoff_bernoulli_sampleMean :
    ¬ ∀ (n : ℕ) (_ : 1 ≤ n) (p : I) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (X : Fin n → Ω → ℝ) (_ : iIndepFun X P)
        (_ : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P) (ε : ℝ) (_ : 0 < ε),
      P.real {ω | ε < |sampleMean (fun i ↦ X i ω) - ∫ ω', X ⟨0, by omega⟩ ω' ∂P|} ≤
        2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * Var[X ⟨0, by omega⟩; P])) := by
  intro h; let P : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 ⟨1 / 100, by norm_num, by norm_num⟩
  have hind : iIndepFun (fun (_ : Fin 1) ↦ (id : ℝ → ℝ)) P := by
    rw [iIndepFun_iff]; intro s f' _
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨i, hi⟩
    · simp
    · have hs : s = {0} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Fin.eq_zero i ▸ hi, fun j _ ↦ Fin.eq_zero j⟩; subst hs; simp
  have hbad := h 1 (le_refl 1) ⟨1 / 100, by norm_num, by norm_num⟩ ℝ P (fun _ ↦ id) hind
    (fun _ ↦ HasLaw.id) (1 / 2) (by norm_num)
  simp only [sampleMean_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Fintype.card_fin, Nat.cast_one, div_one, id_eq, neg_mul, one_mul] at hbad
  linarith [chernoff_bernoulli_counterexample.2.2.2]

section SubGaussianRepair
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma chernoff_abs_of_centered [IsFiniteMeasure P] {Y : Ω → ℝ} {c : ℝ≥0} {μ ε : ℝ}
    (hY : HasSubgaussianMGF (fun ω ↦ Y ω - μ) c P) (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |Y ω - μ|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * (c : ℝ))) ∧
      P.real {ω | ε < |Y ω - μ|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * (c : ℝ))) := by
  have hu : P.real {ω | ε ≤ |Y ω - μ|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * (c : ℝ))) := by
    rw [show {ω | ε ≤ |Y ω - μ|} = {ω | ε ≤ Y ω - μ} ∪ {ω | ε ≤ -(Y ω - μ)} by
      ext ω; simp [le_abs]]
    calc P.real ({ω | ε ≤ Y ω - μ} ∪ {ω | ε ≤ -(Y ω - μ)})
        ≤ P.real {ω | ε ≤ Y ω - μ} + P.real {ω | ε ≤ -(Y ω - μ)} := measureReal_union_le _ _
      _ ≤ Real.exp (-ε ^ 2 / (2 * (c : ℝ))) + Real.exp (-ε ^ 2 / (2 * (c : ℝ))) :=
          add_le_add (hY.measure_ge_le hε) (hY.neg.measure_ge_le hε)
      _ = 2 * Real.exp (-ε ^ 2 / (2 * (c : ℝ))) := by ring
  exact ⟨hu, (measureReal_lt_le_of_le (fun ω ↦ |Y ω - μ|) ε).trans hu⟩
/-- Sharp two-sided Chernoff tail bound for any centered sub-Gaussian random variable. -/
theorem chernoff_two_sided_of_hasSubgaussianMGF [IsFiniteMeasure P] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂P) c P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |X ω - ∫ ω', X ω' ∂P|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * (c : ℝ))) ∧
      P.real {ω | ε < |X ω - ∫ ω', X ω' ∂P|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * (c : ℝ))) :=
  chernoff_abs_of_centered hX hε
/-- Sample mean of independent centered sub-Gaussian variables has variance proxy $c / |\iota|$. -/
theorem hasSubgaussianMGF_sampleMean_sub [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ} {c : ℝ≥0}
    {μ : ℝ} (h_indep : iIndepFun X P) (h_subG : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ) c P) :
    HasSubgaussianMGF (fun ω ↦ sampleMean (fun i ↦ X i ω) - μ)
      (c / (Fintype.card ι : ℝ≥0)) P := by
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun
    (h_indep.comp (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub measurable_const)
    (s := Finset.univ) (c := fun _ ↦ c) fun i _ ↦ h_subG i
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfun : ∀ ω, sampleMean (fun i ↦ X i ω) - μ =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (X i ω - μ) := fun ω ↦ by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      sampleMean_apply]; field_simp [hn]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simp_rw [hfun, ← mul_assoc]; exact hsum.integrable_exp_mul (t * (Fintype.card ι : ℝ)⁻¹)
  · simp_rw [show (fun ω ↦ sampleMean (fun i ↦ X i ω) - μ) =
      fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (X i ω - μ) from funext hfun,
      mgf_const_mul, mul_comm (Fintype.card ι : ℝ)⁻¹ t]
    refine (hsum.mgf_le (t * (Fintype.card ι : ℝ)⁻¹)).trans_eq (congrArg Real.exp ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_div, NNReal.coe_mul,
      NNReal.coe_natCast]; field_simp [hn]
/-- Chernoff inequality for the sample mean of independent sub-Gaussian random variables. -/
theorem chernoff_sampleMean_of_hasSubgaussianMGF [IsProbabilityMeasure P] [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} {c : ℝ≥0} {μ : ℝ} (h_indep : iIndepFun X P)
    (h_subG : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ) c P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |sampleMean (fun i ↦ X i ω) - μ|} ≤
        2 * Real.exp (-(Fintype.card ι : ℝ) * ε ^ 2 / (2 * (c : ℝ))) ∧
      P.real {ω | ε < |sampleMean (fun i ↦ X i ω) - μ|} ≤
        2 * Real.exp (-(Fintype.card ι : ℝ) * ε ^ 2 / (2 * (c : ℝ))) := by
  have hch := chernoff_abs_of_centered (hasSubgaussianMGF_sampleMean_sub h_indep h_subG) hε
  rwa [show -ε ^ 2 / (2 * ((c / (Fintype.card ι : ℝ≥0) : ℝ≥0) : ℝ)) =
      -(Fintype.card ι : ℝ) * ε ^ 2 / (2 * (c : ℝ)) by
    push_cast; by_cases hc : (c : ℝ) = 0
    · simp [hc]
    · field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero, hc]] at hch
/-- Chernoff $(1 - \delta)$ confidence interval for i.i.d. centered sub-Gaussian samples. -/
theorem chernoff_confidence_interval [IsProbabilityMeasure P] [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} (i₀ : ι) (h_indep : iIndepFun X P)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P) {c : ℝ≥0}
    (h_subG : HasSubgaussianMGF (fun ω ↦ X i₀ ω - ∫ ω', X i₀ ω' ∂P) c P)
    (hc : 0 < (c : ℝ)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let μ := ∫ ω, X i₀ ω ∂P; let r := √(2 * (c : ℝ) / (Fintype.card ι : ℝ) * Real.log (2 / δ))
    r = √(c : ℝ) * √(2 / (Fintype.card ι : ℝ) * Real.log (2 / δ)) ∧
      P.real {ω | r < |sampleMean (fun i ↦ X i ω) - μ|} ≤ δ ∧
      1 - δ ≤ P.real {ω | sampleMean (fun i ↦ X i ω) ∈ Set.Icc (μ - r) (μ + r)} := by
  dsimp only; set μ := ∫ ω, X i₀ ω ∂P
  set r := √(2 * (c : ℝ) / (Fintype.card ι : ℝ) * Real.log (2 / δ))
  have hlog_nonneg : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hreq : r = √(c : ℝ) * √(2 / (Fintype.card ι : ℝ) * Real.log (2 / δ)) := by
    dsimp only [r]; rw [← Real.sqrt_mul c.coe_nonneg]; congr 1; ring
  have h_subG_all : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ) c P := fun i ↦
    h_subG.congr_identDistrib ((h_ident i).symm.sub_const μ)
  have htail : P.real {ω | r < |sampleMean (fun i ↦ X i ω) - μ|} ≤ δ := by
    refine (chernoff_sampleMean_of_hasSubgaussianMGF h_indep h_subG_all
      (Real.sqrt_nonneg _)).2.trans_eq ?_
    rw [show -(Fintype.card ι : ℝ) * r ^ 2 / (2 * (c : ℝ)) = -Real.log (2 / δ) by
      rw [Real.sq_sqrt (by positivity)]; field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero,
        hc.ne'], Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hδ0.ne']
  have hM : AEMeasurable (fun ω ↦ sampleMean (fun i ↦ X i ω)) P := by simpa only [sub_add_cancel]
    using ((hasSubgaussianMGF_sampleMean_sub h_indep h_subG_all).aemeasurable.add_const μ)
  exact ⟨hreq, htail, measureReal_mem_Icc_of_abs_gt_le hM htail⟩
end SubGaussianRepair
end Chernoff

/-! ### 4. Chernoff--Hoeffding Inequalities -/
section ChernoffHoeffding
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma hoeffding_proxy_coe {a b : ℝ} (hab : a < b) :
    2 * (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (b - a) ^ 2 / 2 := by
  push_cast [coe_nnNorm]; rw [Real.norm_of_nonneg (sub_nonneg.mpr hab.le)]; ring

/-- **Chernoff--Hoeffding inequality** for a single random variable almost surely in $[a, b]$. -/
theorem chernoff_hoeffding_single [IsProbabilityMeasure P] {X : Ω → ℝ} {a b ε : ℝ}
    (hab : a < b) (hm : AEMeasurable X P) (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |X ω - ∫ ω', X ω' ∂P|} ≤ 2 * Real.exp (-2 * ε ^ 2 / (b - a) ^ 2) ∧
      P.real {ω | ε < |X ω - ∫ ω', X ω' ∂P|} ≤ 2 * Real.exp (-2 * ε ^ 2 / (b - a) ^ 2) := by
  have hch := chernoff_two_sided_of_hasSubgaussianMGF (hasSubgaussianMGF_of_mem_Icc hm hb) hε
  rwa [show -ε ^ 2 / (2 * (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) = -2 * ε ^ 2 / (b - a) ^ 2 by
    rw [hoeffding_proxy_coe hab]; field_simp [pow_ne_zero 2 (sub_ne_zero.mpr hab.ne')]] at hch
/-- **Chernoff--Hoeffding inequality** for independent $[a, b]$-bounded RVs with mean $\mu$. -/
theorem chernoff_hoeffding_sampleMean_of_forall [IsProbabilityMeasure P] [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} {a b μ ε : ℝ} (hab : a < b) (h_indep : iIndepFun X P)
    (hm : ∀ i, AEMeasurable (X i) P) (hb : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc a b)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = μ) (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |sampleMean (fun i ↦ X i ω) - μ|} ≤
        2 * Real.exp (-2 * (Fintype.card ι : ℝ) * ε ^ 2 / (b - a) ^ 2) ∧
      P.real {ω | ε < |sampleMean (fun i ↦ X i ω) - μ|} ≤
        2 * Real.exp (-2 * (Fintype.card ι : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have hch := chernoff_sampleMean_of_hasSubgaussianMGF h_indep (fun i ↦ by
    simpa only [hmean i] using hasSubgaussianMGF_of_mem_Icc (hm i) (hb i)) hε
  rwa [show -(Fintype.card ι : ℝ) * ε ^ 2 / (2 * (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) =
      -2 * (Fintype.card ι : ℝ) * ε ^ 2 / (b - a) ^ 2 by
    rw [hoeffding_proxy_coe hab]; field_simp [pow_ne_zero 2 (sub_ne_zero.mpr hab.ne')]] at hch
/-- **Chernoff--Hoeffding inequality** for the sample mean of i.i.d. $[a, b]$-bounded RVs. -/
theorem chernoff_hoeffding_sampleMean [IsProbabilityMeasure P] [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} (i₀ : ι) {a b ε : ℝ} (hab : a < b) (h_indep : iIndepFun X P)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P)
    (hb : ∀ᵐ ω ∂P, X i₀ ω ∈ Set.Icc a b) (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |sampleMean (fun i ↦ X i ω) - ∫ ω', X i₀ ω' ∂P|} ≤
        2 * Real.exp (-2 * (Fintype.card ι : ℝ) * ε ^ 2 / (b - a) ^ 2) ∧
      P.real {ω | ε < |sampleMean (fun i ↦ X i ω) - ∫ ω', X i₀ ω' ∂P|} ≤
        2 * Real.exp (-2 * (Fintype.card ι : ℝ) * ε ^ 2 / (b - a) ^ 2) :=
  chernoff_hoeffding_sampleMean_of_forall hab h_indep (fun i ↦ (h_ident i).aemeasurable_fst)
    (fun i ↦ (h_ident i).symm.ae_mem_snd measurableSet_Icc hb) (fun i ↦ (h_ident i).integral_eq) hε
/-- **Chernoff--Hoeffding confidence interval** for i.i.d. $[a, b]$-bounded samples. -/
theorem chernoff_hoeffding_confidence_interval [IsProbabilityMeasure P] [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} (i₀ : ι) {a b δ : ℝ} (hab : a < b) (h_indep : iIndepFun X P)
    (h_ident : ∀ i, IdentDistrib (X i) (X i₀) P P)
    (hb : ∀ᵐ ω ∂P, X i₀ ω ∈ Set.Icc a b) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let μ := ∫ ω, X i₀ ω ∂P
    let r := (b - a) * √(1 / (2 * (Fintype.card ι : ℝ)) * Real.log (2 / δ))
    P.real {ω | r < |sampleMean (fun i ↦ X i ω) - μ|} ≤ δ ∧
      1 - δ ≤ P.real {ω | sampleMean (fun i ↦ X i ω) ∈ Set.Icc (μ - r) (μ + r)} := by
  dsimp only
  have hc : 0 < (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) := by
    have := hoeffding_proxy_coe hab; nlinarith [sq_pos_of_pos (sub_pos.mpr hab)]
  have hci := (chernoff_confidence_interval i₀ h_indep h_ident
    (hasSubgaussianMGF_of_mem_Icc (h_ident i₀).aemeasurable_fst hb) hc hδ0 hδ1).2
  rwa [show √(2 * (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) / (Fintype.card ι : ℝ) * Real.log (2 / δ)) =
      (b - a) * √(1 / (2 * (Fintype.card ι : ℝ)) * Real.log (2 / δ)) by
    rw [hoeffding_proxy_coe hab, show (b - a) ^ 2 / 2 / (Fintype.card ι : ℝ) * Real.log (2 / δ) =
        (b - a) ^ 2 * (1 / (2 * (Fintype.card ι : ℝ)) * Real.log (2 / δ)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hab.le)]] at hci
/-- Sharp Hoeffding bound for i.i.d. $\mathrm{Ber}(p)$ sample means. -/
theorem chernoff_bernoulli_sampleMean_hoeffding [IsProbabilityMeasure P] [Fintype ι]
    [Nonempty ι] {p : I} {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (h_law : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε < |sampleMean (fun i ↦ X i ω) - (p : ℝ)|} ≤
      2 * Real.exp (-2 * (Fintype.card ι : ℝ) * ε ^ 2) := by
  let i₀ : ι := Classical.arbitrary ι
  have h01 : ∀ᵐ x ∂Ber((1 : ℝ), 0, p), x ∈ Set.Icc (0 : ℝ) 1 := ae_iff.mpr
    (bernoulliMeasure_apply_of_notMem_of_notMem p measurableSet_Icc.compl (by simp) (by simp))
  rw [← (h_law i₀).map_eq] at h01
  have hmean : ∫ ω, X i₀ ω ∂P = (p : ℝ) := by
    rw [(h_law i₀).integral_eq, integral_bernoulliMeasure]; simp
  simpa [hmean] using (chernoff_hoeffding_sampleMean i₀ zero_lt_one h_indep
    (fun i ↦ ⟨(h_law i).aemeasurable, (h_law i₀).aemeasurable,
      (h_law i).map_eq.trans (h_law i₀).map_eq.symm⟩)
    ((ae_map_iff (h_law i₀).aemeasurable measurableSet_Icc).mp h01) hε).2
end ChernoffHoeffding
end Papers.arxiv_2401_08622
