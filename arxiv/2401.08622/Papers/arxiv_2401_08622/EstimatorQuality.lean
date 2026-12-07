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

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2401_08622.ConcentrationInequalities
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Relations
import TauCeti.Probability.Distributions.Sums

/-!
# Estimator Quality: Bias, MSE, and Consistency

Formalization of Chapter "Statistical Methods", Section "Characteristics of an Estimator"
(bias, mean squared error and the bias--variance decomposition, and consistency in probability
and in MSE) under standard Lean axioms.

Includes counterexamples and sharp repairs for source discrepancies (`statm.tex:757, 835`) and
the non-consistent estimator example (`statm.tex:848`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2401_08622

/-! ### 1. Estimation Bias and Examples -/
section Bias
variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- An estimator $T$ is unbiased for $\theta$ under a probability measure $P$ if
$T \in L^1(P)$ and $\mathrm{Bias}_P(T, \theta) = 0$. -/
def IsUnbiasedEstimator (T : Ω → ℝ) (P : Measure Ω) (θ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ Integrable T P ∧ sampleEstimatorBias T P θ = 0

/-- Definitional unfolding of `IsUnbiasedEstimator`. -/
theorem isUnbiasedEstimator_def :
    (IsUnbiasedEstimator : (Ω → ℝ) → Measure Ω → ℝ → Prop) =
      fun T P θ ↦ IsProbabilityMeasure P ∧ Integrable T P ∧ sampleEstimatorBias T P θ = 0 := by rfl

/-- Characterization of `IsUnbiasedEstimator`. -/
@[simp] theorem isUnbiasedEstimator_iff (T : Ω → ℝ) (P : Measure Ω) (θ : ℝ) :
    IsUnbiasedEstimator T P θ ↔
      IsProbabilityMeasure P ∧ Integrable T P ∧ sampleEstimatorBias T P θ = 0 := by rfl

/-- An unbiased estimator satisfies $\mathbb{E}_P[T] = \theta$ (with $P$ a probability measure and
$T \in L^1(P)$). -/
theorem isUnbiasedEstimator_iff_integral_eq (T : Ω → ℝ) (P : Measure Ω) (θ : ℝ) :
    IsUnbiasedEstimator T P θ ↔ IsProbabilityMeasure P ∧ Integrable T P ∧ ∫ ω, T ω ∂P = θ := by
  simp only [isUnbiasedEstimator_iff, sampleEstimatorBias_apply, sub_eq_zero]

/-- An estimator $T$ is positively biased under a probability measure $P$ if
$T \in L^1(P)$ and $\mathrm{Bias}_P(T, \theta) > 0$. -/
def IsPositivelyBiased (T : Ω → ℝ) (P : Measure Ω) (θ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ Integrable T P ∧ 0 < sampleEstimatorBias T P θ

/-- Definitional unfolding of `IsPositivelyBiased`. -/
theorem isPositivelyBiased_def :
    (IsPositivelyBiased : (Ω → ℝ) → Measure Ω → ℝ → Prop) =
      fun T P θ ↦ IsProbabilityMeasure P ∧ Integrable T P ∧ 0 < sampleEstimatorBias T P θ := by rfl

/-- Characterization of `IsPositivelyBiased`. -/
@[simp] theorem isPositivelyBiased_iff (T : Ω → ℝ) (P : Measure Ω) (θ : ℝ) :
    IsPositivelyBiased T P θ ↔
      IsProbabilityMeasure P ∧ Integrable T P ∧ 0 < sampleEstimatorBias T P θ := by rfl

/-- An estimator $T$ is negatively biased under a probability measure $P$ if
$T \in L^1(P)$ and $\mathrm{Bias}_P(T, \theta) < 0$. -/
def IsNegativelyBiased (T : Ω → ℝ) (P : Measure Ω) (θ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ Integrable T P ∧ sampleEstimatorBias T P θ < 0

/-- Definitional unfolding of `IsNegativelyBiased`. -/
theorem isNegativelyBiased_def :
    (IsNegativelyBiased : (Ω → ℝ) → Measure Ω → ℝ → Prop) =
      fun T P θ ↦ IsProbabilityMeasure P ∧ Integrable T P ∧ sampleEstimatorBias T P θ < 0 := by rfl

/-- Characterization of `IsNegativelyBiased`. -/
@[simp] theorem isNegativelyBiased_iff (T : Ω → ℝ) (P : Measure Ω) (θ : ℝ) :
    IsNegativelyBiased T P θ ↔
      IsProbabilityMeasure P ∧ Integrable T P ∧ sampleEstimatorBias T P θ < 0 := by rfl

/-- The sample mean of i.i.d. $\mathrm{Po}(r)$ random variables is unbiased for $r$. -/
theorem poisson_sampleMean_unbiased {P : Measure Ω}
    [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ} {r : ℝ≥0} (hX : ∀ i, HasLaw (X i) Po(ℝ, r) P) :
    sampleEstimatorBias (fun ω ↦ sampleMean (fun i ↦ X i ω)) P (r : ℝ) = 0 ∧
      IsUnbiasedEstimator (fun ω ↦ sampleMean (fun i ↦ X i ω)) P (r : ℝ) := by
  have hP : IsProbabilityMeasure P := (hX (Classical.arbitrary ι)).isProbabilityMeasure
  have hint : ∀ i, Integrable (X i) P := fun i ↦
    (hX i).integrable ((TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 1).integrable le_rfl)
  have hint_mean : Integrable (fun ω ↦ sampleMean (fun i ↦ X i ω)) P := by
    simpa [sampleMean_apply] using (integrable_finsetSum Finset.univ fun i _ ↦ hint i).div_const _
  have hmean : ∫ ω, sampleMean (fun i ↦ X i ω) ∂P = (r : ℝ) := by
    rw [integral_sampleMean_eq hint]
    simp_rw [fun i ↦ TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure (hX i),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [(Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card ι : ℝ) ≠ 0)]
  have hbias : sampleEstimatorBias (fun ω ↦ sampleMean (fun i ↦ X i ω)) P (r : ℝ) = 0 := by
    rw [sampleEstimatorBias_apply, hmean, sub_self]
  exact ⟨hbias, (isUnbiasedEstimator_iff _ _ _).mpr ⟨hP, hint_mean, hbias⟩⟩

/-- Sample maximum $X_{\max} = \max_{1 \le i \le n} X_i$ on `Fin n → ℝ` for `[NeZero n]`. -/
noncomputable def sampleMax {n : ℕ} [NeZero n] (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

/-- Definitional unfolding of `sampleMax`. -/
theorem sampleMax_def {n : ℕ} [NeZero n] :
    (sampleMax : (Fin n → ℝ) → ℝ) = fun x ↦ Finset.univ.sup' Finset.univ_nonempty x := by rfl

/-- Evaluation lemma for `sampleMax`. -/
@[simp] theorem sampleMax_apply {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    sampleMax x = Finset.univ.sup' Finset.univ_nonempty x := by rfl

/-- Measurability of `sampleMax`. -/
@[fun_prop] theorem measurable_sampleMax {n : ℕ} [NeZero n] :
    Measurable (sampleMax : (Fin n → ℝ) → ℝ) := by
  have hm := Finset.measurable_sup' (δ := Fin n → ℝ) Finset.univ_nonempty
    fun i _ ↦ measurable_pi_apply i
  convert hm using 1
  ext f; simp [sampleMax_apply, Finset.sup'_apply]

/-- Cumulative distribution function of `sampleMax` for i.i.d. $\mathrm{Unif}(0, \theta)$ samples.
-/
theorem measureReal_setOf_sampleMax_le_uniform {P : Measure Ω}
    {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ} {θ : ℝ} (hθ : 0 < θ) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 θ) P) (x : ℝ) :
    P.real {ω | sampleMax (fun i ↦ X i ω) ≤ x} =
      if x ≤ 0 then 0 else if θ ≤ x then 1 else (x / θ) ^ n := by
  simp only [sampleMax_apply]
  rw [TauCeti.Probability.measureReal_setOf_max_le_iid hindep hlaw x,
    TauCeti.Probability.cdf_uniformMeasure hθ x, Fintype.card_fin]
  split_ifs <;> simp [NeZero.ne n]

private noncomputable def sampleMaxPDF (n : ℕ) (θ x : ℝ) : ℝ :=
  if x ∈ Set.Ioc 0 θ then (n : ℝ) * x ^ (n - 1) / θ ^ n else 0

private lemma sampleMaxPDF_nonneg {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    0 ≤ sampleMaxPDF n θ x := by
  dsimp [sampleMaxPDF]
  split_ifs with hx
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hx.1.le _)) (pow_nonneg hθ.le _)
  · exact le_rfl

private lemma lintegral_Iic_sampleMaxPDF {n : ℕ} [NeZero n] {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    ∫⁻ t in Set.Iic x, ENNReal.ofReal (sampleMaxPDF n θ t) =
      ENNReal.ofReal (if x ≤ 0 then 0 else if θ ≤ x then 1 else (x / θ) ^ n) := by
  have heq : (fun t ↦ ENNReal.ofReal (sampleMaxPDF n θ t)) =
      (Set.Ioc 0 θ).indicator (fun t ↦ ENNReal.ofReal ((n : ℝ) * t ^ (n - 1) / θ ^ n)) := by
    ext t; by_cases ht : t ∈ Set.Ioc 0 θ
    · simp only [Set.indicator_of_mem ht, sampleMaxPDF, ht, ↓reduceIte]
    · simp only [Set.indicator_of_notMem ht, sampleMaxPDF, ht, ↓reduceIte, ENNReal.ofReal_zero]
  have hinter : Set.Ioc 0 θ ∩ Set.Iic x = Set.Ioc 0 (min x θ) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun ⟨⟨h2, h3⟩, h1⟩ ↦ ⟨h2, le_min h1 h3⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (min_le_right _ _)⟩, h2.trans (min_le_left _ _)⟩⟩
  rw [heq, setLIntegral_indicator measurableSet_Ioc, hinter]
  by_cases hx0 : x ≤ 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hx0).elim), ENNReal.ofReal_zero,
      Set.Ioc_eq_empty_of_le (min_le_of_left_le hx0), setLIntegral_empty]
  have hx0' : 0 < x := lt_of_not_ge hx0
  have hint_pos : ∀ {b : ℝ}, 0 ≤ b → b ≤ θ →
      ∫⁻ t in Set.Ioc 0 b, ENNReal.ofReal ((n : ℝ) * t ^ (n - 1) / θ ^ n) =
        ENNReal.ofReal ((b / θ) ^ n) := fun {b} hb0 hbθ ↦ by
    have hI : IntegrableOn (fun t ↦ (n : ℝ) * t ^ (n - 1) / θ ^ n) (Set.Ioc 0 b) volume :=
      (Continuous.continuousOn (by fun_prop) : ContinuousOn
        (fun t ↦ (n : ℝ) * t ^ (n - 1) / θ ^ n) (Set.Icc 0 b)).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hnn : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 b), 0 ≤ (n : ℝ) * t ^ (n - 1) / θ ^ n :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        div_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg ht.1.le _)) (pow_nonneg hθ.le _)
    rw [← ofReal_integral_eq_lintegral_ofReal hI hnn, ← intervalIntegral.integral_of_le hb0]
    have hderiv : ∀ t, HasDerivAt (fun s ↦ (s / θ) ^ n) ((n : ℝ) * t ^ (n - 1) / θ ^ n) t :=
      fun t ↦ by
        have h1 := ((hasDerivAt_id t).div_const θ).fun_pow n
        simp only [id_eq] at h1
        convert h1 using 1
        have hθn : θ ^ n = θ ^ (n - 1) * θ := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos n))]
        rw [div_pow, hθn]; field_simp [hθ.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)]
    simp [NeZero.ne n]
  by_cases hxθ : θ ≤ x
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hx0 h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hxθ).elim), min_eq_right hxθ,
      hint_pos hθ.le le_rfl, div_self hθ.ne', one_pow]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hx0 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hxθ h).elim), min_eq_left (le_of_not_ge hxθ),
      hint_pos hx0'.le (le_of_not_ge hxθ)]

/-- Exact density representation for the law of `sampleMax` on i.i.d. $\mathrm{Unif}(0, \theta)$
samples. -/
theorem hasLaw_sampleMax_uniformMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ} {θ : ℝ} (hθ : 0 < θ) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 θ) P) :
    HasLaw (fun ω ↦ sampleMax (fun i ↦ X i ω))
      (volume.withDensity fun x ↦ ENNReal.ofReal
        (if x ∈ Set.Ioc 0 θ then (n : ℝ) * x ^ (n - 1) / θ ^ n else 0)) P := by
  let ν := volume.withDensity fun x ↦ ENNReal.ofReal (sampleMaxPDF n θ x)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have hzero : ∫⁻ t in Set.Ioi θ, ENNReal.ofReal (sampleMaxPDF n θ t) = 0 :=
      MeasureTheory.setLIntegral_eq_zero measurableSet_Ioi fun t ht ↦ by
        simp [sampleMaxPDF, show t ∉ Set.Ioc 0 θ from fun h ↦ by linarith [h.2, ht.out]]
    rw [← Set.Iic_union_Ioi (a := θ), measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
      withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Ioi,
      lintegral_Iic_sampleMaxPDF hθ θ, hzero, add_zero,
      ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim),
      ENNReal.ofReal_one]
  have hmax_meas : AEMeasurable (fun ω ↦ sampleMax (fun i ↦ X i ω)) P :=
    measurable_sampleMax.comp_aemeasurable (aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable)
  have : IsProbabilityMeasure (P.map fun ω ↦ sampleMax (fun i ↦ X i ω)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hmax_meas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine ⟨hmax_meas, (MeasureTheory.Measure.cdf_eq_iff _ ν).1 ?_⟩
  ext x
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real,
    map_measureReal_apply_of_aemeasurable hmax_meas measurableSet_Iic,
    show (fun ω ↦ sampleMax (fun i ↦ X i ω)) ⁻¹' Set.Iic x =
      {ω | sampleMax (fun i ↦ X i ω) ≤ x} from rfl,
    measureReal_setOf_sampleMax_le_uniform hθ hindep hlaw x,
    measureReal_def, withDensity_apply _ measurableSet_Iic,
    lintegral_Iic_sampleMaxPDF hθ x, ENNReal.toReal_ofReal]
  split_ifs with h1 h2
  · exact le_rfl
  · exact zero_le_one
  · exact pow_nonneg (div_nonneg (lt_of_not_ge h1).le hθ.le) _

private lemma integral_sampleMax_pow_uniform {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ} {θ : ℝ} (hθ : 0 < θ) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 θ) P) (k : ℕ) :
    ∫ ω, (sampleMax (fun i ↦ X i ω)) ^ k ∂P = (n : ℝ) * θ ^ k / ((n : ℝ) + k) := by
  have hlawM := hasLaw_sampleMax_uniformMeasure hθ hindep hlaw
  have hf_meas : Measurable fun x ↦ ENNReal.ofReal (sampleMaxPDF n θ x) :=
    (Measurable.ite measurableSet_Ioc (by fun_prop) measurable_const).ennreal_ofReal
  rw [← integral_map (f := fun x : ℝ ↦ x ^ k) hlawM.aemeasurable (by fun_prop), hlawM.map_eq]
  change ∫ x, x ^ k ∂(volume.withDensity fun x ↦ ENNReal.ofReal (sampleMaxPDF n θ x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcompl : ∫ x, (ENNReal.ofReal (sampleMaxPDF n θ x)).toReal • x ^ k ∂volume =
      ∫ x in Set.Ioc 0 θ, (ENNReal.ofReal (sampleMaxPDF n θ x)).toReal • x ^ k ∂volume :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [sampleMaxPDF, hx]).symm
  rw [hcompl, ← intervalIntegral.integral_of_le hθ.le]
  have hn_pos : 0 < n := NeZero.pos n
  have hint : ∫ x in (0 : ℝ)..θ, (ENNReal.ofReal (sampleMaxPDF n θ x)).toReal • x ^ k =
      ∫ x in (0 : ℝ)..θ, ((n : ℝ) / θ ^ n) * x ^ (n + k - 1) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
    rw [Set.uIoc_of_le hθ.le] at hx
    rw [smul_eq_mul, ENNReal.toReal_ofReal (sampleMaxPDF_nonneg hθ x)]
    simp only [sampleMaxPDF, Set.mem_Ioc, hx.1, hx.2, and_self, ↓reduceIte]
    have hnk : n + k - 1 = (n - 1) + k := by omega
    rw [hnk, pow_add]; ring
  have hnk_ne : ((n : ℝ) + (k : ℝ)) ≠ 0 := by positivity
  have hderiv : ∀ t, HasDerivAt (fun s : ℝ ↦ s ^ (n + k) / ((n : ℝ) + k))
      (t ^ (n + k - 1)) t := fun t ↦ by
    have h1 := (hasDerivAt_pow (n + k) t).div_const ((n : ℝ) + k)
    convert h1 using 1
    rw [Nat.cast_add]; field_simp [hnk_ne]
  rw [hint, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)]
  simp only [zero_pow (Nat.add_pos_left hn_pos k).ne', zero_div, sub_zero]
  rw [pow_add]; field_simp [hθ.ne', hnk_ne]

/-- Expectation of `sampleMax` for i.i.d. $\mathrm{Unif}(0, \theta)$ samples equals
$\frac{n}{n + 1}\theta$. -/
theorem integral_sampleMax_uniformMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ} {θ : ℝ} (hθ : 0 < θ) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 θ) P) :
    ∫ ω, sampleMax (fun i ↦ X i ω) ∂P = (n : ℝ) * θ / ((n : ℝ) + 1) := by
  simpa using integral_sampleMax_pow_uniform hθ hindep hlaw 1

/-- Bias of `sampleMax` is $-\theta / (n + 1) < 0$, while $\frac{n + 1}{n} X_{\max}$ is
unbiased for $\theta$. -/
theorem sampleMax_uniform_bias_and_debiased {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ} {θ : ℝ} (hθ : 0 < θ) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 θ) P) :
    sampleEstimatorBias (fun ω ↦ sampleMax (fun i ↦ X i ω)) P θ = -θ / ((n : ℝ) + 1) ∧
      IsNegativelyBiased (fun ω ↦ sampleMax (fun i ↦ X i ω)) P θ ∧
      IsUnbiasedEstimator (fun ω ↦ ((n : ℝ) + 1) / (n : ℝ) * sampleMax (fun i ↦ X i ω)) P θ := by
  have hE := integral_sampleMax_uniformMeasure hθ hindep hlaw
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hint_max : Integrable (fun ω ↦ sampleMax (fun i ↦ X i ω)) P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ sampleMax (fun i ↦ X i ω)) P :=
      (measurable_sampleMax.comp_aemeasurable
        (aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable)).aestronglyMeasurable
    have hae_i : ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω ∈ Set.Ioc 0 θ := ae_all_iff.mpr fun i ↦
      (ae_map_iff (hlaw i).aemeasurable measurableSet_Ioc).mp
        (by rw [(hlaw i).map_eq]; exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
    refine (MemLp.of_bound hmeas θ ?_).integrable one_le_two
    filter_upwards [hae_i] with ω hω
    have h0 : 0 ≤ sampleMax (fun i ↦ X i ω) := le_trans (hω 0).1.le
      (Finset.le_sup' (fun i : Fin n ↦ X i ω) (Finset.mem_univ 0))
    rw [Real.norm_of_nonneg h0]; exact Finset.sup'_le _ _ fun i _ ↦ (hω i).2
  have hbias : sampleEstimatorBias (fun ω ↦ sampleMax (fun i ↦ X i ω)) P θ =
      -θ / ((n : ℝ) + 1) := by
    rw [sampleEstimatorBias_apply, hE]; field_simp [hn1]; ring
  have hneg : IsNegativelyBiased (fun ω ↦ sampleMax (fun i ↦ X i ω)) P θ := by
    rw [isNegativelyBiased_iff, hbias]
    exact ⟨inferInstance, hint_max, div_neg_of_neg_of_pos (neg_lt_zero.mpr hθ) (by positivity)⟩
  have hunb :
      IsUnbiasedEstimator (fun ω ↦ ((n : ℝ) + 1) / (n : ℝ) * sampleMax (fun i ↦ X i ω)) P θ := by
    rw [isUnbiasedEstimator_iff_integral_eq, integral_const_mul, hE]
    refine ⟨inferInstance, hint_max.const_mul _, ?_⟩
    field_simp [hn0, hn1]
  exact ⟨hbias, hneg, hunb⟩

/-- Asymptotic unbiasedness of `sampleMax`: $-\theta / (n + 1) \to 0$ as $n \to \infty$. -/
theorem tendsto_sampleMax_bias_zero (θ : ℝ) :
    Tendsto (fun n : ℕ ↦ -θ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- MoM estimator $2\bar{X}$ is unbiased for $\theta$ under $\mathrm{Unif}(0, \theta)$. -/
theorem two_mul_sampleMean_uniform_unbiased {P : Measure Ω}
    {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 θ) P) :
    IsUnbiasedEstimator (fun ω ↦ 2 * sampleMean (fun i ↦ X i ω)) P θ := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 θ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hθ
  have hP : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  have hint : ∀ i, Integrable (X i) P := fun i ↦
    (hlaw i).integrable (TauCeti.Probability.integrable_uniformMeasure
      ((continuousOn_id (s := Set.Icc 0 θ)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
  have hint_mean : Integrable (fun ω ↦ 2 * sampleMean (fun i ↦ X i ω)) P := by
    simpa [sampleMean_apply] using
      ((integrable_finsetSum Finset.univ fun i _ ↦ hint i).div_const _).const_mul 2
  rw [isUnbiasedEstimator_iff_integral_eq, integral_const_mul, integral_sampleMean_eq hint]
  refine ⟨hP, hint_mean, ?_⟩
  simp_rw [fun i ↦ (hlaw i).integral_eq, TauCeti.Probability.integral_id_uniformMeasure hθ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0)]; ring

/-- On `![1, 9, 2]`, $2\bar{X} = 8 < 9 = X_{\max}$, giving an impossible estimate
(`statm.tex:735`). -/
theorem uniform_mom_impossible_estimate_witness :
    let x : Fin 3 → ℝ := ![1, 9, 2]
    2 * sampleMean x = 8 ∧ sampleMax x = 9 ∧ 2 * sampleMean x < sampleMax x := by
  dsimp only
  have hm : (2 : ℝ) * sampleMean (![1, 9, 2] : Fin 3 → ℝ) = 8 := by
    simp [sampleMean_apply, Fin.sum_univ_three]; norm_num
  have hmax : sampleMax (![1, 9, 2] : Fin 3 → ℝ) = 9 := by
    simp [sampleMax_apply, Fin.univ_succ]; norm_num
  exact ⟨hm, hmax, by linarith⟩

private lemma hasLaw_sum_expMeasure_gamma {P : Measure Ω}
    [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ} {θ : ℝ} (hθ : 0 < θ) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P) :
    HasLaw (fun ω ↦ ∑ i, X i ω) (gammaMeasure (Fintype.card ι) θ) P :=
  TauCeti.Probability.iIndepFun.hasLaw_sum_expMeasure hindep hθ hlaw

/-- For $n = |\iota| \ge 2$ and i.i.d. $X_i \sim \mathrm{Exp}(\theta)$ ($\theta > 0$), $1/\bar{X}$
is integrable with mean $\frac{n}{n-1}\theta > \theta$, satisfies $(E[\bar{X}])^{-1} = \theta \le
E[1/\bar{X}]$, and is positively biased for $\theta$. -/
theorem integral_inv_sampleMean_expMeasure {P : Measure Ω} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {X : ι → Ω → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P) :
    Integrable (fun ω ↦ (sampleMean (fun i ↦ X i ω))⁻¹) P ∧
      ∫ ω, (sampleMean (fun i ↦ X i ω))⁻¹ ∂P =
        (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * θ ∧
      IsPositivelyBiased (fun ω ↦ (sampleMean (fun i ↦ X i ω))⁻¹) P θ ∧
      (∫ ω, sampleMean (fun i ↦ X i ω) ∂P)⁻¹ ≤ ∫ ω, (sampleMean (fun i ↦ X i ω))⁻¹ ∂P ∧
      θ ≤ ∫ ω, (sampleMean (fun i ↦ X i ω))⁻¹ ∂P := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  have hsum_law := hasLaw_sum_expMeasure_gamma hθ hindep hlaw
  have ha : (1 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 1 < Fintype.card ι)
  have ha0 : (0 : ℝ) < Fintype.card ι := by positivity
  have hfn_eq : (fun ω ↦ (sampleMean (fun i ↦ X i ω))⁻¹) =
      fun ω ↦ (Fintype.card ι : ℝ) * (∑ i, X i ω)⁻¹ := by
    ext ω; simp [sampleMean_apply, div_eq_mul_inv]
  have hint_sum_inv : Integrable (fun ω ↦ (∑ i, X i ω)⁻¹) P := by
    have hg : Integrable (fun x : ℝ ↦ x⁻¹) (gammaMeasure (Fintype.card ι) θ) := by
      simpa only [pow_one] using
        (TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff ha0 hθ 1).mpr (by simpa using ha)
    exact (integrable_map_measure measurable_inv.aestronglyMeasurable
      hsum_law.aemeasurable).mp (by rw [hsum_law.map_eq]; exact hg)
  have hint_inv : Integrable (fun ω ↦ (sampleMean (fun i ↦ X i ω))⁻¹) P := by
    rw [hfn_eq]; exact hint_sum_inv.const_mul _
  have hE_inv : ∫ ω, (sampleMean (fun i ↦ X i ω))⁻¹ ∂P =
      (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * θ := by
    rw [hfn_eq, integral_const_mul,
      ← integral_map (f := fun x : ℝ ↦ x⁻¹) hsum_law.aemeasurable
        measurable_inv.aestronglyMeasurable,
      hsum_law.map_eq]
    have hg := TauCeti.Probability.integral_inv_pow_gammaMeasure (a := (Fintype.card ι : ℝ))
      hθ 1 (by simpa using ha)
    simp only [pow_one, Nat.cast_one] at hg
    have hG_rec : Real.Gamma (Fintype.card ι : ℝ) =
        ((Fintype.card ι : ℝ) - 1) * Real.Gamma ((Fintype.card ι : ℝ) - 1) := by
      simpa only [sub_add_cancel] using
        Real.Gamma_add_one (by linarith : (Fintype.card ι : ℝ) - 1 ≠ 0)
    have hG : Real.Gamma ((Fintype.card ι : ℝ) - 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hc1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
    rw [hg, hG_rec]; field_simp [hG, hc1]
  have hint_i : ∀ i, Integrable (X i) P := fun i ↦
    (hlaw i).integrable ((TauCeti.Probability.memLp_id_expMeasure hθ).integrable one_le_two)
  have hmean_eq : ∫ ω, sampleMean (fun i ↦ X i ω) ∂P = θ⁻¹ := by
    rw [integral_sampleMean_eq hint_i]
    simp_rw [fun i ↦ (hlaw i).integral_eq, TauCeti.Probability.integral_id_expMeasure hθ,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [ha0.ne']
  have hθ_lt : θ < (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * θ := by
    have h1 : (1 : ℝ) < (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) :=
      (one_lt_div (by linarith)).mpr (by linarith)
    linarith [mul_lt_mul_of_pos_right h1 hθ]
  have hP : IsProbabilityMeasure P := (hlaw (Classical.arbitrary ι)).isProbabilityMeasure
  have hpos_bias : IsPositivelyBiased (fun ω ↦ (sampleMean (fun i ↦ X i ω))⁻¹) P θ := by
    rw [isPositivelyBiased_iff, sampleEstimatorBias_apply, hE_inv]
    exact ⟨hP, hint_inv, by linarith⟩
  exact ⟨hint_inv, hE_inv, hpos_bias,
    by rw [hmean_eq, inv_inv, hE_inv]; exact hθ_lt.le, by rw [hE_inv]; exact hθ_lt.le⟩

/-- **Erratum (`statm.tex:757`)**: for rate $\mathrm{Exp}(\theta)$, the printed lower bound
$\theta^{-1}$ fails for $\theta < 1$; at $n = 2, \theta = 1/2$, $E[1/\bar{X}] = 1 < 2 =
\theta^{-1}$, while $(E[\bar{X}])^{-1} = 1/2 = \theta < 1$. -/
theorem exp_inv_sampleMean_erratum_counterexample :
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ expMeasure (1 / 2)
    ∫ x, (sampleMean (fun i : Fin 2 ↦ x i))⁻¹ ∂P = 1 ∧
      (∫ x, sampleMean (fun i : Fin 2 ↦ x i) ∂P)⁻¹ = 1 / 2 ∧
      (1 / 2 : ℝ)⁻¹ = 2 ∧
      ∫ x, (sampleMean (fun i : Fin 2 ↦ x i))⁻¹ ∂P < (1 / 2 : ℝ)⁻¹ := by
  dsimp only
  have : IsProbabilityMeasure (expMeasure (1 / 2 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ expMeasure (1 / 2)
  have hind : iIndepFun (fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 2, HasLaw (fun x : Fin 2 → ℝ ↦ x i) (expMeasure (1 / 2)) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have h := (integral_inv_sampleMean_expMeasure (P := P) (by simp) (by norm_num) hind hlaw).2.1
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  have h1 : ∫ x, (sampleMean (fun i : Fin 2 ↦ x i))⁻¹ ∂P = 1 := by linarith
  have hmean : (∫ x, sampleMean (fun i : Fin 2 ↦ x i) ∂P)⁻¹ = 1 / 2 := by
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hint : ∀ i : Fin 2, Integrable (fun x : Fin 2 → ℝ ↦ x i) P := fun i ↦
      (hlaw i).integrable ((TauCeti.Probability.memLp_id_expMeasure hhalf).integrable one_le_two)
    rw [integral_sampleMean_eq hint]
    simp_rw [fun i ↦ (hlaw i).integral_eq, TauCeti.Probability.integral_id_expMeasure hhalf,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  exact ⟨h1, hmean, by norm_num, by linarith⟩

end Bias

/-! ### 2. Variance, Mean Squared Error, and Bias–Variance Decomposition -/
section VarianceAndMSE
variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Mean squared error $\mathrm{MSE}_P(T, \theta) = \mathbb{E}_P[(T - \theta)^2]$. -/
noncomputable def estimatorMSE (T : Ω → ℝ) (P : Measure Ω) (θ : ℝ) : ℝ :=
  ∫ ω, (T ω - θ) ^ 2 ∂P

/-- Definitional unfolding of `estimatorMSE`. -/
theorem estimatorMSE_def :
    (estimatorMSE : (Ω → ℝ) → Measure Ω → ℝ → ℝ) =
      fun T P θ ↦ ∫ ω, (T ω - θ) ^ 2 ∂P := by rfl

/-- Evaluation lemma for `estimatorMSE`. -/
@[simp] theorem estimatorMSE_apply (T : Ω → ℝ) (P : Measure Ω) (θ : ℝ) :
    estimatorMSE T P θ = ∫ ω, (T ω - θ) ^ 2 ∂P := by rfl

/-- **Bias--variance decomposition**:
$\mathrm{MSE}_P(T, \theta) = \mathrm{Var}_P(T) + \mathrm{Bias}_P(T, \theta)^2$. -/
theorem estimatorMSE_eq_variance_add_bias_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → ℝ} (hT : MemLp T 2 P) (θ : ℝ) :
    estimatorMSE T P θ = Var[T; P] + sampleEstimatorBias T P θ ^ 2 := by
  set μ := ∫ ω, T ω ∂P
  have hT_int : Integrable T P := hT.integrable one_le_two
  have hT_sub_sq : Integrable (fun ω ↦ (T ω - μ) ^ 2) P := (hT.sub (memLp_const μ)).integrable_sq
  have hcross : Integrable (fun ω ↦ 2 * (μ - θ) * (T ω - μ)) P :=
    (hT_int.sub (integrable_const μ)).const_mul (2 * (μ - θ))
  have hconst : Integrable (fun _ : Ω ↦ (μ - θ) ^ 2) P := integrable_const _
  have hexp : (fun ω ↦ (T ω - θ) ^ 2) =
      fun ω ↦ ((T ω - μ) ^ 2 + 2 * (μ - θ) * (T ω - μ)) + (μ - θ) ^ 2 := by ext ω; ring
  rw [estimatorMSE_apply, hexp, integral_add (by exact hT_sub_sq.add hcross) hconst,
    integral_add hT_sub_sq hcross, ← variance_eq_integral hT.aestronglyMeasurable.aemeasurable,
    integral_const_mul, integral_sub hT_int (integrable_const μ), integral_const,
    probReal_univ, one_smul, sub_self, mul_zero, add_zero, integral_const, probReal_univ,
    one_smul, sampleEstimatorBias_apply]

/-- For an unbiased estimator $T \in L^2(P)$, $\mathrm{MSE}_P(T, \theta) = \mathrm{Var}_P(T)$. -/
theorem estimatorMSE_eq_variance_of_unbiased {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → ℝ} (hT : MemLp T 2 P) {θ : ℝ} (hunb : IsUnbiasedEstimator T P θ) :
    estimatorMSE T P θ = Var[T; P] := by
  rw [estimatorMSE_eq_variance_add_bias_sq hT θ, ((isUnbiasedEstimator_iff T P θ).mp hunb).2.2,
    zero_pow two_ne_zero, add_zero]

/-- MSE of the sample mean of i.i.d. $\mathrm{Po}(\theta)$ variables equals $\theta / |\iota|$. -/
theorem poisson_sampleMean_mse {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} {θ : ℝ≥0} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) Po(ℝ, θ) P) :
    estimatorMSE (fun ω ↦ sampleMean (fun i ↦ X i ω)) P (θ : ℝ) =
      (θ : ℝ) / (Fintype.card ι : ℝ) := by
  have i₀ : ι := Classical.arbitrary ι
  have hL2 : MemLp (X i₀) 2 P :=
    (hX i₀).memLp (TauCeti.Probability.memLp_id_map_cast_poissonMeasure θ 2)
  have hident : ∀ i, IdentDistrib (X i) (X i₀) P P := fun i ↦
    ⟨(hX i).aemeasurable, (hX i₀).aemeasurable, by rw [(hX i).map_eq, (hX i₀).map_eq]⟩
  have hmeanL2 : MemLp (fun ω ↦ sampleMean (fun i ↦ X i ω)) 2 P :=
    memLp_sampleMean_two fun i ↦ (hident i).symm.memLp_snd hL2
  rw [estimatorMSE_eq_variance_of_unbiased hmeanL2 (poisson_sampleMean_unbiased hX).2,
    variance_sampleMean_eq_div i₀ hindep hident hL2,
    TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure (hX i₀)]

end VarianceAndMSE

/-! ### 3. Consistency in Probability and MSE -/
section Consistency
variable {Ω : Type*} [MeasurableSpace Ω]

/-- An estimator sequence $T_n$ is consistent in probability for $\theta$ under $P$. -/
def IsConsistentInProb (T : ℕ → Ω → ℝ) (P : Measure Ω) (θ : ℝ) : Prop :=
  TendstoInMeasure P T atTop (fun _ ↦ θ)

/-- Definitional unfolding of `IsConsistentInProb`. -/
theorem isConsistentInProb_def :
    (IsConsistentInProb : (ℕ → Ω → ℝ) → Measure Ω → ℝ → Prop) =
      fun T P θ ↦ TendstoInMeasure P T atTop (fun _ ↦ θ) := by rfl

/-- Characterization of `IsConsistentInProb`. -/
@[simp] theorem isConsistentInProb_iff (T : ℕ → Ω → ℝ) (P : Measure Ω) (θ : ℝ) :
    IsConsistentInProb T P θ ↔ TendstoInMeasure P T atTop (fun _ ↦ θ) := by rfl

/-- Real-measure tail characterization of consistency in probability on a finite measure space. -/
theorem isConsistentInProb_iff_measureReal {P : Measure Ω} [IsFiniteMeasure P]
    (T : ℕ → Ω → ℝ) (θ : ℝ) :
    IsConsistentInProb T P θ ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |T n ω - θ|}) atTop (𝓝 0) := by
  simpa only [Real.dist_eq, isConsistentInProb_iff] using
    tendstoInMeasure_iff_measureReal_dist (μ := P) (f := T)

/-- An estimator sequence $T_n$ is MSE-consistent for $\theta$ under a probability measure $P$ if
eventually $(T_n - \theta)^2 \in L^1(P)$ and $\mathrm{MSE}_P(T_n, \theta) \to 0$. -/
def IsMSEConsistent (T : ℕ → Ω → ℝ) (P : Measure Ω) (θ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ᶠ n in atTop, Integrable (fun ω ↦ (T n ω - θ) ^ 2) P) ∧
    Tendsto (fun n ↦ estimatorMSE (T n) P θ) atTop (𝓝 0)

/-- Definitional unfolding of `IsMSEConsistent`. -/
theorem isMSEConsistent_def :
    (IsMSEConsistent : (ℕ → Ω → ℝ) → Measure Ω → ℝ → Prop) =
      fun T P θ ↦ IsProbabilityMeasure P ∧
        (∀ᶠ n in atTop, Integrable (fun ω ↦ (T n ω - θ) ^ 2) P) ∧
        Tendsto (fun n ↦ estimatorMSE (T n) P θ) atTop (𝓝 0) := by rfl

/-- Characterization of `IsMSEConsistent`. -/
@[simp] theorem isMSEConsistent_iff (T : ℕ → Ω → ℝ) (P : Measure Ω) (θ : ℝ) :
    IsMSEConsistent T P θ ↔
      IsProbabilityMeasure P ∧
        (∀ᶠ n in atTop, Integrable (fun ω ↦ (T n ω - θ) ^ 2) P) ∧
        Tendsto (fun n ↦ estimatorMSE (T n) P θ) atTop (𝓝 0) := by rfl

/-- MSE consistency implies consistency in probability via Markov's inequality. -/
theorem IsMSEConsistent.isConsistentInProb {P : Measure Ω}
    {T : ℕ → Ω → ℝ} {θ : ℝ}
    (hmse : IsMSEConsistent T P θ) : IsConsistentInProb T P θ := by
  rcases hmse with ⟨hP, hL2, hmse⟩
  rw [isConsistentInProb_iff_measureReal]
  intro ε hε
  have hlim : Tendsto (fun n ↦ estimatorMSE (T n) P θ / ε ^ 2) atTop (𝓝 0) := by
    simpa only [zero_div] using hmse.div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hL2] with n hn
  have hm := (markov_inequality_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hn (sq_pos_of_pos hε)).1
  have hset : {ω | ε ≤ |T n ω - θ|} = {ω | ε ^ 2 ≤ (T n ω - θ) ^ 2} := by
    ext ω; simp only [Set.mem_ofPred_eq, ← sq_abs (T n ω - θ)]
    exact (sq_le_sq₀ hε.le (abs_nonneg _)).symm
  change P.real {ω | ε ≤ |T n ω - θ|} ≤ (∫ ω, (T n ω - θ) ^ 2 ∂P) / ε ^ 2
  rw [hset]; exact hm

section UniformConsistencyExamples
variable {P : Measure Ω} {X : ℕ → Ω → ℝ} {θ : ℝ}

private lemma uniform_memLp_id (_hθ : 0 < θ)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 θ) P) (i : ℕ) :
    MemLp (X i) 2 P := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (TauCeti.Probability.uniformMeasure 0 θ) :=
    TauCeti.Probability.integrable_uniformMeasure
      (((continuous_pow 2).continuousOn (s := Set.Icc 0 θ)).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self)
  exact (hlaw i).memLp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hsq)

/-- **Uniform $(0, \theta)$ MoM estimator**: $2\bar{X}_n$ is unbiased with variance and MSE
$\theta^2 / (3(n + 1))$, hence MSE-consistent and consistent in probability. -/
theorem uniform_two_sampleMean_mse_and_consistent [IsProbabilityMeasure P] (hθ : 0 < θ)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 θ) P) :
    let T : ℕ → Ω → ℝ := fun n ω ↦ 2 * sampleMean (fun i : Fin (n + 1) ↦ X i ω)
    (∀ n, IsUnbiasedEstimator (T n) P θ) ∧
      (∀ n, Var[T n; P] = θ ^ 2 / (3 * ((n : ℝ) + 1))) ∧
      (∀ n, estimatorMSE (T n) P θ = θ ^ 2 / (3 * ((n : ℝ) + 1))) ∧
      IsMSEConsistent T P θ ∧ IsConsistentInProb T P θ := by
  dsimp only; set T : ℕ → Ω → ℝ := fun n ω ↦ 2 * sampleMean (fun i : Fin (n + 1) ↦ X i ω)
  have hunb : ∀ n, IsUnbiasedEstimator (T n) P θ := fun n ↦
    two_mul_sampleMean_uniform_unbiased hθ fun i ↦ hlaw i
  have hL2 : ∀ n, MemLp (T n) 2 P := fun n ↦
    (memLp_sampleMean_two fun i : Fin (n + 1) ↦ uniform_memLp_id hθ hlaw i).const_mul 2
  have hvar : ∀ n, Var[T n; P] = θ ^ 2 / (3 * ((n : ℝ) + 1)) := fun n ↦ by
    have hind_n : iIndepFun (fun i : Fin (n + 1) ↦ X i) P := hindep.precomp Fin.val_injective
    have hident : ∀ i : Fin (n + 1), IdentDistrib (X i) (X 0) P P := fun i ↦
      ⟨(hlaw i).aemeasurable, (hlaw 0).aemeasurable, by rw [(hlaw i).map_eq, (hlaw 0).map_eq]⟩
    have hv0 : Var[X 0; P] = θ ^ 2 / 12 := by
      rw [(hlaw 0).variance_eq, TauCeti.Probability.variance_id_uniformMeasure hθ]; ring
    rw [show T n = fun ω ↦ 2 * sampleMean (fun i : Fin (n + 1) ↦ X i ω) from rfl,
      variance_const_mul, variance_sampleMean_eq_div (0 : Fin (n + 1)) hind_n hident
        (uniform_memLp_id hθ hlaw 0), Fin.val_zero, hv0, Fintype.card_fin, Nat.cast_add,
      Nat.cast_one]
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
  have hmse_eq : ∀ n, estimatorMSE (T n) P θ = θ ^ 2 / (3 * ((n : ℝ) + 1)) := fun n ↦ by
    rw [estimatorMSE_eq_variance_of_unbiased (hL2 n) (hunb n), hvar n]
  have hmse : IsMSEConsistent T P θ := by
    refine ⟨inferInstance,
      Eventually.of_forall fun n ↦ ((hL2 n).sub (memLp_const θ)).integrable_sq, ?_⟩
    simp_rw [hmse_eq]
    exact tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
  exact ⟨hunb, hvar, hmse_eq, hmse, hmse.isConsistentInProb⟩

/-- Tail probability of `sampleMax`: for $\varepsilon > 0$,
$P(|X_{\max} - \theta| > \varepsilon) = ((\theta - \varepsilon)/\theta)^{n+1}$ if
$\varepsilon < \theta$ and $0$ otherwise. -/
theorem uniform_sampleMax_tail_formula (hθ : 0 < θ)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 θ) P)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε < |sampleMax (fun i : Fin (n + 1) ↦ X i ω) - θ|} =
      if ε < θ then ((θ - ε) / θ) ^ (n + 1) else 0 := by
  set M := fun ω ↦ sampleMax (fun i : Fin (n + 1) ↦ X i ω)
  have hind_n : iIndepFun (fun i : Fin (n + 1) ↦ X i) P := hindep.precomp Fin.val_injective
  have hae_Ioc : ∀ᵐ ω ∂P, 0 < M ω ∧ M ω ≤ θ := by
    have hae_i : ∀ᵐ ω ∂P, ∀ i : Fin (n + 1), X i ω ∈ Set.Ioc 0 θ := ae_all_iff.mpr fun i ↦
      (ae_map_iff (hlaw i).aemeasurable measurableSet_Ioc).mp
        (by rw [(hlaw i).map_eq]; exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
    filter_upwards [hae_i] with ω hω
    exact ⟨lt_of_lt_of_le (hω 0).1
        (Finset.le_sup' (fun i : Fin (n + 1) ↦ X i ω) (Finset.mem_univ 0)),
      Finset.sup'_le _ _ fun i _ ↦ (hω i).2⟩
  by_cases hlt : ε < θ
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)]
    have hset : {ω | ε < |M ω - θ|} =ᵐ[P] {ω | M ω < θ - ε} := by
      filter_upwards [hae_Ioc] with ω ⟨_, hω⟩
      change (ε < |M ω - θ|) ↔ (M ω < θ - ε)
      rw [abs_of_nonpos (sub_nonpos.mpr hω), neg_sub]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hinter : {ω | M ω < θ - ε} = ⋂ i ∈ (Finset.univ : Finset (Fin (n + 1))),
        (fun ω ↦ X i ω) ⁻¹' Set.Iio (θ - ε) := by
      ext ω; simp [M, sampleMax_apply, Finset.sup'_lt_iff]
    rw [measureReal_congr hset, measureReal_def, hinter,
      hind_n.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ ↦ Set.Iio (θ - ε))
        fun _ _ ↦ measurableSet_Iio]
    have hprod : ∏ i : Fin (n + 1), P ((fun ω ↦ X (↑i) ω) ⁻¹' Set.Iio (θ - ε)) =
        (ENNReal.ofReal ((θ - ε) / θ)) ^ (n + 1) := by
      calc ∏ i : Fin (n + 1), P ((fun ω ↦ X (↑i) ω) ⁻¹' Set.Iio (θ - ε))
          = ∏ _i : Fin (n + 1), TauCeti.Probability.uniformMeasure 0 θ (Set.Iio (θ - ε)) :=
            Finset.prod_congr rfl fun i _ ↦
              (hlaw i).measure_eq (p := fun y ↦ y < θ - ε) measurableSet_Iio
        _ = (ENNReal.ofReal ((θ - ε) / θ)) ^ (n + 1) := by
            simp_rw [TauCeti.Probability.uniformMeasure_Iio hθ (by linarith : θ - ε ≤ θ), sub_zero,
              Finset.prod_const, Finset.card_fin]
    rw [hprod, ← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim)]
    have hzero : P {ω | ε < |M ω - θ|} = 0 := measure_mono_null (fun ω hω ↦ by
      simp only [not_and]
      intro hpos hle
      have : |M ω - θ| < θ := by rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; linarith
      linarith [show ε < |M ω - θ| from hω, not_lt.mp hlt]) (ae_iff.mp hae_Ioc)
    rw [measureReal_def]; change (P {ω | ε < |M ω - θ|}).toReal = 0
    rw [hzero, ENNReal.toReal_zero]

/-- **Uniform $(0, \theta)$ MLE**: for sample size $N = n + 1$, `sampleMax` has exact MSE
$2\theta^2/((N+1)(N+2)) = 2\theta^2/((n+2)(n+3))$, hence is MSE-consistent and consistent in
probability despite being negatively biased. -/
theorem uniform_sampleMax_mse_and_consistent [IsProbabilityMeasure P] (hθ : 0 < θ)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 θ) P) :
    let M : ℕ → Ω → ℝ := fun n ω ↦ sampleMax (fun i : Fin (n + 1) ↦ X i ω)
    (∀ n, estimatorMSE (M n) P θ = 2 * θ ^ 2 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) ∧
      IsMSEConsistent M P θ ∧ IsConsistentInProb M P θ := by
  dsimp only; set M : ℕ → Ω → ℝ := fun n ω ↦ sampleMax (fun i : Fin (n + 1) ↦ X i ω)
  have hM_L2 : ∀ n, MemLp (M n) 2 P := fun n ↦ by
    have hmeas : AEStronglyMeasurable (M n) P := (measurable_sampleMax.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable)).aestronglyMeasurable
    refine MemLp.of_bound hmeas θ ?_
    have hae_i : ∀ᵐ ω ∂P, ∀ i : Fin (n + 1), X i ω ∈ Set.Ioc 0 θ := ae_all_iff.mpr fun i ↦
      (ae_map_iff (hlaw i).aemeasurable measurableSet_Ioc).mp
        (by rw [(hlaw i).map_eq]; exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
    filter_upwards [hae_i] with ω hω
    have h0 : 0 ≤ M n ω := le_trans (hω 0).1.le
      (Finset.le_sup' (fun i : Fin (n + 1) ↦ X i ω) (Finset.mem_univ 0))
    rw [Real.norm_of_nonneg h0]; exact Finset.sup'_le _ _ fun i _ ↦ (hω i).2
  have hmse_eq : ∀ n, estimatorMSE (M n) P θ =
      2 * θ ^ 2 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := fun n ↦ by
    have hind_n : iIndepFun (fun i : Fin (n + 1) ↦ X i) P := hindep.precomp Fin.val_injective
    have hE1 := integral_sampleMax_pow_uniform hθ hind_n (fun i ↦ hlaw i) 1
    simp only [pow_one] at hE1
    have hE2 := integral_sampleMax_pow_uniform hθ hind_n (fun i ↦ hlaw i) 2
    have h1 : Integrable (M n) P := (hM_L2 n).integrable one_le_two
    have h2 : Integrable (fun ω ↦ M n ω ^ 2) P := (hM_L2 n).integrable_sq
    have h12 : Integrable (fun ω ↦ M n ω ^ 2 - 2 * θ * M n ω) P := h2.sub (h1.const_mul (2 * θ))
    have hexp : (fun ω ↦ (M n ω - θ) ^ 2) = fun ω ↦ (M n ω ^ 2 - 2 * θ * M n ω) + θ ^ 2 := by
      ext ω; ring
    rw [estimatorMSE_apply, hexp, integral_add h12 (integrable_const (θ ^ 2)),
      integral_sub h2 (h1.const_mul (2 * θ)), integral_const_mul, integral_const, probReal_univ,
      one_smul]
    change ∫ ω, sampleMax (fun i : Fin (n + 1) ↦ X i ω) ^ 2 ∂P -
        2 * θ * ∫ ω, sampleMax (fun i : Fin (n + 1) ↦ X i ω) ∂P + θ ^ 2 = _
    rw [hE2, hE1]; simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    field_simp [(by positivity : (n : ℝ) + 2 ≠ 0), (by positivity : (n : ℝ) + 3 ≠ 0),
      (by positivity : (n : ℝ) + 1 + 1 ≠ 0), (by positivity : (n : ℝ) + 1 + 2 ≠ 0)]
    ring
  have hmse : IsMSEConsistent M P θ := by
    refine ⟨inferInstance,
      Eventually.of_forall fun n ↦ ((hM_L2 n).sub (memLp_const θ)).integrable_sq, ?_⟩
    simp_rw [hmse_eq]
    have hden : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) * ((n : ℝ) + 3)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_atTop₀
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop hden
  exact ⟨hmse_eq, hmse, hmse.isConsistentInProb⟩

/-- **Erratum (`statm.tex:835`)**: the displayed tail equality prints $\hat{\Theta}_{MoM}$
($2\bar{X}$) instead of $\hat{\Theta}_{MLE}$ ($X_{\max}$); in fact
$P(2\bar{X} > \theta + \varepsilon) > 0$ whenever $0 < \varepsilon < \theta$. -/
theorem uniform_mom_exceeds_theta_plus_eps_pos [IsProbabilityMeasure P] (hθ : 0 < θ)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 θ) P)
    (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hεθ : ε < θ) :
    0 < P.real {ω | θ + ε < 2 * sampleMean (fun i : Fin (n + 1) ↦ X i ω)} := by
  let a := (θ + ε) / 2
  have haθ : a < θ := by dsimp [a]; linarith
  have hsub : (⋂ i ∈ (Finset.univ : Finset (Fin (n + 1))), (fun ω ↦ X i ω) ⁻¹' Set.Ioi a) ⊆
      {ω | θ + ε < 2 * sampleMean (fun i : Fin (n + 1) ↦ X i ω)} := by
    intro ω hω
    simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_preimage, Set.mem_Ioi]
      at hω
    change θ + ε < 2 * sampleMean (fun i : Fin (n + 1) ↦ X i ω)
    have hsum : ((n + 1 : ℕ) : ℝ) * a < ∑ i : Fin (n + 1), X i ω := by
      simpa [Finset.sum_const, Finset.card_univ, Finset.card_fin, nsmul_eq_mul] using
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin (n + 1))) fun i _ ↦ hω i
    rw [sampleMean_apply, Fintype.card_fin]
    have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).mpr
      (by linarith : a * ((n + 1 : ℕ) : ℝ) < ∑ i : Fin (n + 1), X i ω)
    dsimp [a] at hlt; linarith
  have hind_n : iIndepFun (fun i : Fin (n + 1) ↦ X i) P := hindep.precomp Fin.val_injective
  have hmeas_pos : 0 < TauCeti.Probability.uniformMeasure 0 θ (Set.Ioi a) := by
    have hm := TauCeti.Probability.uniformMeasure_Ici (a := 0) (b := θ) (t := (θ + a) / 2) hθ
      (by dsimp [a]; linarith)
    have hpos : 0 < ENNReal.ofReal ((θ - (θ + a) / 2) / (θ - 0)) :=
      ENNReal.ofReal_pos.mpr (div_pos (by linarith) (sub_pos.mpr hθ))
    rw [← hm] at hpos
    exact hpos.trans_le (measure_mono fun x hx ↦
      Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx, haθ]))
  have hprod : 0 < P (⋂ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      (fun ω ↦ X i ω) ⁻¹' Set.Ioi a) := by
    rw [hind_n.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ ↦ Set.Ioi a)
      fun _ _ ↦ measurableSet_Ioi]
    have hpeq : ∏ i : Fin (n + 1), P (X (↑i) ⁻¹' Set.Ioi a) =
        ∏ _i : Fin (n + 1), TauCeti.Probability.uniformMeasure 0 θ (Set.Ioi a) :=
      Finset.prod_congr rfl fun i _ ↦
        (hlaw i).measure_eq (p := fun y ↦ a < y) measurableSet_Ioi
    rw [hpeq, Finset.prod_const, Finset.card_fin]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ hmeas_pos.ne')
  rw [measureReal_def]
  exact ENNReal.toReal_pos (ne_of_gt (hprod.trans_le (measure_mono hsub))) (measure_ne_top _ _)

/-- The constant-sample estimator $2 X_0$ is unbiased for $\theta$ under $\mathrm{Unif}(0, \theta)$
yet NOT consistent in probability: $P(|2 X_0 - \theta| \ge \theta / 4) = 3 / 4$ for all $n$. -/
theorem uniform_two_X0_unbiased_not_consistent [IsProbabilityMeasure P] (hθ : 0 < θ)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 θ) P) :
    let T : ℕ → Ω → ℝ := fun _ ω ↦ 2 * X 0 ω
    (∀ n, IsUnbiasedEstimator (T n) P θ) ∧
      (∀ n, P.real {ω | θ / 4 ≤ |T n ω - θ|} = 3 / 4) ∧
      ¬ IsConsistentInProb T P θ := by
  dsimp only; set T : ℕ → Ω → ℝ := fun _ ω ↦ 2 * X 0 ω
  have hunb : ∀ n, IsUnbiasedEstimator (T n) P θ := fun n ↦ by
    rw [isUnbiasedEstimator_iff_integral_eq, integral_const_mul, (hlaw 0).integral_eq,
      TauCeti.Probability.integral_id_uniformMeasure hθ]
    refine ⟨inferInstance, ((uniform_memLp_id hθ hlaw 0).integrable one_le_two).const_mul 2, ?_⟩
    ring
  have htail : ∀ n, P.real {ω | θ / 4 ≤ |T n ω - θ|} = 3 / 4 := fun n ↦ by
    have hset : {ω | θ / 4 ≤ |2 * X 0 ω - θ|} =
        (X 0 ⁻¹' Set.Iic (3 * θ / 8)) ∪ (X 0 ⁻¹' Set.Ici (5 * θ / 8)) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Set.mem_Iic,
        Set.mem_Ici, le_abs]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith)),
        fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith))⟩
    have hdisj : Disjoint (X 0 ⁻¹' Set.Iic (3 * θ / 8)) (X 0 ⁻¹' Set.Ici (5 * θ / 8)) :=
      Set.disjoint_iff.mpr fun ω ⟨h1, h2⟩ ↦ by
        linarith [Set.mem_Iic.mp h1, Set.mem_Ici.mp h2]
    have hmeas2 : NullMeasurableSet (X 0 ⁻¹' Set.Ici (5 * θ / 8)) P :=
      (hlaw 0).aemeasurable.nullMeasurableSet_preimage measurableSet_Ici
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 θ) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure hθ
    have h1 : P.real (X 0 ⁻¹' Set.Iic (3 * θ / 8)) = 3 / 8 := by
      change P.real {ω | X 0 ω ≤ 3 * θ / 8} = 3 / 8
      rw [(hlaw 0).measureReal_eq (p := fun y ↦ y ≤ 3 * θ / 8) measurableSet_Iic]
      change (TauCeti.Probability.uniformMeasure 0 θ).real (Set.Iic (3 * θ / 8)) = 3 / 8
      rw [← ProbabilityTheory.cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure hθ,
        ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ by linarith)]
      field_simp [hθ.ne']; norm_num
    have h2 : P.real (X 0 ⁻¹' Set.Ici (5 * θ / 8)) = 3 / 8 := by
      rw [measureReal_def]; change (P {ω | 5 * θ / 8 ≤ X 0 ω}).toReal = 3 / 8
      rw [(hlaw 0).measure_eq (p := fun y ↦ 5 * θ / 8 ≤ y) measurableSet_Ici]
      change ((TauCeti.Probability.uniformMeasure 0 θ) (Set.Ici (5 * θ / 8))).toReal = 3 / 8
      rw [TauCeti.Probability.uniformMeasure_Ici hθ (by linarith),
        ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith))]
      field_simp [hθ.ne']; norm_num
    change P.real {ω | θ / 4 ≤ |2 * X 0 ω - θ|} = 3 / 4
    rw [hset, measureReal_union₀ hmeas2 hdisj.aedisjoint, h1, h2]; norm_num
  have hnot : ¬ IsConsistentInProb T P θ := by
    rw [isConsistentInProb_iff_measureReal]
    intro h; have ht := h (θ / 4) (by positivity)
    simp_rw [htail] at ht; linarith [tendsto_nhds_unique ht tendsto_const_nhds]
  exact ⟨hunb, htail, hnot⟩

/-- The estimator $1 / \bar{X}_n^2$ under i.i.d. $\mathrm{Unif}(0, \theta)$ converges in
probability to $4 / \theta^2$, hence fails consistency for every $\theta > 0$ with
$\theta^3 \neq 4$ (`statm.tex:848`). -/
theorem uniform_inv_sq_sampleMean_not_consistent [IsProbabilityMeasure P] (hθ : 0 < θ)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 θ) P) :
    let T : ℕ → Ω → ℝ := fun n ω ↦ (sampleMean (fun i : Fin (n + 1) ↦ X i ω))⁻¹ ^ 2
    TendstoInMeasure P T atTop (fun _ ↦ 4 / θ ^ 2) ∧
      (θ ^ 3 ≠ 4 → ¬ IsConsistentInProb T P θ) := by
  dsimp only
  set S : ℕ → Ω → ℝ := fun n ω ↦ sampleMean (fun i : Fin (n + 1) ↦ X i ω)
  set T : ℕ → Ω → ℝ := fun n ω ↦ (S n ω)⁻¹ ^ 2
  have h2S := (uniform_two_sampleMean_mse_and_consistent hθ hindep hlaw).2.2.2.2
  have hS_lim : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P.real {ω | δ ≤ |S n ω - θ / 2|}) atTop (𝓝 0) := fun δ hδ ↦ by
    have ht := (isConsistentInProb_iff_measureReal _ θ).mp h2S (2 * δ) (by positivity)
    refine ht.congr fun n ↦ congrArg P.real (Set.ext fun ω ↦ ?_)
    have heq : 2 * S n ω - θ = 2 * (S n ω - θ / 2) := by ring
    simp only [Set.mem_ofPred_eq]
    rw [heq, abs_mul, abs_of_pos two_pos]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have htend : TendstoInMeasure P T atTop (fun _ ↦ 4 / θ ^ 2) := by
    rw [tendstoInMeasure_iff_measureReal_dist]
    intro ε hε
    set δ := min (θ / 4) (ε * θ ^ 3 / 160)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hsub : ∀ n, {ω | ε ≤ dist (T n ω) (4 / θ ^ 2)} ⊆ {ω | δ ≤ |S n ω - θ / 2|} := by
      intro n ω hω; by_contra hnot; simp only [Set.mem_ofPred_eq, not_le] at hnot
      have h1 : |S n ω - θ / 2| < θ / 4 := hnot.trans_le (min_le_left _ _)
      have h2 : |S n ω - θ / 2| < ε * θ ^ 3 / 160 := hnot.trans_le (min_le_right _ _)
      have hs_lo : θ / 4 < S n ω := by linarith [(abs_lt.mp h1).1]
      have hs_hi : S n ω < 3 * θ / 4 := by linarith [(abs_lt.mp h1).2]
      have hdiff : |(S n ω)⁻¹ ^ 2 - 4 / θ ^ 2| =
          (2 * |S n ω - θ / 2|) * |θ + 2 * S n ω| / (S n ω ^ 2 * θ ^ 2) := by
        have hS_ne : S n ω ≠ 0 := by linarith
        have hfrac : (S n ω)⁻¹ ^ 2 - 4 / θ ^ 2 =
            ((θ - 2 * S n ω) * (θ + 2 * S n ω)) / (S n ω ^ 2 * θ ^ 2) := by
          rw [inv_eq_one_div, div_pow, one_pow]; field_simp [hS_ne, hθ.ne']; ring
        rw [hfrac, abs_div, abs_mul,
          abs_of_nonneg (a := S n ω ^ 2 * θ ^ 2) (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
          show θ - 2 * S n ω = -(2 * (S n ω - θ / 2)) by ring, abs_neg, abs_mul,
          abs_of_pos two_pos]
      have hnum : (2 * |S n ω - θ / 2|) * |θ + 2 * S n ω| ≤
          (2 * |S n ω - θ / 2|) * (5 * θ / 2) :=
        mul_le_mul_of_nonneg_left (by rw [abs_of_pos (by linarith)]; linarith) (by positivity)
      have hden : θ ^ 4 / 16 ≤ S n ω ^ 2 * θ ^ 2 := by
        have hsq : θ ^ 2 / 16 ≤ S n ω ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg θ)]
      have hbound : dist (T n ω) (4 / θ ^ 2) < ε := by
        rw [Real.dist_eq]; dsimp [T]; rw [hdiff]
        calc (2 * |S n ω - θ / 2|) * |θ + 2 * S n ω| / (S n ω ^ 2 * θ ^ 2)
            ≤ (2 * |S n ω - θ / 2|) * (5 * θ / 2) / (θ ^ 4 / 16) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 80 * |S n ω - θ / 2| / θ ^ 3 := by field_simp [hθ.ne']; ring
          _ < 80 * (ε * θ ^ 3 / 160) / θ ^ 3 :=
              div_lt_div_of_pos_right (by linarith) (by positivity)
          _ = ε / 2 := by field_simp [hθ.ne']; ring
          _ < ε := half_lt_self hε
      exact (not_le_of_gt hbound) hω
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hS_lim δ hδ)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ measureReal_mono (hsub n))
  refine ⟨htend, fun hne hcons ↦ ?_⟩
  have hdiff_pos : 0 < |4 / θ ^ 2 - θ| := abs_pos.mpr fun h ↦ hne (by
    have : 4 / θ ^ 2 * θ ^ 2 = θ * θ ^ 2 := by rw [sub_eq_zero.mp h]
    field_simp [hθ.ne'] at this; linarith)
  set η := |4 / θ ^ 2 - θ| / 2
  have hη : 0 < η := half_pos hdiff_pos
  have hcover : ∀ n, Set.univ ⊆ {ω | η ≤ |T n ω - 4 / θ ^ 2|} ∪ {ω | η ≤ |T n ω - θ|} := by
    intro n ω _; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have htri := abs_sub_le (4 / θ ^ 2) (T n ω) θ
    rw [abs_sub_comm (4 / θ ^ 2) (T n ω)] at htri
    dsimp [η] at hnot; linarith [hnot.1, hnot.2, htri]
  have hle1 : ∀ n, (1 : ℝ) ≤
      P.real {ω | η ≤ |T n ω - 4 / θ ^ 2|} + P.real {ω | η ≤ |T n ω - θ|} := fun n ↦ by
    calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ ≤ P.real ({ω | η ≤ |T n ω - 4 / θ ^ 2|} ∪ {ω | η ≤ |T n ω - θ|}) :=
          measureReal_mono (hcover n)
      _ ≤ _ := measureReal_union_le _ _
  have hlim0 : Tendsto (fun n ↦ P.real {ω | η ≤ |T n ω - 4 / θ ^ 2|} +
      P.real {ω | η ≤ |T n ω - θ|}) atTop (𝓝 (0 + 0)) :=
    ((tendstoInMeasure_iff_measureReal_dist.mp htend η hη).congr fun n ↦ by
      simp only [Real.dist_eq]).add ((isConsistentInProb_iff_measureReal T θ).mp hcons η hη)
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds hlim0 hle1]

end UniformConsistencyExamples
end Consistency

end Papers.arxiv_2401_08622
