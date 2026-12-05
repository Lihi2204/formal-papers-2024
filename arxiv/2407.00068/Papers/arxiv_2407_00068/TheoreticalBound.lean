module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Siong Yow, Chunbo Li, "D&A: Resource
   Optimisation in Personalised PageRank Computations Using Multi-Core Machines",
   arXiv:2407.00068 (v1), https://arxiv.org/abs/2407.00068. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2407_00068.DivideAndAllocate
public import Papers.arxiv_2407_00068.ProblemAndSampleSize
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Theoretical Baseline Core Bound via Hoeffding's Inequality

This module formalizes Section III.B (`sec:theoretical_cound`) and the analytical upper-bound
sensitivity observations of Section IV.B (`sec:results`) of `arXiv:2407.00068v1` (*D&A: Resource
Optimisation in Personalised PageRank Computations Using Multi-Core Machines* by Kai Siong Yow
and Chunbo Li), using only standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2407.00068».sampleMeanTime`: The sample mean processing time
  $\bar{t_k} = \frac{1}{k} \sum_{i=1}^k t_i$ across $k$ sample queries.
* `Papers.«arxiv-2407.00068».hoeffdingTailBound` and
  `Papers.«arxiv-2407.00068».hoeffdingTailBound_eq`: The two-sided Hoeffding tail bound
  $2 \exp \left(-\frac{2 k^2 \lambda^2}{k \hat{t}^2}\right) =
  2 \exp \left(-\frac{2 k \lambda^2}{\hat{t}^2}\right)$ from the proof of Lemma 2.
* `Papers.«arxiv-2407.00068».measureReal_abs_sampleMeanTime_sub_ge_le_hoeffdingTailBound`:
  Measure-theoretic two-sided Hoeffding inequality
  $P(\lvert \bar{t_k} - E[t] \rvert \ge \lambda) \le
  2 \exp \left(-\frac{2 k^2 \lambda^2}{k \hat{t}^2}\right)$ for $k$ independent query times
  bounded in $[0, \hat{t}]$ with common expectation $E[t]$.
* `Papers.«arxiv-2407.00068».hoeffdingRadius` and
  `Papers.«arxiv-2407.00068».hoeffdingCoreBound`: The Hoeffding deviation radius
  $\sqrt{\frac{\hat{t}^2 \ln(2 / p_f)}{2 k}}$ and theoretical baseline core formula
  $\frac{\mathcal{X}}{\mathcal{T}} \left(\bar{t_k} +
  \sqrt{\frac{\hat{t}^2 \ln(2 / p_f)}{2 k}}\right)$ from Lemma 2, Equation (5).
* `Papers.«arxiv-2407.00068».hoeffdingTailBound_le_iff_radius_le` and
  `Papers.«arxiv-2407.00068».lemma_hoeffdings_inequality_algebraic_iff`: The step-by-step
  equivalence in lines 261–266 of the proof of Lemma 2 equating
  $2 \exp \left(-\frac{2 k (\frac{\mathcal{T} \mathcal{C}}{\mathcal{X}} - \bar{t_k})^2}
  {\hat{t}^2}\right) \le p_f$ (with $\bar{t_k} \le \frac{\mathcal{T} \mathcal{C}}{\mathcal{X}}$)
  to Equation (5), $\mathcal{C} \ge \frac{\mathcal{X}}{\mathcal{T}} \left(\bar{t_k} +
  \sqrt{\frac{\hat{t}^2 \ln(2 / p_f)}{2 k}}\right)$.
* `Papers.«arxiv-2407.00068».lemma_hoeffdings_inequality_confidence_guarantee`: The probabilistic
  confidence guarantee showing that any random core allocation $\mathcal{C}(\omega)$ satisfying
  Equation (5) meets the workload constraint $\frac{\mathcal{X} \cdot E[t]}{\mathcal{C}(\omega)}
  \le \mathcal{T}$ of Equation (6) (`eqn:constraint`) with probability at least $1 - p_f$.
* `Papers.«arxiv-2407.00068».lemma_hoeffdings_inequality_not_necessary_counterexample`: Genuine
  non-constant i.i.d. product probability-space counterexample on `Fin 2 → Bool` showing that
  Problem 1's minimum feasible core count `C = 1` satisfies Equation (6) with probability $1$
  while violating Equation (5) strictly at every sample outcome.
* `Papers.«arxiv-2407.00068».lemma_hoeffdings_inequality_nonvacuous_witness`: Non-vacuity witness
  on the same non-constant i.i.d. product probability space showing that all hypotheses of
  `lemma_hoeffdings_inequality_confidence_guarantee` hold jointly and yield Equation (6).
* `Papers.«arxiv-2407.00068».hoeffdingRadius_mono_upperBound`,
  `Papers.«arxiv-2407.00068».hoeffdingCoreBound_mono_upperBound`,
  `Papers.«arxiv-2407.00068».hoeffdingCoreBound_le_of_smaller_upperBound`, and
  `Papers.«arxiv-2407.00068».hoeffdingCoreBound_nonmonotone_queries_example`: Analytical
  sensitivity of Equation (5) to the query-time upper bound $\hat{t}$ in Section IV.B.

## Source correspondence

* `lem:hoeffdings_inequality`, `eqn:hoeffdings_inequality`, and `eqn:constraint` (Section III.B,
  Lemma 2 and Equations (5)–(6), lines 238–268 of `arXiv:2407.00068v1`):
  `sampleMeanTime`, `hoeffdingTailBound`, `hoeffdingRadius`, `hoeffdingCoreBound`,
  `measureReal_abs_sampleMeanTime_sub_ge_le_hoeffdingTailBound`,
  `hoeffdingTailBound_le_iff_radius_le`, `lemma_hoeffdings_inequality_algebraic_iff`,
  `lemma_hoeffdings_inequality_confidence_guarantee`,
  `lemma_hoeffdings_inequality_not_necessary_counterexample`,
  `lemma_hoeffdings_inequality_nonvacuous_witness`.
* `sec:results` (Section IV.B, line 335 of `arXiv:2407.00068v1`):
  `hoeffdingRadius_mono_upperBound`, `hoeffdingCoreBound_mono_upperBound`,
  `hoeffdingCoreBound_le_of_smaller_upperBound`,
  `hoeffdingCoreBound_nonmonotone_queries_example`.

## Formalization notes

In `arXiv:2407.00068v1`, Lemma 2 (`lem:hoeffdings_inequality`, lines 238–268) states Equation (5)
as a lower bound on $\mathcal{C}$ in Problem 1 subject to the probabilistic constraint
$P(\frac{\mathcal{X} \cdot E[t]}{\mathcal{C}} \le \mathcal{T}) \ge 1 - p_f$ of Equation (6)
(`eqn:constraint`). In the proof (lines 257–266), the authors upper-bound the deviation tail
$P(\lvert \bar{t_k} - E[t] \rvert \ge \lambda)$ by Hoeffding's bound
$2 \exp(-\frac{2 k \lambda^2}{\hat{t}^2})$ and solve
$2 \exp(-\frac{2 k (\frac{\mathcal{T}\mathcal{C}}{\mathcal{X}} - \bar{t_k})^2}{\hat{t}^2}) \le p_f$
for $\mathcal{C}$. Because Hoeffding's inequality is an upper bound on the deviation tail,
Equation (5) is a sufficient upper-confidence baseline guaranteeing Equation (6)
(`lemma_hoeffdings_inequality_confidence_guarantee`) and is equivalent to the Hoeffding tail
inequality in line 262 (`lemma_hoeffdings_inequality_algebraic_iff`), rather than a necessary
lower bound on every $\mathcal{C}$ satisfying Equation (6) or on Problem 1's minimum feasible
core count (`lemma_hoeffdings_inequality_not_necessary_counterexample`). In addition, line 256
writes $\bar{t_k} = \frac{1}{k} \sum_{i=0}^k t_i$ for the $k$ sample times $t_1, t_2, \dots, t_k$
($k$ summands indexed over `Fin k`). See `Papers/arxiv-2407.00068/README.md`.
-/

public section

namespace Papers.arxiv_2407_00068

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

/-! ## Section III.B: Sample Mean, Hoeffding Tail Bound, and Baseline Core Formula -/

/-- Average processing time $\bar{t_k} = \frac{1}{k} \sum_{i=1}^k t_i$ of $k$ sample queries
in Lemma 2 (`lem:hoeffdings_inequality`, line 256). -/
noncomputable def sampleMeanTime {k : ℕ} (t : Fin k → ℝ) : ℝ :=
  (∑ i : Fin k, t i) / (k : ℝ)

theorem sampleMeanTime_def {k : ℕ} (t : Fin k → ℝ) :
    sampleMeanTime t = (∑ i : Fin k, t i) / (k : ℝ) := by
  rfl

/-- The sample mean processing time coincides with `sampleAvgTime 1 t` from Algorithm 2 when
$c = 1$ preprocessing core is used. -/
@[simp]
theorem sampleMeanTime_eq_sampleAvgTime_one {k : ℕ} (t : Fin k → ℝ) :
    sampleMeanTime t = sampleAvgTime 1 t := by
  rw [sampleMeanTime, sampleAvgTime_one, samplePreprocessTime_def]

/-- If every sample query time $t_i$ lies in $[0, \hat{t}]$ and $k > 0$, then the sample mean
$\bar{t_k}$ also lies in $[0, \hat{t}]$. -/
theorem sampleMeanTime_mem_Icc {k : ℕ} (hk : 0 < k) {tHat : ℝ} (t : Fin k → ℝ)
    (ht : ∀ i : Fin k, t i ∈ Set.Icc 0 tHat) :
    sampleMeanTime t ∈ Set.Icc 0 tHat := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [sampleMeanTime, Set.mem_Icc]
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (ht i).1) hkR.le, ?_⟩
  rw [div_le_iff₀ hkR]
  calc
    ∑ i : Fin k, t i ≤ ∑ _i : Fin k, tHat := Finset.sum_le_sum fun i _ ↦ (ht i).2
    _ = tHat * (k : ℝ) := by simp [mul_comm]

/-- Two-sided Hoeffding tail bound $2 \exp \left(-\frac{2 k^2 \lambda^2}{k \hat{t}^2}\right)$
appearing in line 258 of the proof of Lemma 2 (`lem:hoeffdings_inequality`). -/
noncomputable def hoeffdingTailBound (k : ℕ) (tHat lam : ℝ) : ℝ :=
  2 * exp (-(2 * (k : ℝ) ^ 2 * lam ^ 2) / ((k : ℝ) * tHat ^ 2))

theorem hoeffdingTailBound_def (k : ℕ) (tHat lam : ℝ) :
    hoeffdingTailBound k tHat lam =
      2 * exp (-(2 * (k : ℝ) ^ 2 * lam ^ 2) / ((k : ℝ) * tHat ^ 2)) := by
  rfl

/-- For $k > 0$, cancelling $k$ in the numerator and denominator of `hoeffdingTailBound` yields
$2 \exp \left(-\frac{2 k \lambda^2}{\hat{t}^2}\right)$ as used in line 262 of
`arXiv:2407.00068v1`. -/
theorem hoeffdingTailBound_eq {k : ℕ} (hk : 0 < k) (tHat lam : ℝ) :
    hoeffdingTailBound k tHat lam = 2 * exp (-(2 * (k : ℝ) * lam ^ 2) / tHat ^ 2) := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [hoeffdingTailBound]
  congr 2
  calc
    -(2 * (k : ℝ) ^ 2 * lam ^ 2) / ((k : ℝ) * tHat ^ 2) =
        ((k : ℝ) * -(2 * (k : ℝ) * lam ^ 2)) / ((k : ℝ) * tHat ^ 2) := by ring
    _ = -(2 * (k : ℝ) * lam ^ 2) / tHat ^ 2 := mul_div_mul_left _ _ hkR

/-- Deviation radius $\sqrt{\frac{\hat{t}^2 \ln(2 / p_f)}{2 k}}$ from Lemma 2
(`lem:hoeffdings_inequality`, Equations (5) and line 264). -/
noncomputable def hoeffdingRadius (tHat pFail : ℝ) (k : ℕ) : ℝ :=
  sqrt ((tHat ^ 2 * log (2 / pFail)) / (2 * (k : ℝ)))

theorem hoeffdingRadius_def (tHat pFail : ℝ) (k : ℕ) :
    hoeffdingRadius tHat pFail k = sqrt ((tHat ^ 2 * log (2 / pFail)) / (2 * (k : ℝ))) := by
  rfl

/-- `hoeffdingRadius` is always nonnegative. -/
theorem hoeffdingRadius_nonneg (tHat pFail : ℝ) (k : ℕ) :
    0 ≤ hoeffdingRadius tHat pFail k :=
  sqrt_nonneg _

/-- Theoretical baseline core bound
$\frac{\mathcal{X}}{\mathcal{T}} \cdot \left(\bar{t_k} +
\sqrt{\frac{\hat{t}^2 \ln(2 / p_f)}{2 k}}\right)$ from Lemma 2, Equation (5)
(`eqn:hoeffdings_inequality`). -/
noncomputable def hoeffdingCoreBound (X k : ℕ) (T tBar tHat pFail : ℝ) : ℝ :=
  ((X : ℝ) / T) * (tBar + hoeffdingRadius tHat pFail k)

theorem hoeffdingCoreBound_def (X k : ℕ) (T tBar tHat pFail : ℝ) :
    hoeffdingCoreBound X k T tBar tHat pFail =
      ((X : ℝ) / T) * (tBar + hoeffdingRadius tHat pFail k) := by
  rfl

/-! ## Measure-Theoretic Proof of Hoeffding's Inequality for the Sample Mean -/

/-- **Hoeffding's inequality for the sample mean** (line 258 in the proof of Lemma 2,
`lem:hoeffdings_inequality`): let `queryVar : Fin k → Ω → ℝ` be $k > 0$ mutually independent
random query processing times on a probability space $(\Omega, \mu)$, each almost surely bounded
in $[0, \hat{t}]$ ($\hat{t} \ge 0$) with common expectation $\mu[\text{queryVar } i] =
\mu_{\mathrm{mean}}$. Then for every threshold $\lambda \ge 0$,
$$P\left(\lvert \bar{t_k} - E[t] \rvert \ge \lambda\right) \le
  2 \exp \left(-\frac{2 k^2 \lambda^2}{k \hat{t}^2}\right).$$ -/
theorem measureReal_abs_sampleMeanTime_sub_ge_le_hoeffdingTailBound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) {tHat μMean lam : ℝ} (htHat : 0 ≤ tHat) (hlam : 0 ≤ lam)
    (queryVar : Fin k → Ω → ℝ) (hindep : iIndepFun queryVar μ)
    (hmeas : ∀ i : Fin k, AEMeasurable (queryVar i) μ)
    (hbound : ∀ i : Fin k, ∀ᵐ ω ∂μ, queryVar i ω ∈ Set.Icc 0 tHat)
    (hmean : ∀ i : Fin k, ∫ ω, queryVar i ω ∂μ = μMean) :
    μ.real {ω | lam ≤ |sampleMeanTime (fun i ↦ queryVar i ω) - μMean|} ≤
      hoeffdingTailBound k tHat lam := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let c : ℝ≥0 := (‖tHat - 0‖₊ / 2) ^ 2
  have hc_coe : (c : ℝ) = tHat ^ 2 / 4 := by
    change (((‖tHat - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = tHat ^ 2 / 4
    push_cast
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg htHat]
    ring
  have hsubG_each :
      ∀ i ∈ (Finset.univ : Finset (Fin k)),
        HasSubgaussianMGF (fun ω ↦ queryVar i ω - μMean) c μ := by
    intro i _
    have hsub := hasSubgaussianMGF_of_mem_Icc (μ := μ) (hmeas i) (hbound i)
    rwa [hmean i] at hsub
  have hindep_centered : iIndepFun (fun i ω ↦ queryVar i ω - μMean) μ :=
    hindep.comp (fun _ x ↦ x - μMean) (fun _ ↦ measurable_id.sub_const μMean)
  have hsubG_sum :
      HasSubgaussianMGF (fun ω ↦ ∑ i : Fin k, (queryVar i ω - μMean))
        (∑ _i : Fin k, c) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hindep_centered hsubG_each
  have hε : 0 ≤ (k : ℝ) * lam := mul_nonneg hkR.le hlam
  have htail_pos := hsubG_sum.measure_ge_le hε
  have htail_neg := hsubG_sum.neg.measure_ge_le hε
  have hsum_eq : ∀ ω, sampleMeanTime (fun i ↦ queryVar i ω) - μMean =
      (∑ i : Fin k, (queryVar i ω - μMean)) / (k : ℝ) := by
    intro ω
    rw [sampleMeanTime, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hkR.ne']
  have hset_abs :
      {ω | lam ≤ |sampleMeanTime (fun i ↦ queryVar i ω) - μMean|} =
        {ω | (k : ℝ) * lam ≤ |∑ i : Fin k, (queryVar i ω - μMean)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hsum_eq ω, abs_div, abs_of_pos hkR, le_div_iff₀ hkR, mul_comm]
  have hexp_eq :
      exp (-((k : ℝ) * lam) ^ 2 / (2 * ((∑ _i : Fin k, c : ℝ≥0) : ℝ))) =
        exp (-(2 * (k : ℝ) * lam ^ 2) / tHat ^ 2) := by
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, hc_coe]
    have h2k : (k : ℝ) ≠ 0 := hkR.ne'
    calc
      -((k : ℝ) * lam) ^ 2 / (2 * ((k : ℝ) * (tHat ^ 2 / 4))) =
          ((k : ℝ) * -(2 * (k : ℝ) * lam ^ 2)) / ((k : ℝ) * tHat ^ 2) := by ring
      _ = -(2 * (k : ℝ) * lam ^ 2) / tHat ^ 2 := mul_div_mul_left _ _ h2k
  rw [hset_abs, hoeffdingTailBound_eq hk]
  calc
    μ.real {ω | (k : ℝ) * lam ≤ |∑ i : Fin k, (queryVar i ω - μMean)|} ≤
        μ.real {ω | (k : ℝ) * lam ≤ ∑ i : Fin k, (queryVar i ω - μMean)} +
          μ.real {ω | (k : ℝ) * lam ≤ -(∑ i : Fin k, (queryVar i ω - μMean))} :=
      TauCeti.measureReal_le_abs_le_add
    _ ≤ exp (-((k : ℝ) * lam) ^ 2 / (2 * ((∑ _i : Fin k, c : ℝ≥0) : ℝ))) +
          exp (-((k : ℝ) * lam) ^ 2 / (2 * ((∑ _i : Fin k, c : ℝ≥0) : ℝ))) :=
      add_le_add htail_pos htail_neg
    _ = 2 * exp (-(2 * (k : ℝ) * lam ^ 2) / tHat ^ 2) := by
      rw [hexp_eq]
      ring

/-! ## Section III.B: Algebraic and Probabilistic Derivations of Lemma 2 (Equations (5) and (6)) -/

/-- Lines 262–264 in the proof of Lemma 2 (`lem:hoeffdings_inequality`): for $k > 0$,
$\hat{t} > 0$, $0 < p_f$, and $\lambda \ge 0$, the Hoeffding tail condition
$2 \exp \left(-\frac{2 k \lambda^2}{\hat{t}^2}\right) \le p_f$ is equivalent to
$\frac{2 k \lambda^2}{\hat{t}^2} \ge \ln(2 / p_f)$ and to
$\lambda \ge \sqrt{\frac{\hat{t}^2 \ln(2 / p_f)}{2 k}}$. -/
theorem hoeffdingTailBound_le_iff_radius_le {k : ℕ} (hk : 0 < k) {tHat pFail lam : ℝ}
    (htHat : 0 < tHat) (hp0 : 0 < pFail) (hlam : 0 ≤ lam) :
    (hoeffdingTailBound k tHat lam ≤ pFail ↔
      log (2 / pFail) ≤ (2 * (k : ℝ) * lam ^ 2) / tHat ^ 2) ∧
    (log (2 / pFail) ≤ (2 * (k : ℝ) * lam ^ 2) / tHat ^ 2 ↔
      hoeffdingRadius tHat pFail k ≤ lam) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h2k : 0 < 2 * (k : ℝ) := by positivity
  have ht2 : 0 < tHat ^ 2 := sq_pos_of_pos htHat
  have hdiv_pos : 0 < pFail / 2 := by positivity
  have hlog_inv : log (pFail / 2) = -log (2 / pFail) := by
    rw [← log_inv, inv_div]
  refine ⟨?_, ?_⟩
  · rw [hoeffdingTailBound_eq hk, neg_div]
    constructor
    · intro h
      have hexp : exp (-((2 * (k : ℝ) * lam ^ 2) / tHat ^ 2)) ≤ exp (log (pFail / 2)) := by
        rw [exp_log hdiv_pos]
        linarith
      have hlog := exp_le_exp.mp hexp
      linarith
    · intro h
      have hle : -((2 * (k : ℝ) * lam ^ 2) / tHat ^ 2) ≤ log (pFail / 2) := by linarith
      have hexp : exp (-((2 * (k : ℝ) * lam ^ 2) / tHat ^ 2)) ≤ pFail / 2 := by
        rw [← exp_log hdiv_pos]
        exact exp_le_exp.mpr hle
      linarith
  · rw [hoeffdingRadius, sqrt_le_left hlam]
    constructor
    · intro h
      rw [div_le_iff₀ h2k]
      have hmul := (le_div_iff₀ ht2).mp h
      linarith
    · intro h
      rw [le_div_iff₀ ht2]
      have hmul := (div_le_iff₀ h2k).mp h
      linarith

/-- **Algebraic derivation of Lemma 2 (`lem:hoeffdings_inequality`, lines 260–266)**:
setting $\lambda = \frac{\mathcal{T} \mathcal{C}}{\mathcal{X}} - \bar{t_k} \ge 0$ with
$\mathcal{X} > 0$, $\mathcal{T} > 0$, $k > 0$, $\hat{t} > 0$, and $0 < p_f$, the Hoeffding
tail condition
$2 \exp \left(-\frac{2 k (\frac{\mathcal{T} \mathcal{C}}{\mathcal{X}} - \bar{t_k})^2}
{\hat{t}^2}\right) \le p_f$ holds if and only if Equation (5) (`eqn:hoeffdings_inequality`) holds:
$$\mathcal{C} \ge \frac{\mathcal{X}}{\mathcal{T}} \cdot \left(\bar{t_k} +
  \sqrt{\frac{\hat{t}^2 \ln(2 / p_f)}{2 k}}\right).$$ -/
theorem lemma_hoeffdings_inequality_algebraic_iff {X k : ℕ} (hX : 0 < X) (hk : 0 < k)
    {T C tBar tHat pFail : ℝ} (hT : 0 < T) (htHat : 0 < tHat) (hp0 : 0 < pFail)
    (hlam : tBar ≤ (T * C) / (X : ℝ)) :
    hoeffdingTailBound k tHat ((T * C) / (X : ℝ) - tBar) ≤ pFail ↔
      hoeffdingCoreBound X k T tBar tHat pFail ≤ C := by
  have hXR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hlam0 : 0 ≤ (T * C) / (X : ℝ) - tBar := sub_nonneg.mpr hlam
  have hchain := hoeffdingTailBound_le_iff_radius_le hk htHat hp0 hlam0
  rw [hchain.1, hchain.2, hoeffdingCoreBound]
  constructor
  · intro h
    have hsum : tBar + hoeffdingRadius tHat pFail k ≤ (T * C) / (X : ℝ) := by linarith
    have hmul := (le_div_iff₀ hXR).mp hsum
    have hdiv : ((X : ℝ) * (tBar + hoeffdingRadius tHat pFail k)) / T ≤ C := by
      rw [div_le_iff₀ hT]
      linarith
    calc
      ((X : ℝ) / T) * (tBar + hoeffdingRadius tHat pFail k) =
          ((X : ℝ) * (tBar + hoeffdingRadius tHat pFail k)) / T := by ring
      _ ≤ C := hdiv
  · intro h
    have hmul : (X : ℝ) * (tBar + hoeffdingRadius tHat pFail k) ≤ T * C := by
      have h' : ((X : ℝ) * (tBar + hoeffdingRadius tHat pFail k)) / T ≤ C := by
        calc
          ((X : ℝ) * (tBar + hoeffdingRadius tHat pFail k)) / T =
              ((X : ℝ) / T) * (tBar + hoeffdingRadius tHat pFail k) := by ring
          _ ≤ C := h
      have := (div_le_iff₀ hT).mp h'
      linarith
    have hdiv : tBar + hoeffdingRadius tHat pFail k ≤ (T * C) / (X : ℝ) := by
      rw [le_div_iff₀ hXR]
      linarith
    linarith

/-- **Probabilistic confidence guarantee of Lemma 2 (`lem:hoeffdings_inequality`) and Equation (6)
(`eqn:constraint`)**: let `queryVar : Fin k → Ω → ℝ` be $k > 0$ independent sample query
processing times on a probability space $(\Omega, \mu)$, each a.e. bounded in $[0, \hat{t}]$
($\hat{t} > 0$) with common expected value $E[t] = \mu_{\mathrm{mean}}$. If $\mathcal{T} > 0$,
$0 < p_f$, and $\mathcal{C} : \Omega \to \mathbb{R}$ is any core allocation satisfying
Equation (5) (`hoeffdingCoreBound X k T (sampleMeanTime (fun i ↦ queryVar i ω)) tHat pFail ≤ C ω`)
and $\mathcal{C}(\omega) > 0$, then the workload constraint of Equation (6) (`eqn:constraint`)
holds with probability at least $1 - p_f$:
$$P\left(\frac{\mathcal{X} \cdot E[t]}{\mathcal{C}} \le \mathcal{T}\right) \ge 1 - p_f.$$ -/
theorem lemma_hoeffdings_inequality_confidence_guarantee
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X k : ℕ} (hk : 0 < k) {T tHat μMean pFail : ℝ} (hT : 0 < T) (htHat : 0 < tHat)
    (hp0 : 0 < pFail)
    (queryVar : Fin k → Ω → ℝ) (hindep : iIndepFun queryVar μ)
    (hmeas : ∀ i : Fin k, AEMeasurable (queryVar i) μ)
    (hbound : ∀ i : Fin k, ∀ᵐ ω ∂μ, queryVar i ω ∈ Set.Icc 0 tHat)
    (hmean : ∀ i : Fin k, ∫ ω, queryVar i ω ∂μ = μMean)
    (C : Ω → ℝ) (hC_pos : ∀ ω, 0 < C ω)
    (hC_bound : ∀ ω,
      hoeffdingCoreBound X k T (sampleMeanTime (fun i ↦ queryVar i ω)) tHat pFail ≤ C ω) :
    1 - pFail ≤ μ.real {ω | ((X : ℝ) * μMean) / C ω ≤ T} := by
  let lam := hoeffdingRadius tHat pFail k
  have hlam : 0 ≤ lam := hoeffdingRadius_nonneg tHat pFail k
  have htail_eq : hoeffdingTailBound k tHat lam ≤ pFail := by
    have hchain := hoeffdingTailBound_le_iff_radius_le hk htHat hp0 hlam
    exact hchain.1.mpr (hchain.2.mpr (le_refl lam))
  have hhoeff :=
    measureReal_abs_sampleMeanTime_sub_ge_le_hoeffdingTailBound μ hk htHat.le hlam
      queryVar hindep hmeas hbound hmean
  have htail_le :
      μ.real {ω | lam ≤ |sampleMeanTime (fun i ↦ queryVar i ω) - μMean|} ≤ pFail :=
    hhoeff.trans htail_eq
  have hsubset :
      {ω | ((X : ℝ) * μMean) / C ω ≤ T}ᶜ ⊆
        {ω | lam ≤ |sampleMeanTime (fun i ↦ queryVar i ω) - μMean|} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    have hCw : 0 < C ω := hC_pos ω
    have hXM : T * C ω < (X : ℝ) * μMean := by
      have := (lt_div_iff₀ hCw).mp hω
      linarith
    have hCB := hC_bound ω
    rw [hoeffdingCoreBound] at hCB
    have hmul : (X : ℝ) * (sampleMeanTime (fun i ↦ queryVar i ω) + lam) ≤ T * C ω := by
      have h1 := mul_le_mul_of_nonneg_left hCB hT.le
      have h2 : T * (((X : ℝ) / T) * (sampleMeanTime (fun i ↦ queryVar i ω) + lam)) =
          (X : ℝ) * (sampleMeanTime (fun i ↦ queryVar i ω) + lam) := by
        field_simp [hT.ne']
      linarith
    have hXlt :
        (X : ℝ) * (sampleMeanTime (fun i ↦ queryVar i ω) + lam) < (X : ℝ) * μMean :=
      hmul.trans_lt hXM
    have hXpos : (0 : ℝ) < (X : ℝ) := by
      by_contra hX0
      have hXeq : (X : ℝ) = 0 := le_antisymm (not_lt.mp hX0) (Nat.cast_nonneg X)
      rw [hXeq, zero_mul, zero_mul] at hXlt
      exact lt_irrefl 0 hXlt
    have hlt_mean : sampleMeanTime (fun i ↦ queryVar i ω) + lam < μMean :=
      lt_of_mul_lt_mul_left hXlt hXpos.le
    have hdiff : lam ≤ -(sampleMeanTime (fun i ↦ queryVar i ω) - μMean) := by linarith
    exact hdiff.trans (neg_le_abs _)
  have hcompl_le :
      μ.real {ω | ((X : ℝ) * μMean) / C ω ≤ T}ᶜ ≤ pFail :=
    (measureReal_mono hsubset).trans htail_le
  have huniv :
      1 ≤ μ.real {ω | ((X : ℝ) * μMean) / C ω ≤ T} +
        μ.real {ω | ((X : ℝ) * μMean) / C ω ≤ T}ᶜ := by
    have hprob : μ.real Set.univ = 1 := probReal_univ
    rw [← hprob, ← Set.union_compl_self {ω | ((X : ℝ) * μMean) / C ω ≤ T}]
    exact measureReal_union_le _ _
  linarith

private theorem isProbabilityMeasure_uniformBool :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self]

private theorem isProbabilityMeasure_piUniformBool :
    IsProbabilityMeasure
      (Measure.pi (fun _ : Fin 2 ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))) := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformBool
  infer_instance

private theorem iIndepFun_boolQueryVar :
    iIndepFun (fun (i : Fin 2) (ω : Fin 2 → Bool) ↦ if ω i then (3 / 4 : ℝ) else 1 / 4)
      (Measure.pi (fun _ : Fin 2 ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))) := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformBool
  exact iIndepFun_pi (X := fun (_ : Fin 2) (b : Bool) ↦ if b then (3 / 4 : ℝ) else 1 / 4)
    fun _ ↦ (measurable_of_countable _).aemeasurable

private theorem identDistrib_boolQueryVar (i j : Fin 2) :
    IdentDistrib
      (fun ω : Fin 2 → Bool ↦ if ω i then (3 / 4 : ℝ) else 1 / 4)
      (fun ω : Fin 2 → Bool ↦ if ω j then (3 / 4 : ℝ) else 1 / 4)
      (Measure.pi (fun _ : Fin 2 ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)))
      (Measure.pi (fun _ : Fin 2 ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))) := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformBool
  let ν : Fin 2 → Measure Bool := fun _ ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)
  have heval : IdentDistrib (Function.eval i) (Function.eval j) (Measure.pi ν) (Measure.pi ν) :=
    { aemeasurable_fst := (measurable_pi_apply i).aemeasurable
      aemeasurable_snd := (measurable_pi_apply j).aemeasurable
      map_eq := by
        rw [(measurePreserving_eval ν i).map_eq, (measurePreserving_eval ν j).map_eq] }
  exact heval.comp (u := fun b : Bool ↦ if b then (3 / 4 : ℝ) else 1 / 4)
    (measurable_of_countable _)

private theorem integral_boolQueryVar (i : Fin 2) :
    ∫ ω : Fin 2 → Bool, (if ω i then (3 / 4 : ℝ) else 1 / 4)
      ∂(Measure.pi (fun _ : Fin 2 ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))) =
      1 / 2 := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformBool
  let ν : Fin 2 → Measure Bool := fun _ ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)
  let f : Bool → ℝ := fun b ↦ if b then 3 / 4 else 1 / 4
  have hmp : MeasurePreserving (Function.eval i) (Measure.pi ν) (ν i) :=
    measurePreserving_eval ν i
  have hmap : ∫ ω, f (ω i) ∂(Measure.pi ν) = ∫ b, f b ∂(ν i) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable]
  rw [hmap, integral_fintype Integrable.of_finite]
  simp only [ν, f, Fintype.sum_bool, Measure.real_def,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_bool, Nat.cast_ofNat, smul_eq_mul]
  norm_num

private theorem one_lt_hoeffdingCoreBound_boolQueryVar (ω : Fin 2 → Bool) :
    (1 : ℝ) <
      hoeffdingCoreBound 10 2 5
        (sampleMeanTime (fun i : Fin 2 ↦ if ω i then (3 / 4 : ℝ) else 1 / 4)) 1 (1 / 2) := by
  have hmean_ge :
      (1 / 4 : ℝ) ≤ sampleMeanTime (fun i : Fin 2 ↦ if ω i then (3 / 4 : ℝ) else 1 / 4) := by
    rw [sampleMeanTime_def, Fin.sum_univ_two]
    cases ω 0 <;> cases ω 1 <;> norm_num
  have hlog4 : log (2 / (1 / 2 : ℝ)) = 2 * log 2 := by
    have h4 : (2 : ℝ) / (1 / 2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, log_pow]
    norm_num
  have hrad_gt : (1 / 2 : ℝ) < hoeffdingRadius 1 (1 / 2) 2 := by
    rw [hoeffdingRadius_def, lt_sqrt (by norm_num), hlog4]
    have hlog2 : (0.6931471803 : ℝ) < log 2 := log_two_gt_d9
    norm_num
    linarith
  rw [hoeffdingCoreBound_def]
  linarith

/-- Counterexample on Lemma 2 (`lem:hoeffdings_inequality`): because Hoeffding's
inequality is an upper bound on the deviation tail probability, satisfying Equation (6)
($P(\frac{\mathcal{X} \cdot E[t]}{\mathcal{C}} \le \mathcal{T}) \ge 1 - p_f$) does not force
the minimum feasible core count $\mathcal{C}$ of Problem 1 to be at least the Hoeffding upper
confidence bound of Equation (5). On the uniform product probability space
`Ω := Fin 2 → Bool` with non-constant i.i.d. query times taking values $1/4$ and $3/4$ with
probability $1/2$ each ($E[t] = 1/2$, bounded in $[0, 1]$), $\mathcal{X} = 10$, $k = 2$,
$\mathcal{T} = 5$, $\hat{t} = 1$, $p_f = 1/2$, and concrete workload `queryTime` having five
queries of duration $1/4$ and five of duration $3/4$, $\mathcal{C} = 1$ is the exact Problem 1
minimum feasible core count and satisfies Equation (6) with probability $1 \ge 1 - p_f$, yet
Equation (5) exceeds $1 = \mathcal{C}$ strictly at every sample outcome $\omega$. -/
theorem lemma_hoeffdings_inequality_not_necessary_counterexample :
    let μ : Measure (Fin 2 → Bool) :=
      Measure.pi (fun _ : Fin 2 ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
    let queryVar : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ if ω i then 3 / 4 else 1 / 4
    let X : ℕ := 10
    let k : ℕ := 2
    let T : ℝ := 5
    let tHat : ℝ := 1
    let pFail : ℝ := 1 / 2
    let μMean : ℝ := 1 / 2
    let C : ℕ := 1
    let queryTime : Fin 10 → ℝ := fun i ↦ if i.val < 5 then 1 / 4 else 3 / 4
    IsProbabilityMeasure μ ∧
      iIndepFun queryVar μ ∧
      (∀ i j : Fin 2, IdentDistrib (queryVar i) (queryVar j) μ μ) ∧
      queryVar 0 (fun _ ↦ false) ≠ queryVar 0 (fun _ ↦ true) ∧
      (∀ i : Fin 2, AEMeasurable (queryVar i) μ) ∧
      (∀ i : Fin 2, ∀ᵐ ω ∂μ, queryVar i ω ∈ Set.Icc 0 tHat) ∧
      (∀ i : Fin 2, ∫ ω, queryVar i ω ∂μ = μMean) ∧
      1 - pFail ≤ μ.real {_ω | ((X : ℝ) * μMean) / (C : ℝ) ≤ T} ∧
      IsMinFeasibleCoreCount queryTime T C ∧
      ∀ ω : Fin 2 → Bool,
        (C : ℝ) < hoeffdingCoreBound X k T (sampleMeanTime (fun i ↦ queryVar i ω)) tHat pFail := by
  dsimp only
  have hprob :
      IsProbabilityMeasure
        (Measure.pi (fun _ : Fin 2 ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))) :=
    isProbabilityMeasure_piUniformBool
  refine ⟨hprob, iIndepFun_boolQueryVar, identDistrib_boolQueryVar, by norm_num,
    fun _ ↦ (measurable_of_countable _).aemeasurable,
    fun i ↦ Filter.Eventually.of_forall fun ω ↦ by cases ω i <;> simp <;> norm_num,
    integral_boolQueryVar, ?_, ?_, ?_⟩
  · have huniv :
        {_ω : Fin 2 → Bool | (((10 : ℕ) : ℝ) * (1 / 2)) / ((1 : ℕ) : ℝ) ≤ 5} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      norm_num
    rw [huniv, probReal_univ]
    norm_num
  · rw [isMinFeasibleCoreCount_def]
    refine ⟨⟨fun _ ↦ ⟨0, by decide⟩, (isFeasibleCoreAllocation_def _ _ _).mpr ⟨by decide, ?_⟩⟩, ?_⟩
    · intro j
      fin_cases j
      have hfilt :
          Finset.univ.filter (fun _ : Fin 10 ↦ (⟨0, by decide⟩ : Fin 1) = ⟨0, by decide⟩) =
            Finset.univ := by
        simp
      rw [hfilt, Fin.sum_univ_def]
      norm_num [List.finRange]
    · rintro C' ⟨assign', hfeas'⟩
      exact (isFeasibleCoreAllocation_def _ _ _).mp hfeas' |>.1
  · intro ω
    simpa using one_lt_hoeffdingCoreBound_boolQueryVar ω

/-- Non-vacuity witness for `lemma_hoeffdings_inequality_confidence_guarantee`: on the uniform
product probability space `Fin 2 → Bool` with non-constant i.i.d. query times taking values $1/4$
and $3/4$, every hypothesis of `lemma_hoeffdings_inequality_confidence_guarantee` holds jointly
for the Equation (5) core allocation `C ω = hoeffdingCoreBound ...`, yielding the probabilistic
workload guarantee of Equation (6). -/
theorem lemma_hoeffdings_inequality_nonvacuous_witness :
    let μ : Measure (Fin 2 → Bool) :=
      Measure.pi (fun _ : Fin 2 ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
    let queryVar : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ if ω i then 3 / 4 else 1 / 4
    let X : ℕ := 10
    let k : ℕ := 2
    let T : ℝ := 5
    let tHat : ℝ := 1
    let pFail : ℝ := 1 / 2
    let μMean : ℝ := 1 / 2
    let C : (Fin 2 → Bool) → ℝ := fun ω ↦
      hoeffdingCoreBound X k T (sampleMeanTime (fun i ↦ queryVar i ω)) tHat pFail
    IsProbabilityMeasure μ ∧
      0 < k ∧ 0 < T ∧ 0 < tHat ∧ 0 < pFail ∧
      iIndepFun queryVar μ ∧
      (∀ i j : Fin 2, IdentDistrib (queryVar i) (queryVar j) μ μ) ∧
      queryVar 0 (fun _ ↦ false) ≠ queryVar 0 (fun _ ↦ true) ∧
      (∀ i : Fin 2, AEMeasurable (queryVar i) μ) ∧
      (∀ i : Fin 2, ∀ᵐ ω ∂μ, queryVar i ω ∈ Set.Icc 0 tHat) ∧
      (∀ i : Fin 2, ∫ ω, queryVar i ω ∂μ = μMean) ∧
      (∀ ω : Fin 2 → Bool, 0 < C ω) ∧
      (∀ ω : Fin 2 → Bool,
        hoeffdingCoreBound X k T (sampleMeanTime (fun i ↦ queryVar i ω)) tHat pFail ≤ C ω) ∧
      1 - pFail ≤ μ.real {ω | ((X : ℝ) * μMean) / C ω ≤ T} := by
  dsimp only
  have hprob :
      IsProbabilityMeasure
        (Measure.pi (fun _ : Fin 2 ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))) :=
    isProbabilityMeasure_piUniformBool
  have hmeas :
      ∀ i : Fin 2,
        AEMeasurable (fun ω : Fin 2 → Bool ↦ if ω i then (3 / 4 : ℝ) else 1 / 4)
          (Measure.pi (fun _ : Fin 2 ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))) :=
    fun _ ↦ (measurable_of_countable _).aemeasurable
  have hbound :
      ∀ i : Fin 2,
        ∀ᵐ ω ∂(Measure.pi (fun _ : Fin 2 ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))),
          (if ω i then (3 / 4 : ℝ) else 1 / 4) ∈ Set.Icc (0 : ℝ) 1 :=
    fun i ↦ Filter.Eventually.of_forall fun ω ↦ by cases ω i <;> simp <;> norm_num
  have hC_pos :
      ∀ ω : Fin 2 → Bool,
        0 < hoeffdingCoreBound 10 2 5
          (sampleMeanTime (fun i : Fin 2 ↦ if ω i then (3 / 4 : ℝ) else 1 / 4)) 1 (1 / 2) :=
    fun ω ↦ zero_lt_one.trans (one_lt_hoeffdingCoreBound_boolQueryVar ω)
  have hC_bound :
      ∀ ω : Fin 2 → Bool,
        hoeffdingCoreBound 10 2 5
          (sampleMeanTime (fun i : Fin 2 ↦ if ω i then (3 / 4 : ℝ) else 1 / 4)) 1 (1 / 2) ≤
        hoeffdingCoreBound 10 2 5
          (sampleMeanTime (fun i : Fin 2 ↦ if ω i then (3 / 4 : ℝ) else 1 / 4)) 1 (1 / 2) :=
    fun _ ↦ le_refl _
  refine ⟨hprob, by decide, by norm_num, by norm_num, by norm_num,
    iIndepFun_boolQueryVar, identDistrib_boolQueryVar, by norm_num,
    hmeas, hbound, integral_boolQueryVar, hC_pos, hC_bound, ?_⟩
  exact lemma_hoeffdings_inequality_confidence_guarantee
    (Measure.pi (fun _ : Fin 2 ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)))
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (fun i ω ↦ if ω i then 3 / 4 else 1 / 4) iIndepFun_boolQueryVar hmeas hbound
    integral_boolQueryVar
    (fun ω ↦ hoeffdingCoreBound 10 2 5
      (sampleMeanTime (fun i : Fin 2 ↦ if ω i then (3 / 4 : ℝ) else 1 / 4)) 1 (1 / 2))
    hC_pos hC_bound

/-! ## Section IV.B: Upper-Bound Sensitivity Analysis -/

/-- Section IV.B (line 335): a lower upper bound $\hat{t}_1 \le \hat{t}_2$ (with $0 \le \hat{t}_1$
and $0 < p_f \le 2$) yields a smaller Hoeffding deviation radius. -/
theorem hoeffdingRadius_mono_upperBound {tHat₁ tHat₂ pFail : ℝ} (k : ℕ)
    (ht₁ : 0 ≤ tHat₁) (ht : tHat₁ ≤ tHat₂) (hp0 : 0 < pFail) (hp2 : pFail ≤ 2) :
    hoeffdingRadius tHat₁ pFail k ≤ hoeffdingRadius tHat₂ pFail k := by
  rw [hoeffdingRadius, hoeffdingRadius]
  apply sqrt_le_sqrt
  have hlog : 0 ≤ log (2 / pFail) := log_nonneg ((one_le_div hp0).mpr hp2)
  have hsq : tHat₁ ^ 2 ≤ tHat₂ ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg ht₁, abs_of_nonneg (ht₁.trans ht)]; exact ht)
  have hnum : tHat₁ ^ 2 * log (2 / pFail) ≤ tHat₂ ^ 2 * log (2 / pFail) :=
    mul_le_mul_of_nonneg_right hsq hlog
  exact div_le_div_of_nonneg_right hnum (by positivity)

/-- Section IV.B (line 335): a lower upper bound $\hat{t}_1 \le \hat{t}_2$ on sample query running
times produces a smaller boundary in Equation (5) (`eqn:hoeffdings_inequality`). -/
theorem hoeffdingCoreBound_mono_upperBound (X k : ℕ) {T tBar tHat₁ tHat₂ pFail : ℝ}
    (hT : 0 < T) (ht₁ : 0 ≤ tHat₁) (ht : tHat₁ ≤ tHat₂) (hp0 : 0 < pFail) (hp2 : pFail ≤ 2) :
    hoeffdingCoreBound X k T tBar tHat₁ pFail ≤ hoeffdingCoreBound X k T tBar tHat₂ pFail := by
  rw [hoeffdingCoreBound, hoeffdingCoreBound]
  have hXT : 0 ≤ (X : ℝ) / T := div_nonneg (Nat.cast_nonneg X) hT.le
  have hrad := hoeffdingRadius_mono_upperBound k ht₁ ht hp0 hp2
  exact mul_le_mul_of_nonneg_left (by linarith) hXT

/-- Section IV.B (line 335): even when the number of queries increases ($\mathcal{X}_1 <
\mathcal{X}_2$), the required core bound in Equation (5) can be smaller or equal if the associated
query-time upper bound decreases ($\hat{t}_1 > \hat{t}_2$) sufficiently so that
$\mathcal{X}_2 (\bar{t}_2 + r(\hat{t}_2)) \le \mathcal{X}_1 (\bar{t}_1 + r(\hat{t}_1))$. -/
theorem hoeffdingCoreBound_le_of_smaller_upperBound {X₁ X₂ k : ℕ}
    {T tBar₁ tBar₂ tHat₁ tHat₂ pFail : ℝ} (hT : 0 < T)
    (hbalance :
      (X₂ : ℝ) * (tBar₂ + hoeffdingRadius tHat₂ pFail k) ≤
        (X₁ : ℝ) * (tBar₁ + hoeffdingRadius tHat₁ pFail k)) :
    hoeffdingCoreBound X₂ k T tBar₂ tHat₂ pFail ≤
      hoeffdingCoreBound X₁ k T tBar₁ tHat₁ pFail := by
  rw [hoeffdingCoreBound, hoeffdingCoreBound, div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hbalance hT.le

/-- Concrete instance of the Section IV.B phenomenon (line 335): for $\mathcal{X}_1 = 100 <
\mathcal{X}_2 = 120$, $\hat{t}_1 = 4 > \hat{t}_2 = 1$, $\bar{t_k} = 1$, $\mathcal{T} = 10$,
$k = 1$, and $p_f = 2 / \exp 2$, the larger workload $\mathcal{X}_2$ has a strictly smaller
Equation (5) core bound ($24 < 50$) because $\hat{t}_1 > \hat{t}_2$. -/
theorem hoeffdingCoreBound_nonmonotone_queries_example :
    let X₁ : ℕ := 100
    let X₂ : ℕ := 120
    let k : ℕ := 1
    let T : ℝ := 10
    let tBar : ℝ := 1
    let tHat₁ : ℝ := 4
    let tHat₂ : ℝ := 1
    let pFail : ℝ := 2 / exp 2
    X₁ < X₂ ∧ tHat₂ < tHat₁ ∧
      hoeffdingCoreBound X₂ k T tBar tHat₂ pFail <
        hoeffdingCoreBound X₁ k T tBar tHat₁ pFail := by
  dsimp only
  have hlog : log (2 / (2 / exp 2)) = 2 := by
    have hdiv : (2 : ℝ) / (2 / exp 2) = exp 2 := by
      field_simp [(exp_pos 2).ne']
    rw [hdiv, log_exp]
  have hrad₁ : hoeffdingRadius 4 (2 / exp 2) 1 = 4 := by
    rw [hoeffdingRadius, hlog]
    have h16 : (4 : ℝ) ^ 2 * 2 / (2 * (1 : ℕ)) = (4 : ℝ) ^ 2 := by norm_num
    rw [h16, sqrt_sq (by norm_num)]
  have hrad₂ : hoeffdingRadius 1 (2 / exp 2) 1 = 1 := by
    rw [hoeffdingRadius, hlog]
    have h1 : (1 : ℝ) ^ 2 * 2 / (2 * (1 : ℕ)) = 1 := by norm_num
    rw [h1, sqrt_one]
  refine ⟨by decide, by norm_num, ?_⟩
  rw [hoeffdingCoreBound, hoeffdingCoreBound, hrad₁, hrad₂]
  norm_num

end Papers.arxiv_2407_00068
