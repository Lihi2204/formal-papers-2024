module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Bell, Avinash Mudireddy, Ivan
   Johnson-Eversoll, Soura Dasgupta, Raghu Mudumbai, "Slaves to the Law of Large Numbers: An
   Asymptotic Equipartition Property for Perplexity in Generative Language Models",
   arXiv:2405.13798 (v1), https://arxiv.org/abs/2405.13798. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Entropy.Varentropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Process.Filtration

import Mathlib.Basic.Real.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core Definitions for Sequential Generative Language Models and Perplexity (`arXiv:2405.13798v1`)

Core definitions, canonical-carrier bridges, and basic API lemmas for
*Slaves to the Law of Large Numbers: An Asymptotic Equipartition Property for Perplexity in
Generative Language Models* (`arXiv:2405.13798v1`, `theory.tex`),
verified under standard Lean axioms.

## Main declarations

- `crossEntropyBase2`, `logSqSumBase2`, `logDev`, `logDev_sq_eq_varentropy_div`: base-$2$
  cross-entropy, second log-moment, and log-deviation $\lambda(p)$ bridged to
  `InformationTheory.pmfEntropyBase`, `InformationTheory.pmfCrossEntropy`, and
  `InformationTheory.varentropy`.
- `SequentialModel`, `SequentialModel.iid`, `SequentialModel.indep`,
  `SequentialModel.auxIndependent`: sequential token-distribution models on a finite dictionary.
- `SequentialModel.prefixPMF`, `SequentialModel.prefixPMF_eq_prod`,
  `bayes_factorization`: finite-prefix probability laws, sequential factorization, and Bayes-rule
  converse factorization.
- `SequentialModel.seqMeasure`, `SequentialModel.seqMeasure_map_takePrefix`: infinite-sequence
  probability measure via Ionescu–Tulcea (`ProbabilityTheory.Kernel.trajMeasure`) and finite-prefix
  consistency.
- `SequentialModel.perplexity`, `SequentialModel.logPerplexity`, `SequentialModel.empiricalEntropy`,
  `SequentialModel.stringLogDev`, `SequentialModel.typicalSet`: perplexity, log-perplexity,
  empirical entropy, string log-deviation, and typical sets.

## Source correspondence

- `theory.tex`:
  - Sequential factorization (`\label{eq:pdffactor}`, Remark line 16): `SequentialModel.prefixPMF`,
    `SequentialModel.prefixPMF_eq_prod`, `bayes_factorization`.
  - Perplexity and log-perplexity: `SequentialModel.perplexity`,
    `SequentialModel.logPerplexity`, `SequentialModel.logb_perplexity`.
  - Cross-entropy and uniform bound (`theory.tex:39,79`): `crossEntropyBase2`,
    `pmfEntropyBase_two_le_crossEntropyBase2`, `pmfEntropyBase_two_le_logb_card`.
  - Empirical entropy: `SequentialModel.empiricalEntropy`.
  - Log-deviation: `logSqSumBase2`, `logDev`,
    `SequentialModel.stringLogDev`.
  - Auxiliary independent model (`\label{sec:informal}`, `fig:prob_tree`):
    `SequentialModel.auxIndependent`.
  - Typical set: `SequentialModel.typicalSet`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_13798

/-! ### 1. Base-2 Cross-Entropy, Second Moment, and Log-Deviation -/

section Base2Information

variable {𝒴 : Type*} [Fintype 𝒴]

/-- Base-$2$ cross-entropy $H_2(p, q) = -\sum_{y} p(y) \log_2 q(y)$ between probability mass
functions on a finite alphabet `𝒴` (with `0 * logb 2 0 = 0`; natural under `p.support ⊆ q.support`).
-/
def crossEntropyBase2 (p q : PMF 𝒴) : ℝ :=
  ∑ y : 𝒴, -(p y).toReal * Real.logb 2 (q y).toReal

/-- Definitional unfolding of `crossEntropyBase2`. -/
lemma crossEntropyBase2_def (p q : PMF 𝒴) :
    crossEntropyBase2 p q = ∑ y : 𝒴, -(p y).toReal * Real.logb 2 (q y).toReal := by rfl

/-- Self cross-entropy in base $2$ coincides with `InformationTheory.pmfEntropyBase 2 p`. -/
@[simp, grind =] lemma crossEntropyBase2_self (p : PMF 𝒴) :
    crossEntropyBase2 p p = InformationTheory.pmfEntropyBase 2 p := by
  rw [crossEntropyBase2_def, InformationTheory.pmfEntropyBase_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Real.negMulLog, Real.logb, Nat.cast_ofNat]
  ring

/-- Bridge from `crossEntropyBase2` to `InformationTheory.pmfCrossEntropy` when
`p.support ⊆ q.support`. -/
theorem crossEntropyBase2_eq_toReal_pmfCrossEntropy_div_log_two {p q : PMF 𝒴}
    (hsub : p.support ⊆ q.support) :
    crossEntropyBase2 p q = (InformationTheory.pmfCrossEntropy p q).toReal / Real.log 2 := by
  have hsum_nn : 0 ≤ ∑ y : 𝒴, -(p y).toReal * Real.log (q y).toReal := by
    refine Finset.sum_nonneg fun y _ ↦ ?_
    by_cases hpy : p y = 0
    · simp [hpy]
    · have hqy : q y ≠ 0 := hsub ((p.mem_support_iff y).2 hpy)
      have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos hqy (q.apply_ne_top y)
      have hq_le : (q y).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one y)
      nlinarith [ENNReal.toReal_nonneg (a := p y), Real.log_nonpos hq_pos.le hq_le]
  rw [InformationTheory.pmfCrossEntropy_fintype hsub, ENNReal.toReal_ofReal hsum_nn,
    crossEntropyBase2_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Real.logb]; ring

/-- Gibbs' inequality in base $2$: $H_2(p) \le H_2(p, q)$ whenever `p.support ⊆ q.support`. -/
theorem pmfEntropyBase_two_le_crossEntropyBase2 {p q : PMF 𝒴} (hsub : p.support ⊆ q.support) :
    InformationTheory.pmfEntropyBase 2 p ≤ crossEntropyBase2 p q := by
  rw [crossEntropyBase2_eq_toReal_pmfCrossEntropy_div_log_two hsub]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : InformationTheory.pmfShannonEntropy p ≤ InformationTheory.pmfCrossEntropy p q :=
    InformationTheory.pmfShannonEntropy_le_pmfCrossEntropy p q
  have hfin : InformationTheory.pmfCrossEntropy p q ≠ ∞ := by
    rw [InformationTheory.pmfCrossEntropy_fintype hsub]; exact ENNReal.ofReal_ne_top
  have htoReal : (InformationTheory.pmfShannonEntropy p).toReal ≤
      (InformationTheory.pmfCrossEntropy p q).toReal :=
    ENNReal.toReal_mono hfin hle
  rw [InformationTheory.pmfShannonEntropy_eq_ofReal_log_mul_pmfEntropyBase (D := 2)
      (by norm_num) p, Nat.cast_ofNat,
    ENNReal.toReal_ofReal (mul_nonneg hlog2.le (InformationTheory.pmfEntropyBase_nonneg 2 p))]
    at htoReal
  exact (le_div_iff₀' hlog2).2 htoReal

/-- Equality in Gibbs' inequality in base $2$: $H_2(p) = H_2(p, q) \iff p = q$ when
`p.support ⊆ q.support`. -/
theorem pmfEntropyBase_two_eq_crossEntropyBase2_iff {p q : PMF 𝒴}
    (hsub : p.support ⊆ q.support) :
    InformationTheory.pmfEntropyBase 2 p = crossEntropyBase2 p q ↔ p = q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsh_fin : InformationTheory.pmfShannonEntropy p ≠ ∞ := by
    rw [InformationTheory.pmfShannonEntropy_eq_ofReal_log_mul_pmfEntropyBase (D := 2)
      (by norm_num) p]
    exact ENNReal.ofReal_ne_top
  have hce_fin : InformationTheory.pmfCrossEntropy p q ≠ ∞ := by
    rw [InformationTheory.pmfCrossEntropy_fintype hsub]; exact ENNReal.ofReal_ne_top
  rw [crossEntropyBase2_eq_toReal_pmfCrossEntropy_div_log_two hsub, eq_div_iff hlog2.ne',
    mul_comm, ← ENNReal.toReal_ofReal (mul_nonneg hlog2.le
      (InformationTheory.pmfEntropyBase_nonneg 2 p)),
    ← Nat.cast_ofNat (n := 2),
    ← InformationTheory.pmfShannonEntropy_eq_ofReal_log_mul_pmfEntropyBase (D := 2)
      (by norm_num) p,
    ENNReal.toReal_eq_toReal_iff' hsh_fin hce_fin, eq_comm]
  exact InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_iff hsh_fin

/-- Uniform upper bound $H_2(p) \le \log_2 |\mathcal{Y}|$ on a finite alphabet `𝒴`. -/
theorem pmfEntropyBase_two_le_logb_card (p : PMF 𝒴) :
    InformationTheory.pmfEntropyBase 2 p ≤ Real.logb 2 (Fintype.card 𝒴) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [InformationTheory.pmfEntropyBase_def, Real.logb, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (InformationTheory.pmfShannonEntropyReal_le_log_card p) hlog2.le

/-- Characterization of uniform maximum entropy in base $2$: $H_2(p) = \log_2 |\mathcal{Y}|$ iff
$p$ is uniform on `𝒴`. -/
theorem pmfEntropyBase_two_eq_logb_card_iff [Nonempty 𝒴] (p : PMF 𝒴) :
    InformationTheory.pmfEntropyBase 2 p = Real.logb 2 (Fintype.card 𝒴) ↔
      p = PMF.uniformFintype 𝒴 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [InformationTheory.pmfEntropyBase_def, Real.logb, Nat.cast_ofNat,
    div_left_inj₀ hlog2.ne']
  exact InformationTheory.pmfShannonEntropyReal_eq_log_card_iff p

/-- Second moment of base-$2$ log-likelihood $S(p) = \sum_{y} p(y) (\log_2 p(y))^2$. -/
def logSqSumBase2 (p : PMF 𝒴) : ℝ :=
  ∑ y : 𝒴, (p y).toReal * (Real.logb 2 (p y).toReal) ^ 2

/-- Definitional unfolding of `logSqSumBase2`. -/
lemma logSqSumBase2_def (p : PMF 𝒴) :
    logSqSumBase2 p = ∑ y : 𝒴, (p y).toReal * (Real.logb 2 (p y).toReal) ^ 2 := by rfl

/-- `logSqSumBase2 p` is always nonnegative. -/
theorem logSqSumBase2_nonneg (p : PMF 𝒴) : 0 ≤ logSqSumBase2 p :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Elementary pointwise bound $x (\ln x)^2 \le 4 e^{-2}$ for all $x \in [0, 1]$. -/
private lemma mul_log_sq_le_four_div_exp_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * (Real.log x) ^ 2 ≤ 4 / (Real.exp 1) ^ 2 := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [Real.log_zero, zero_pow (by norm_num), mul_zero]
    positivity
  · set u : ℝ := -(Real.log x) / 2
    have hu_nn : 0 ≤ u := by
      dsimp [u]
      linarith [Real.log_nonpos hx_pos.le hx1]
    have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
    have h2 : u * Real.exp (-u) ≤ (Real.exp 1)⁻¹ := by
      rw [Real.exp_sub] at h1
      have hmul : u * Real.exp (-u) ≤ (Real.exp u / Real.exp 1) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
      have hrhs : (Real.exp u / Real.exp 1) * Real.exp (-u) = (Real.exp 1)⁻¹ := by
        rw [div_mul_eq_mul_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_div]
      exact hmul.trans_eq hrhs
    have hsq : (u * Real.exp (-u)) ^ 2 ≤ ((Real.exp 1)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hu_nn (Real.exp_pos _).le) h2 2
    have hexp2 : Real.exp (-2 * u) = x := by
      have hu2 : -2 * u = Real.log x := by dsimp [u]; ring
      rw [hu2, Real.exp_log hx_pos]
    have hlhs : x * (Real.log x) ^ 2 = 4 * (u * Real.exp (-u)) ^ 2 := by
      have hlog_eq : Real.log x = -2 * u := by dsimp [u]; ring
      have hexp_sq : (Real.exp (-u)) ^ 2 = x := by
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, show (2 : ℝ) * -u = -2 * u by ring, hexp2]
      rw [hlog_eq, ← hexp_sq, mul_pow]
      ring
    rw [hlhs]
    have h4 : 4 * (u * Real.exp (-u)) ^ 2 ≤ 4 * ((Real.exp 1)⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by norm_num)
    exact h4.trans_eq (by rw [inv_pow]; ring)

/-- Uniform upper bound on `logSqSumBase2 p` over any finite alphabet `𝒴`:
$S(p) \le |\mathcal{Y}| \cdot \frac{4}{(e \ln 2)^2}$, independent of `p`. -/
theorem logSqSumBase2_le_uniform (p : PMF 𝒴) :
    logSqSumBase2 p ≤ (Fintype.card 𝒴 : ℝ) * (4 / (Real.exp 1 * Real.log 2) ^ 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [logSqSumBase2_def]
  calc
    ∑ y : 𝒴, (p y).toReal * (Real.logb 2 (p y).toReal) ^ 2
        ≤ ∑ _y : 𝒴, 4 / (Real.exp 1 * Real.log 2) ^ 2 := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hy0 : 0 ≤ (p y).toReal := ENNReal.toReal_nonneg
      have hy1 : (p y).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one y)
      rw [Real.logb, div_pow, mul_div_assoc']
      have hbd := mul_log_sq_le_four_div_exp_sq hy0 hy1
      rw [mul_pow, ← div_div, div_le_div_iff_of_pos_right (pow_pos hlog2 2)]
      exact hbd
    _ = (Fintype.card 𝒴 : ℝ) * (4 / (Real.exp 1 * Real.log 2) ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Variance identity for the base-$2$ surprisal $-\log_2 p(y)$:
$\sum_y p(y) (-\log_2 p(y) - H_2(p))^2 = S(p) - H_2(p)^2$. -/
theorem sum_mul_neg_logb_sub_entropy_sq (p : PMF 𝒴) :
    ∑ y : 𝒴, (p y).toReal * (-Real.logb 2 (p y).toReal - InformationTheory.pmfEntropyBase 2 p) ^ 2 =
      logSqSumBase2 p - (InformationTheory.pmfEntropyBase 2 p) ^ 2 := by
  have hH : ∑ y : 𝒴, (p y).toReal * (-Real.logb 2 (p y).toReal) =
      InformationTheory.pmfEntropyBase 2 p := by
    rw [← crossEntropyBase2_self p, crossEntropyBase2_def]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  calc
    ∑ y : 𝒴, (p y).toReal * (-Real.logb 2 (p y).toReal - InformationTheory.pmfEntropyBase 2 p) ^ 2
    _ = ∑ y : 𝒴, ((p y).toReal * (Real.logb 2 (p y).toReal) ^ 2 -
            2 * InformationTheory.pmfEntropyBase 2 p *
              ((p y).toReal * (-Real.logb 2 (p y).toReal)) +
            (InformationTheory.pmfEntropyBase 2 p) ^ 2 * (p y).toReal) := by
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    _ = logSqSumBase2 p - 2 * InformationTheory.pmfEntropyBase 2 p *
          (∑ y : 𝒴, (p y).toReal * (-Real.logb 2 (p y).toReal)) +
          (InformationTheory.pmfEntropyBase 2 p) ^ 2 * (∑ y : 𝒴, (p y).toReal) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← logSqSumBase2_def]
    _ = logSqSumBase2 p - (InformationTheory.pmfEntropyBase 2 p) ^ 2 := by
      rw [hH, p.sum_toReal_eq_one]; ring

/-- Nonnegativity of the variance expression $S(p) - H_2(p)^2$. -/
theorem logSqSumBase2_sub_sq_nonneg (p : PMF 𝒴) :
    0 ≤ logSqSumBase2 p - (InformationTheory.pmfEntropyBase 2 p) ^ 2 := by
  rw [← sum_mul_neg_logb_sub_entropy_sq p]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Log-deviation $\lambda(p) = \sqrt{S(p) - H_2(p)^2}$ of a finite distribution $p$. -/
def logDev (p : PMF 𝒴) : ℝ :=
  Real.sqrt (logSqSumBase2 p - (InformationTheory.pmfEntropyBase 2 p) ^ 2)

/-- Definitional unfolding of `logDev`. -/
lemma logDev_def (p : PMF 𝒴) :
    logDev p = Real.sqrt (logSqSumBase2 p - (InformationTheory.pmfEntropyBase 2 p) ^ 2) := by rfl

/-- `logDev p` is nonnegative. -/
theorem logDev_nonneg (p : PMF 𝒴) : 0 ≤ logDev p := Real.sqrt_nonneg _

/-- Exact squared log-deviation identity $\lambda(p)^2 = S(p) - H_2(p)^2$. -/
@[simp, grind =] theorem logDev_sq (p : PMF 𝒴) :
    (logDev p) ^ 2 = logSqSumBase2 p - (InformationTheory.pmfEntropyBase 2 p) ^ 2 :=
  Real.sq_sqrt (logSqSumBase2_sub_sq_nonneg p)

/-- Variance sum formula for $\lambda(p)^2$. -/
theorem logDev_sq_eq_sum_sub_sq (p : PMF 𝒴) :
    (logDev p) ^ 2 = ∑ y : 𝒴,
      (p y).toReal * (-Real.logb 2 (p y).toReal - InformationTheory.pmfEntropyBase 2 p) ^ 2 :=
  (logDev_sq p).trans (sum_mul_neg_logb_sub_entropy_sq p).symm

/-- Uniform upper bound on $\lambda(p)^2$. -/
theorem logDev_sq_le_uniform (p : PMF 𝒴) :
    (logDev p) ^ 2 ≤ (Fintype.card 𝒴 : ℝ) * (4 / (Real.exp 1 * Real.log 2) ^ 2) := by
  rw [logDev_sq]
  exact (sub_le_self _ (sq_nonneg _)).trans (logSqSumBase2_le_uniform p)

/-- Bridge from squared log-deviation $\lambda(p)^2$ to `InformationTheory.varentropy p.toMeasure`
(natural-log base): $\lambda(p)^2 = V_{\mathrm{nat}}(p) / (\ln 2)^2$. -/
theorem logDev_sq_eq_varentropy_div [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (p : PMF 𝒴) :
    (logDev p) ^ 2 = InformationTheory.varentropy p.toMeasure / (Real.log 2) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [InformationTheory.varentropy_def, ProbabilityTheory.variance_eq_integral
    (Measurable.of_discrete.aemeasurable)]
  have hmean : (p.toMeasure)[InformationTheory.infoContent p.toMeasure] =
      InformationTheory.pmfShannonEntropyReal p := by
    rw [PMF.integral_eq_sum, InformationTheory.pmfShannonEntropyReal_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [InformationTheory.infoContent_apply, Measure.real,
      p.toMeasure_apply_singleton y (measurableSet_singleton y), smul_eq_mul, Real.negMulLog]
    ring
  rw [PMF.integral_eq_sum, hmean, logDev_sq_eq_sum_sub_sq, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [InformationTheory.infoContent_apply, Measure.real,
    p.toMeasure_apply_singleton y (measurableSet_singleton y),
    InformationTheory.pmfEntropyBase_def, InformationTheory.pmfShannonEntropyReal_def,
    Real.logb, Nat.cast_ofNat, smul_eq_mul]
  simp only [Real.negMulLog]
  ring

end Base2Information

/-! ### 2. Sequential Language Models, Prefix Laws, and Ionescu–Tulcea Measure -/

section SequentialModels

variable {𝒴 : Type*}

/-- A sequential generative language model `M` over a token dictionary `𝒴` (for a fixed prompt),
specifying the conditional next-token distribution `nextDist n pref : PMF 𝒴` given a prefix
`pref : Fin n → 𝒴`. -/
@[ext] structure SequentialModel (𝒴 : Type*) where
  /-- Conditional distribution of the `(n + 1)`-st token given the length-`n` prefix. -/
  nextDist : (n : ℕ) → (Fin n → 𝒴) → PMF 𝒴

/-- An IID generative model drawing every token independently from `α : PMF 𝒴`. -/
def SequentialModel.iid (α : PMF 𝒴) : SequentialModel 𝒴 where
  nextDist _ _ := α

@[simp] lemma SequentialModel.iid_nextDist (α : PMF 𝒴) (n : ℕ) (pref : Fin n → 𝒴) :
    (SequentialModel.iid α).nextDist n pref = α := by rfl

/-- A non-stationary independent generative model drawing token `n` from `α n : PMF 𝒴`. -/
def SequentialModel.indep (α : ℕ → PMF 𝒴) : SequentialModel 𝒴 where
  nextDist n _ := α n

@[simp] lemma SequentialModel.indep_nextDist (α : ℕ → PMF 𝒴) (n : ℕ) (pref : Fin n → 𝒴) :
    (SequentialModel.indep α).nextDist n pref = α n := by rfl

/-- Conditional distribution $p_k(\cdot \mid \mathbf{y}_{<k})$ of model `M` at position `k : Fin n`
along a prefix `y : Fin n → 𝒴`. -/
def SequentialModel.condDistAt (M : SequentialModel 𝒴) {n : ℕ} (y : Fin n → 𝒴) (k : Fin n) :
    PMF 𝒴 :=
  M.nextDist k.val (Fin.take k.val (Nat.le_of_lt k.isLt) y)

lemma SequentialModel.condDistAt_def (M : SequentialModel 𝒴) {n : ℕ} (y : Fin n → 𝒴)
    (k : Fin n) :
    M.condDistAt y k = M.nextDist k.val (Fin.take k.val (Nat.le_of_lt k.isLt) y) := by rfl

@[simp] lemma SequentialModel.condDistAt_iid (α : PMF 𝒴) {n : ℕ} (y : Fin n → 𝒴) (k : Fin n) :
    (SequentialModel.iid α).condDistAt y k = α := by rfl

@[simp] lemma SequentialModel.condDistAt_indep (α : ℕ → PMF 𝒴) {n : ℕ} (y : Fin n → 𝒴)
    (k : Fin n) : (SequentialModel.indep α).condDistAt y k = α k.val := by rfl

lemma SequentialModel.condDistAt_snoc_castSucc (M : SequentialModel 𝒴) {n : ℕ}
    (pref : Fin n → 𝒴) (a : 𝒴) (k : Fin n) :
    M.condDistAt (Fin.snoc pref a) k.castSucc = M.condDistAt pref k := by
  rw [condDistAt_def, condDistAt_def]
  congr 1
  ext j
  simp only [Fin.take_apply, Fin.val_castSucc]
  have hcast : Fin.castLE (Nat.le_of_lt k.castSucc.isLt) j =
      (Fin.castLE (Nat.le_of_lt k.isLt) j).castSucc := by
    ext; simp
  rw [hcast, Fin.snoc_castSucc]

@[simp] lemma SequentialModel.condDistAt_snoc_last (M : SequentialModel 𝒴) {n : ℕ}
    (pref : Fin n → 𝒴) (a : 𝒴) :
    M.condDistAt (Fin.snoc pref a) (Fin.last n) = M.nextDist n pref := by
  rw [condDistAt_def]
  congr 1
  ext j
  have hcast : Fin.castLE (Nat.le_of_lt (Fin.last n).isLt) j = j.castSucc := by
    ext; simp
  rw [Fin.take_apply, hcast, Fin.snoc_castSucc]

/-- Auxiliary independent generative model $M'_\mathbf{s}$ along a fixed string `s : ℕ → 𝒴`
(`\label{sec:informal}`, `fig:prob_tree`). -/
def SequentialModel.auxIndependent (M : SequentialModel 𝒴) (s : ℕ → 𝒴) :
    SequentialModel 𝒴 :=
  SequentialModel.indep fun n ↦ M.nextDist n (fun k : Fin n ↦ s k.val)

@[simp] lemma SequentialModel.auxIndependent_nextDist (M : SequentialModel 𝒴) (s : ℕ → 𝒴)
    (n : ℕ) (pref : Fin n → 𝒴) :
    (M.auxIndependent s).nextDist n pref = M.nextDist n (fun k : Fin n ↦ s k.val) := by rfl

/-- Joint prefix probability mass function `prefixPMF M n : PMF (Fin n → 𝒴)` on length-`n`
strings generated sequentially by `M`. -/
def SequentialModel.prefixPMF (M : SequentialModel 𝒴) : (n : ℕ) → PMF (Fin n → 𝒴)
  | 0 => PMF.pure Fin.elim0
  | n + 1 => (M.prefixPMF n).bind fun pref ↦ (M.nextDist n pref).map (Fin.snoc pref)

@[simp] lemma SequentialModel.prefixPMF_zero (M : SequentialModel 𝒴) :
    M.prefixPMF 0 = PMF.pure Fin.elim0 := by rfl

lemma SequentialModel.prefixPMF_succ (M : SequentialModel 𝒴) (n : ℕ) :
    M.prefixPMF (n + 1) = (M.prefixPMF n).bind fun pref ↦ (M.nextDist n pref).map (Fin.snoc pref) :=
  by rfl

/-- Exact two-step evaluation of `M.prefixPMF (n + 1)` at `y : Fin (n + 1) → 𝒴`. -/
@[simp] theorem SequentialModel.prefixPMF_succ_apply (M : SequentialModel 𝒴) (n : ℕ)
    (y : Fin (n + 1) → 𝒴) :
    M.prefixPMF (n + 1) y =
      M.prefixPMF n (Fin.init y) * M.nextDist n (Fin.init y) (y (Fin.last n)) := by
  classical
  rw [prefixPMF_succ, PMF.bind_apply]
  have hsnoc : Fin.snoc (Fin.init y) (y (Fin.last n)) = y := Fin.snoc_init_self y
  have hinit : ∀ (pref : Fin n → 𝒴) (a : 𝒴),
      Fin.snoc pref a = y ↔ pref = Fin.init y ∧ a = y (Fin.last n) := by
    intro pref a
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, hsnoc]⟩
    refine ⟨?_, ?_⟩
    · ext j; rw [← h]; simp [Fin.init, Fin.snoc_castSucc]
    · rw [← h]; simp
  rw [tsum_eq_single (Fin.init y)]
  · rw [PMF.map_apply, tsum_eq_single (y (Fin.last n))]
    · simp [hsnoc]
    · intro a ha
      have hne : y ≠ Fin.snoc (Fin.init y) a := fun h ↦ ha ((hinit (Fin.init y) a).1 h.symm).2
      simp [hne]
  · intro pref hpref
    have hmap : ((M.nextDist n pref).map (Fin.snoc pref)) y = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun a ↦ ?_
      have hne : y ≠ Fin.snoc pref a := fun h ↦ hpref ((hinit pref a).1 h.symm).1
      simp [hne]
    simp [hmap]

/-- Equation `\label{eq:pdffactor}`: sequential factorization of `M.prefixPMF n` into the product
of conditional token probabilities along `y`. -/
theorem SequentialModel.prefixPMF_eq_prod (M : SequentialModel 𝒴) (n : ℕ) (y : Fin n → 𝒴) :
    M.prefixPMF n y = ∏ k : Fin n, M.condDistAt y k (y k) := by
  induction n with
  | zero =>
    have hy : y = Fin.elim0 := Subsingleton.elim _ _
    subst hy
    simp
  | succ m ih =>
    rw [prefixPMF_succ_apply, ih (Fin.init y), Fin.prod_univ_castSucc]
    have hinit : (∏ k : Fin m, M.condDistAt (Fin.init y) k (Fin.init y k)) =
        ∏ k : Fin m, M.condDistAt y k.castSucc (y k.castSucc) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have htake : Fin.take k.val (Nat.le_of_lt k.isLt) (Fin.init y) =
          Fin.take k.castSucc.val (Nat.le_of_lt k.castSucc.isLt) y := by
        ext j; rfl
      rw [condDistAt_def, condDistAt_def, htake]; rfl
    have hlast : M.nextDist m (Fin.init y) (y (Fin.last m)) =
        M.condDistAt y (Fin.last m) (y (Fin.last m)) := by
      rw [condDistAt_def]
      congr 2
    rw [hinit, hlast]

/-- Real-valued sequential factorization. -/
theorem SequentialModel.toReal_prefixPMF_eq_prod (M : SequentialModel 𝒴) (n : ℕ) (y : Fin n → 𝒴) :
    (M.prefixPMF n y).toReal = ∏ k : Fin n, (M.condDistAt y k (y k)).toReal := by
  rw [prefixPMF_eq_prod, ENNReal.toReal_prod]

/-- Marginal consistency: dropping the last token of `M.prefixPMF (n + 1)` recovers `M.prefixPMF n`.
-/
theorem SequentialModel.map_init_prefixPMF (M : SequentialModel 𝒴) (n : ℕ) :
    (M.prefixPMF (n + 1)).map Fin.init = M.prefixPMF n := by
  have hinit : (M.prefixPMF (n + 1)).map Fin.init =
      (M.prefixPMF (n + 1)).map (Fin.init : (Fin (n + 1) → 𝒴) → Fin n → 𝒴) := rfl
  rw [hinit, prefixPMF_succ, PMF.map_bind]
  have hrow (pref : Fin n → 𝒴) :
      ((M.nextDist n pref).map (Fin.snoc pref)).map
        (Fin.init : (Fin (n + 1) → 𝒴) → Fin n → 𝒴) = PMF.pure pref := by
    rw [PMF.map_comp, show (Fin.init : (Fin (n + 1) → 𝒴) → Fin n → 𝒴) ∘ Fin.snoc pref =
      Function.const 𝒴 pref from funext fun a ↦ by ext j; simp [Fin.init, Fin.snoc_castSucc],
      PMF.map_const]
  simp_rw [hrow]
  exact PMF.bind_pure _

/-- A string `y : Fin n → 𝒴` has positive probability under `M.prefixPMF n` iff every step
conditional probability is positive. -/
theorem SequentialModel.prefixPMF_ne_zero_iff (M : SequentialModel 𝒴) (n : ℕ) (y : Fin n → 𝒴) :
    M.prefixPMF n y ≠ 0 ↔ ∀ k : Fin n, M.condDistAt y k (y k) ≠ 0 := by
  rw [prefixPMF_eq_prod, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies]

/-- Prefix factorization specialization for `SequentialModel.indep α`. -/
theorem SequentialModel.prefixPMF_indep (α : ℕ → PMF 𝒴) (n : ℕ) :
    (SequentialModel.indep α).prefixPMF n = PMF.pi (fun k : Fin n ↦ α k.val) := by
  ext y
  rw [prefixPMF_eq_prod, PMF.pi_apply]
  refine Finset.prod_congr rfl fun k _ ↦ by simp

/-- **Bayes-rule converse factorization** (Remark in `theory.tex:16`): any joint `PMF (Fin n → 𝒴)`
arises as `M.prefixPMF n` for a sequential model `M` formed by conditioning on prefixes. -/
theorem bayes_factorization [Nonempty 𝒴] (n : ℕ) (p : PMF (Fin n → 𝒴)) :
    ∃ M : SequentialModel 𝒴, M.prefixPMF n = p := by
  classical
  let marg : (k : ℕ) → k ≤ n → PMF (Fin k → 𝒴) := fun k hk ↦ p.map (Fin.take k hk)
  have hmarg_init : ∀ m (hm : m < n), (marg (m + 1) hm).map Fin.init = marg m hm.le := by
    intro m hm
    dsimp [marg]
    rw [PMF.map_comp]
    congr 1
  let nextCond : (k : ℕ) → (Fin k → 𝒴) → PMF 𝒴 := fun k pref ↦
    if hk : k < n then
      if hpos : marg k hk.le pref ≠ 0 then
        ((marg (k + 1) hk).fiberCond Fin.init pref (by rw [hmarg_init k hk]; exact hpos)).map
          (fun z ↦ z (Fin.last k))
      else PMF.pure (Classical.arbitrary 𝒴)
    else PMF.pure (Classical.arbitrary 𝒴)
  refine ⟨⟨nextCond⟩, ?_⟩
  have hprefix : ∀ k (hk : k ≤ n), (SequentialModel.mk nextCond).prefixPMF k = marg k hk := by
    intro k
    induction k with
    | zero =>
      intro hk
      ext y
      have hy : y = Fin.elim0 := Subsingleton.elim _ _
      subst hy
      have huniq : Unique (Fin 0 → 𝒴) := inferInstance
      have h1 : marg 0 hk Fin.elim0 = 1 := by
        have hsum := (marg 0 hk).tsum_coe
        rw [tsum_fintype, Finset.univ_unique] at hsum
        simpa [Subsingleton.elim (default : Fin 0 → 𝒴) Fin.elim0] using hsum
      simp [h1]
    | succ m ih =>
      intro hm
      ext y
      rw [SequentialModel.prefixPMF_succ_apply, ih (Nat.le_of_succ_le hm)]
      have hm_lt : m < n := hm
      dsimp only [nextCond]
      rw [dite_eq_left hm_lt]
      by_cases hpos : marg m hm_lt.le (Fin.init y) = 0
      · have hmap0 : ((marg (m + 1) hm).map Fin.init) (Fin.init y) = 0 := by
          rw [hmarg_init m hm_lt]; exact hpos
        rw [PMF.map_apply, tsum_eq_zero_iff] at hmap0
        have hy0 : marg (m + 1) hm y = 0 := by
          have hzero := hmap0 y
          simp only [↓reduceIte] at hzero
          exact hzero
        exact (mul_eq_zero_of_left hpos _).trans hy0.symm
      · rw [dite_eq_left hpos]
        have hfib_nonzero : (marg (m + 1) hm_lt).map Fin.init (Fin.init y) ≠ 0 := by
          rw [hmarg_init m hm_lt]; exact hpos
        have hmap_val :
            (((marg (m + 1) hm_lt).fiberCond Fin.init (Fin.init y) hfib_nonzero).map
              (fun z ↦ z (Fin.last m))) (y (Fin.last m)) =
              (marg m hm_lt.le (Fin.init y))⁻¹ * marg (m + 1) hm y := by
          rw [PMF.map_apply, tsum_eq_single y]
          · rw [PMF.fiberCond_apply, Set.indicator_of_mem (by simp), hmarg_init m hm_lt, mul_comm]
            simp
          · intro z hz
            by_cases hinit : Fin.init z = Fin.init y
            · have hlast : z (Fin.last m) ≠ y (Fin.last m) := by
                intro hl
                apply hz
                rw [← Fin.snoc_init_self z, ← Fin.snoc_init_self y, hinit, hl]
              simp [hlast.symm]
            · have hz0 :
                  ((marg (m + 1) hm_lt).fiberCond Fin.init (Fin.init y) hfib_nonzero) z = 0 := by
                rw [PMF.fiberCond_apply]
                simp [Set.mem_preimage, Set.mem_singleton_iff, hinit]
              simp [hz0]
        rw [hmap_val, ← mul_assoc,
          ENNReal.mul_inv_cancel hpos ((marg m hm_lt.le).apply_ne_top _), one_mul]
  rw [hprefix n le_rfl]
  ext y
  dsimp [marg]
  have hid : Fin.take n le_rfl = (id : (Fin n → 𝒴) → (Fin n → 𝒴)) := by
    ext z k; simp [Fin.take_apply]
  rw [hid, PMF.map_id]

section InfiniteTrajectory

open Preorder

/-- Projection of an infinite token sequence `ω : ℕ → 𝒴` onto its first `n` tokens `Fin n → 𝒴`. -/
def takePrefix (n : ℕ) (ω : ℕ → 𝒴) : Fin n → 𝒴 := fun k ↦ ω k.val

lemma takePrefix_def (n : ℕ) : (takePrefix n : (ℕ → 𝒴) → Fin n → 𝒴) = fun ω k ↦ ω k.val :=
  by rfl

@[simp] lemma takePrefix_apply (n : ℕ) (ω : ℕ → 𝒴) (k : Fin n) :
    takePrefix n ω k = ω k.val := by rfl

lemma measurable_takePrefix [MeasurableSpace 𝒴] (n : ℕ) :
    Measurable (takePrefix n : (ℕ → 𝒴) → Fin n → 𝒴) :=
  measurable_pi_iff.2 fun k ↦ measurable_pi_apply k.val

/-- Conversion from `Π _ : Finset.Iic n, 𝒴` to `Fin (n + 1) → 𝒴`. -/
def iicToFin (n : ℕ) (x : Π _ : Finset.Iic n, 𝒴) : Fin (n + 1) → 𝒴 :=
  fun k ↦ x ⟨k.val, Finset.mem_Iic.2 (Nat.le_of_lt_succ k.isLt)⟩

@[simp] lemma iicToFin_frestrictLe (n : ℕ) (ω : ℕ → 𝒴) :
    iicToFin n (frestrictLe n ω) = takePrefix (n + 1) ω := by rfl

variable [Countable 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]

/-- Step Markov kernel on `Π _ : Finset.Iic n, 𝒴 → Measure 𝒴` induced by `M.nextDist (n + 1)`. -/
def SequentialModel.seqKernel (M : SequentialModel 𝒴) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, 𝒴) 𝒴 where
  toFun x := (M.nextDist (n + 1) (iicToFin n x)).toMeasure
  measurable' := Measure.measurable_of_measurable_coe _ fun _ _ ↦ Measurable.of_discrete

@[simp] lemma SequentialModel.seqKernel_apply (M : SequentialModel 𝒴) (n : ℕ)
    (x : Π _ : Finset.Iic n, 𝒴) :
    M.seqKernel n x = (M.nextDist (n + 1) (iicToFin n x)).toMeasure := by rfl

instance instIsMarkovKernelSeqKernel (M : SequentialModel 𝒴) (n : ℕ) :
    IsMarkovKernel (M.seqKernel n) := by
  refine ⟨fun _ ↦ ?_⟩
  rw [SequentialModel.seqKernel_apply]
  infer_instance

/-- Infinite-sequence probability measure on `ℕ → 𝒴` generated by `M` via the Ionescu–Tulcea
theorem (`ProbabilityTheory.Kernel.trajMeasure`). Note `ω 0` is the first token ($Y_1$). -/
def SequentialModel.seqMeasure (M : SequentialModel 𝒴) : Measure (ℕ → 𝒴) :=
  ProbabilityTheory.Kernel.trajMeasure (M.nextDist 0 Fin.elim0).toMeasure M.seqKernel

instance instIsProbabilityMeasureSeqMeasure (M : SequentialModel 𝒴) :
    IsProbabilityMeasure (M.seqMeasure) := by
  rw [SequentialModel.seqMeasure]
  infer_instance

/-- Every finite prefix projection `(takePrefix n) # M.seqMeasure` coincides exactly with
`(M.prefixPMF n).toMeasure`. -/
theorem SequentialModel.seqMeasure_map_takePrefix (M : SequentialModel 𝒴) (n : ℕ) :
    M.seqMeasure.map (takePrefix n) = (M.prefixPMF n).toMeasure := by
  induction n with
  | zero =>
    have hconst : (takePrefix 0 : (ℕ → 𝒴) → Fin 0 → 𝒴) = fun _ ↦ Fin.elim0 := by
      ext ω k; exact k.elim0
    rw [hconst, Measure.map_const, measure_univ, one_smul, prefixPMF_zero, PMF.toMeasure_pure]
  | succ m ih =>
    cases m with
    | zero =>
      have hproj : (takePrefix 1 : (ℕ → 𝒴) → Fin 1 → 𝒴) =
          (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ 𝒴)).symm ∘ fun ω : ℕ → 𝒴 ↦ ω 0 := by
        ext ω k; fin_cases k; rfl
      have h0 : (fun ω : ℕ → 𝒴 ↦ ω 0) =
          (fun x : Π _ : Finset.Iic 0, 𝒴 ↦ x ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
            frestrictLe 0 := by rfl
      have hmap_split : M.seqMeasure.map
          ((fun x : Π _ : Finset.Iic 0, 𝒴 ↦ x ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘ frestrictLe 0) =
          (M.seqMeasure.map (frestrictLe 0)).map
            (fun x : Π _ : Finset.Iic 0, 𝒴 ↦ x ⟨0, Finset.mem_Iic.2 le_rfl⟩) :=
        (Measure.map_map (measurable_pi_apply (⟨0, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic 0))
          (measurable_frestrictLe 0)).symm
      rw [hproj, ← Measure.map_map (MeasurableEquiv.piUnique _).symm.measurable
          (measurable_pi_apply 0),
        h0, hmap_split]
      have hmap0 : M.seqMeasure.map (frestrictLe 0) =
          (M.nextDist 0 Fin.elim0).toMeasure.map (MeasurableEquiv.piUnique _).symm := by
        rw [seqMeasure, ProbabilityTheory.Kernel.trajMeasure,
          Measure.map_comp _ _ (measurable_frestrictLe 0),
          ProbabilityTheory.Kernel.traj_map_frestrictLe, ProbabilityTheory.Kernel.partialTraj_self,
          Measure.id_comp]
      rw [hmap0, Measure.map_map (measurable_pi_apply _)
        (MeasurableEquiv.piUnique _).symm.measurable]
      have hid : ((fun x : Π _ : Finset.Iic 0, 𝒴 ↦ x ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
          ⇑(MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ 𝒴)).symm) = id := by
        ext y; rfl
      rw [hid, Measure.map_id]
      ext s _
      have hsnoc0 : (⇑(MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ 𝒴)).symm : 𝒴 → Fin 1 → 𝒴) =
          Fin.snoc (α := fun _ ↦ 𝒴) Fin.elim0 := by
        ext a k; fin_cases k; rfl
      rw [prefixPMF_succ, prefixPMF_zero, PMF.pure_bind, hsnoc0,
        ← PMF.toMeasure_map _ _ Measurable.of_discrete]
    | succ k =>
      let m := k + 1
      have hstep : (takePrefix (m + 1) : (ℕ → 𝒴) → Fin (m + 1) → 𝒴) =
          (fun p : (Π _ : Finset.Iic k, 𝒴) × 𝒴 ↦ Fin.snoc (iicToFin k p.1) p.2) ∘
            (fun ω ↦ (frestrictLe k ω, ω (k + 1))) := by
        ext ω j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [takePrefix_apply, m]
        · simp only [Function.comp_apply, Fin.snoc_castSucc, takePrefix_apply]
          rfl
      have hm_rec : (takePrefix m : (ℕ → 𝒴) → Fin m → 𝒴) = iicToFin k ∘ frestrictLe k := by
        ext ω j; rfl
      have hm_meas : Measurable (iicToFin k : (Π _ : Finset.Iic k, 𝒴) → Fin m → 𝒴) :=
        Measurable.of_discrete
      have hcomb : M.seqMeasure.map (fun ω ↦ (frestrictLe k ω, ω (k + 1))) =
          M.seqMeasure.map (frestrictLe k) ⊗ₘ M.seqKernel k := by
        rw [seqMeasure,
          ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
      have hg_meas : Measurable (fun ω : ℕ → 𝒴 ↦ (frestrictLe k ω, ω (k + 1))) :=
        (measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
      have hf_meas : Measurable (fun p : (Π _ : Finset.Iic k, 𝒴) × 𝒴 ↦
          Fin.snoc (α := fun _ ↦ 𝒴) (iicToFin k p.1) p.2) := Measurable.of_discrete
      rw [hstep, ← Measure.map_map hf_meas hg_meas, hcomb]
      ext s _
      rw [Measure.map_apply hf_meas MeasurableSet.of_discrete,
        Measure.compProd_apply MeasurableSet.of_discrete]
      have hlhs : ∫⁻ a, (M.seqKernel k a)
          (Prod.mk a ⁻¹' ((fun p : (Π _ : Finset.Iic k, 𝒴) × 𝒴 ↦
            Fin.snoc (iicToFin k p.1) p.2) ⁻¹' s)) ∂(M.seqMeasure.map (frestrictLe k)) =
          ∫⁻ pref, ((M.nextDist m pref).map (Fin.snoc pref)).toMeasure s
            ∂(M.seqMeasure.map (takePrefix m)) := by
        rw [hm_rec, ← Measure.map_map hm_meas (measurable_frestrictLe k),
          MeasureTheory.lintegral_map' (Measurable.of_discrete.aemeasurable) hm_meas.aemeasurable]
        refine MeasureTheory.lintegral_congr fun a ↦ ?_
        rw [seqKernel_apply, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
          Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
        rfl
      rw [hlhs, ih, MeasureTheory.lintegral_countable', prefixPMF_succ M m,
        PMF.toMeasure_bind_apply _ _ _ MeasurableSet.of_discrete]
      refine tsum_congr fun pref ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton pref), mul_comm]

end InfiniteTrajectory

end SequentialModels

/-! ### 3. Perplexity, Empirical Entropy, Log-Deviation, and Typical Sets -/

section Perplexity

variable {𝒴 : Type*}

/-- Perplexity $\mathrm{perp}_M(\mathbf{y}_N) = \bigl(\prod_{k=1}^N p_k(y_k)\bigr)^{-1/N}$ of a
length-`n` string `y` under sequential model `M` (`theory.tex:18`). -/
def SequentialModel.perplexity (M : SequentialModel 𝒴) {n : ℕ} (y : Fin n → 𝒴) : ℝ :=
  (∏ k : Fin n, (M.condDistAt y k (y k)).toReal) ^ (-(n : ℝ)⁻¹)

lemma SequentialModel.perplexity_def (M : SequentialModel 𝒴) {n : ℕ} (y : Fin n → 𝒴) :
    M.perplexity y = (∏ k : Fin n, (M.condDistAt y k (y k)).toReal) ^ (-(n : ℝ)⁻¹) := by rfl

/-- When `y` has positive probability, `perplexity M y = (M.prefixPMF n y).toReal ^ (-(n : ℝ)⁻¹)`.
-/
theorem SequentialModel.perplexity_eq_rpow_prefixPMF (M : SequentialModel 𝒴) {n : ℕ}
    (y : Fin n → 𝒴) :
    M.perplexity y = (M.prefixPMF n y).toReal ^ (-(n : ℝ)⁻¹) := by
  rw [perplexity_def, toReal_prefixPMF_eq_prod]

/-- Log-perplexity $l_M(\mathbf{y}_N) = -\frac{1}{N} \sum_{k=1}^N \log_2 p_k(y_k)$. -/
def SequentialModel.logPerplexity (M : SequentialModel 𝒴) {n : ℕ} (y : Fin n → 𝒴) : ℝ :=
  -(n : ℝ)⁻¹ * ∑ k : Fin n, Real.logb 2 (M.condDistAt y k (y k)).toReal

lemma SequentialModel.logPerplexity_def (M : SequentialModel 𝒴) {n : ℕ} (y : Fin n → 𝒴) :
    M.logPerplexity y = -(n : ℝ)⁻¹ * ∑ k : Fin n, Real.logb 2 (M.condDistAt y k (y k)).toReal := by
  rfl

/-- Log-perplexity is nonnegative. -/
theorem SequentialModel.logPerplexity_nonneg (M : SequentialModel 𝒴) {n : ℕ} (y : Fin n → 𝒴) :
    0 ≤ M.logPerplexity y := by
  rw [logPerplexity_def, neg_mul, neg_nonneg]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonpos fun k _ ↦ ?_)
  by_cases h0 : (M.condDistAt y k (y k)).toReal = 0
  · rw [h0, Real.logb_zero]
  · have hpos : 0 < (M.condDistAt y k (y k)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    have hle1 : (M.condDistAt y k (y k)).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
    exact Real.logb_nonpos (by norm_num) hpos.le hle1

/-- For positive-probability strings, `logb 2 (M.perplexity y) = M.logPerplexity y`. -/
theorem SequentialModel.logb_perplexity (M : SequentialModel 𝒴) {n : ℕ}
    (y : Fin n → 𝒴) (hpos : M.prefixPMF n y ≠ 0) :
    Real.logb 2 (M.perplexity y) = M.logPerplexity y := by
  have hk_pos : ∀ k : Fin n, 0 < (M.condDistAt y k (y k)).toReal := fun k ↦
    ENNReal.toReal_pos ((M.prefixPMF_ne_zero_iff n y).1 hpos k) (PMF.apply_ne_top _ _)
  have hprod_pos : 0 < ∏ k : Fin n, (M.condDistAt y k (y k)).toReal :=
    Finset.prod_pos fun k _ ↦ hk_pos k
  rw [perplexity_def, Real.logb_rpow_eq_mul_logb_of_pos hprod_pos, logPerplexity_def]
  congr 1
  clear hprod_pos
  induction Finset.univ (α := Fin n) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Real.logb_mul (hk_pos a).ne' (Finset.prod_pos fun k _ ↦ hk_pos k).ne', ih]

/-- For positive-probability strings,
`M.logPerplexity y = -(n : ℝ)⁻¹ * logb 2 (M.prefixPMF n y).toReal`. -/
theorem SequentialModel.logPerplexity_eq_neg_inv_mul_logb_prefixPMF (M : SequentialModel 𝒴) {n : ℕ}
    (y : Fin n → 𝒴) (hpos : M.prefixPMF n y ≠ 0) :
    M.logPerplexity y = -(n : ℝ)⁻¹ * Real.logb 2 (M.prefixPMF n y).toReal := by
  rw [← logb_perplexity M y hpos, perplexity_eq_rpow_prefixPMF,
    Real.logb_rpow_eq_mul_logb_of_pos (ENNReal.toReal_pos hpos (PMF.apply_ne_top _ _))]

/-- For positive-probability strings of length `n ≥ 1`,
`(M.prefixPMF n y).toReal = 2 ^ (-n * l_M(y))`. -/
theorem SequentialModel.toReal_prefixPMF_eq_two_rpow_neg_mul_logPerplexity (M : SequentialModel 𝒴)
    {n : ℕ} (hn : 0 < n) (y : Fin n → 𝒴) (hpos : M.prefixPMF n y ≠ 0) :
    (M.prefixPMF n y).toReal = (2 : ℝ) ^ (-(n : ℝ) * M.logPerplexity y) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [logPerplexity_eq_neg_inv_mul_logb_prefixPMF M y hpos]
  have hexp : -(n : ℝ) * (-(n : ℝ)⁻¹ * Real.logb 2 (M.prefixPMF n y).toReal) =
      Real.logb 2 (M.prefixPMF n y).toReal := by
    field_simp [hn']
  rw [hexp,
    Real.rpow_logb (by norm_num) (by norm_num) (ENNReal.toReal_pos hpos (PMF.apply_ne_top _ _))]

end Perplexity

section EmpiricalEntropyAndTypical

variable {𝒴 : Type*} [Fintype 𝒴]

/-- Empirical entropy $h_M(\mathbf{y}_N) = \frac{1}{N} \sum_{k=1}^N H_2(p_k)$. -/
def SequentialModel.empiricalEntropy (M : SequentialModel 𝒴) {n : ℕ} (y : Fin n → 𝒴) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k : Fin n, InformationTheory.pmfEntropyBase 2 (M.condDistAt y k)

lemma SequentialModel.empiricalEntropy_def (M : SequentialModel 𝒴) {n : ℕ} (y : Fin n → 𝒴) :
    M.empiricalEntropy y =
      (n : ℝ)⁻¹ * ∑ k : Fin n, InformationTheory.pmfEntropyBase 2 (M.condDistAt y k) := by rfl

theorem SequentialModel.empiricalEntropy_nonneg (M : SequentialModel 𝒴) {n : ℕ}
    (y : Fin n → 𝒴) : 0 ≤ M.empiricalEntropy y :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ InformationTheory.pmfEntropyBase_nonneg _ _)

/-- String log-deviation $\lambda_M(\mathbf{y}_N) = \frac{1}{N} \sqrt{\sum_{k=1}^N
\lambda^2(p_k)}$. -/
def SequentialModel.stringLogDev (M : SequentialModel 𝒴) {n : ℕ} (y : Fin n → 𝒴) : ℝ :=
  (n : ℝ)⁻¹ * Real.sqrt (∑ k : Fin n, (logDev (M.condDistAt y k)) ^ 2)

lemma SequentialModel.stringLogDev_def (M : SequentialModel 𝒴) {n : ℕ} (y : Fin n → 𝒴) :
    M.stringLogDev y = (n : ℝ)⁻¹ * Real.sqrt (∑ k : Fin n, (logDev (M.condDistAt y k)) ^ 2) := by
  rfl

theorem SequentialModel.stringLogDev_nonneg (M : SequentialModel 𝒴) {n : ℕ} (y : Fin n → 𝒴) :
    0 ≤ M.stringLogDev y :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Real.sqrt_nonneg _)

/-- Squared string log-deviation
$\lambda_M(\mathbf{y}_N)^2 = \frac{1}{N^2} \sum_{k=1}^N \lambda^2(p_k)$. -/
theorem SequentialModel.stringLogDev_sq (M : SequentialModel 𝒴) {n : ℕ} (y : Fin n → 𝒴) :
    (M.stringLogDev y) ^ 2 = ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin n, (logDev (M.condDistAt y k)) ^ 2 := by
  rw [stringLogDev_def, mul_pow, inv_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Typical set $\mathcal{T}_M^n(\varepsilon)$: positive-probability strings
of length `n` satisfying $|l_M(\mathbf{y}_n) - h_M(\mathbf{y}_n)| < \varepsilon$. -/
def SequentialModel.typicalSet (M : SequentialModel 𝒴) (n : ℕ) (ε : ℝ) :
    Finset (Fin n → 𝒴) :=
  Finset.univ.filter fun y ↦
    M.prefixPMF n y ≠ 0 ∧ |M.logPerplexity y - M.empiricalEntropy y| < ε

lemma SequentialModel.typicalSet_def (M : SequentialModel 𝒴) (n : ℕ) (ε : ℝ) :
    M.typicalSet n ε = Finset.univ.filter fun y ↦
      M.prefixPMF n y ≠ 0 ∧ |M.logPerplexity y - M.empiricalEntropy y| < ε := by rfl

@[simp, grind =] lemma SequentialModel.mem_typicalSet_iff (M : SequentialModel 𝒴) (n : ℕ)
    (ε : ℝ) (y : Fin n → 𝒴) :
    y ∈ M.typicalSet n ε ↔
      M.prefixPMF n y ≠ 0 ∧ |M.logPerplexity y - M.empiricalEntropy y| < ε := by
  simp [typicalSet_def]

/-- Equivalent probability formulation of `typicalSet`:
$|h_M(\mathbf{y}_n) + \frac{1}{n} \log_2 \Pr(\mathbf{y}_n)| < \varepsilon$. -/
theorem SequentialModel.mem_typicalSet_iff_logb (M : SequentialModel 𝒴) (n : ℕ) (ε : ℝ)
    (y : Fin n → 𝒴) :
    y ∈ M.typicalSet n ε ↔
      M.prefixPMF n y ≠ 0 ∧
        |M.empiricalEntropy y + (n : ℝ)⁻¹ * Real.logb 2 (M.prefixPMF n y).toReal| < ε := by
  rw [mem_typicalSet_iff]
  refine and_congr_right fun hpos ↦ ?_
  rw [logPerplexity_eq_neg_inv_mul_logb_prefixPMF M y hpos, abs_sub_comm,
    show M.empiricalEntropy y - -(n : ℝ)⁻¹ * Real.logb 2 (M.prefixPMF n y).toReal =
      M.empiricalEntropy y + (n : ℝ)⁻¹ * Real.logb 2 (M.prefixPMF n y).toReal by ring]

end EmpiricalEntropyAndTypical

end Papers.arxiv_2405_13798

end
