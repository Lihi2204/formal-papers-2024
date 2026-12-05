module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Clare, "A universal robust bound
   for the intrinsic Bayes factor", arXiv:2402.06112, https://arxiv.org/abs/2402.06112. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2402_06112.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Exponential Model Hypothesis Test (Chapter 6 and Section 9.2)

Exact Bayes factors, Intrinsic Bayes Factor (IBF) bounds, Supremum Posterior (SP) and Expected
Posterior (EP) priors and Bayes factors, asymptotic comparison between $B^{SP}_{10}$ and
$\overline{B}^I_{10}$, and Ghosh--Samanta (GS) non-existence for the exponential rate test
$H_0 : \lambda = \lambda_0$ versus $H_1 : \lambda \neq \lambda_0$ with density
$f(y \mid \lambda) = \lambda e^{-\lambda y}$ (`ProbabilityTheory.exponentialPDFReal`) and Jeffreys
prior $\pi^N(\lambda) = \lambda^{-1}$.

## Main declarations

- `expSampleLik`, `expMarginal1`, `expMarginal1_eq`, `expMarginal1_erratum_counterexample`:
  exponential sample likelihood, exact Jeffreys marginal $\Gamma(n) / S^n$, and counterexample to
  the inverted formula in the source.
- `expPosterior_eq_gammaPDFReal`, `integral_expPosterior_eq_one`: exact Gamma posterior
  `ProbabilityTheory.gammaPDFReal n S` and its unit integral.
- `expBF01`, `expBF01_eq`, `expSingleBF01_eq`, `expSingleBF01_le_exp_neg_one`,
  `expSingleBF01_eq_exp_neg_one_iff`, `sSup_expSingleBF01_Ioi`: full and minimal training sample
  Bayes factors and the exact supremum $e^{-1}$ over $(0, \infty)$.
- `expIbfUpperBound_eq`, `expIbfLowerBound_eq`, `expEmpIbfLowerBound_eq`,
  `expEmpIbf_argmin_erratum_counterexample`: boxed theoretical and empirical IBF bounds and
  counterexample to the $\arg\min$ typographical slip in the empirical formula.
- `expSPPrior`, `expSPPrior_eq_exponentialPDFReal`, `integral_expSPPrior_eq_one`,
  `expSPMarginal1_eq`, `expSPBF10`, `expSPBF10_eq`: theoretical SP prior, SP marginal, and boxed SP
  Bayes factor.
- `expSPBF10_div_ibfUpperBound`, `tendsto_expSPBF10_div_ibfUpperBound`,
  `tendsto_expSPBF10_div_ibfUpperBound_H0`, `expSPBF10_div_ibfUpperBound_H1_lt_one`,
  `expSPBF10_ne_ibfUpperBound_counterexample`: exact ratio, asymptotic limit under $H_0$ and $H_1$,
  and finite-sample counterexample disproving $B^{SP}_{10} = \overline{B}^I_{10}$.
- `expEPPrior`, `expEPPrior_eq`, `integral_expEPPrior_eq_one`, `expEPMarginal1_eq`, `expEPBF10`,
  `expEPBF10_eq`: EP prior, exact EP marginal, and boxed EP Bayes factor.
- `expNullMarginal_le_at_zero`, `not_integrableOn_expMarginal1_zero`,
  `not_isProperTrainingSample_exp_zero`, `tendsto_expSingleBF01_zero`: Ghosh--Samanta
  non-existence at $y_0 = 0$ (Section 9.2).

## Source correspondence

From `Paper_2024.tex` (`arXiv:2402.06112`):
- Chapter 6 intro (lines 1071--1089): `expSampleLik`, `expMarginal1_eq`,
  `expPosterior_eq_gammaPDFReal`, `integral_expPosterior_eq_one`.
- Section 6.1 (lines 1093--1115): `expSingleBF01_eq`, `expBF01_eq`, `expEmpIbfLowerBound_eq`,
  `sSup_expSingleBF01_Ioi`, `expIbfUpperBound_eq`, `expIbfLowerBound_eq`.
- Section 6.2 (lines 1116--1170): `expSPPrior_eq_exponentialPDFReal`, `expSPMarginal1_eq`,
  `expSPBF10_eq`, `tendsto_expSPBF10_div_ibfUpperBound`,
  `expSPBF10_ne_ibfUpperBound_counterexample` (also refuting Chapter 4 Theorem 4.3.2, lines
  573--575).
- Section 6.3 (lines 1172--1216): `expEPPrior_eq`, `integral_expEPPrior_eq_one`,
  `expEPMarginal1_eq`, `expEPBF10_eq`.
- Section 9.2 (lines 2064--2079): `expNullMarginal_le_at_zero`,
  `not_integrableOn_expMarginal1_zero`, `not_isProperTrainingSample_exp_zero`,
  `tendsto_expSingleBF01_zero`.

## Source discrepancies

Four discrepancies in `arXiv:2402.06112` are repaired and accompanied by counterexamples:
1. Lines 1082, 1087, 2069, 2072 invert $\Gamma(n) / S^n$ as $S^n / \Gamma(n)$ (and correspondingly
   invert the normalizing constant of the Gamma posterior); see
   `expMarginal1_erratum_counterexample`.
2. Line 1100 writes $\arg\min$ instead of $\arg\max$ on $B^N_{01}(y_i)$ for the empirical IBF lower
   bound; see `expEmpIbf_argmin_erratum_counterexample`.
3. Chapter 4 Theorem 4.3.2 (lines 573--575) equates $B^{SP}_{01}$ with $\underline{B}^I_{01}$;
in the
   exponential model $B^{SP}_{10} / \overline{B}^I_{10} \to e (\lambda/\lambda_0)
   e^{-\lambda/\lambda_0}$, which is strictly less than $1$ for $\lambda \neq \lambda_0$ and
   unequal to $1$ already at $n = 1$; see `expSPBF10_div_ibfUpperBound_H1_lt_one` and
   `expSPBF10_ne_ibfUpperBound_counterexample`.
4. Line 2077 evaluates $B^N_{01}(y)$ at $y \to 0^+$ as $\infty$ (due to the inverted marginal
   formula), whereas the true limit is $0$ (`tendsto_expSingleBF01_zero`), while the conclusion that
   the GS Bayes factor does not exist remains valid because $y_0 = 0$ is not a proper training
   sample (`not_isProperTrainingSample_exp_zero`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Finset Topology

namespace Papers.arxiv_2402_06112

/-! ### Chapter 6, Section 6.1: Exponential Likelihood, Marginal, Posterior, and IBF Bounds -/

section ExponentialIBF

/-- Joint likelihood $L(\lambda \mid \mathbf{y}) = \prod_{i=1}^n f(y_i \mid \lambda)$ for an
i.i.d. exponential sample of size `n`. -/
def expSampleLik {n : ℕ} (y : Fin n → ℝ) (lam : ℝ) : ℝ :=
  ∏ i : Fin n, exponentialPDFReal lam (y i)

lemma expSampleLik_def {n : ℕ} (y : Fin n → ℝ) (lam : ℝ) :
    expSampleLik y lam = ∏ i : Fin n, exponentialPDFReal lam (y i) := rfl

/-- Evaluation of `exponentialPDFReal` on nonnegative inputs:
`exponentialPDFReal r x = r * exp (-(r * x))`. -/
lemma exponentialPDFReal_of_nonneg {r x : ℝ} (hx : 0 ≤ x) :
    exponentialPDFReal r x = r * Real.exp (-(r * x)) := by
  rw [exponentialPDFReal, gammaPDFReal, ite_eq_left hx, rpow_one, Gamma_one, div_one, sub_self,
    rpow_zero, mul_one]

/-- Exact formula for the exponential sample likelihood on nonnegative observations:
$L(\lambda \mid \mathbf{y}) = \lambda^n \exp(-\lambda \sum_{i=1}^n y_i)$. -/
theorem expSampleLik_eq {n : ℕ} {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) (lam : ℝ) :
    expSampleLik y lam = lam ^ n * Real.exp (-(lam * ∑ i : Fin n, y i)) := by
  rw [expSampleLik_def]
  have hterm : ∀ i : Fin n, exponentialPDFReal lam (y i) = lam * Real.exp (-(lam * y i)) :=
    fun i ↦ exponentialPDFReal_of_nonneg (hy i)
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- Reference measure on the positive parameter space $\Lambda = (0, \infty)$. -/
abbrev expParamMeasure : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

/-- Null marginal $m_0(\mathbf{y}) = L(\lambda_0 \mid \mathbf{y})$ under $H_0 : \lambda =
\lambda_0$. -/
def expMarginal0 {n : ℕ} (lam₀ : ℝ) (y : Fin n → ℝ) : ℝ :=
  expSampleLik y lam₀

lemma expMarginal0_def {n : ℕ} (lam₀ : ℝ) (y : Fin n → ℝ) :
    expMarginal0 lam₀ y = expSampleLik y lam₀ := rfl

/-- Alternative marginal $m_1(\mathbf{y}) = \int_0^\infty L(\lambda \mid \mathbf{y}) \lambda^{-1}
d\lambda$ under Jeffreys prior $\pi^N(\lambda) = \lambda^{-1}$. -/
def expMarginal1 {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  marginal expParamMeasure expSampleLik (·⁻¹) y

lemma expMarginal1_def {n : ℕ} (y : Fin n → ℝ) :
    expMarginal1 y = ∫ lam in Ioi (0 : ℝ), expSampleLik y lam * lam⁻¹ := rfl

/-- Exact marginal under $H_1$ with Jeffreys prior $\pi^N(\lambda) = \lambda^{-1}$:
$m_1(\mathbf{y}) = \Gamma(n) / (\sum_{i=1}^n y_i)^n$. -/
theorem expMarginal1_eq {n : ℕ} (hn : 1 ≤ n) {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hS : 0 < ∑ i : Fin n, y i) :
    expMarginal1 y = Real.Gamma n / (∑ i : Fin n, y i) ^ n := by
  rw [expMarginal1_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcongr : EqOn (fun lam ↦ expSampleLik y lam * lam⁻¹)
      (fun lam ↦ lam ^ ((n : ℝ) - 1) * Real.exp (-((∑ i : Fin n, y i) * lam))) (Ioi 0) := by
    intro lam (hlam : 0 < lam)
    dsimp only
    rw [expSampleLik_eq hy lam, mul_right_comm, mul_comm lam (∑ i, y i)]
    congr 1
    rw [Real.rpow_sub hlam, Real.rpow_natCast, Real.rpow_one, div_eq_mul_inv]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hn_pos hS, one_div,
    Real.inv_rpow hS.le, Real.rpow_natCast, inv_mul_eq_div]

/-- Counterexample showing the exponential Jeffreys marginal is $\Gamma(n) / S^n$ rather than
$S^n / \Gamma(n)$: for $n = 2$ and $\mathbf{y} = (1, 1)$ (so $\sum y_i = 2$), the marginal is
$\Gamma(2) / 2^2 = 1/4 \neq 4 = (\sum y_i)^2 / \Gamma(2)$. -/
theorem expMarginal1_erratum_counterexample :
    let y : Fin 2 → ℝ := fun _ ↦ 1
    expMarginal1 y = 1 / 4 ∧ (∑ i : Fin 2, y i) ^ 2 / Real.Gamma 2 = 4 ∧
      expMarginal1 y ≠ (∑ i : Fin 2, y i) ^ 2 / Real.Gamma 2 := by
  intro y
  have hy : ∀ i : Fin 2, 0 ≤ y i := fun _ ↦ zero_le_one
  have hsum : ∑ i : Fin 2, y i = 2 := by norm_num [y]
  have hG : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hm : expMarginal1 y = 1 / 4 := by
    rw [expMarginal1_eq (by omega) hy (by linarith), hsum]
    norm_num [hG]
  exact ⟨hm, by norm_num [hsum, hG], by rw [hm]; norm_num [hsum, hG]⟩

/-- Exact posterior density under Jeffreys prior $\pi^N(\lambda) = \lambda^{-1}$:
$\pi(\lambda \mid \mathbf{y}) = \mathrm{Gamma}(n, \sum_{i=1}^n y_i)$ on $(0, \infty)$. -/
theorem expPosterior_eq_gammaPDFReal {n : ℕ} (hn : 1 ≤ n) {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hS : 0 < ∑ i : Fin n, y i) {lam : ℝ} (hlam : 0 < lam) :
    posteriorDensity expParamMeasure expSampleLik (·⁻¹) y lam =
      gammaPDFReal n (∑ i : Fin n, y i) lam := by
  rw [posteriorDensity_def, show marginal expParamMeasure expSampleLik (·⁻¹) y = expMarginal1 y
      from rfl, expMarginal1_eq hn hy hS, expSampleLik_eq hy lam, gammaPDFReal,
    ite_eq_left hlam.le, Real.rpow_natCast, Real.rpow_sub hlam, Real.rpow_natCast, Real.rpow_one,
    mul_comm lam (∑ i, y i)]
  have hG : Real.Gamma n ≠ 0 := (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
  have hS0 : (∑ i : Fin n, y i) ^ n ≠ 0 := (pow_pos hS n).ne'
  field_simp [hG, hS0, hlam.ne']

/-- The exponential Jeffreys posterior integrates to `1` over $(0, \infty)$. -/
theorem integral_expPosterior_eq_one {n : ℕ} (hn : 1 ≤ n) {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hS : 0 < ∑ i : Fin n, y i) :
    ∫ lam in Ioi (0 : ℝ), posteriorDensity expParamMeasure expSampleLik (·⁻¹) y lam = 1 := by
  have hm : marginal expParamMeasure expSampleLik (·⁻¹) y ≠ 0 := by
    change expMarginal1 y ≠ 0
    rw [expMarginal1_eq hn hy hS]
    exact (div_pos (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))) (pow_pos hS n)).ne'
  exact integral_posteriorDensity_eq_one hm

/-- Single-observation null marginal $m_0(y) = f(y \mid \lambda_0)$ for a minimal training sample
of size $1$. -/
def expSingleMarginal0 (lam₀ y : ℝ) : ℝ := exponentialPDFReal lam₀ y

/-- Single-observation alternative marginal $m_1(y) = \int_0^\infty f(y \mid \lambda) \lambda^{-1}
d\lambda$ for a minimal training sample of size $1$. -/
def expSingleMarginal1 (y : ℝ) : ℝ :=
  marginal expParamMeasure (fun x lam ↦ exponentialPDFReal lam x) (·⁻¹) y

/-- Single-observation Jeffreys marginal equals $1/y$ for $y > 0$. -/
theorem expSingleMarginal1_eq {y : ℝ} (hy : 0 < y) : expSingleMarginal1 y = y⁻¹ := by
  rw [expSingleMarginal1, marginal_def]
  have hcongr : EqOn (fun lam ↦ exponentialPDFReal lam y * lam⁻¹)
      (fun lam ↦ lam ^ ((1 : ℝ) - 1) * Real.exp (-(y * lam))) (Ioi 0) := by
    intro lam (hlam : 0 < lam)
    dsimp only
    rw [exponentialPDFReal_of_nonneg hy.le, sub_self, Real.rpow_zero, one_mul, mul_right_comm,
      mul_inv_cancel₀ hlam.ne', one_mul, mul_comm lam y]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hy, Real.Gamma_one, mul_one,
    Real.rpow_one, one_div]

/-- Full-sample Bayes factor $B^N_{01}(\mathbf{y}) = m_0(\mathbf{y}) / m_1(\mathbf{y})$. -/
def expBF01 {n : ℕ} (lam₀ : ℝ) (y : Fin n → ℝ) : ℝ :=
  bayesFactor (expMarginal0 lam₀) expMarginal1 y

/-- Exact full-sample Bayes factor:
$B^N_{01}(\mathbf{y}) = \lambda_0^n \exp(-\lambda_0 S) S^n / \Gamma(n)$. -/
theorem expBF01_eq {n : ℕ} (hn : 1 ≤ n) (lam₀ : ℝ) {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hS : 0 < ∑ i : Fin n, y i) :
    expBF01 lam₀ y =
      lam₀ ^ n * Real.exp (-(lam₀ * ∑ i : Fin n, y i)) * (∑ i : Fin n, y i) ^ n / Real.Gamma n := by
  rw [expBF01, bayesFactor_def, expMarginal0_def, expSampleLik_eq hy lam₀, expMarginal1_eq hn hy hS,
    div_div_eq_mul_div]

/-- Exact single-observation minimal training sample Bayes factor:
$B^N_{01}(y) = y \lambda_0 \exp(-\lambda_0 y)$ for $y > 0$. -/
theorem expSingleBF01_eq (lam₀ : ℝ) {y : ℝ} (hy : 0 < y) :
    bayesFactor (expSingleMarginal0 lam₀) expSingleMarginal1 y =
      y * lam₀ * Real.exp (-(lam₀ * y)) := by
  rw [bayesFactor_def, expSingleMarginal0, exponentialPDFReal_of_nonneg hy.le,
    expSingleMarginal1_eq hy, div_inv_eq_mul]
  ring

/-- Universal upper bound $y \lambda_0 e^{-\lambda_0 y} \le e^{-1}$ for all real $\lambda_0, y$. -/
theorem expSingleBF01_le_exp_neg_one (lam₀ y : ℝ) :
    y * lam₀ * Real.exp (-(lam₀ * y)) ≤ Real.exp (-1) := by
  have hbound : lam₀ * y ≤ Real.exp (lam₀ * y - 1) := by
    linarith [Real.add_one_le_exp (lam₀ * y - 1)]
  calc y * lam₀ * Real.exp (-(lam₀ * y))
      = (lam₀ * y) * Real.exp (-(lam₀ * y)) := by ring
    _ ≤ Real.exp (lam₀ * y - 1) * Real.exp (-(lam₀ * y)) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring

/-- Equality $y \lambda_0 e^{-\lambda_0 y} = e^{-1}$ holds for $\lambda_0 > 0$ if and only if
$y = \lambda_0^{-1}$. -/
theorem expSingleBF01_eq_exp_neg_one_iff {lam₀ y : ℝ} (hlam₀ : 0 < lam₀) :
    y * lam₀ * Real.exp (-(lam₀ * y)) = Real.exp (-1) ↔ y = lam₀⁻¹ := by
  constructor
  · intro heq
    have h1 : lam₀ * y = Real.exp (lam₀ * y - 1) := by
      refine mul_right_cancel₀ (Real.exp_pos (-(lam₀ * y))).ne' ?_
      rw [← Real.exp_add, show lam₀ * y - 1 + -(lam₀ * y) = -1 by ring]; linarith
    have h3 : lam₀ * y - 1 = 0 := by
      by_contra hne; linarith [Real.add_one_lt_exp hne]
    exact eq_inv_of_mul_eq_one_right (by linarith)
  · rintro rfl
    rw [inv_mul_cancel₀ hlam₀.ne', mul_inv_cancel₀ hlam₀.ne', one_mul]

/-- Exact supremum of the minimal training sample Bayes factor over $D = (0, \infty)$:
$\sup_{y > 0} B^N_{01}(y) = e^{-1}$. -/
theorem sSup_expSingleBF01_Ioi {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    sSup (bayesFactor (expSingleMarginal0 lam₀) expSingleMarginal1 '' Ioi (0 : ℝ)) =
      Real.exp (-1) := by
  have hub : ∀ z ∈ bayesFactor (expSingleMarginal0 lam₀) expSingleMarginal1 '' Ioi (0 : ℝ),
      z ≤ Real.exp (-1) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [expSingleBF01_eq lam₀ hy]
    exact expSingleBF01_le_exp_neg_one lam₀ y
  refine le_antisymm (csSup_le ⟨_, ⟨lam₀⁻¹, inv_pos.mpr hlam₀, rfl⟩⟩ hub)
    (le_csSup ⟨Real.exp (-1), hub⟩ ⟨lam₀⁻¹, inv_pos.mpr hlam₀, ?_⟩)
  rw [expSingleBF01_eq lam₀ (inv_pos.mpr hlam₀)]
  exact (expSingleBF01_eq_exp_neg_one_iff hlam₀).mpr rfl

/-- Theoretical IBF upper bound $\overline{B}^I_{10}(\mathbf{y}) = B^N_{10}(\mathbf{y}) \cdot
\sup_{y > 0} B^N_{01}(y)$ for the exponential model. -/
def expIbfUpperBound {n : ℕ} (lam₀ : ℝ) (y : Fin n → ℝ) : ℝ :=
  bayesFactor expMarginal1 (expMarginal0 lam₀) y *
    sSup (bayesFactor (expSingleMarginal0 lam₀) expSingleMarginal1 '' Ioi (0 : ℝ))

/-- Theoretical IBF lower bound $\underline{B}^I_{01}(\mathbf{y}) = B^N_{01}(\mathbf{y}) \cdot
\inf_{y > 0} B^N_{10}(y)$ for the exponential model. -/
def expIbfLowerBound {n : ℕ} (lam₀ : ℝ) (y : Fin n → ℝ) : ℝ :=
  bayesFactor (expMarginal0 lam₀) expMarginal1 y *
    sInf (bayesFactor expSingleMarginal1 (expSingleMarginal0 lam₀) '' Ioi (0 : ℝ))

/-- Closed-form theoretical IBF upper bound:
$\overline{B}^I_{10}(\mathbf{y}) = e^{-1} \frac{\Gamma(n) \exp(\lambda_0 S)}{S^n \lambda_0^n}$. -/
theorem expIbfUpperBound_eq {n : ℕ} (hn : 1 ≤ n) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) (hS : 0 < ∑ i : Fin n, y i) :
    expIbfUpperBound lam₀ y =
      Real.exp (-1) * (Real.Gamma n * Real.exp (lam₀ * ∑ i : Fin n, y i)) /
        ((∑ i : Fin n, y i) ^ n * lam₀ ^ n) := by
  rw [expIbfUpperBound, sSup_expSingleBF01_Ioi hlam₀, bayesFactor_def, expMarginal1_eq hn hy hS,
    expMarginal0_def, expSampleLik_eq hy lam₀, Real.exp_neg]
  field_simp [(pow_pos hS n).ne', (pow_pos hlam₀ n).ne', (Real.exp_pos _).ne']

/-- Closed-form theoretical IBF lower bound:
$\underline{B}^I_{01}(\mathbf{y}) = \frac{e S^n \lambda_0^n}{\Gamma(n) \exp(\lambda_0 S)}$. -/
theorem expIbfLowerBound_eq {n : ℕ} (hn : 1 ≤ n) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) (hS : 0 < ∑ i : Fin n, y i) :
    expIbfLowerBound lam₀ y =
      Real.exp 1 * (∑ i : Fin n, y i) ^ n * lam₀ ^ n /
        (Real.Gamma n * Real.exp (lam₀ * ∑ i : Fin n, y i)) := by
  have hpos : ∀ d ∈ Ioi (0 : ℝ),
      0 < bayesFactor (expSingleMarginal0 lam₀) expSingleMarginal1 d := fun d (hd : 0 < d) ↦ by
    rw [expSingleBF01_eq lam₀ hd]; exact mul_pos (mul_pos hd hlam₀) (Real.exp_pos _)
  have hbdd : BddAbove
      (bayesFactor (expSingleMarginal0 lam₀) expSingleMarginal1 '' Ioi (0 : ℝ)) :=
    ⟨Real.exp (-1), by rintro _ ⟨d, hd, rfl⟩; rw [expSingleBF01_eq lam₀ hd]
                       exact expSingleBF01_le_exp_neg_one lam₀ d⟩
  rw [expIbfLowerBound, sInf_bayesFactor_eq_inv_sSup ⟨1, zero_lt_one⟩ hpos hbdd,
    sSup_expSingleBF01_Ioi hlam₀, ← expBF01, expBF01_eq hn lam₀ hy hS, Real.exp_neg, Real.exp_neg,
    inv_inv]
  have hG : Real.Gamma n ≠ 0 := (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
  field_simp [hG, (Real.exp_pos _).ne']

/-- Empirical IBF lower bound $\underline{B}^{I^*}_{01}(\mathbf{y}) = B^N_{01}(\mathbf{y}) \cdot
\min_i B^N_{10}(y_i)$ for the exponential model over the observed sample `y`. -/
def expEmpIbfLowerBound {n : ℕ} (hn : 1 ≤ n) (lam₀ : ℝ) (y : Fin n → ℝ) : ℝ :=
  let hT : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  bayesFactor (expMarginal0 lam₀) expMarginal1 y *
    Finset.univ.inf' hT (fun i ↦ bayesFactor expSingleMarginal1 (expSingleMarginal0 lam₀) (y i))

/-- Exact empirical IBF lower bound using the maximizer of $B^N_{01}(y_i)$ (equivalently the
minimizer of $B^N_{10}(y_i)$): if $i^*$ maximizes $y_i \lambda_0 e^{-\lambda_0 y_i}$, then
$\underline{B}^{I^*}_{01}(\mathbf{y}) = \frac{S^n \lambda_0^{n-1}}{y_{i^*} \Gamma(n)}
\exp(\lambda_0(y_{i^*} - S))$. -/
theorem expEmpIbfLowerBound_eq {n : ℕ} (hn : 1 ≤ n) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {y : Fin n → ℝ} (hy : ∀ i, 0 < y i) {iStar : Fin n}
    (hmax : ∀ i : Fin n, y i * lam₀ * Real.exp (-(lam₀ * y i)) ≤
      y iStar * lam₀ * Real.exp (-(lam₀ * y iStar))) :
    expEmpIbfLowerBound hn lam₀ y =
      (∑ i : Fin n, y i) ^ n * lam₀ ^ (n - 1) / (y iStar * Real.Gamma n) *
        Real.exp (lam₀ * (y iStar - ∑ i : Fin n, y i)) := by
  have hT : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hpos : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 < bayesFactor (expSingleMarginal0 lam₀) expSingleMarginal1 (y i) := fun i _ ↦ by
    rw [expSingleBF01_eq lam₀ (hy i)]; exact mul_pos (mul_pos (hy i) hlam₀) (Real.exp_pos _)
  have hsup : Finset.univ.sup' hT
      (fun i ↦ bayesFactor (expSingleMarginal0 lam₀) expSingleMarginal1 (y i)) =
        y iStar * lam₀ * Real.exp (-(lam₀ * y iStar)) := by
    refine le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦ by rw [expSingleBF01_eq lam₀ (hy i)]; exact hmax i) ?_
    rw [← expSingleBF01_eq lam₀ (hy iStar)]
    exact Finset.le_sup'
      (f := fun i ↦ bayesFactor (expSingleMarginal0 lam₀) expSingleMarginal1 (y i))
      (Finset.mem_univ iStar)
  have hS : 0 < ∑ i : Fin n, y i := Finset.sum_pos (fun i _ ↦ hy i) hT
  have hpow : lam₀ ^ n = lam₀ ^ (n - 1) * lam₀ := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  have hexp : Real.exp (lam₀ * (y iStar - ∑ i : Fin n, y i)) =
      Real.exp (-(lam₀ * ∑ i : Fin n, y i)) / Real.exp (-(lam₀ * y iStar)) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [expEmpIbfLowerBound, inf'_bayesFactor_eq_inv_sup' hT hpos, hsup, ← expBF01,
    expBF01_eq hn lam₀ (fun i ↦ (hy i).le) hS, hpow, hexp]
  have hG : Real.Gamma n ≠ 0 := (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
  field_simp [hG, (hy iStar).ne', hlam₀.ne', (Real.exp_pos _).ne']

/-- Counterexample showing that taking $\arg\min$ of $B^N_{01}(y_i)$ rather than $\arg\max$ fails
to lower-bound $B^{AI}_{01}$: on $\mathbf{y} = (1, 10)$ with $\lambda_0 = 1$,
$B^N_{01}(10) < B^N_{01}(1)$ and $B^{AI}_{01}(\mathbf{y}) < B^N_{01}(\mathbf{y}) / B^N_{01}(10)$. -/
theorem expEmpIbf_argmin_erratum_counterexample :
    let y : Fin 2 → ℝ := ![1, 10]
    bayesFactor (expSingleMarginal0 1) expSingleMarginal1 (y 1) <
      bayesFactor (expSingleMarginal0 1) expSingleMarginal1 (y 0) ∧
    (bayesFactor (expMarginal0 1) expMarginal1 y *
        ((2 : ℝ)⁻¹ * (bayesFactor (expSingleMarginal0 1) expSingleMarginal1 (y 0) +
          bayesFactor (expSingleMarginal0 1) expSingleMarginal1 (y 1)))⁻¹) <
      bayesFactor (expMarginal0 1) expMarginal1 y *
        (bayesFactor (expSingleMarginal0 1) expSingleMarginal1 (y 1))⁻¹ := by
  intro y
  have hb0 : bayesFactor (expSingleMarginal0 1) expSingleMarginal1 (y 0) = Real.exp (-1) := by
    rw [show y 0 = 1 from rfl, expSingleBF01_eq 1 zero_lt_one]; norm_num
  have hb1 : bayesFactor (expSingleMarginal0 1) expSingleMarginal1 (y 1) = 10 * Real.exp (-10) := by
    rw [show y 1 = 10 from rfl, expSingleBF01_eq 1 (by norm_num)]; norm_num
  have hlt : 10 * Real.exp (-10) < Real.exp (-1) := by
    have h9 : (10 : ℝ) < Real.exp 9 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have hpow : (2 : ℝ) ^ 9 < (Real.exp 1) ^ 9 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow ⊢; linarith
    calc 10 * Real.exp (-10) < Real.exp 9 * Real.exp (-10) :=
          mul_lt_mul_of_pos_right h9 (Real.exp_pos _)
      _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  refine ⟨by rw [hb0, hb1]; exact hlt, ?_⟩
  have hS : 0 < ∑ i : Fin 2, y i := by rw [Fin.sum_univ_two]; norm_num [y]
  have hbf_pos : 0 < bayesFactor (expMarginal0 1) expMarginal1 y := by
    rw [← expBF01, expBF01_eq (by omega) 1 (fun i ↦ by fin_cases i <;> norm_num [y]) hS]
    have hG : 0 < Real.Gamma 2 := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  refine mul_lt_mul_of_pos_left ?_ hbf_pos
  rw [hb0, hb1]
  exact inv_strictAnti₀ (by positivity) (by linarith)

end ExponentialIBF

/-! ### Chapter 6, Section 6.2: Exponential SP Prior, SP Bayes Factor, and Asymptotic Ratio -/

section ExponentialSP

/-- Theoretical Supremum Posterior (SP) prior for $H_1$ in the exponential model: the Jeffreys
posterior conditioned on $y^* = \lambda_0^{-1}$. -/
def expSPPrior (lam₀ lam : ℝ) : ℝ :=
  posteriorDensity expParamMeasure (fun y l ↦ exponentialPDFReal l y) (·⁻¹) lam₀⁻¹ lam

/-- The exponential SP prior equals the exponential density with rate $\lambda_0^{-1}$ on
$(0, \infty)$. -/
theorem expSPPrior_eq_exponentialPDFReal {lam₀ lam : ℝ} (hlam₀ : 0 < lam₀) (hlam : 0 < lam) :
    expSPPrior lam₀ lam = exponentialPDFReal lam₀⁻¹ lam := by
  rw [expSPPrior, posteriorDensity_def, ← expSingleMarginal1,
    expSingleMarginal1_eq (inv_pos.mpr hlam₀), inv_inv,
    exponentialPDFReal_of_nonneg (inv_pos.mpr hlam₀).le,
    exponentialPDFReal_of_nonneg hlam.le, mul_right_comm, mul_inv_cancel₀ hlam.ne', one_mul,
    div_eq_inv_mul, mul_comm lam lam₀⁻¹]

/-- The exponential SP prior integrates to `1` over $(0, \infty)$. -/
theorem integral_expSPPrior_eq_one {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∫ lam in Ioi (0 : ℝ), expSPPrior lam₀ lam = 1 := by
  have hm : marginal expParamMeasure (fun y l ↦ exponentialPDFReal l y) (·⁻¹) lam₀⁻¹ ≠ 0 := by
    rw [← expSingleMarginal1, expSingleMarginal1_eq (inv_pos.mpr hlam₀), inv_inv]
    exact hlam₀.ne'
  exact integral_posteriorDensity_eq_one hm

/-- Alternative SP marginal $m_1^{SP}(\mathbf{y}) = \int_0^\infty L(\lambda \mid \mathbf{y})
\pi_1^{SP}(\lambda)\, d\lambda$. -/
def expSPMarginal1 {n : ℕ} (lam₀ : ℝ) (y : Fin n → ℝ) : ℝ :=
  marginal expParamMeasure expSampleLik (expSPPrior lam₀) y

/-- Exact SP marginal under $H_1$:
$m_1^{SP}(\mathbf{y}) = \Gamma(n + 1) / (\lambda_0 (S + \lambda_0^{-1})^{n + 1})$. -/
theorem expSPMarginal1_eq {n : ℕ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀) {y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) :
    expSPMarginal1 lam₀ y =
      Real.Gamma (n + 1) / (lam₀ * (∑ i : Fin n, y i + lam₀⁻¹) ^ (n + 1)) := by
  rw [expSPMarginal1, marginal_def]
  have hS_nonneg : 0 ≤ ∑ i : Fin n, y i := Finset.sum_nonneg fun i _ ↦ hy i
  have hr : 0 < ∑ i : Fin n, y i + lam₀⁻¹ := add_pos_of_nonneg_of_pos hS_nonneg (inv_pos.mpr hlam₀)
  have hcongr : EqOn (fun lam ↦ expSampleLik y lam * expSPPrior lam₀ lam)
      (fun lam ↦ lam₀⁻¹ * (lam ^ (((n : ℝ) + 1) - 1) *
        Real.exp (-((∑ i : Fin n, y i + lam₀⁻¹) * lam)))) (Ioi 0) := by
    intro lam (hlam : 0 < lam)
    dsimp only
    rw [expSampleLik_eq hy lam, expSPPrior_eq_exponentialPDFReal hlam₀ hlam,
      exponentialPDFReal_of_nonneg hlam.le, add_sub_cancel_right, Real.rpow_natCast]
    have hexp : Real.exp (-(lam * ∑ i : Fin n, y i)) * Real.exp (-(lam₀⁻¹ * lam)) =
        Real.exp (-((∑ i : Fin n, y i + lam₀⁻¹) * lam)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc lam ^ n * Real.exp (-(lam * ∑ i : Fin n, y i)) * (lam₀⁻¹ * Real.exp (-(lam₀⁻¹ * lam)))
        = lam₀⁻¹ * (lam ^ n *
            (Real.exp (-(lam * ∑ i : Fin n, y i)) * Real.exp (-(lam₀⁻¹ * lam)))) := by ring
      _ = lam₀⁻¹ * (lam ^ n * Real.exp (-((∑ i : Fin n, y i + lam₀⁻¹) * lam))) := by rw [hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : (0 : ℝ) < (n : ℝ) + 1) hr, one_div,
    Real.inv_rpow hr.le, ← Nat.cast_add_one, Real.rpow_natCast, Nat.cast_add_one]
  field_simp [hlam₀.ne', (pow_pos hr (n + 1)).ne']

/-- Supremum Posterior Bayes factor $B^{SP}_{10}(\mathbf{y}) = m_1^{SP}(\mathbf{y}) /
m_0^{SP}(\mathbf{y})$. -/
def expSPBF10 {n : ℕ} (lam₀ : ℝ) (y : Fin n → ℝ) : ℝ :=
  bayesFactor (expSPMarginal1 lam₀) (expMarginal0 lam₀) y

/-- Closed-form theoretical SP Bayes factor:
$B^{SP}_{10}(\mathbf{y}) = \frac{\Gamma(n + 1) e^{\lambda_0 S}}{(S + \lambda_0^{-1})^{n + 1}
\lambda_0^{n + 1}}$. -/
theorem expSPBF10_eq {n : ℕ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀) {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) :
    expSPBF10 lam₀ y =
      Real.Gamma (n + 1) * Real.exp (lam₀ * ∑ i : Fin n, y i) /
        ((∑ i : Fin n, y i + lam₀⁻¹) ^ (n + 1) * lam₀ ^ (n + 1)) := by
  rw [expSPBF10, bayesFactor_def, expSPMarginal1_eq hlam₀ hy, expMarginal0_def,
    expSampleLik_eq hy lam₀, Real.exp_neg, pow_succ']
  have hr : 0 < ∑ i : Fin n, y i + lam₀⁻¹ :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ hy i) (inv_pos.mpr hlam₀)
  field_simp [hlam₀.ne', (pow_pos hr (n + 1)).ne', (pow_pos hlam₀ n).ne', (Real.exp_pos _).ne']
  ring

/-- Exact algebraic ratio between $B^{SP}_{10}(\mathbf{y})$ and $\overline{B}^I_{10}(\mathbf{y})$:
$B^{SP}_{10} / \overline{B}^I_{10} = e \cdot \frac{n}{\lambda_0 S} \cdot
(1 + (\lambda_0 S)^{-1})^{-(n + 1)}$. -/
theorem expSPBF10_div_ibfUpperBound {n : ℕ} (hn : 1 ≤ n) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) (hS : 0 < ∑ i : Fin n, y i) :
    expSPBF10 lam₀ y / expIbfUpperBound lam₀ y =
      Real.exp 1 * ((n : ℝ) / (lam₀ * ∑ i : Fin n, y i)) *
        (1 + (lam₀ * ∑ i : Fin n, y i)⁻¹) ^ (-((n : ℝ) + 1)) := by
  have hGamma : Real.Gamma ((n : ℝ) + 1) = (n : ℝ) * Real.Gamma (n : ℝ) :=
    Real.Gamma_add_one (Nat.cast_ne_zero.mpr (by omega))
  set S := ∑ i : Fin n, y i
  have h1 : 0 < 1 + (lam₀ * S)⁻¹ := by positivity
  have hfac : (S + lam₀⁻¹) * lam₀ = (lam₀ * S) * (1 + (lam₀ * S)⁻¹) := by
    field_simp [hlam₀.ne', hS.ne']
  have hpow : (S + lam₀⁻¹) ^ (n + 1) * lam₀ ^ (n + 1) =
      (lam₀ * S) ^ (n + 1) * (1 + (lam₀ * S)⁻¹) ^ (n + 1) := by
    rw [← mul_pow, hfac, mul_pow]
  have hrpow : (1 + (lam₀ * S)⁻¹) ^ (-((n : ℝ) + 1)) = ((1 + (lam₀ * S)⁻¹) ^ (n + 1))⁻¹ := by
    rw [Real.rpow_neg h1.le, ← Nat.cast_add_one, Real.rpow_natCast]
  rw [expSPBF10_eq hlam₀ hy, expIbfUpperBound_eq hn hlam₀ hy hS]
  change (Real.Gamma (n + 1) * Real.exp (lam₀ * S) / ((S + lam₀⁻¹) ^ (n + 1) * lam₀ ^ (n + 1))) /
      (Real.exp (-1) * (Real.Gamma n * Real.exp (lam₀ * S)) / (S ^ n * lam₀ ^ n)) =
    Real.exp 1 * ((n : ℝ) / (lam₀ * S)) * (1 + (lam₀ * S)⁻¹) ^ (-((n : ℝ) + 1))
  rw [hGamma, hpow, hrpow, Real.exp_neg, pow_succ, mul_pow]
  have hG : Real.Gamma n ≠ 0 := (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
  field_simp [hG, (Real.exp_pos (lam₀ * S)).ne', (Real.exp_pos 1).ne', (pow_pos h1 (n + 1)).ne',
    hlam₀.ne', hS.ne', (pow_pos hlam₀ n).ne', (pow_pos hS n).ne']

/-- Asymptotic limit of $B^{SP}_{10}(\mathbf{y}_n) / \overline{B}^I_{10}(\mathbf{y}_n)$ for
nonnegative sample sequences whose sample mean converges to $\lambda^{-1}$ (true rate $\lambda$
vs. null rate $\lambda_0$): $\lim_{n \to \infty} B^{SP}_{10}(\mathbf{y}_n) /
\overline{B}^I_{10}(\mathbf{y}_n) = e \cdot (\lambda / \lambda_0) \cdot
\exp(-\lambda / \lambda_0)$. -/
theorem tendsto_expSPBF10_div_ibfUpperBound {lam lam₀ : ℝ} (hlam : 0 < lam) (hlam₀ : 0 < lam₀)
    {y : (n : ℕ) → Fin n → ℝ} (hy : ∀ n i, 0 ≤ y n i)
    (hmean : Tendsto (fun n : ℕ ↦ sampleMean (y n)) atTop (𝓝 lam⁻¹)) :
    Tendsto (fun n : ℕ ↦ expSPBF10 lam₀ (y n) / expIbfUpperBound lam₀ (y n)) atTop
      (𝓝 (Real.exp 1 * (lam / lam₀) * Real.exp (-(lam / lam₀)))) := by
  set c : ℝ := lam / lam₀
  have hc : 0 < c := div_pos hlam hlam₀
  let a : ℕ → ℝ := fun n ↦ (lam₀ * sampleMean (y n))⁻¹
  have ha : Tendsto a atTop (𝓝 c) := by
    have hmul : Tendsto (fun n ↦ lam₀ * sampleMean (y n)) atTop (𝓝 (lam₀ * lam⁻¹)) :=
      tendsto_const_nhds.mul hmean
    have hinv := hmul.inv₀ (mul_pos hlam₀ (inv_pos.mpr hlam)).ne'
    simpa only [a, c, mul_inv, inv_inv, div_eq_inv_mul] using hinv
  have ha_pos : ∀ᶠ n in atTop, 0 < a n := ha.eventually (Ioi_mem_nhds hc)
  have hmean_pos : ∀ᶠ n in atTop, 0 < sampleMean (y n) :=
    hmean.eventually (Ioi_mem_nhds (inv_pos.mpr hlam))
  let x : ℕ → ℝ := fun n ↦ a n / (n : ℝ)
  have hx0 : Tendsto x atTop (𝓝 0) := by
    simpa [x] using ha.div_atTop tendsto_natCast_atTop_atTop
  have hx_pos : ∀ᶠ n in atTop, 0 < x n := by
    filter_upwards [ha_pos, eventually_ge_atTop 1] with n hna hn1
    exact div_pos hna (Nat.cast_pos.mpr (by omega))
  have hx_nhds : Tendsto x atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx0, hx_pos.mono fun _ h ↦ h.ne'⟩
  have hslope : Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (𝓝[≠] 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero
    simpa [smul_eq_mul, Real.log_one, sub_zero, div_eq_inv_mul] using h
  have hlog_div : Tendsto (fun n ↦ Real.log (1 + x n) / x n) atTop (𝓝 1) :=
    hslope.comp hx_nhds
  have hn1_div : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hexp_arg : Tendsto (fun n : ℕ ↦ Real.log (1 + x n) * (-((n : ℝ) + 1))) atTop (𝓝 (-c)) := by
    have hprod : Tendsto (fun n : ℕ ↦ -((((n : ℝ) + 1) / (n : ℝ)) * a n *
        (Real.log (1 + x n) / x n))) atTop (𝓝 (-(1 * c * 1))) :=
      ((hn1_div.mul ha).mul hlog_div).neg
    rw [one_mul, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [ha_pos, eventually_ge_atTop 1] with n hna hn1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [x]; field_simp [hn0, hna.ne']
  have hrpow : Tendsto (fun n : ℕ ↦ (1 + x n) ^ (-((n : ℝ) + 1))) atTop (𝓝 (Real.exp (-c))) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp hexp_arg).congr' ?_
    filter_upwards [hx_pos] with n hxn
    simp only [Function.comp_apply, Real.rpow_def_of_pos (by linarith : 0 < 1 + x n)]
  have hmain : Tendsto (fun n : ℕ ↦ Real.exp 1 * a n * (1 + x n) ^ (-((n : ℝ) + 1))) atTop
      (𝓝 (Real.exp 1 * c * Real.exp (-c))) := ((tendsto_const_nhds.mul ha).mul hrpow)
  refine hmain.congr' ?_
  filter_upwards [hmean_pos, eventually_ge_atTop 1] with n hmn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_eq : ∑ i : Fin n, y n i = sampleMean (y n) * (n : ℝ) := by
    rw [sampleMean_apply, Fintype.card_fin, div_mul_cancel₀ _ hn_pos.ne']
  have hS_pos : 0 < ∑ i : Fin n, y n i := by rw [hS_eq]; exact mul_pos hmn hn_pos
  rw [expSPBF10_div_ibfUpperBound hn1 hlam₀ (hy n) hS_pos, hS_eq]
  have hr1 : (n : ℝ) / (lam₀ * (sampleMean (y n) * (n : ℝ))) = a n := by
    simp only [a]; field_simp [hlam₀.ne', hmn.ne', hn_pos.ne']
  have hr2 : (lam₀ * (sampleMean (y n) * (n : ℝ)))⁻¹ = x n := by
    simp only [x, a]; field_simp [hlam₀.ne', hmn.ne', hn_pos.ne']
  rw [hr1, hr2]

/-- Under $H_0$ ($\lambda = \lambda_0$), for any nonnegative sample sequence with sample mean
converging to $\lambda_0^{-1}$, the ratio
$B^{SP}_{10}(\mathbf{y}_n) / \overline{B}^I_{10}(\mathbf{y}_n)$ converges to `1`. -/
theorem tendsto_expSPBF10_div_ibfUpperBound_H0 {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {y : (n : ℕ) → Fin n → ℝ} (hy : ∀ n i, 0 ≤ y n i)
    (hmean : Tendsto (fun n : ℕ ↦ sampleMean (y n)) atTop (𝓝 lam₀⁻¹)) :
    Tendsto (fun n : ℕ ↦ expSPBF10 lam₀ (y n) / expIbfUpperBound lam₀ (y n)) atTop (𝓝 1) := by
  have h := tendsto_expSPBF10_div_ibfUpperBound hlam₀ hlam₀ hy hmean
  have hval : Real.exp 1 * (lam₀ / lam₀) * Real.exp (-(lam₀ / lam₀)) = 1 := by
    rw [div_self hlam₀.ne', mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rwa [hval] at h

/-- Under $H_1$ ($\lambda \neq \lambda_0$), the asymptotic limit $e (\lambda / \lambda_0)
e^{-\lambda / \lambda_0}$ of $B^{SP}_{10} / \overline{B}^I_{10}$ is strictly less than `1`,
showing that $B^{SP}_{10}$ and $\overline{B}^I_{10}$ do not agree asymptotically under $H_1$. -/
theorem expSPBF10_div_ibfUpperBound_H1_lt_one {lam lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hne : lam ≠ lam₀) :
    Real.exp 1 * (lam / lam₀) * Real.exp (-(lam / lam₀)) < 1 := by
  set c := lam / lam₀
  have hc_ne : c ≠ 1 := fun hc1 ↦
    hne (by simpa [c] using (div_eq_one_iff_eq hlam₀.ne').mp hc1)
  have hstrict : c < Real.exp (c - 1) := by linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hc_ne)]
  calc Real.exp 1 * c * Real.exp (-c) = c * (Real.exp 1 * Real.exp (-c)) := by ring
    _ < Real.exp (c - 1) * (Real.exp 1 * Real.exp (-c)) :=
        mul_lt_mul_of_pos_right hstrict (mul_pos (Real.exp_pos 1) (Real.exp_pos (-c)))
    _ = 1 := by
        rw [← Real.exp_add, ← Real.exp_add, show c - 1 + (1 + -c) = 0 by ring, Real.exp_zero]

/-- Finite-sample counterexample showing $B^{SP}_{10} \neq \overline{B}^I_{10}$: at $n = 1$,
$\mathbf{y} = (1)$, and $\lambda_0 = 1$, $B^{SP}_{10} = e / 4 \neq 1 = \overline{B}^I_{10}$. -/
theorem expSPBF10_ne_ibfUpperBound_counterexample :
    let y : Fin 1 → ℝ := ![1]
    expSPBF10 1 y = Real.exp 1 / 4 ∧ expIbfUpperBound 1 y = 1 ∧
      expSPBF10 1 y ≠ expIbfUpperBound 1 y := by
  intro y
  have hy : ∀ i : Fin 1, 0 ≤ y i := fun i ↦ by fin_cases i; norm_num [y]
  have hS : ∑ i : Fin 1, y i = 1 := by simp [y]
  have hsp : expSPBF10 1 y = Real.exp 1 / 4 := by
    rw [expSPBF10_eq zero_lt_one hy, hS, Nat.cast_one, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one]
    norm_num
  have hibf : expIbfUpperBound 1 y = 1 := by
    rw [expIbfUpperBound_eq (by omega) zero_lt_one hy (by linarith), hS, Nat.cast_one,
      Real.Gamma_one]
    simp [← Real.exp_add]
  have hne : Real.exp 1 / 4 ≠ 1 := by linarith [Real.exp_one_lt_three]
  exact ⟨hsp, hibf, by rw [hsp, hibf]; exact hne⟩

end ExponentialSP

/-! ### Chapter 6, Section 6.3: Exponential EP Prior and EP Bayes Factor -/

section ExponentialEP

/-- Expected Posterior (EP) prior for $H_1$ in the exponential model: the equal-weight mixture of
the $n$ single-observation Jeffreys posteriors $\pi(\lambda \mid y_i) = y_i e^{-\lambda y_i}$. -/
def expEPPrior {n : ℕ} (y : Fin n → ℝ) (lam : ℝ) : ℝ :=
  epPrior expParamMeasure (fun x l ↦ exponentialPDFReal l x) (·⁻¹) Finset.univ y lam

/-- Exact closed form of the exponential EP prior:
$\pi_1^{EP}(\lambda) = n^{-1} \sum_{i=1}^n \mathrm{Exp}(y_i)(\lambda)$ for $\lambda > 0$. -/
theorem expEPPrior_eq {n : ℕ} {y : Fin n → ℝ} (hy : ∀ i, 0 < y i) {lam : ℝ} (hlam : 0 < lam) :
    expEPPrior y lam = (n : ℝ)⁻¹ * ∑ i : Fin n, exponentialPDFReal (y i) lam := by
  rw [expEPPrior, epPrior_def, Finset.card_univ, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [posteriorDensity_def, ← expSingleMarginal1, expSingleMarginal1_eq (hy i),
    exponentialPDFReal_of_nonneg (hy i).le, exponentialPDFReal_of_nonneg hlam.le,
    mul_right_comm, mul_inv_cancel₀ hlam.ne', one_mul, div_inv_eq_mul, mul_comm lam (y i)]
  ring

/-- The exponential EP prior integrates to `1` over $(0, \infty)$ for positive samples. -/
theorem integral_expEPPrior_eq_one {n : ℕ} (hn : 1 ≤ n) {y : Fin n → ℝ} (hy : ∀ i, 0 < y i) :
    ∫ lam in Ioi (0 : ℝ), expEPPrior y lam = 1 := by
  have hT : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine integral_epPrior_eq_one hT fun i _ ↦ ⟨?_, ?_⟩
  · have hcongr : EqOn (fun lam ↦ exponentialPDFReal lam (y i) * lam⁻¹)
        (fun lam ↦ lam ^ ((1 : ℝ) - 1) * Real.exp (-(y i * lam))) (Ioi 0) := by
      intro lam (hlam : 0 < lam)
      dsimp only
      rw [exponentialPDFReal_of_nonneg (hy i).le, sub_self, Real.rpow_zero, one_mul,
        mul_right_comm, mul_inv_cancel₀ hlam.ne', one_mul, mul_comm lam (y i)]
    exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one (hy i)).congr_fun
      hcongr.symm measurableSet_Ioi
  · rw [← expSingleMarginal1, expSingleMarginal1_eq (hy i)]
    exact inv_pos.mpr (hy i)

/-- Alternative EP marginal $m_1^{EP}(\mathbf{y}) = \int_0^\infty L(\lambda \mid \mathbf{y})
\pi_1^{EP}(\lambda)\, d\lambda$. -/
def expEPMarginal1 {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  marginal expParamMeasure expSampleLik (expEPPrior y) y

private lemma integral_finset_sum_Ioi {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi (0 : ℝ)) volume) :
    ∫ x in Ioi (0 : ℝ), ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in Ioi (0 : ℝ), f i x := by
  classical
  have haux : ∀ t : Finset ι, (∀ i ∈ t, IntegrableOn (f i) (Ioi (0 : ℝ)) volume) →
      IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) (Ioi (0 : ℝ)) volume ∧
        ∫ x in Ioi (0 : ℝ), ∑ i ∈ t, f i x = ∑ i ∈ t, ∫ x in Ioi (0 : ℝ), f i x := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; exact ⟨by simp only [Finset.sum_empty]; exact integrableOn_zero, by simp⟩
    | insert a u ha ih =>
      intro hu
      have ha_int := hu a (Finset.mem_insert_self a u)
      obtain ⟨hu_int, hu_eq⟩ := ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hu_int, by rw [integral_add ha_int hu_int, hu_eq]⟩
  exact (haux s hf).2

/-- Exact EP marginal under $H_1$:
$m_1^{EP}(\mathbf{y}) = n^{-1} \Gamma(n + 1) \sum_{i=1}^n y_i (S + y_i)^{-(n + 1)}$. -/
theorem expEPMarginal1_eq {n : ℕ} {y : Fin n → ℝ} (hy : ∀ i, 0 < y i) :
    expEPMarginal1 y =
      (n : ℝ)⁻¹ * Real.Gamma (n + 1) *
        ∑ i : Fin n, y i * (∑ j : Fin n, y j + y i) ^ (-((n : ℝ) + 1)) := by
  set S := ∑ j : Fin n, y j
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ (hy i).le
  have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [expEPMarginal1, marginal_def]
  have hcongr : EqOn (fun lam ↦ expSampleLik y lam * expEPPrior y lam)
      (fun lam ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        y i * (lam ^ (((n : ℝ) + 1) - 1) * Real.exp (-((S + y i) * lam)))) (Ioi 0) := by
    intro lam (hlam : 0 < lam)
    dsimp only
    rw [expSampleLik_eq (fun i ↦ (hy i).le) lam, expEPPrior_eq hy hlam, ← mul_assoc,
      mul_comm (lam ^ n * Real.exp (-(lam * S))) (n : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [exponentialPDFReal_of_nonneg hlam.le, add_sub_cancel_right, Real.rpow_natCast]
    have hexp : Real.exp (-(lam * S)) * Real.exp (-(y i * lam)) =
        Real.exp (-((S + y i) * lam)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc lam ^ n * Real.exp (-(lam * S)) * (y i * Real.exp (-(y i * lam)))
        = y i * (lam ^ n * (Real.exp (-(lam * S)) * Real.exp (-(y i * lam)))) := by ring
      _ = y i * (lam ^ n * Real.exp (-((S + y i) * lam))) := by rw [hexp]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      IntegrableOn
        (fun lam ↦ y i * (lam ^ (((n : ℝ) + 1) - 1) * Real.exp (-((S + y i) * lam)))) (Ioi 0) :=
    fun i _ ↦
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha
        (add_pos_of_nonneg_of_pos hS_nonneg (hy i))).const_mul (y i)
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_finset_sum_Ioi Finset.univ hint, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hr : 0 < S + y i := add_pos_of_nonneg_of_pos hS_nonneg (hy i)
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, one_div,
    Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
  ring

/-- Expected Posterior Bayes factor $B^{EP}_{10}(\mathbf{y}) = m_1^{EP}(\mathbf{y}) /
m_0^{EP}(\mathbf{y})$. -/
def expEPBF10 {n : ℕ} (lam₀ : ℝ) (y : Fin n → ℝ) : ℝ :=
  bayesFactor expEPMarginal1 (expMarginal0 lam₀) y

/-- Closed-form EP Bayes factor:
$B^{EP}_{10}(\mathbf{y}) = \frac{n^{-1} \Gamma(n + 1) \sum_{i=1}^n y_i (S + y_i)^{-(n + 1)}}
{\lambda_0^n \exp(-\lambda_0 S)}$. -/
theorem expEPBF10_eq {n : ℕ} (lam₀ : ℝ) {y : Fin n → ℝ} (hy : ∀ i, 0 < y i) :
    expEPBF10 lam₀ y =
      ((n : ℝ)⁻¹ * Real.Gamma (n + 1) *
        ∑ i : Fin n, y i * (∑ j : Fin n, y j + y i) ^ (-((n : ℝ) + 1))) /
        (lam₀ ^ n * Real.exp (-(lam₀ * ∑ j : Fin n, y j))) := by
  rw [expEPBF10, bayesFactor_def, expEPMarginal1_eq hy, expMarginal0_def,
    expSampleLik_eq (fun i ↦ (hy i).le) lam₀]

end ExponentialEP

/-! ### Chapter 9, Section 9.2: Ghosh--Samanta Non-Existence for the Exponential Model -/

section ExponentialGS

/-- Under $H_0$, the single-observation marginal $m_0(y) = \lambda_0 e^{-\lambda_0 y}$ attains
its maximum on $[0, \infty)$ at $y_0 = 0$. -/
theorem expNullMarginal_le_at_zero {lam₀ y : ℝ} (hlam₀ : 0 < lam₀) (hy : 0 ≤ y) :
    expSingleMarginal0 lam₀ y ≤ expSingleMarginal0 lam₀ 0 := by
  rw [expSingleMarginal0, expSingleMarginal0, exponentialPDFReal_of_nonneg hy,
    exponentialPDFReal_of_nonneg le_rfl, mul_zero, neg_zero, Real.exp_zero, mul_one]
  nlinarith [Real.exp_le_one_iff.mpr (by nlinarith : -(lam₀ * y) ≤ 0)]

/-- Strict maximality of $m_0(y)$ at $y_0 = 0$ for every $y > 0$. -/
theorem expNullMarginal_lt_at_zero {lam₀ y : ℝ} (hlam₀ : 0 < lam₀) (hy : 0 < y) :
    expSingleMarginal0 lam₀ y < expSingleMarginal0 lam₀ 0 := by
  rw [expSingleMarginal0, expSingleMarginal0, exponentialPDFReal_of_nonneg hy.le,
    exponentialPDFReal_of_nonneg le_rfl, mul_zero, neg_zero, Real.exp_zero, mul_one]
  nlinarith [Real.exp_lt_one_iff.mpr (by nlinarith : -(lam₀ * y) < 0)]

/-- At $y_0 = 0$, the integrand $\lambda \mapsto f(0 \mid \lambda) \lambda^{-1}$ is identically
`1` on $(0, \infty)$, so it is not integrable on $(0, \infty)$. -/
theorem not_integrableOn_expMarginal1_zero :
    ¬ IntegrableOn (fun lam ↦ exponentialPDFReal lam 0 * lam⁻¹) (Ioi (0 : ℝ)) volume := by
  have hcongr : EqOn (fun lam ↦ exponentialPDFReal lam 0 * lam⁻¹) (fun _ ↦ (1 : ℝ)) (Ioi 0) := by
    intro lam (hlam : 0 < lam)
    dsimp only
    rw [exponentialPDFReal_of_nonneg le_rfl, mul_zero, neg_zero, Real.exp_zero, mul_one,
      mul_inv_cancel₀ hlam.ne']
  rw [integrableOn_congr_fun hcongr measurableSet_Ioi, integrableOn_const_iff]
  push Not
  exact ⟨by simp, by simp [Real.volume_Ioi]⟩

/-- Consequently $y_0 = 0$ is not a proper training sample under the Jeffreys prior, so the
Ghosh--Samanta calibration at $y_0 = \arg\sup_{y \ge 0} m_0(y) = 0$ does not exist. -/
theorem not_isProperTrainingSample_exp_zero :
    ¬ IsProperTrainingSample expParamMeasure (fun x lam ↦ exponentialPDFReal lam x) (·⁻¹) 0 :=
  fun h ↦ not_integrableOn_expMarginal1_zero h.1

/-- Right-hand limit of $B^N_{01}(y)$ as $y \to 0^+$: $B^N_{01}(y) = y \lambda_0 e^{-\lambda_0 y}$
tends to `0`, confirming that no finite nonzero constant $c$ satisfies $c B_{10}(y_0) = 1$. -/
theorem tendsto_expSingleBF01_zero (lam₀ : ℝ) :
    Tendsto (bayesFactor (expSingleMarginal0 lam₀) expSingleMarginal1) (𝓝[>] 0) (𝓝 0) := by
  have hfun : Continuous (fun y : ℝ ↦ y * lam₀ * Real.exp (-(lam₀ * y))) :=
    (continuous_id.mul continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  have hcont : Tendsto (fun y : ℝ ↦ y * lam₀ * Real.exp (-(lam₀ * y))) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ ↦ y * lam₀ * Real.exp (-(lam₀ * y))) (𝓝[>] (0 : ℝ))
        (𝓝 (0 * lam₀ * Real.exp (-(lam₀ * 0)))) :=
      (hfun.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h0
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (expSingleBF01_eq lam₀ hy).symm

end ExponentialGS

end Papers.arxiv_2402_06112
