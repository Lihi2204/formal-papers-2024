module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kim, Piotr Kokoszka, "Extremal
   correlation coefficient for functional data", arXiv:2405.17318,
   https://arxiv.org/abs/2405.17318. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Martingale-Difference Bernstein Inequality for Functions of Independent Variables

Formalizes McDiarmid's martingale-difference Bernstein concentration inequality for real-valued
measurable functions of mutually independent random variables taking values in an arbitrary
measurable space $\mathcal{Z}$, together with its regular conditional expectation identification,
variance decomposition, two-sided concentration corollary, and a concrete non-vacuity witness on a
product Rademacher space (`arXiv:2405.17318`, under standard Lean axioms).

## Main declarations

- `Papers.«arxiv-2405.17318».prefixSplice`: splices the first `k` coordinates of `z` with the
  remaining coordinates of `w` on `Fin n → 𝓏`.
- `Papers.«arxiv-2405.17318».condPrefixExpectation`: marginal expectation of `f` holding the first
  `k` coordinates fixed at `z`.
- `Papers.«arxiv-2405.17318».deviationFun`,
  `Papers.«arxiv-2405.17318».deviationFun_eq_integral_sub`,
  `Papers.«arxiv-2405.17318».sum_deviationFun_eq_sub_integral`: coordinate martingale-difference
  deviation $g_i$ and its telescoping decomposition.
- `Papers.«arxiv-2405.17318».prefixSigmaAlgebra`,
  `Papers.«arxiv-2405.17318».condPrefixExpectation_ae_eq_condExp`,
  `Papers.«arxiv-2405.17318».deviationFun_ae_eq_condExp_sub`: almost-everywhere identification of
  `condPrefixExpectation` and `deviationFun` with measure-theoretic conditional expectations under
  `iIndepFun Z P`.
- `Papers.«arxiv-2405.17318».stepCondVar`,
  `Papers.«arxiv-2405.17318».integral_deviationFun_update_eq_zero`,
  `Papers.«arxiv-2405.17318».stepCondVar_eq_variance`,
  `Papers.«arxiv-2405.17318».stepCondVar_le_integral_sub_sq`: conditional step variance, centered
  martingale-difference property, `ProbabilityTheory.variance` identity, and quadratic difference
  bound.
- `Papers.«arxiv-2405.17318».maxDeviation`,
  `Papers.«arxiv-2405.17318».supSumCondVar`: supremum upper deviation $b$ and supremum sum of
  conditional variances $\hat{v}$.
- `Papers.«arxiv-2405.17318».mgf_sub_integral_le_exp_bennettPhi`,
  `Papers.«arxiv-2405.17318».measureReal_sub_integral_ge_le_exp_bennettRate`,
  `Papers.«arxiv-2405.17318».measureReal_sub_integral_ge_le_exp_bernstein`,
  `Papers.«arxiv-2405.17318».mcdiarmid_bernstein_ge_le`,
  `Papers.«arxiv-2405.17318».measureReal_abs_sub_integral_ge_le_two_mul_exp_bernstein`:
  supermartingale Bennett MGF bound, one-sided Bennett and Bernstein tail bounds, supremum form,
  and two-sided Bernstein concentration inequality.
- `Papers.«arxiv-2405.17318».exists_nontrivial_martingale_bernstein_witness`: concrete non-vacuity
  witness on a two-coordinate Rademacher product space with genuinely state-dependent conditional
  variance.

## Source correspondence

- `ecc.tex` (`arXiv:2405.17318`):
  - Equations `\label{eq:gi}`, `\label{eq:b}`, `\label{eq:v}` (`ecc.tex:1184-1195`) and martingale
    difference reductions (`ecc.tex:1243, 1254-1258`):
    `prefixSplice`, `condPrefixExpectation`, `deviationFun`, `deviationFun_eq_integral_sub`,
    `sum_deviationFun_eq_sub_integral`, `prefixSigmaAlgebra`,
    `condPrefixExpectation_ae_eq_condExp`, `deviationFun_ae_eq_condExp_sub`, `stepCondVar`,
    `integral_deviationFun_update_eq_zero`, `stepCondVar_eq_variance`,
    `stepCondVar_le_integral_sub_sq`, `maxDeviation`, `supSumCondVar`.
  - Lemma `\label{l:Bern}` (`ecc.tex:1181-1199`) and its one-sided and two-sided applications
    (`ecc.tex:1264-1270`):
    `mgf_sub_integral_le_exp_bennettPhi`, `measureReal_sub_integral_ge_le_exp_bennettRate`,
    `measureReal_sub_integral_ge_le_exp_bernstein`, `mcdiarmid_bernstein_ge_le`,
    `measureReal_abs_sub_integral_ge_le_two_mul_exp_bernstein`.

## Formalization Notes

In `ecc.tex` (`arXiv:2405.17318`), the display of `\label{l:Bern}`
(`ecc.tex:1197`) writes threshold variable `t` on the left-hand side while quantifying
`\varepsilon \ge 0` at `ecc.tex:1195` and writing `\varepsilon` in the right-hand exponent and in
the subsequent application at `ecc.tex:1265`; our formalization uses a single threshold variable
`ε` on both sides, states mutual independence `iIndepFun Z P` explicitly (as invoked at
`ecc.tex:1241`), and guards the positive denominator `0 < v + b * ε / 3`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace Papers.arxiv_2405_17318

/-! ### Coordinate prefix splicing -/

section PrefixSplice

/-- Splices the first `k` coordinates of `z` with the remaining coordinates of `w` on
`Fin n → 𝓏`. -/
def prefixSplice {n : ℕ} {𝓏 : Type*} (k : ℕ) (z w : Fin n → 𝓏) : Fin n → 𝓏 :=
  fun j ↦ if (j : ℕ) < k then z j else w j

theorem prefixSplice_def {n : ℕ} {𝓏 : Type*} (k : ℕ) (z w : Fin n → 𝓏) :
    prefixSplice k z w = fun j : Fin n ↦ if (j : ℕ) < k then z j else w j := by
  rfl

@[simp, grind =]
theorem prefixSplice_apply {n : ℕ} {𝓏 : Type*} (k : ℕ) (z w : Fin n → 𝓏) (j : Fin n) :
    prefixSplice k z w j = if (j : ℕ) < k then z j else w j := by
  rfl

@[simp, grind =]
theorem prefixSplice_zero {n : ℕ} {𝓏 : Type*} (z w : Fin n → 𝓏) :
    prefixSplice 0 z w = w := by ext j; simp

/-- When `n ≤ k`, `prefixSplice k z w` equals `z` at every coordinate. -/
theorem prefixSplice_of_ge {n : ℕ} {𝓏 : Type*} {k : ℕ} (hk : n ≤ k) (z w : Fin n → 𝓏) :
    prefixSplice k z w = z := by ext j; simp [lt_of_lt_of_le j.isLt hk]

@[simp, grind =]
theorem prefixSplice_self {n : ℕ} {𝓏 : Type*} (z w : Fin n → 𝓏) :
    prefixSplice n z w = z := by
  exact prefixSplice_of_ge le_rfl z w

@[simp, grind =]
theorem prefixSplice_idem {n : ℕ} {𝓏 : Type*} (k : ℕ) (z : Fin n → 𝓏) :
    prefixSplice k z z = z := by ext j; simp

theorem prefixSplice_apply_of_lt {n : ℕ} {𝓏 : Type*} {k : ℕ} (z w : Fin n → 𝓏) {j : Fin n}
    (hj : (j : ℕ) < k) : prefixSplice k z w j = z j := by simp [hj]

theorem prefixSplice_apply_of_le {n : ℕ} {𝓏 : Type*} {k : ℕ} (z w : Fin n → 𝓏) {j : Fin n}
    (hj : k ≤ (j : ℕ)) : prefixSplice k z w j = w j := by simp [Nat.not_lt.mpr hj]

/-- Updating `z` at coordinate `i` with `k ≤ i` leaves `prefixSplice k z w` unchanged. -/
@[simp, grind =]
theorem prefixSplice_update_of_le {n : ℕ} {𝓏 : Type*} {k : ℕ} {i : Fin n} (hi : k ≤ (i : ℕ))
    (z w : Fin n → 𝓏) (x : 𝓏) :
    prefixSplice k (Function.update z i x) w = prefixSplice k z w := by
  classical
  ext j
  by_cases hj : (j : ℕ) < k
  · have hji : j ≠ i := fun h ↦ by omega
    simp [hj, hji]
  · simp [hj]

/-- Single-step coordinate transfer between `prefixSplice (i + 1)` and `prefixSplice i`. -/
theorem prefixSplice_succ_update_eq {n : ℕ} {𝓏 : Type*} (i : Fin n) (z w : Fin n → 𝓏) (x : 𝓏) :
    prefixSplice ((i : ℕ) + 1) (Function.update z i x) w =
      prefixSplice (i : ℕ) z (Function.update w i x) := by
  classical
  ext j
  rcases lt_trichotomy (j : ℕ) (i : ℕ) with hlt | heq | hgt
  · have hji : j ≠ i := fun h ↦ by omega
    simp [hlt, (by omega : (j : ℕ) < (i : ℕ) + 1), hji]
  · have hji : j = i := Fin.ext heq
    subst hji; simp
  · have hji : j ≠ i := fun h ↦ by omega
    have hn1 : ¬(j : ℕ) < (i : ℕ) + 1 := by omega
    have hn0 : ¬(j : ℕ) < (i : ℕ) := by omega
    simp only [prefixSplice_apply, hn1, hn0, ↓reduceIte, Function.update_of_ne hji]

private lemma measurable_prefixSplice_uncurry {n : ℕ} {𝓏 : Type*} [MeasurableSpace 𝓏] (k : ℕ) :
    Measurable (fun p : (Fin n → 𝓏) × (Fin n → 𝓏) ↦ prefixSplice k p.1 p.2) := by
  refine Measurable.of_eval fun j ↦ ?_
  by_cases hj : (j : ℕ) < k
  · simp only [prefixSplice_apply, hj, ↓reduceIte]
    exact (measurable_pi_apply j).comp measurable_fst
  · simp only [prefixSplice_apply, hj, ↓reduceIte]
    exact (measurable_pi_apply j).comp measurable_snd

private lemma measurable_prefixSplice_right {n : ℕ} {𝓏 : Type*} [MeasurableSpace 𝓏] (k : ℕ)
    (z : Fin n → 𝓏) : Measurable (fun w : Fin n → 𝓏 ↦ prefixSplice k z w) :=
  (measurable_prefixSplice_uncurry k).comp (measurable_const.prodMk measurable_id)

private lemma measurable_update_uncurry {n : ℕ} {𝓏 : Type*} [MeasurableSpace 𝓏] (i : Fin n) :
    Measurable (fun p : (Fin n → 𝓏) × 𝓏 ↦ Function.update p.1 i p.2) := by
  classical
  refine Measurable.of_eval fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self]; exact measurable_snd
  · simp only [Function.update_of_ne hji]; exact (measurable_pi_apply j).comp measurable_fst

end PrefixSplice

/-! ### Prefix marginal expectations, deviations, and conditional variances -/

section FunctionalDefinitions

variable {Ω 𝓏 : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Marginal expectation of `f` when the first `k` coordinates are fixed to `z` and the remaining
coordinates follow `Z` under `P`. -/
noncomputable def condPrefixExpectation (P : Measure Ω) (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (k : ℕ) (z : Fin n → 𝓏) : ℝ :=
  ∫ ω, f (prefixSplice k z (fun j ↦ Z j ω)) ∂P

theorem condPrefixExpectation_def (P : Measure Ω) (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (k : ℕ) (z : Fin n → 𝓏) :
    condPrefixExpectation P Z f k z = ∫ ω, f (prefixSplice k z (fun j ↦ Z j ω)) ∂P := by
  rfl

@[simp, grind =]
theorem condPrefixExpectation_zero (P : Measure Ω) (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (z : Fin n → 𝓏) :
    condPrefixExpectation P Z f 0 z = ∫ ω, f (fun j ↦ Z j ω) ∂P := by
  simp [condPrefixExpectation_def]

/-- When `n ≤ k` and `P` is a probability measure, `condPrefixExpectation P Z f k z = f z`. -/
theorem condPrefixExpectation_of_ge (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) {k : ℕ} (hk : n ≤ k) (z : Fin n → 𝓏) :
    condPrefixExpectation P Z f k z = f z := by
  simp [condPrefixExpectation_def, prefixSplice_of_ge hk]

@[simp, grind =]
theorem condPrefixExpectation_self (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) (z : Fin n → 𝓏) :
    condPrefixExpectation P Z f n z = f z := by
  exact condPrefixExpectation_of_ge P Z f le_rfl z

@[simp, grind =]
theorem condPrefixExpectation_update_of_le (P : Measure Ω) (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) {k : ℕ} {i : Fin n} (hi : k ≤ (i : ℕ)) (z : Fin n → 𝓏) (x : 𝓏) :
    condPrefixExpectation P Z f k (Function.update z i x) = condPrefixExpectation P Z f k z := by
  simp [condPrefixExpectation_def, prefixSplice_update_of_le hi]

@[simp]
theorem condPrefixExpectation_neg (P : Measure Ω) (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (k : ℕ) (z : Fin n → 𝓏) :
    condPrefixExpectation P Z (fun w ↦ -f w) k z = -condPrefixExpectation P Z f k z := by
  simp [condPrefixExpectation_def, integral_neg]

/-- Coordinate martingale-difference deviation function
`g_i(z) = condPrefixExpectation P Z f (i + 1) z - condPrefixExpectation P Z f i z`. -/
noncomputable def deviationFun (P : Measure Ω) (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (i : Fin n) (z : Fin n → 𝓏) : ℝ :=
  condPrefixExpectation P Z f ((i : ℕ) + 1) z - condPrefixExpectation P Z f (i : ℕ) z

theorem deviationFun_def (P : Measure Ω) (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (i : Fin n) (z : Fin n → 𝓏) :
    deviationFun P Z f i z =
      condPrefixExpectation P Z f ((i : ℕ) + 1) z - condPrefixExpectation P Z f (i : ℕ) z := by
  rfl

/-- Integral-of-difference representation of `deviationFun`. -/
theorem deviationFun_eq_integral_sub {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    {f : (Fin n → 𝓏) → ℝ} {i : Fin n} {z : Fin n → 𝓏}
    (hi1 : Integrable (fun ω ↦ f (prefixSplice ((i : ℕ) + 1) z (fun j ↦ Z j ω))) P)
    (hi0 : Integrable (fun ω ↦ f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) P) :
    deviationFun P Z f i z =
      ∫ ω, (f (prefixSplice ((i : ℕ) + 1) z (fun j ↦ Z j ω)) -
        f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) ∂P := by
  rw [deviationFun_def, condPrefixExpectation_def, condPrefixExpectation_def,
    ← integral_sub hi1 hi0]

@[simp, grind =]
theorem deviationFun_update_of_lt (P : Measure Ω) (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) {i j : Fin n} (hij : (i : ℕ) < (j : ℕ)) (z : Fin n → 𝓏) (x : 𝓏) :
    deviationFun P Z f i (Function.update z j x) = deviationFun P Z f i z := by
  simp [deviationFun_def, condPrefixExpectation_update_of_le P Z f (Nat.succ_le_of_lt hij),
    condPrefixExpectation_update_of_le P Z f hij.le]

@[simp]
theorem deviationFun_neg (P : Measure Ω) (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (i : Fin n) (z : Fin n → 𝓏) :
    deviationFun P Z (fun w ↦ -f w) i z = -deviationFun P Z f i z := by
  rw [deviationFun_def, deviationFun_def, condPrefixExpectation_neg, condPrefixExpectation_neg]
  ring

/-- Pointwise telescoping decomposition of `f z - ∫ ω, f (fun j ↦ Z j ω) ∂P` as the sum of
coordinate deviations `deviationFun P Z f i z`. -/
theorem sum_deviationFun_eq_sub_integral (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) (z : Fin n → 𝓏) :
    ∑ i : Fin n, deviationFun P Z f i z = f z - ∫ ω, f (fun j ↦ Z j ω) ∂P := by
  have htel := Finset.sum_range_sub (fun k ↦ condPrefixExpectation P Z f k z) n
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦
    condPrefixExpectation P Z f (k + 1) z - condPrefixExpectation P Z f k z) n] at htel
  simpa [deviationFun_def] using htel

/-- Step conditional second moment
`∫ ω', (deviationFun P Z f i (Function.update z i (Z i ω'))) ^ 2 ∂P`,
which equals the conditional variance of `g_i(z_0, ..., z_{i-1}, Z'_i)` under `iIndepFun Z P`. -/
noncomputable def stepCondVar (P : Measure Ω) (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (i : Fin n) (z : Fin n → 𝓏) : ℝ :=
  ∫ ω', (deviationFun P Z f i (Function.update z i (Z i ω'))) ^ 2 ∂P

theorem stepCondVar_def (P : Measure Ω) (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (i : Fin n) (z : Fin n → 𝓏) :
    stepCondVar P Z f i z =
      ∫ ω', (deviationFun P Z f i (Function.update z i (Z i ω'))) ^ 2 ∂P := by
  rfl

/-- `stepCondVar` is nonnegative everywhere. -/
theorem stepCondVar_nonneg (P : Measure Ω) (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (i : Fin n) (z : Fin n → 𝓏) :
    0 ≤ stepCondVar P Z f i z := by
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- `stepCondVar P Z f i z` depends only on coordinates strictly before `i`. -/
@[simp, grind =]
theorem stepCondVar_update_of_le (P : Measure Ω) (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) {i j : Fin n} (hij : (i : ℕ) ≤ (j : ℕ)) (z : Fin n → 𝓏) (x : 𝓏) :
    stepCondVar P Z f i (Function.update z j x) = stepCondVar P Z f i z := by
  classical
  rw [stepCondVar_def, stepCondVar_def]
  congr with ω'
  rcases hij.eq_or_lt with heq | hlt
  · have hji : j = i := Fin.ext heq.symm
    subst hji; simp
  · rw [Function.update_comm (Fin.ne_of_gt hlt), deviationFun_update_of_lt P Z f hlt]

@[simp]
theorem stepCondVar_neg (P : Measure Ω) (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (i : Fin n) (z : Fin n → 𝓏) :
    stepCondVar P Z (fun w ↦ -f w) i z = stepCondVar P Z f i z := by
  simp [stepCondVar_def]

private lemma exists_mem_univ_of_prob (P : Measure Ω) [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra! h
  have h0 : P Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty (Set.univ : Set Ω)]
  exact one_ne_zero ((IsProbabilityMeasure.measure_univ (μ := P)).symm.trans h0)

/-- Supremum upper deviation `b = sup_{(i, z)} deviationFun P Z f i z`. -/
noncomputable def maxDeviation (P : Measure Ω) (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) : ℝ :=
  sSup (Set.range fun p : Fin n × (Fin n → 𝓏) ↦ deviationFun P Z f p.1 p.2)

theorem maxDeviation_def (P : Measure Ω) (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) :
    maxDeviation P Z f =
      sSup (Set.range fun p : Fin n × (Fin n → 𝓏) ↦ deviationFun P Z f p.1 p.2) := by
  rfl

/-- Every coordinate deviation is bounded above by `maxDeviation` when bounded above. -/
theorem deviationFun_le_maxDeviation {P : Measure Ω} {Z : Fin n → Ω → 𝓏} {f : (Fin n → 𝓏) → ℝ}
    (hb : BddAbove (Set.range fun p : Fin n × (Fin n → 𝓏) ↦ deviationFun P Z f p.1 p.2))
    (i : Fin n) (z : Fin n → 𝓏) :
    deviationFun P Z f i z ≤ maxDeviation P Z f := by
  exact le_csSup hb ⟨(i, z), rfl⟩

/-- Upper bound criterion for `maxDeviation` when `0 < n` and `P` is a probability measure. -/
theorem maxDeviation_le_of_forall_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝓏} {f : (Fin n → 𝓏) → ℝ} (hn : 0 < n) {B : ℝ}
    (hB : ∀ (i : Fin n) (z : Fin n → 𝓏), deviationFun P Z f i z ≤ B) :
    maxDeviation P Z f ≤ B := by
  obtain ⟨ω₀⟩ := exists_mem_univ_of_prob P
  refine csSup_le ⟨_, ⟨(⟨0, hn⟩, fun j ↦ Z j ω₀), rfl⟩⟩ ?_
  rintro _ ⟨⟨i, z⟩, rfl⟩; exact hB i z

/-- Supremum sum of conditional step variances
`v̂ = sup_z ∑ i : Fin n, stepCondVar P Z f i z`. -/
noncomputable def supSumCondVar (P : Measure Ω) (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) : ℝ :=
  sSup (Set.range fun z : Fin n → 𝓏 ↦ ∑ i : Fin n, stepCondVar P Z f i z)

theorem supSumCondVar_def (P : Measure Ω) (Z : Fin n → Ω → 𝓏) (f : (Fin n → 𝓏) → ℝ) :
    supSumCondVar P Z f =
      sSup (Set.range fun z : Fin n → 𝓏 ↦ ∑ i : Fin n, stepCondVar P Z f i z) := by
  rfl

/-- Every coordinate variance sum is bounded above by `supSumCondVar` when bounded above. -/
theorem sum_stepCondVar_le_supSumCondVar {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    {f : (Fin n → 𝓏) → ℝ}
    (hv : BddAbove (Set.range fun z : Fin n → 𝓏 ↦ ∑ i : Fin n, stepCondVar P Z f i z))
    (z : Fin n → 𝓏) :
    ∑ i : Fin n, stepCondVar P Z f i z ≤ supSumCondVar P Z f := by
  exact le_csSup hv ⟨z, rfl⟩

/-- Upper bound criterion for `supSumCondVar` on a probability space. -/
theorem supSumCondVar_le_of_forall_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝓏} {f : (Fin n → 𝓏) → ℝ} {V : ℝ}
    (hV : ∀ z : Fin n → 𝓏, ∑ i : Fin n, stepCondVar P Z f i z ≤ V) :
    supSumCondVar P Z f ≤ V := by
  obtain ⟨ω₀⟩ := exists_mem_univ_of_prob P
  refine csSup_le ⟨_, ⟨fun j ↦ Z j ω₀, rfl⟩⟩ ?_
  rintro _ ⟨z, rfl⟩; exact hV z

/-- `supSumCondVar` is nonnegative whenever it is bounded above on a probability space. -/
theorem supSumCondVar_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝓏} {f : (Fin n → 𝓏) → ℝ}
    (hv : BddAbove (Set.range fun z : Fin n → 𝓏 ↦ ∑ i : Fin n, stepCondVar P Z f i z)) :
    0 ≤ supSumCondVar P Z f := by
  obtain ⟨ω₀⟩ := exists_mem_univ_of_prob P
  exact (Finset.sum_nonneg fun i _ ↦ stepCondVar_nonneg P Z f i _).trans
    (sum_stepCondVar_le_supSumCondVar hv (fun j ↦ Z j ω₀))

/-- Uniformly bounded measurable functions automatically satisfy `MemLp` across all prefix slices
on a probability space. -/
theorem memLp_prefixSplice_of_bound [MeasurableSpace 𝓏] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝓏} {f : (Fin n → 𝓏) → ℝ} (hZ : ∀ j, AEMeasurable (Z j) P)
    (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) (k : ℕ) (z : Fin n → 𝓏) :
    MemLp (fun ω ↦ f (prefixSplice k z (fun j ↦ Z j ω))) 2 P := by
  have hmeas : AEMeasurable (fun ω ↦ f (prefixSplice k z (fun j ↦ Z j ω))) P :=
    (hf.comp (measurable_prefixSplice_right k z)).comp_aemeasurable (AEMeasurable.of_eval hZ)
  exact MemLp.of_bound hmeas.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hC _)

end FunctionalDefinitions

/-! ### Product measure representation, conditional expectations, and step variance -/

section ProductMeasureAndCondExp

variable {Ω 𝓏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏] {n : ℕ}

private lemma isProbabilityMeasure_map_ae {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → 𝓏}
    (hφ : AEMeasurable φ P) : IsProbabilityMeasure (P.map φ) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hφ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma integral_of_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μa : Measure α} {μb : Measure β} {φ : α → β} (hφ : MeasurePreserving φ μa μb)
    {g : β → ℝ} (hg : Measurable g) : ∫ x, g (φ x) ∂μa = ∫ y, g y ∂μb := by
  have h := integral_map (μ := μa) hφ.measurable.aemeasurable hg.aestronglyMeasurable (f := g)
  rw [hφ.map_eq] at h
  exact h.symm

private lemma lintegral_of_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μa : Measure α} {μb : Measure β} {φ : α → β} (hφ : MeasurePreserving φ μa μb)
    {g : β → ℝ≥0∞} (hg : Measurable g) : ∫⁻ x, g (φ x) ∂μa = ∫⁻ y, g y ∂μb := by
  have h := lintegral_map hg hφ.measurable (μ := μa) (f := g)
  rw [hφ.map_eq] at h
  exact h.symm

private lemma integrable_pi_of_indep {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P) {g : (Fin n → 𝓏) → ℝ}
    (hg : Measurable g) (hint : Integrable (fun ω ↦ g (fun j ↦ Z j ω)) P) :
    Integrable g (Measure.pi fun j ↦ P.map (Z j)) := by
  have hmap := h_indep.map_fun_eq_pi_map hZ
  rw [← hmap]
  exact (integrable_map_measure hg.aestronglyMeasurable (AEMeasurable.of_eval hZ)).mpr hint

private lemma memLp_pi_of_indep {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P) {g : (Fin n → 𝓏) → ℝ}
    (hg : Measurable g) (hL2 : MemLp (fun ω ↦ g (fun j ↦ Z j ω)) 2 P) :
    MemLp g 2 (Measure.pi fun j ↦ P.map (Z j)) := by
  have hmap := h_indep.map_fun_eq_pi_map hZ
  rw [← hmap]
  exact (memLp_map_measure_iff hg.aestronglyMeasurable (AEMeasurable.of_eval hZ)).mpr hL2

/-- Single-coordinate resampling `(w, x) ↦ Function.update w i x` preserves the product law
`(Measure.pi μ).prod (μ i) → Measure.pi μ` for probability measures `μ`. -/
private lemma measurePreserving_update_pi (μ : Fin n → Measure 𝓏) [∀ j, IsProbabilityMeasure (μ j)]
    (i : Fin n) :
    MeasurePreserving (fun p : (Fin n → 𝓏) × 𝓏 ↦ Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  classical
  rcases Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne' with ⟨m, rfl⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ 𝓏) i
  have he := measurePreserving_piFinSuccAbove μ i
  have hrem : MeasurePreserving (fun w : Fin (m + 1) → 𝓏 ↦ fun j ↦ w (i.succAbove j))
      (Measure.pi μ) (Measure.pi fun j ↦ μ (i.succAbove j)) :=
    measurePreserving_snd.comp he
  have hprod : MeasurePreserving
      (fun p : 𝓏 × (Fin (m + 1) → 𝓏) ↦ (p.1, fun j ↦ p.2 (i.succAbove j)))
      ((μ i).prod (Measure.pi μ)) ((μ i).prod (Measure.pi fun j ↦ μ (i.succAbove j))) :=
    (MeasurePreserving.id (μ i)).prod hrem
  have hcomp := (he.symm e).comp (hprod.comp Measure.measurePreserving_swap)
  have hfn : (⇑e.symm ∘ (fun p : 𝓏 × (Fin (m + 1) → 𝓏) ↦ (p.1, fun j ↦ p.2 (i.succAbove j))) ∘
      Prod.swap) = fun p : (Fin (m + 1) → 𝓏) × 𝓏 ↦ Function.update p.1 i p.2 := by
    ext p j
    change e.symm (p.2, fun k ↦ p.1 (i.succAbove k)) j = Function.update p.1 i p.2 j
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    by_cases hji : j = i
    · subst hji; simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      simp [Fin.succAbove_ne]
  rwa [← hfn]

private lemma condPrefixExpectation_eq_integral_pi {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (k : ℕ) (z : Fin n → 𝓏) :
    condPrefixExpectation P Z f k z =
      ∫ w, f (prefixSplice k z w) ∂Measure.pi (fun j ↦ P.map (Z j)) := by
  rw [← h_indep.map_fun_eq_pi_map hZ, condPrefixExpectation_def]
  exact (integral_map (AEMeasurable.of_eval hZ)
    (hf.comp (measurable_prefixSplice_right k z)).aestronglyMeasurable).symm

private lemma measurable_condPrefixExpectation {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (k : ℕ) :
    Measurable (condPrefixExpectation P Z f k) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let μ : Fin n → Measure 𝓏 := fun j ↦ P.map (Z j)
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ isProbabilityMeasure_map_ae (hZ j)
  have heq : condPrefixExpectation P Z f k = fun z ↦ ∫ w, f (prefixSplice k z w) ∂Measure.pi μ :=
    funext (condPrefixExpectation_eq_integral_pi h_indep hZ hf k)
  rw [heq]
  exact (hf.comp (measurable_prefixSplice_uncurry k)).stronglyMeasurable.integral_prod_right'
    |>.measurable

private lemma measurable_deviationFun {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (i : Fin n) :
    Measurable (deviationFun P Z f i) :=
  (measurable_condPrefixExpectation h_indep hZ hf ((i : ℕ) + 1)).sub
    (measurable_condPrefixExpectation h_indep hZ hf (i : ℕ))

private lemma measurable_stepCondVar {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (i : Fin n) :
    Measurable (stepCondVar P Z f i) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map (Z i)) := isProbabilityMeasure_map_ae (hZ i)
  have hg := measurable_deviationFun h_indep hZ hf i
  have heq : stepCondVar P Z f i =
      fun z ↦ ∫ x, (deviationFun P Z f i (Function.update z i x)) ^ 2 ∂P.map (Z i) := by
    ext z; rw [stepCondVar_def]
    exact (integral_map (hZ i) ((hg.comp ((measurable_update_uncurry i).comp
      (measurable_const.prodMk measurable_id))).pow_const 2).aestronglyMeasurable).symm
  rw [heq]
  exact ((hg.comp (measurable_update_uncurry i)).pow_const 2).stronglyMeasurable
    |>.integral_prod_right'.measurable

private lemma deviationFun_update_eq_integral_pi {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (i : Fin n) (z : Fin n → 𝓏) (x : 𝓏) :
    deviationFun P Z f i (Function.update z i x) =
      (∫ w, f (prefixSplice (i : ℕ) z (Function.update w i x))
        ∂Measure.pi (fun j ↦ P.map (Z j))) - condPrefixExpectation P Z f (i : ℕ) z := by
  rw [deviationFun_def, condPrefixExpectation_update_of_le P Z f le_rfl,
    condPrefixExpectation_eq_integral_pi h_indep hZ hf ((i : ℕ) + 1)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [prefixSplice_succ_update_eq]

/-- Sub-sigma-algebra on `Ω` generated by the first `k` variables `(Z_j)_{(j : ℕ) < k}`. -/
@[instance_reducible]
def prefixSigmaAlgebra {Ω : Type*} (Z : Fin n → Ω → 𝓏) (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (j : {j : Fin n // (j : ℕ) < k}) ↦ Z j.1 ω) inferInstance

theorem prefixSigmaAlgebra_def {Ω : Type*} (Z : Fin n → Ω → 𝓏) (k : ℕ) :
    prefixSigmaAlgebra Z k =
      MeasurableSpace.comap (fun ω (j : {j : Fin n // (j : ℕ) < k}) ↦ Z j.1 ω) inferInstance := by
  rfl

/-- When every `Z j` is measurable, `prefixSigmaAlgebra Z k` is a sub-sigma-algebra of the ambient
measurable space on `Ω`. -/
theorem prefixSigmaAlgebra_le {Z : Fin n → Ω → 𝓏} (hZ : ∀ j, Measurable (Z j)) (k : ℕ) :
    prefixSigmaAlgebra Z k ≤ ‹MeasurableSpace Ω› := by
  rw [prefixSigmaAlgebra_def]
  exact (Measurable.of_eval fun j : {j : Fin n // (j : ℕ) < k} ↦ hZ j.1).comap_le

/-- Under `iIndepFun Z P`, the marginal prefix expectation `condPrefixExpectation P Z f k`
evaluated along `Z` agrees `P`-almost everywhere with the measure-theoretic conditional expectation
`P[fun ω' ↦ f (fun j ↦ Z j ω') | prefixSigmaAlgebra Z k]`. -/
theorem condPrefixExpectation_ae_eq_condExp {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, Measurable (Z j))
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (fun j ↦ Z j ω)) P) (k : ℕ) :
    (fun ω ↦ condPrefixExpectation P Z f k (fun j ↦ Z j ω)) =ᵐ[P]
      P[fun ω' ↦ f (fun j ↦ Z j ω') | prefixSigmaAlgebra Z k] := by
  classical
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hm : prefixSigmaAlgebra Z k ≤ ‹MeasurableSpace Ω› := prefixSigmaAlgebra_le hZ k
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  let μ : Fin n → Measure 𝓏 := fun j ↦ P.map (Z j)
  have : ∀ j, IsProbabilityMeasure (μ j) :=
    fun j ↦ isProbabilityMeasure_map_ae (hZ j).aemeasurable
  let p : Fin n → Prop := fun j ↦ (j : ℕ) < k
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ 𝓏) p
  let μ₁ : Measure (∀ j : {j : Fin n // p j}, 𝓏) := Measure.pi fun j ↦ μ j.1
  let μ₂ : Measure (∀ j : {j : Fin n // ¬p j}, 𝓏) := Measure.pi fun j ↦ μ j.1
  have hZ_mp : MeasurePreserving (fun ω j ↦ Z j ω) P (Measure.pi μ) :=
    ⟨Measurable.of_eval hZ, h_indep.map_fun_eq_pi_map fun j ↦ (hZ j).aemeasurable⟩
  have he_mp : MeasurePreserving e (Measure.pi μ) (μ₁.prod μ₂) :=
    measurePreserving_piEquivPiSubtypeProd μ p
  have hpair_mp : MeasurePreserving (fun ω ↦ e (fun j ↦ Z j ω)) P (μ₁.prod μ₂) :=
    he_mp.comp hZ_mp
  let π₁ : Ω → ∀ j : {j : Fin n // p j}, 𝓏 := fun ω j ↦ Z j.1 ω
  have hπ₁_mp : MeasurePreserving π₁ P μ₁ := measurePreserving_fst.comp hpair_mp
  let G : (∀ j : {j : Fin n // p j}, 𝓏) → ℝ := fun u ↦ ∫ v, f (e.symm (u, v)) ∂μ₂
  have hfe_meas : Measurable (fun q ↦ f (e.symm q)) := hf.comp e.symm.measurable
  have hG_meas : Measurable G := hfe_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hfe_int : Integrable (fun q ↦ f (e.symm q)) (μ₁.prod μ₂) :=
    ((he_mp.symm e).integrable_comp hf.aestronglyMeasurable).mpr
      ((hZ_mp.integrable_comp hf.aestronglyMeasurable).mp hf_int)
  have hg_eq : (fun ω ↦ condPrefixExpectation P Z f k (fun j ↦ Z j ω)) = G ∘ π₁ := by
    ext ω
    rw [condPrefixExpectation_eq_integral_pi h_indep (fun j ↦ (hZ j).aemeasurable) hf]
    have hsnd_mp : MeasurePreserving (fun w ↦ (e w).2) (Measure.pi μ) μ₂ :=
      measurePreserving_snd.comp he_mp
    have hsplice : (fun w : Fin n → 𝓏 ↦ f (prefixSplice k (fun j ↦ Z j ω) w)) =
        fun w ↦ f (e.symm (π₁ ω, (e w).2)) := by
      ext w
      refine congrArg f (funext fun j ↦ ?_)
      rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      by_cases hj : p j
      · simp [prefixSplice_apply, p, hj, π₁]
      · simp [prefixSplice_apply, p, hj, e, MeasurableEquiv.piEquivPiSubtypeProd]
    rw [hsplice]
    exact integral_of_measurePreserving hsnd_mp
      (hfe_meas.comp (measurable_const.prodMk measurable_id))
  have hg_int : Integrable (G ∘ π₁) P :=
    (hπ₁_mp.integrable_comp hG_meas.aestronglyMeasurable).mpr hfe_int.integral_prod_left
  have hg_m : @Measurable Ω ℝ (prefixSigmaAlgebra Z k) _ (G ∘ π₁) :=
    hG_meas.comp (Measurable.of_comap_le le_rfl)
  rw [hg_eq]
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_)
    hg_m.stronglyMeasurable.aestronglyMeasurable
  rcases hs with ⟨S, hS, rfl⟩
  have lhs_eq : ∫ ω in π₁ ⁻¹' S, (G ∘ π₁) ω ∂P = ∫ u in S, G u ∂μ₁ := by
    have h := setIntegral_map (μ := P) hS (f := G) hG_meas.aestronglyMeasurable
      hπ₁_mp.measurable.aemeasurable
    rw [hπ₁_mp.map_eq] at h
    exact h.symm
  have hpre : (fun ω ↦ e (fun j ↦ Z j ω)) ⁻¹' (S ×ˢ Set.univ) = π₁ ⁻¹' S := by
    ext ω; simp [π₁, e, MeasurableEquiv.piEquivPiSubtypeProd]
  have rhs_eq : ∫ ω in π₁ ⁻¹' S, f (fun j ↦ Z j ω) ∂P = ∫ u in S, G u ∂μ₁ := by
    have hcomp_f : (fun ω ↦ f (fun j ↦ Z j ω)) = fun ω ↦ f (e.symm (e (fun j ↦ Z j ω))) := by
      ext ω; simp
    rw [← hpre, hcomp_f]
    have hmap_set := setIntegral_map (μ := P) (hS.prod MeasurableSet.univ)
      (f := fun q ↦ f (e.symm q)) hfe_meas.aestronglyMeasurable hpair_mp.measurable.aemeasurable
    rw [hpair_mp.map_eq] at hmap_set
    rw [← hmap_set, setIntegral_prod _ hfe_int.integrableOn]
    simp [G]
  exact lhs_eq.trans rhs_eq.symm

/-- Under `iIndepFun Z P`, `deviationFun P Z f i` evaluated along `Z` agrees `P`-almost everywhere
with the martingale difference between consecutive conditional expectations. -/
theorem deviationFun_ae_eq_condExp_sub {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, Measurable (Z j))
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (fun j ↦ Z j ω)) P) (i : Fin n) :
    (fun ω ↦ deviationFun P Z f i (fun j ↦ Z j ω)) =ᵐ[P]
      P[fun ω' ↦ f (fun j ↦ Z j ω') | prefixSigmaAlgebra Z ((i : ℕ) + 1)] -
        P[fun ω' ↦ f (fun j ↦ Z j ω') | prefixSigmaAlgebra Z (i : ℕ)] := by
  filter_upwards [condPrefixExpectation_ae_eq_condExp h_indep hZ hf hf_int ((i : ℕ) + 1),
    condPrefixExpectation_ae_eq_condExp h_indep hZ hf hf_int (i : ℕ)] with ω h1 h0
  simp [deviationFun_def, Pi.sub_apply, h1, h0]

private lemma integrable_prefixSplice_update_prod {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (i : Fin n) (z : Fin n → 𝓏)
    (hf_int : Integrable (fun ω ↦ f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) P) :
    Integrable (fun p : (Fin n → 𝓏) × 𝓏 ↦ f (prefixSplice (i : ℕ) z (Function.update p.1 i p.2)))
      ((Measure.pi fun j ↦ P.map (Z j)).prod (P.map (Z i))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : ∀ j, IsProbabilityMeasure (P.map (Z j)) := fun j ↦ isProbabilityMeasure_map_ae (hZ j)
  have hg₀_meas := hf.comp (measurable_prefixSplice_right (i : ℕ) z)
  exact ((measurePreserving_update_pi (fun j ↦ P.map (Z j)) i).integrable_comp
    hg₀_meas.aestronglyMeasurable).mpr (integrable_pi_of_indep h_indep hZ hg₀_meas hf_int)

private lemma integrable_sq_prefixSplice_update_prod {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (i : Fin n) (z : Fin n → 𝓏)
    (hf_L2 : MemLp (fun ω ↦ f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) 2 P) :
    Integrable
      (fun p : (Fin n → 𝓏) × 𝓏 ↦ (f (prefixSplice (i : ℕ) z (Function.update p.1 i p.2))) ^ 2)
      ((Measure.pi fun j ↦ P.map (Z j)).prod (P.map (Z i))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : ∀ j, IsProbabilityMeasure (P.map (Z j)) := fun j ↦ isProbabilityMeasure_map_ae (hZ j)
  have hg₀_meas := hf.comp (measurable_prefixSplice_right (i : ℕ) z)
  exact ((measurePreserving_update_pi (fun j ↦ P.map (Z j)) i).integrable_comp
    (hg₀_meas.pow_const 2).aestronglyMeasurable).mpr
    (memLp_pi_of_indep h_indep hZ hg₀_meas hf_L2).integrable_sq

private lemma integrable_deviationFun_update_map {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (i : Fin n) (z : Fin n → 𝓏)
    (hf_int : Integrable (fun ω ↦ f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) P) :
    Integrable (fun x ↦ deviationFun P Z f i (Function.update z i x)) (P.map (Z i)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : ∀ j, IsProbabilityMeasure (P.map (Z j)) := fun j ↦ isProbabilityMeasure_map_ae (hZ j)
  have hg₀_prod := integrable_prefixSplice_update_prod h_indep hZ hf i z hf_int
  have hrew : (fun x ↦ deviationFun P Z f i (Function.update z i x)) =
      fun x ↦ (∫ w, f (prefixSplice (i : ℕ) z (Function.update w i x))
        ∂Measure.pi (fun j ↦ P.map (Z j))) - condPrefixExpectation P Z f (i : ℕ) z :=
    funext (deviationFun_update_eq_integral_pi h_indep hZ hf i z)
  rw [hrew]
  exact hg₀_prod.integral_prod_right.sub (integrable_const _)

/-- Centered martingale-difference property: under `iIndepFun Z P`, replacing the `i`-th coordinate
of `z` by `Z i ω'` in `deviationFun P Z f i` has expectation `0`. -/
theorem integral_deviationFun_update_eq_zero {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (i : Fin n) (z : Fin n → 𝓏)
    (hf_int : Integrable (fun ω ↦ f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) P) :
    ∫ ω', deviationFun P Z f i (Function.update z i (Z i ω')) ∂P = 0 := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : ∀ j, IsProbabilityMeasure (P.map (Z j)) := fun j ↦ isProbabilityMeasure_map_ae (hZ j)
  have hg₀_prod := integrable_prefixSplice_update_prod h_indep hZ hf i z hf_int
  have hdev_meas : Measurable (fun x ↦ deviationFun P Z f i (Function.update z i x)) :=
    (measurable_deviationFun h_indep hZ hf i).comp
      ((measurable_update_uncurry i).comp (measurable_const.prodMk measurable_id))
  rw [← integral_map (hZ i) hdev_meas.aestronglyMeasurable]
  simp_rw [deviationFun_update_eq_integral_pi h_indep hZ hf i z]
  rw [integral_sub hg₀_prod.integral_prod_right (integrable_const _), integral_const,
    ← integral_prod_symm _ hg₀_prod,
    integral_of_measurePreserving (measurePreserving_update_pi (fun j ↦ P.map (Z j)) i)
      (g := fun w ↦ f (prefixSplice (i : ℕ) z w))
      (hf.comp (measurable_prefixSplice_right (i : ℕ) z)),
    condPrefixExpectation_eq_integral_pi h_indep hZ hf (i : ℕ) z]
  simp

private lemma memLp_deviationFun_update_map {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (i : Fin n) (z : Fin n → 𝓏)
    (hf_L2 : MemLp (fun ω ↦ f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) 2 P) :
    MemLp (fun x ↦ deviationFun P Z f i (Function.update z i x)) 2 (P.map (Z i)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : ∀ j, IsProbabilityMeasure (P.map (Z j)) := fun j ↦ isProbabilityMeasure_map_ae (hZ j)
  have hg₀_meas := hf.comp (measurable_prefixSplice_right (i : ℕ) z)
  have hsq_prod := integrable_sq_prefixSplice_update_prod h_indep hZ hf i z hf_L2
  let H : 𝓏 → ℝ := fun x ↦ ∫ w, f (prefixSplice (i : ℕ) z (Function.update w i x))
    ∂Measure.pi (fun j ↦ P.map (Z j))
  have hH_meas : Measurable H :=
    (hg₀_meas.comp (measurable_update_uncurry i)).stronglyMeasurable.integral_prod_left'.measurable
  have hH_L2 : MemLp H 2 (P.map (Z i)) := by
    rw [memLp_two_iff_integrable_sq hH_meas.aestronglyMeasurable]
    refine hsq_prod.integral_prod_right.mono' (hH_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hsq_prod.prod_left_ae] with x hx_sq
    have hx_meas : Measurable (fun w ↦ f (prefixSplice (i : ℕ) z (Function.update w i x))) :=
      (hg₀_meas.comp (measurable_update_uncurry i)).comp (measurable_id.prodMk measurable_const)
    have hx_L2 : MemLp (fun w ↦ f (prefixSplice (i : ℕ) z (Function.update w i x))) 2
        (Measure.pi fun j ↦ P.map (Z j)) :=
      (memLp_two_iff_integrable_sq hx_meas.aestronglyMeasurable).mpr hx_sq
    have hvar := variance_nonneg (fun w ↦ f (prefixSplice (i : ℕ) z (Function.update w i x)))
      (Measure.pi fun j ↦ P.map (Z j))
    rw [variance_eq_sub hx_L2] at hvar
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [H, Pi.pow_apply] at hvar ⊢
    linarith
  have hrew : (fun x ↦ deviationFun P Z f i (Function.update z i x)) =
      fun x ↦ H x - condPrefixExpectation P Z f (i : ℕ) z :=
    funext (deviationFun_update_eq_integral_pi h_indep hZ hf i z)
  rw [hrew]
  exact hH_L2.sub (memLp_const _)

/-- Under `iIndepFun Z P`, `stepCondVar P Z f i z` coincides with the `ProbabilityTheory.variance`
of `ω' ↦ deviationFun P Z f i (Function.update z i (Z i ω'))` under `P`. -/
theorem stepCondVar_eq_variance {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (i : Fin n) (z : Fin n → 𝓏)
    (hf_L2 : MemLp (fun ω ↦ f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) 2 P) :
    stepCondVar P Z f i z =
      variance (fun ω' ↦ deviationFun P Z f i (Function.update z i (Z i ω'))) P := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hmeas : AEMeasurable (fun ω' ↦ deviationFun P Z f i (Function.update z i (Z i ω'))) P :=
    ((measurable_deviationFun h_indep hZ hf i).comp
      ((measurable_update_uncurry i).comp (measurable_const.prodMk measurable_id)))
      |>.comp_aemeasurable (hZ i)
  exact (variance_of_integral_eq_zero hmeas
    (integral_deviationFun_update_eq_zero h_indep hZ hf i z (hf_L2.integrable one_le_two))).symm

/-- Jensen quadratic difference bound on `stepCondVar`: under `iIndepFun Z P`, the conditional step
variance is bounded above by the expected squared single-coordinate difference. -/
theorem stepCondVar_le_integral_sub_sq {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (i : Fin n) (z : Fin n → 𝓏)
    (hf_L2 : MemLp (fun ω ↦ f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) 2 P) :
    stepCondVar P Z f i z ≤
      ∫ ω', ∫ ω, (f (prefixSplice ((i : ℕ) + 1) (Function.update z i (Z i ω')) (fun j ↦ Z j ω)) -
        f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) ^ 2 ∂P ∂P := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let μ : Fin n → Measure 𝓏 := fun j ↦ P.map (Z j)
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ isProbabilityMeasure_map_ae (hZ j)
  let g₀ : (Fin n → 𝓏) → ℝ := fun w ↦ f (prefixSplice (i : ℕ) z w)
  have hg₀_meas : Measurable g₀ := hf.comp (measurable_prefixSplice_right (i : ℕ) z)
  have hg₀_L2 := memLp_pi_of_indep h_indep hZ hg₀_meas hf_L2
  have hsq_prod : Integrable (fun p : (Fin n → 𝓏) × 𝓏 ↦ (g₀ (Function.update p.1 i p.2)) ^ 2)
      ((Measure.pi μ).prod (μ i)) :=
    integrable_sq_prefixSplice_update_prod h_indep hZ hf i z hf_L2
  let D : 𝓏 → (Fin n → 𝓏) → ℝ := fun x w ↦ g₀ (Function.update w i x) - g₀ w
  have hD_prod_L2 : Integrable (fun p : (Fin n → 𝓏) × 𝓏 ↦ (D p.2 p.1) ^ 2)
      ((Measure.pi μ).prod (μ i)) := by
    have h1 : MemLp (fun p : (Fin n → 𝓏) × 𝓏 ↦ g₀ (Function.update p.1 i p.2)) 2
        ((Measure.pi μ).prod (μ i)) :=
      (memLp_two_iff_integrable_sq
        (hg₀_meas.comp (measurable_update_uncurry i)).aestronglyMeasurable).mpr hsq_prod
    have h2 : MemLp (fun p : (Fin n → 𝓏) × 𝓏 ↦ g₀ p.1) 2 ((Measure.pi μ).prod (μ i)) :=
      (memLp_two_iff_integrable_sq (hg₀_meas.comp measurable_fst).aestronglyMeasurable).mpr
        (((measurePreserving_fst (μ := Measure.pi μ) (ν := μ i)).integrable_comp
          (hg₀_meas.pow_const 2).aestronglyMeasurable).mpr hg₀_L2.integrable_sq)
    exact (h1.sub h2).integrable_sq
  have hQ_meas : Measurable (fun x ↦ ∫ w, (D x w) ^ 2 ∂Measure.pi μ) :=
    (((hg₀_meas.comp (measurable_update_uncurry i)).sub
      (hg₀_meas.comp measurable_fst)).pow_const 2).stronglyMeasurable
      |>.integral_prod_left'.measurable
  have hdev_L2 := memLp_deviationFun_update_map h_indep hZ hf i z hf_L2
  have hdev_meas : Measurable (fun x ↦ (deviationFun P Z f i (Function.update z i x)) ^ 2) :=
    ((measurable_deviationFun h_indep hZ hf i).comp
      ((measurable_update_uncurry i).comp (measurable_const.prodMk measurable_id))).pow_const 2
  have hstep_eq : stepCondVar P Z f i z =
      ∫ x, (deviationFun P Z f i (Function.update z i x)) ^ 2 ∂μ i :=
    (integral_map (hZ i) hdev_meas.aestronglyMeasurable).symm
  have hrhs_eq : (∫ ω', ∫ ω,
        (f (prefixSplice ((i : ℕ) + 1) (Function.update z i (Z i ω')) (fun j ↦ Z j ω)) -
          f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) ^ 2 ∂P ∂P) =
      ∫ x, ∫ w, (D x w) ^ 2 ∂Measure.pi μ ∂μ i := by
    have hmap_pi := h_indep.map_fun_eq_pi_map hZ
    have hinner : ∀ x : 𝓏,
        (∫ ω, (f (prefixSplice ((i : ℕ) + 1) (Function.update z i x) (fun j ↦ Z j ω)) -
          f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) ^ 2 ∂P) =
        ∫ w, (D x w) ^ 2 ∂Measure.pi μ := by
      intro x
      have hwx_meas : Measurable (fun w ↦ (D x w) ^ 2) :=
        (((hg₀_meas.comp (measurable_update_uncurry i)).comp
          (measurable_id.prodMk measurable_const)).sub hg₀_meas).pow_const 2
      rw [← hmap_pi, integral_map (AEMeasurable.of_eval hZ)
        (hmap_pi ▸ hwx_meas.aestronglyMeasurable)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
        dsimp only [D, g₀]; rw [prefixSplice_succ_update_eq])
    simp_rw [hinner]
    exact (integral_map (hZ i) hQ_meas.aestronglyMeasurable).symm
  rw [hstep_eq, hrhs_eq]
  refine integral_mono_ae hdev_L2.integrable_sq hD_prod_L2.integral_prod_right ?_
  filter_upwards [hsq_prod.prod_left_ae, hD_prod_L2.prod_left_ae] with x hx1 hxD
  have hx_meas : Measurable (fun w ↦ g₀ (Function.update w i x)) :=
    (hg₀_meas.comp (measurable_update_uncurry i)).comp (measurable_id.prodMk measurable_const)
  have hx1_int : Integrable (fun w ↦ g₀ (Function.update w i x)) (Measure.pi μ) :=
    ((memLp_two_iff_integrable_sq hx_meas.aestronglyMeasurable).mpr hx1).integrable one_le_two
  have hD_L2 : MemLp (D x) 2 (Measure.pi μ) :=
    (memLp_two_iff_integrable_sq (hx_meas.sub hg₀_meas).aestronglyMeasurable).mpr hxD
  have hdev_x : deviationFun P Z f i (Function.update z i x) = ∫ w, D x w ∂Measure.pi μ := by
    rw [deviationFun_update_eq_integral_pi h_indep hZ hf i z x,
      condPrefixExpectation_eq_integral_pi h_indep hZ hf (i : ℕ) z,
      ← integral_sub hx1_int (hg₀_L2.integrable one_le_two)]
  have hvar := variance_nonneg (D x) (Measure.pi μ)
  rw [variance_eq_sub hD_L2] at hvar
  rw [hdev_x]; dsimp only [Pi.pow_apply] at hvar; linarith

/-- `maxDeviation` is nonnegative whenever it is bounded above under `iIndepFun Z P`. -/
theorem maxDeviation_nonneg {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_int : ∀ (i : Fin n) (z : Fin n → 𝓏),
      Integrable (fun ω ↦ f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) P)
    (hb : BddAbove (Set.range fun p : Fin n × (Fin n → 𝓏) ↦ deviationFun P Z f p.1 p.2)) :
    0 ≤ maxDeviation P Z f := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : (Set.range fun p : Fin 0 × (Fin 0 → 𝓏) ↦ deviationFun P Z f p.1 p.2) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨⟨i, _⟩, _⟩ ↦ i.elim0
    simp [maxDeviation_def, hempty]
  · obtain ⟨ω₀⟩ := exists_mem_univ_of_prob P
    let i₀ : Fin n := ⟨0, hn⟩
    let z₀ : Fin n → 𝓏 := fun j ↦ Z j ω₀
    have hdev_meas : Measurable (fun x ↦ deviationFun P Z f i₀ (Function.update z₀ i₀ x)) :=
      (measurable_deviationFun h_indep hZ hf i₀).comp
        ((measurable_update_uncurry i₀).comp (measurable_const.prodMk measurable_id))
    have hint_dev : Integrable
        (fun ω' ↦ deviationFun P Z f i₀ (Function.update z₀ i₀ (Z i₀ ω'))) P :=
      (integrable_map_measure hdev_meas.aestronglyMeasurable (hZ i₀)).mp
        (integrable_deviationFun_update_map h_indep hZ hf i₀ z₀ (hf_int i₀ z₀))
    have hmono := integral_mono hint_dev (integrable_const (maxDeviation P Z f))
      fun ω' ↦ deviationFun_le_maxDeviation hb i₀ _
    simpa [integral_deviationFun_update_eq_zero h_indep hZ hf i₀ z₀ (hf_int i₀ z₀)] using hmono

end ProductMeasureAndCondExp

/-! ### Supermartingale Bennett MGF bound and Bernstein concentration inequalities -/

section MartingaleBernstein

variable {Ω 𝓏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏] {n : ℕ}

private noncomputable def supermartingaleExp (P : Measure Ω) (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (t b : ℝ) (k : ℕ) (w : Fin n → 𝓏) : ℝ :=
  Real.exp (t * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
      deviationFun P Z f i w) -
    (bennettPhi (t * b) / b ^ 2) *
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), stepCondVar P Z f i w))

omit [MeasurableSpace 𝓏] in
private lemma supermartingaleExp_nonneg (P : Measure Ω) (Z : Fin n → Ω → 𝓏)
    (f : (Fin n → 𝓏) → ℝ) (t b : ℝ) (k : ℕ) (w : Fin n → 𝓏) :
    0 ≤ supermartingaleExp P Z f t b k w := Real.exp_nonneg _

private lemma supermartingaleExp_measurable {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) (t b : ℝ) (k : ℕ) :
    Measurable (supermartingaleExp P Z f t b k) := by
  unfold supermartingaleExp
  have h1 := Finset.measurable_sum (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k))
    fun i _ ↦ measurable_deviationFun h_indep hZ hf i
  have h2 := Finset.measurable_sum (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k))
    fun i _ ↦ measurable_stepCondVar h_indep hZ hf i
  exact ((h1.const_mul t).sub (h2.const_mul (bennettPhi (t * b) / b ^ 2))).exp

omit [MeasurableSpace 𝓏] in
private lemma supermartingaleExp_le {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    {f : (Fin n → 𝓏) → ℝ} {t b : ℝ} (hb : ∀ i z, deviationFun P Z f i z ≤ b)
    (hb_pos : 0 < b) (ht : 0 ≤ t) (k : ℕ) (w : Fin n → 𝓏) :
    supermartingaleExp P Z f t b k w ≤ Real.exp (t * (n * b)) := by
  unfold supermartingaleExp
  refine Real.exp_le_exp.mpr ?_
  let s := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)
  have hsum_g : ∑ i ∈ s, deviationFun P Z f i w ≤ n * b := by
    calc
      ∑ i ∈ s, deviationFun P Z f i w ≤ ∑ _i ∈ s, b := Finset.sum_le_sum fun i _ ↦ hb i w
      _ = s.card * b := by simp
      _ ≤ n * b := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin n))) hb_pos.le
  have hv_nn : 0 ≤ (bennettPhi (t * b) / b ^ 2) * ∑ i ∈ s, stepCondVar P Z f i w :=
    mul_nonneg (div_nonneg (bennettPhi_nonneg _) (sq_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ stepCondVar_nonneg P Z f i w)
  linarith [mul_le_mul_of_nonneg_left hsum_g ht]

private lemma integrable_supermartingaleExp {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f) {t b : ℝ}
    (hb : ∀ i z, deviationFun P Z f i z ≤ b) (hb_pos : 0 < b) (ht : 0 ≤ t) (k : ℕ) :
    Integrable (supermartingaleExp P Z f t b k) (Measure.pi fun j ↦ P.map (Z j)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : ∀ j, IsProbabilityMeasure (P.map (Z j)) := fun j ↦ isProbabilityMeasure_map_ae (hZ j)
  refine Integrable.of_bound
    (supermartingaleExp_measurable h_indep hZ hf t b k).aestronglyMeasurable
    (Real.exp (t * (n * b))) (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (supermartingaleExp_nonneg P Z f t b k w)]
  exact supermartingaleExp_le hb hb_pos ht k w

private lemma integral_supermartingaleExp_le_one {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_L2 : ∀ (i : Fin n) (z : Fin n → 𝓏),
      MemLp (fun ω ↦ f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) 2 P)
    {t b : ℝ} (hb : ∀ i z, deviationFun P Z f i z ≤ b) (hb_pos : 0 < b) (ht : 0 ≤ t) :
    ∀ k ≤ n, ∫ w, supermartingaleExp P Z f t b k w ∂Measure.pi (fun j ↦ P.map (Z j)) ≤ 1 := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let μ : Fin n → Measure 𝓏 := fun j ↦ P.map (Z j)
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ isProbabilityMeasure_map_ae (hZ j)
  intro k hk
  induction k with
  | zero => simp [supermartingaleExp]
  | succ k ih =>
    have hk_lt : k < n := hk
    let k₀ : Fin n := ⟨k, hk_lt⟩
    have hupd_mp := measurePreserving_update_pi μ k₀
    have hMk1_meas := supermartingaleExp_measurable h_indep hZ hf t b (k + 1)
    have hMk_int := integrable_supermartingaleExp h_indep hZ hf hb hb_pos ht k
    have hMk1_prod : Integrable
        (fun p : (Fin n → 𝓏) × 𝓏 ↦ supermartingaleExp P Z f t b (k + 1)
          (Function.update p.1 k₀ p.2)) ((Measure.pi μ).prod (μ k₀)) :=
      (hupd_mp.integrable_comp hMk1_meas.aestronglyMeasurable).mpr
        (integrable_supermartingaleExp h_indep hZ hf hb hb_pos ht (k + 1))
    have hlhs : ∫ w, supermartingaleExp P Z f t b (k + 1) w ∂Measure.pi μ =
        ∫ w, ∫ x, supermartingaleExp P Z f t b (k + 1) (Function.update w k₀ x)
          ∂μ k₀ ∂Measure.pi μ := by
      rw [← integral_of_measurePreserving hupd_mp hMk1_meas, integral_prod _ hMk1_prod]
    have hfilter_eq : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k + 1) =
        insert k₀ (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim Or.inr fun heq ↦ Or.inl (Fin.ext heq),
        fun h ↦ h.elim (fun h' ↦ h' ▸ Nat.lt_succ_self k) Nat.lt_succ_of_lt⟩
    have hk₀_notMem : k₀ ∉ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) := by simp [k₀]
    have hfact : ∀ (w : Fin n → 𝓏) (x : 𝓏),
        supermartingaleExp P Z f t b (k + 1) (Function.update w k₀ x) =
          (supermartingaleExp P Z f t b k w *
            Real.exp (-(bennettPhi (t * b) / b ^ 2) * stepCondVar P Z f k₀ w)) *
          Real.exp (t * deviationFun P Z f k₀ (Function.update w k₀ x)) := by
      intro w x
      unfold supermartingaleExp
      rw [hfilter_eq, Finset.sum_insert hk₀_notMem, Finset.sum_insert hk₀_notMem]
      have hsum_g : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
          deviationFun P Z f i (Function.update w k₀ x) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), deviationFun P Z f i w :=
        Finset.sum_congr rfl fun i hi ↦ deviationFun_update_of_lt P Z f
          (by simpa [k₀] using hi : (i : ℕ) < (k₀ : ℕ)) w x
      have hsum_v : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
          stepCondVar P Z f i (Function.update w k₀ x) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), stepCondVar P Z f i w :=
        Finset.sum_congr rfl fun i hi ↦ stepCondVar_update_of_le P Z f
          (Nat.le_of_lt (by simpa [k₀] using hi : (i : ℕ) < (k₀ : ℕ))) w x
      rw [hsum_g, hsum_v, stepCondVar_update_of_le P Z f le_rfl w x,
        ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hstep : ∀ w : Fin n → 𝓏,
        ∫ x, supermartingaleExp P Z f t b (k + 1) (Function.update w k₀ x) ∂μ k₀ ≤
          supermartingaleExp P Z f t b k w := by
      intro w
      simp_rw [hfact w]; rw [integral_const_mul]
      let X : 𝓏 → ℝ := fun x ↦ deviationFun P Z f k₀ (Function.update w k₀ x)
      have hX_L2 := memLp_deviationFun_update_map h_indep hZ hf k₀ w (hf_L2 k₀ w)
      have hX_meas : Measurable X :=
        (measurable_deviationFun h_indep hZ hf k₀).comp
          ((measurable_update_uncurry k₀).comp (measurable_const.prodMk measurable_id))
      have hX_mean : (μ k₀)[X] = 0 := by
        rw [integral_map (hZ k₀) hX_meas.aestronglyMeasurable]
        exact integral_deviationFun_update_eq_zero h_indep hZ hf k₀ w
          ((hf_L2 k₀ w).integrable one_le_two)
      have hX_sq : ∫ x, X x ^ 2 ∂μ k₀ = stepCondVar P Z f k₀ w :=
        integral_map (hZ k₀) (hX_meas.pow_const 2).aestronglyMeasurable
      have hmgf := mgf_le_exp_bennettPhi_of_ae_le hX_L2 hX_mean
        (Filter.Eventually.of_forall fun _ ↦ hb k₀ _) hb_pos ht
      rw [hX_sq] at hmgf
      change (supermartingaleExp P Z f t b k w *
          Real.exp (-(bennettPhi (t * b) / b ^ 2) * stepCondVar P Z f k₀ w)) *
        mgf X (μ k₀) t ≤ supermartingaleExp P Z f t b k w
      calc
        _ ≤ (supermartingaleExp P Z f t b k w *
              Real.exp (-(bennettPhi (t * b) / b ^ 2) * stepCondVar P Z f k₀ w)) *
            Real.exp ((bennettPhi (t * b) / b ^ 2) * stepCondVar P Z f k₀ w) :=
            mul_le_mul_of_nonneg_left hmgf
              (mul_nonneg (supermartingaleExp_nonneg _ _ _ _ _ _ _) (Real.exp_nonneg _))
        _ = supermartingaleExp P Z f t b k w := by rw [mul_assoc, ← Real.exp_add]; simp
    rw [hlhs]
    exact (integral_mono hMk1_prod.integral_prod_left hMk_int hstep).trans (ih hk_lt.le)

/-- **Martingale-difference Bennett moment-generating-function bound**: if `(Z j)` are mutually
independent, `deviationFun P Z f i z ≤ b` (`0 < b`), and `∑ i, stepCondVar P Z f i z ≤ v` for all
`z`, then for all `t ≥ 0`,
`mgf (fun ω ↦ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P) P t ≤
  exp ((bennettPhi (t * b) / b ^ 2) * v)`. -/
theorem mgf_sub_integral_le_exp_bennettPhi {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_L2 : ∀ (i : Fin n) (z : Fin n → 𝓏),
      MemLp (fun ω ↦ f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) 2 P)
    {b v t : ℝ} (hb : ∀ i z, deviationFun P Z f i z ≤ b)
    (hv : ∀ z, ∑ i : Fin n, stepCondVar P Z f i z ≤ v) (hb_pos : 0 < b) (ht : 0 ≤ t) :
    mgf (fun ω ↦ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P) P t ≤
      Real.exp ((bennettPhi (t * b) / b ^ 2) * v) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let μ : Fin n → Measure 𝓏 := fun j ↦ P.map (Z j)
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ isProbabilityMeasure_map_ae (hZ j)
  have hmap_pi := h_indep.map_fun_eq_pi_map hZ
  let E_f : ℝ := ∫ ω', f (fun j ↦ Z j ω') ∂P
  have hexp_meas : Measurable (fun w : Fin n → 𝓏 ↦ Real.exp (t * (f w - E_f))) :=
    ((hf.sub measurable_const).const_mul t).exp
  have hmgf_pi : mgf (fun ω ↦ f (fun j ↦ Z j ω) - E_f) P t =
      ∫ w, Real.exp (t * (f w - E_f)) ∂Measure.pi μ := by
    rw [mgf, ← hmap_pi, integral_map (AEMeasurable.of_eval hZ)
      hexp_meas.aestronglyMeasurable]
  have hfilter_univ : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < n) = Finset.univ := by
    ext i; simp
  have hpt : ∀ w : Fin n → 𝓏,
      Real.exp (t * (f w - E_f)) * Real.exp (-(bennettPhi (t * b) / b ^ 2) * v) ≤
        supermartingaleExp P Z f t b n w := by
    intro w; unfold supermartingaleExp
    rw [hfilter_univ, sum_deviationFun_eq_sub_integral P Z f w, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith [mul_le_mul_of_nonneg_left (hv w)
      (div_nonneg (bennettPhi_nonneg (t * b)) (sq_nonneg b))]
  have hexp_int : Integrable (fun w : Fin n → 𝓏 ↦ Real.exp (t * (f w - E_f))) (Measure.pi μ) := by
    refine Integrable.of_bound hexp_meas.aestronglyMeasurable (Real.exp (t * (n * b)))
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← sum_deviationFun_eq_sub_integral P Z f w]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht)
    exact (Finset.sum_le_sum fun i _ ↦ hb i w).trans_eq (by simp)
  have hbound : (∫ w, Real.exp (t * (f w - E_f)) ∂Measure.pi μ) *
      Real.exp (-(bennettPhi (t * b) / b ^ 2) * v) ≤ 1 := by
    rw [← integral_mul_const]
    exact (integral_mono (hexp_int.mul_const _)
      (integrable_supermartingaleExp h_indep hZ hf hb hb_pos ht n) hpt).trans
      (integral_supermartingaleExp_le_one h_indep hZ hf hf_L2 hb hb_pos ht n le_rfl)
  rw [hmgf_pi]
  calc
    ∫ w, Real.exp (t * (f w - E_f)) ∂Measure.pi μ
      = ((∫ w, Real.exp (t * (f w - E_f)) ∂Measure.pi μ) *
          Real.exp (-(bennettPhi (t * b) / b ^ 2) * v)) *
        Real.exp ((bennettPhi (t * b) / b ^ 2) * v) := by rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ 1 * Real.exp ((bennettPhi (t * b) / b ^ 2) * v) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_nonneg _)
    _ = Real.exp ((bennettPhi (t * b) / b ^ 2) * v) := one_mul _

/-- **One-sided martingale-difference Bennett tail inequality**: under `iIndepFun Z P`,
`deviationFun P Z f i z ≤ b` (`0 < b`), `∑ i, stepCondVar P Z f i z ≤ v` (`0 < v`), and `0 ≤ ε`,
`P.real {ω | ε ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} ≤
  exp (-(v / b ^ 2) * bennettRate (b * ε / v))`. -/
theorem measureReal_sub_integral_ge_le_exp_bennettRate {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_L2 : ∀ (i : Fin n) (z : Fin n → 𝓏),
      MemLp (fun ω ↦ f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) 2 P)
    {b v ε : ℝ} (hb : ∀ i z, deviationFun P Z f i z ≤ b)
    (hv : ∀ z, ∑ i : Fin n, stepCondVar P Z f i z ≤ v)
    (hb_pos : 0 < b) (hv_pos : 0 < v) (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} ≤
      Real.exp (-(v / b ^ 2) * bennettRate (b * ε / v)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let u : ℝ := b * ε / v
  have hu : 0 ≤ u := by positivity
  let t : ℝ := Real.log (1 + u) / b
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg (by linarith)) hb_pos.le
  let Y : Ω → ℝ := fun ω ↦ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P
  have hY_meas : AEMeasurable Y P := (hf.comp_aemeasurable (AEMeasurable.of_eval hZ)).sub_const _
  have hY_le : ∀ᵐ ω ∂P, Y ω ≤ n * b := Filter.Eventually.of_forall fun ω ↦ by
    dsimp only [Y]
    rw [← sum_deviationFun_eq_sub_integral P Z f (fun j ↦ Z j ω)]
    exact (Finset.sum_le_sum fun i _ ↦ hb i _).trans_eq (by simp)
  calc
    P.real {ω | ε ≤ Y ω}
      ≤ Real.exp (-t * ε) * mgf Y P t :=
        measure_ge_le_exp_mul_mgf ε ht (integrable_exp_mul_of_le t (n * b) ht hY_meas hY_le)
    _ ≤ Real.exp (-t * ε) * Real.exp ((bennettPhi (t * b) / b ^ 2) * v) :=
        mul_le_mul_of_nonneg_left
          (mgf_sub_integral_le_exp_bennettPhi h_indep hZ hf hf_L2 hb hv hb_pos ht)
          (Real.exp_nonneg _)
    _ = Real.exp (-(v / b ^ 2) * bennettRate u) := by
        rw [← Real.exp_add]; congr 1
        have htb : t * b = Real.log (1 + u) := div_mul_cancel₀ _ hb_pos.ne'
        have hte : t * ε = (v / b ^ 2) * (Real.log (1 + u) * u) := by
          dsimp only [t, u]; field_simp [hb_pos.ne', hv_pos.ne']
        rw [htb, neg_mul, hte, ← mul_sub_bennettPhi_log_one_add (u := u) (by linarith)]; ring

private lemma ae_sub_integral_eq_zero_of_stepCondVar_eq_zero {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_L2 : ∀ (i : Fin n) (z : Fin n → 𝓏),
      MemLp (fun ω ↦ f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) 2 P)
    (hv0 : ∀ (i : Fin n) (z : Fin n → 𝓏), stepCondVar P Z f i z = 0) :
    ∀ᵐ ω ∂P, f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P = 0 := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let μ : Fin n → Measure 𝓏 := fun j ↦ P.map (Z j)
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ isProbabilityMeasure_map_ae (hZ j)
  have hmap_pi := h_indep.map_fun_eq_pi_map hZ
  have hgi_zero : ∀ i : Fin n, ∀ᵐ ω ∂P, deviationFun P Z f i (fun j ↦ Z j ω) = 0 := by
    intro i
    have hupd_mp := measurePreserving_update_pi μ i
    have hdev_meas := measurable_deviationFun h_indep hZ hf i
    have hphi_meas : Measurable (fun w ↦ ENNReal.ofReal ((deviationFun P Z f i w) ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hdev_meas.pow_const 2)
    have hlint : ∫⁻ w, ENNReal.ofReal ((deviationFun P Z f i w) ^ 2) ∂Measure.pi μ = 0 := by
      rw [← lintegral_of_measurePreserving hupd_mp hphi_meas,
        lintegral_prod
          (fun p : (Fin n → 𝓏) × 𝓏 ↦
            ENNReal.ofReal ((deviationFun P Z f i (Function.update p.1 i p.2)) ^ 2))
          (hphi_meas.comp (measurable_update_uncurry i)).aemeasurable]
      have hinner : ∀ w : Fin n → 𝓏,
          ∫⁻ x, ENNReal.ofReal ((deviationFun P Z f i (Function.update w i x)) ^ 2) ∂μ i = 0 := by
        intro w
        have hX_L2 := memLp_deviationFun_update_map h_indep hZ hf i w (hf_L2 i w)
        have hX_meas : Measurable (fun x ↦ (deviationFun P Z f i (Function.update w i x)) ^ 2) :=
          ((hdev_meas.comp ((measurable_update_uncurry i).comp
            (measurable_const.prodMk measurable_id))).pow_const 2)
        have hint_sq : ∫ x, (deviationFun P Z f i (Function.update w i x)) ^ 2 ∂μ i = 0 := by
          have hstep := hv0 i w
          rwa [stepCondVar_def, ← integral_map (hZ i) hX_meas.aestronglyMeasurable] at hstep
        rw [← ofReal_integral_eq_lintegral_ofReal hX_L2.integrable_sq
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), hint_sq, ENNReal.ofReal_zero]
      simp [hinner]
    have hae_pi : ∀ᵐ w ∂Measure.pi μ, deviationFun P Z f i w = 0 := by
      filter_upwards [(lintegral_eq_zero_iff hphi_meas).mp hlint] with w hw
      exact sq_eq_zero_iff.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hw) (sq_nonneg _))
    rw [← hmap_pi] at hae_pi
    exact ae_of_ae_map (AEMeasurable.of_eval hZ) hae_pi
  filter_upwards [Filter.eventually_all.mpr hgi_zero] with ω hω
  rw [← sum_deviationFun_eq_sub_integral P Z f (fun j ↦ Z j ω)]
  simp [hω]

/-- **One-sided martingale-difference Bernstein inequality (upper-bound parameter form)**:
under `iIndepFun Z P`, `deviationFun P Z f i z ≤ b` (`0 ≤ b`),
`∑ i, stepCondVar P Z f i z ≤ v` (`0 ≤ v`), `0 ≤ ε`, and `0 < v + b * ε / 3`,
`P.real {ω | ε ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} ≤
  exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`. -/
theorem measureReal_sub_integral_ge_le_exp_bernstein {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_L2 : ∀ (i : Fin n) (z : Fin n → 𝓏),
      MemLp (fun ω ↦ f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) 2 P)
    {b v ε : ℝ} (hb : ∀ i z, deviationFun P Z f i z ≤ b)
    (hv : ∀ z, ∑ i : Fin n, stepCondVar P Z f i z ≤ v)
    (hb_nn : 0 ≤ b) (hv_nn : 0 ≤ v) (hε : 0 ≤ ε) (hden : 0 < v + b * ε / 3) :
    P.real {ω | ε ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} ≤
      Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp [measureReal_le_one]
  rcases hv_nn.eq_or_lt with rfl | hv_pos
  · have hv0 : ∀ (i : Fin n) (z : Fin n → 𝓏), stepCondVar P Z f i z = 0 := fun i z ↦
      le_antisymm ((Finset.single_le_sum (fun j _ ↦ stepCondVar_nonneg P Z f j z)
        (Finset.mem_univ i)).trans (hv z)) (stepCondVar_nonneg P Z f i z)
    have hae := ae_sub_integral_eq_zero_of_stepCondVar_eq_zero h_indep hZ hf hf_L2 hv0
    have hp0 : P.real {ω | ε ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    rw [hp0]; exact Real.exp_nonneg _
  rcases hb_nn.eq_or_lt with rfl | hb_pos
  · have hv0 : ∀ (i : Fin n) (z : Fin n → 𝓏), stepCondVar P Z f i z = 0 := by
      intro i z
      have hXm : Measurable (fun x ↦ deviationFun P Z f i (Function.update z i x)) :=
        (measurable_deviationFun h_indep hZ hf i).comp
          ((measurable_update_uncurry i).comp (measurable_const.prodMk measurable_id))
      have hX_int : Integrable
          (fun ω' ↦ deviationFun P Z f i (Function.update z i (Z i ω'))) P :=
        (integrable_map_measure hXm.aestronglyMeasurable (hZ i)).mp
          (integrable_deviationFun_update_map h_indep hZ hf i z
            ((hf_L2 i z).integrable one_le_two))
      have hneg_zero : (fun ω' ↦ -deviationFun P Z f i (Function.update z i (Z i ω'))) =ᵐ[P] 0 := by
        refine (integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun _ ↦ neg_nonneg.mpr (hb i _)) hX_int.neg).mp ?_
        simp [integral_neg, integral_deviationFun_update_eq_zero h_indep hZ hf i z
          ((hf_L2 i z).integrable one_le_two)]
      rw [stepCondVar_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hneg_zero] with ω' hω'
      simp [neg_eq_zero.mp hω']
    have hae := ae_sub_integral_eq_zero_of_stepCondVar_eq_zero h_indep hZ hf hf_L2 hv0
    have hp0 : P.real {ω | ε ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    rw [hp0]; exact Real.exp_nonneg _
  · exact (measureReal_sub_integral_ge_le_exp_bennettRate h_indep hZ hf hf_L2 hb hv
      hb_pos hv_pos hε_pos.le).trans
      (exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos hε_pos.le)

/-- **McDiarmid's martingale-difference Bernstein inequality (supremum form)**:
with `b = maxDeviation P Z f` and `v̂ = supSumCondVar P Z f` both bounded above and
`0 < v̂ + b * ε / 3`, for every `ε ≥ 0`,
`P.real {ω | ε ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} ≤
  exp (-ε ^ 2 / (2 * (v̂ + b * ε / 3)))`. -/
theorem mcdiarmid_bernstein_ge_le {P : Measure Ω} {Z : Fin n → Ω → 𝓏}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_L2 : ∀ (i : Fin n) (z : Fin n → 𝓏),
      MemLp (fun ω ↦ f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) 2 P)
    (hb_bdd : BddAbove (Set.range fun p : Fin n × (Fin n → 𝓏) ↦ deviationFun P Z f p.1 p.2))
    (hv_bdd : BddAbove (Set.range fun z : Fin n → 𝓏 ↦ ∑ i : Fin n, stepCondVar P Z f i z))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hden : 0 < supSumCondVar P Z f + maxDeviation P Z f * ε / 3) :
    P.real {ω | ε ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} ≤
      Real.exp (-ε ^ 2 / (2 * (supSumCondVar P Z f + maxDeviation P Z f * ε / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  exact measureReal_sub_integral_ge_le_exp_bernstein h_indep hZ hf hf_L2
    (deviationFun_le_maxDeviation hb_bdd) (sum_stepCondVar_le_supSumCondVar hv_bdd)
    (maxDeviation_nonneg h_indep hZ hf (fun i z ↦ (hf_L2 i z).integrable one_le_two) hb_bdd)
    (supSumCondVar_nonneg hv_bdd) hε hden

/-- **Two-sided martingale-difference Bernstein inequality**: if `|deviationFun P Z f i z| ≤ b`
(`0 ≤ b`) and `∑ i, stepCondVar P Z f i z ≤ v` (`0 ≤ v`) with `0 ≤ ε` and `0 < v + b * ε / 3`,
then
`P.real {ω | ε ≤ |f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P|} ≤
  2 * exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`. -/
theorem measureReal_abs_sub_integral_ge_le_two_mul_exp_bernstein {P : Measure Ω}
    {Z : Fin n → Ω → 𝓏} (h_indep : iIndepFun Z P) (hZ : ∀ j, AEMeasurable (Z j) P)
    {f : (Fin n → 𝓏) → ℝ} (hf : Measurable f)
    (hf_L2 : ∀ (i : Fin n) (z : Fin n → 𝓏),
      MemLp (fun ω ↦ f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) 2 P)
    {b v ε : ℝ} (hb : ∀ i z, |deviationFun P Z f i z| ≤ b)
    (hv : ∀ z, ∑ i : Fin n, stepCondVar P Z f i z ≤ v)
    (hb_nn : 0 ≤ b) (hv_nn : 0 ≤ v) (hε : 0 ≤ ε) (hden : 0 < v + b * ε / 3) :
    P.real {ω | ε ≤ |f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hupper := measureReal_sub_integral_ge_le_exp_bernstein h_indep hZ hf hf_L2
    (fun i z ↦ (le_abs_self _).trans (hb i z)) hv hb_nn hv_nn hε hden
  have hlower := measureReal_sub_integral_ge_le_exp_bernstein (f := fun w ↦ -f w) h_indep hZ
    hf.neg (fun i z ↦ (hf_L2 i z).neg)
    (fun i z ↦ by rw [deviationFun_neg]; exact (neg_le_abs _).trans (hb i z))
    (fun z ↦ by simpa only [stepCondVar_neg] using hv z) hb_nn hv_nn hε hden
  have hneg_event : {ω | ε ≤ (-f (fun j ↦ Z j ω)) - ∫ ω', (-f (fun j ↦ Z j ω')) ∂P} =
      {ω | ε ≤ -(f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P)} := by
    ext ω; simp only [Set.mem_ofPred_eq, integral_neg]; constructor <;> intro h <;> linarith
  rw [hneg_event] at hlower
  calc
    P.real {ω | ε ≤ |f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P|}
      ≤ P.real {ω | ε ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} +
          P.real {ω | ε ≤ -(f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P)} :=
        TauCeti.measureReal_le_abs_le_add
    _ ≤ _ := (add_le_add hupper hlower).trans_eq (by ring)

/-- **Concrete non-vacuity witness**: on the two-coordinate Rademacher product space
`Measure.pi (fun _ : Fin 2 ↦ rademacherMeasure)` with coordinate projections `Z i ω = ω i` and
nonlinear indicator functional `f z = if 0 < z 0 ∧ 0 < z 1 then 1 else 0`, the conditional variance
`stepCondVar P Z f 1 z` depends non-constantly on `z 0`, `maxDeviation P Z f = 1 / 2 > 0`,
`supSumCondVar P Z f = 5 / 16 > 0`, and `mcdiarmid_bernstein_ge_le` holds with a strictly positive
left-hand tail probability bounded above by a constant strictly less than `1`. -/
theorem exists_nontrivial_martingale_bernstein_witness :
    ∃ (P : Measure (Fin 2 → ℝ)) (Z : Fin 2 → (Fin 2 → ℝ) → ℝ) (f : (Fin 2 → ℝ) → ℝ)
      (zPos zNeg : Fin 2 → ℝ),
      IsProbabilityMeasure P ∧ iIndepFun Z P ∧ Measurable f ∧
      maxDeviation P Z f = 1 / 2 ∧ supSumCondVar P Z f = 5 / 16 ∧
      stepCondVar P Z f 1 zPos ≠ stepCondVar P Z f 1 zNeg ∧
      0 < P.real {ω | (3 / 4 : ℝ) ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} ∧
      P.real {ω | (3 / 4 : ℝ) ≤ f (fun j ↦ Z j ω) - ∫ ω', f (fun j ↦ Z j ω') ∂P} ≤
        Real.exp (-(3 / 4 : ℝ) ^ 2 /
          (2 * (supSumCondVar P Z f + maxDeviation P Z f * (3 / 4) / 3))) ∧
      Real.exp (-(3 / 4 : ℝ) ^ 2 /
        (2 * (supSumCondVar P Z f + maxDeviation P Z f * (3 / 4) / 3))) < 1 := by
  classical
  let μ₀ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ μ₀)
  let Z : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  let f : (Fin 2 → ℝ) → ℝ := fun z ↦ if 0 < z 0 ∧ 0 < z 1 then 1 else 0
  let zPos : Fin 2 → ℝ := fun _ ↦ 1
  let zNeg : Fin 2 → ℝ := fun _ ↦ -1
  have h_indep : iIndepFun Z P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hZ : ∀ j, Measurable (Z j) := fun j ↦ measurable_pi_apply j
  have hf : Measurable f :=
    Measurable.ite ((measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
      (measurableSet_Ioi.preimage (measurable_pi_apply 1))) measurable_const measurable_const
  have hf_L2 : ∀ (i : Fin 2) (z : Fin 2 → ℝ),
      MemLp (fun ω ↦ f (prefixSplice (i : ℕ) z (fun j ↦ Z j ω))) 2 P :=
    fun i z ↦ memLp_prefixSplice_of_bound (C := 1) (fun j ↦ (hZ j).aemeasurable) hf
      (fun w ↦ by dsimp only [f]; split_ifs <;> norm_num) (i : ℕ) z
  have hf_eq_prod : ∀ z : Fin 2 → ℝ,
      f z = (if 0 < z 0 then (1 : ℝ) else 0) * (if 0 < z 1 then (1 : ℝ) else 0) := fun z ↦ by
    dsimp only [f]; by_cases h0 : 0 < z 0 <;> by_cases h1 : 0 < z 1 <;> simp [h0, h1]
  have hint_ind : ∫ x : ℝ, (if 0 < x then (1 : ℝ) else 0) ∂μ₀ = 1 / 2 := by
    dsimp only [μ₀]; rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num
  have hE_f : ∫ ω, f (fun j ↦ Z j ω) ∂P = 1 / 4 := by
    change ∫ ω, f ω ∂P = 1 / 4
    let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
    have he := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ₀)
    have hcomp : (fun ω : Fin 2 → ℝ ↦ f ω) =
        fun ω ↦ (if 0 < (e ω).1 then (1 : ℝ) else 0) * (if 0 < (e ω).2 then (1 : ℝ) else 0) :=
      funext hf_eq_prod
    rw [hcomp, he.integral_comp' (fun p : ℝ × ℝ ↦
      (if 0 < p.1 then (1 : ℝ) else 0) * (if 0 < p.2 then (1 : ℝ) else 0)),
      integral_prod_mul (f := fun x ↦ if 0 < x then (1 : ℝ) else 0)
        (g := fun x ↦ if 0 < x then (1 : ℝ) else 0), hint_ind]
    norm_num
  have hcond1 : ∀ z : Fin 2 → ℝ,
      condPrefixExpectation P Z f 1 z = if 0 < z 0 then 1 / 2 else 0 := by
    intro z; rw [condPrefixExpectation_def]
    have hspl : ∀ ω : Fin 2 → ℝ, f (prefixSplice 1 z (fun j ↦ Z j ω)) =
        (if 0 < z 0 then (1 : ℝ) else 0) * (if 0 < ω 1 then (1 : ℝ) else 0) := fun ω ↦ by
      rw [hf_eq_prod]; simp [prefixSplice_apply, Z]
    simp_rw [hspl]; rw [integral_const_mul,
      integral_of_measurePreserving (measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) 1)
        (Measurable.ite measurableSet_Ioi measurable_const measurable_const), hint_ind]
    split_ifs <;> norm_num
  have hg0 : ∀ z : Fin 2 → ℝ,
      deviationFun P Z f 0 z = (if 0 < z 0 then 1 / 2 else 0) - 1 / 4 := fun z ↦ by
    rw [deviationFun_def]; simp [hcond1 z, hE_f]
  have hg1 : ∀ z : Fin 2 → ℝ, deviationFun P Z f 1 z =
      (if 0 < z 0 then (1 : ℝ) else 0) * ((if 0 < z 1 then (1 : ℝ) else 0) - 1 / 2) := fun z ↦ by
    rw [deviationFun_def]
    change condPrefixExpectation P Z f 2 z - condPrefixExpectation P Z f 1 z = _
    rw [condPrefixExpectation_self P Z f z, hcond1 z, hf_eq_prod z]; split_ifs <;> ring
  have hv0 : ∀ z : Fin 2 → ℝ, stepCondVar P Z f 0 z = 1 / 16 := fun z ↦ by
    rw [stepCondVar_def]
    have hfn : ∀ ω' : Fin 2 → ℝ,
        (deviationFun P Z f 0 (Function.update z 0 (Z 0 ω'))) ^ 2 = 1 / 16 := fun ω' ↦ by
      rw [hg0]; simp only [Function.update_self]; split_ifs <;> norm_num
    simp [hfn]
  have hv1 : ∀ z : Fin 2 → ℝ, stepCondVar P Z f 1 z = if 0 < z 0 then 1 / 4 else 0 := fun z ↦ by
    rw [stepCondVar_def]
    have hfn : ∀ ω' : Fin 2 → ℝ,
        (deviationFun P Z f 1 (Function.update z 1 (Z 1 ω'))) ^ 2 =
          (if 0 < z 0 then 1 / 4 else 0) := fun ω' ↦ by
      rw [hg1]
      have hu0 : Function.update z 1 (Z 1 ω') 0 = z 0 := by simp
      have hu1 : Function.update z 1 (Z 1 ω') 1 = ω' 1 := by simp [Z]
      rw [hu0, hu1]
      by_cases h0 : 0 < z 0 <;> by_cases h1 : 0 < ω' 1 <;> simp [h0, h1] <;> norm_num
    simp [hfn]
  have hb_le : ∀ (i : Fin 2) (z : Fin 2 → ℝ), deviationFun P Z f i z ≤ 1 / 2 := by
    intro i z; fin_cases i
    · change deviationFun P Z f 0 z ≤ 1 / 2; rw [hg0 z]; split_ifs <;> norm_num
    · change deviationFun P Z f 1 z ≤ 1 / 2
      rw [hg1 z]
      by_cases h0 : 0 < z 0
      · by_cases h1 : 0 < z 1
        · simp [h0, h1]; norm_num
        · simp [h0, h1]
      · simp [h0]
  have hv_le : ∀ z : Fin 2 → ℝ, ∑ i : Fin 2, stepCondVar P Z f i z ≤ 5 / 16 := fun z ↦ by
    rw [Fin.sum_univ_two, hv0 z, hv1 z]; split_ifs <;> norm_num
  have hb_bdd : BddAbove (Set.range fun p : Fin 2 × (Fin 2 → ℝ) ↦ deviationFun P Z f p.1 p.2) := by
    refine ⟨1 / 2, ?_⟩; rintro _ ⟨⟨i, z⟩, rfl⟩; exact hb_le i z
  have hv_bdd : BddAbove (Set.range fun z : Fin 2 → ℝ ↦ ∑ i : Fin 2, stepCondVar P Z f i z) := by
    refine ⟨5 / 16, ?_⟩; rintro _ ⟨z, rfl⟩; exact hv_le z
  have hb_eq : maxDeviation P Z f = 1 / 2 := by
    refine le_antisymm (maxDeviation_le_of_forall_le (by decide) hb_le) ?_
    have hval : deviationFun P Z f 1 zPos = 1 / 2 := by rw [hg1]; simp [zPos]; norm_num
    exact hval ▸ deviationFun_le_maxDeviation hb_bdd 1 zPos
  have hv_eq : supSumCondVar P Z f = 5 / 16 := by
    refine le_antisymm (supSumCondVar_le_of_forall_le hv_le) ?_
    have hval : ∑ i : Fin 2, stepCondVar P Z f i zPos = 5 / 16 := by
      rw [Fin.sum_univ_two, hv0, hv1]; simp [zPos]; norm_num
    exact hval ▸ sum_stepCondVar_le_supSumCondVar hv_bdd zPos
  have hv_nonconst : stepCondVar P Z f 1 zPos ≠ stepCondVar P Z f 1 zNeg := by
    rw [hv1, hv1]; simp [zPos, zNeg]
  have htail_pos : 0 < P.real {ω | (3 / 4 : ℝ) ≤ f (fun j ↦ Z j ω) -
      ∫ ω', f (fun j ↦ Z j ω') ∂P} := by
    rw [hE_f]
    have hset : {ω : Fin 2 → ℝ | (3 / 4 : ℝ) ≤ f (fun j ↦ Z j ω) - 1 / 4} =
        Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_two, Set.mem_Ioi, f, Z]
      by_cases h : 0 < ω 0 ∧ 0 < ω 1 <;> simp [h] <;> norm_num
    rw [hset, measureReal_def, Measure.pi_pi]
    have hμ0_pos : μ₀ (Set.Ioi (0 : ℝ)) = 1 / 2 := by
      dsimp only [μ₀]; rw [TauCeti.Probability.rademacherMeasure_eq]; simp [Set.mem_Ioi]
    rw [Fin.prod_univ_two, hμ0_pos]; norm_num
  have hden : 0 < supSumCondVar P Z f + maxDeviation P Z f * (3 / 4) / 3 := by
    rw [hb_eq, hv_eq]; norm_num
  have hbern := mcdiarmid_bernstein_ge_le h_indep (fun j ↦ (hZ j).aemeasurable) hf hf_L2
    hb_bdd hv_bdd (by norm_num : (0 : ℝ) ≤ 3 / 4) hden
  have hexp_lt : Real.exp (-(3 / 4 : ℝ) ^ 2 /
      (2 * (supSumCondVar P Z f + maxDeviation P Z f * (3 / 4) / 3))) < 1 := by
    rw [hb_eq, hv_eq, Real.exp_lt_one_iff]; norm_num
  exact ⟨P, Z, f, zPos, zNeg, inferInstance, h_indep, hf, hb_eq, hv_eq, hv_nonconst, htail_pos,
    hbern, hexp_lt⟩

end MartingaleBernstein

end Papers.arxiv_2405_17318
