module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov,
   "Detecting adversarial attacks on random samples", arXiv:2408.06166 (v1),
   https://arxiv.org/abs/2408.06166. Original paper copyright (c) 2024 Gleb Smirnov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2408_06166.ThetaThreshold

import TauCeti.Probability.Distributions.Gaussian.Periodization

/-!
# One-Dimensional Stationary Gaussian Markov Step Kernel

This module formalizes the one-dimensional discrete-step Markov chain on `ℝ` preserving the
standard normal distribution $N(0, 1)$ in Section 5 (`\label{generator}`) of Gleb Smirnov,
*Detecting adversarial attacks on random samples* (`arXiv:2408.06166v1`).

Given step size $a > 0$, we construct the stay probability $\gamma_a(x)$ (`stayProb a x`), the
upward-step probability $\varphi_a(x)$ (`stepUpProb a x`), and the downward-step probability
$1 - \varphi_a(x) - \gamma_a(x)$ (`stepDownProb a x`). We establish positivity and strict upper
bounds in $(0, 1)$, the central Gaussian integral identity
$\int_{\mathbb{R}} \gamma_a(x)\,p(x)\,\mathrm{d}x = G(a)$, detailed balance, reflection symmetry
$\mathrm{stepDownProb}\,a\,x = \mathrm{stepUpProb}\,a\,(-x)$, and the stationary density
equation, and package these weights into a reversible Markov kernel `gaussianStepKernel a` on `ℝ`
preserving `gaussianReal 0 1`.

## Main declarations

* `Papers.«arxiv-2408.06166».stayProb`, `Papers.«arxiv-2408.06166».stepUpProb`,
  `Papers.«arxiv-2408.06166».stepDownProb`: one-dimensional stay, upward-step, and downward-step
  transition probabilities (`stayProb_def`, `stayProb_neg`, `measurable_stayProb`,
  `stayProb_eq_tsum_of_abs_lt_half`, `stayProb_pos_of_abs_lt_half`, `stayProb_nonneg`,
  `stayProb_lt_one`, `integral_stayProb_gaussianReal`, `stepUpProb_def`, `measurable_stepUpProb`,
  `stepDownProb_def`).
* `Papers.«arxiv-2408.06166».stepUpProb_mul_gaussianPDFReal`,
  `Papers.«arxiv-2408.06166».stepDownProb_eq_stepUpProb_neg`,
  `Papers.«arxiv-2408.06166».stepUpProb_pos`,
  `Papers.«arxiv-2408.06166».stepUpProb_add_stayProb_lt_one`,
  `Papers.«arxiv-2408.06166».stationary_identity_gaussianPDFReal`: detailed balance, reflection
  symmetry, strict probability bounds, and the stationary density identity for `N(0, 1)`.
* `Papers.«arxiv-2408.06166».gaussianStepKernel`: reversible one-dimensional Markov step kernel on
  `ℝ` (`gaussianStepKernel_of_pos`, `instIsMarkovKernelGaussianStepKernel`,
  `gaussianStepKernel_apply_support`, `isReversible_gaussianStepKernel`,
  `invariant_gaussianStepKernel`, `compProd_gaussianStepKernel_eq_diag`).

## Source correspondence

Corresponds to Section 5 (`\label{generator}`, lines 576–605 and 666–734), including Equations
(`\label{stationary}`, `\label{int_gamma}`, `\label{positive}`, `\label{nozero}`), of
`main.tex` (`arXiv:2408.06166v1`).
-/

public section

namespace Papers.arxiv_2408_06166

open Filter MeasureTheory Set
open ProbabilityTheory
open scoped ENNReal NNReal Pointwise ProbabilityTheory Topology

/-! ### Standard Normal Density Helpers -/

private lemma neg_one_zpow_neg_step (k : ℤ) : (-1 : ℝ) ^ (-k) = (-1 : ℝ) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma neg_one_zpow_add_one_step (k : ℤ) : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
  ring

private lemma gaussianPDFReal_std_step_eq (y : ℝ) :
    gaussianPDFReal 0 1 y = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  simp

private lemma gaussianPDFReal_std_step_neg (x : ℝ) :
    gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
  rw [gaussianPDFReal_std_step_eq, gaussianPDFReal_std_step_eq, neg_sq]

private lemma continuous_gaussianPDFReal_std_step : Continuous (gaussianPDFReal 0 1) := by
  rw [funext gaussianPDFReal_std_step_eq]
  fun_prop

private lemma summable_shifted_gaussianPDFReal {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    Summable (fun m : ℕ ↦ gaussianPDFReal 0 1 (x + ((m + 1 : ℕ) : ℝ) * a)) := by
  have hp := TauCeti.Probability.summable_gaussianPDFReal_add_zsmul 0 1 ha x
  refine (hp.comp_injective (fun m n hmn ↦
    Int.ofNat.inj (add_right_cancel (hmn : (m : ℤ) + 1 = (n : ℤ) + 1)))).congr fun m ↦ ?_
  simp [zsmul_eq_mul]

private lemma strictAnti_shifted_gaussianPDFReal {a x : ℝ} (ha : 0 < a) (hx : -a / 2 ≤ x) :
    StrictAnti (fun m : ℕ ↦ gaussianPDFReal 0 1 (x + ((m + 1 : ℕ) : ℝ) * a)) := by
  refine strictAnti_nat_of_succ_lt fun m ↦ ?_
  simp only [gaussianPDFReal_std_step_eq]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
  push_cast
  have hma : 0 ≤ (m : ℝ) * a := mul_nonneg (Nat.cast_nonneg m) ha.le
  have hprod : 0 < a * (2 * x + (2 * (m : ℝ) + 3) * a) := mul_pos ha (by linarith)
  have hdiff : (x + ((m : ℝ) + 1 + 1) * a) ^ 2 - (x + ((m : ℝ) + 1) * a) ^ 2 =
      a * (2 * x + (2 * (m : ℝ) + 3) * a) := by ring
  linarith

/-! ### 1D Transition Probabilities `stayProb`, `stepUpProb`, `stepDownProb` -/

/-- One-dimensional stay probability $\gamma_a(x)$ of the stationary Gaussian step chain, equal to
`alternatingGaussian a x / gaussianPDFReal 0 1 x` for `|x| < a / 2` and `0` otherwise. -/
noncomputable def stayProb (a x : ℝ) : ℝ :=
  if |x| < a / 2 then alternatingGaussian a x / gaussianPDFReal 0 1 x else 0

/-- Unfolding identity for `Papers.«arxiv-2408.06166».stayProb`. -/
theorem stayProb_def (a x : ℝ) :
    stayProb a x =
      if |x| < a / 2 then alternatingGaussian a x / gaussianPDFReal 0 1 x else 0 := by
  rfl

@[simp, grind =]
theorem stayProb_neg (a x : ℝ) : stayProb a (-x) = stayProb a x := by
  rw [stayProb_def, stayProb_def, abs_neg, alternatingGaussian_neg, gaussianPDFReal_std_step_neg]

private lemma stayProb_of_half_le_abs {a x : ℝ} (hx : a / 2 ≤ |x|) : stayProb a x = 0 := by
  rw [stayProb_def, ite_eq_right (not_lt.mpr hx)]

private lemma stayProb_mul_gaussianPDFReal (a x : ℝ) :
    stayProb a x * gaussianPDFReal 0 1 x =
      if |x| < a / 2 then alternatingGaussian a x else 0 := by
  rw [stayProb_def]
  split_ifs with hx
  · exact div_mul_cancel₀ _ (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  · exact zero_mul _

/-- For `a > 0`, the stay probability `stayProb a` is Borel measurable on `ℝ`. -/
theorem measurable_stayProb {a : ℝ} (ha : 0 < a) : Measurable (stayProb a) := by
  have hset : MeasurableSet {x : ℝ | |x| < a / 2} :=
    (isOpen_lt continuous_abs continuous_const).measurableSet
  have hfun : Measurable (fun x : ℝ ↦ alternatingGaussian a x / gaussianPDFReal 0 1 x) :=
    (continuous_alternatingGaussian ha).measurable.div
      continuous_gaussianPDFReal_std_step.measurable
  exact Measurable.ite hset hfun measurable_const

/-- On the central interval `|x| < a / 2` (`a > 0`), `stayProb a x` expands as the alternating
exponential lattice series $\sum_{k \in \mathbb{Z}} (-1)^k \exp(-k a x - k^2 a^2 / 2)$. -/
theorem stayProb_eq_tsum_of_abs_lt_half {a x : ℝ} (ha : 0 < a) (hx : |x| < a / 2) :
    stayProb a x =
      ∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-(k : ℝ) * a * x - (k : ℝ) ^ 2 * a ^ 2 / 2) := by
  rw [stayProb_def, ite_eq_left hx, div_eq_mul_inv, alternatingGaussian_eq_tsum_gaussianPDFReal]
  have hsum : Summable (fun k : ℤ ↦ (-1 : ℝ) ^ k * gaussianPDFReal 0 1 (x + (k : ℝ) * a)) := by
    refine ((summable_alternatingGaussian_term ha.ne' x).mul_left
      (Real.sqrt (2 * Real.pi))⁻¹).congr fun k ↦ ?_
    rw [gaussianPDFReal_std_step_eq]; ring
  refine (hsum.hasSum.mul_right (gaussianPDFReal 0 1 x)⁻¹).tsum_eq.symm.trans
    (tsum_congr fun k ↦ ?_)
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  rw [gaussianPDFReal_std_step_eq, gaussianPDFReal_std_step_eq, mul_inv, inv_inv]
  have hexp :
      Real.exp (-(x + (k : ℝ) * a) ^ 2 / 2) * (Real.exp (-x ^ 2 / 2))⁻¹ =
        Real.exp (-(k : ℝ) * a * x - (k : ℝ) ^ 2 * a ^ 2 / 2) := by
    rw [← div_eq_mul_inv, ← Real.exp_sub]; congr 1; ring
  calc
    (-1 : ℝ) ^ k * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x + (k : ℝ) * a) ^ 2 / 2)) *
        (Real.sqrt (2 * Real.pi) * (Real.exp (-x ^ 2 / 2))⁻¹)
      = (-1 : ℝ) ^ k * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi)) *
          (Real.exp (-(x + (k : ℝ) * a) ^ 2 / 2) * (Real.exp (-x ^ 2 / 2))⁻¹) := by ring
    _ = (-1 : ℝ) ^ k * Real.exp (-(k : ℝ) * a * x - (k : ℝ) ^ 2 * a ^ 2 / 2) := by
      rw [inv_mul_cancel₀ hsqrt_ne, mul_one, hexp]

/-- Strict positivity of `stayProb a x` on the central interval `|x| < a / 2` for `a > 0`. -/
theorem stayProb_pos_of_abs_lt_half {a x : ℝ} (ha : 0 < a) (hx : |x| < a / 2) :
    0 < stayProb a x := by
  rw [stayProb_def, ite_eq_left hx]
  exact div_pos (alternatingGaussian_pos_of_abs_lt_half ha hx)
    (gaussianPDFReal_pos 0 1 x one_ne_zero)

/-- Nonnegativity of `stayProb a x` for every `x ∈ ℝ` when `a > 0`. -/
theorem stayProb_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 ≤ stayProb a x := by
  by_cases hx : |x| < a / 2
  · exact (stayProb_pos_of_abs_lt_half ha hx).le
  · rw [stayProb_def, ite_eq_right hx]

/-- Strict upper bound `stayProb a x < 1` for every `x ∈ ℝ` when `a > 0`. -/
theorem stayProb_lt_one {a : ℝ} (ha : 0 < a) (x : ℝ) : stayProb a x < 1 := by
  by_cases hx : |x| < a / 2
  · rw [stayProb_def, ite_eq_left hx, div_lt_one (gaussianPDFReal_pos 0 1 x one_ne_zero)]
    exact alternatingGaussian_lt_gaussianPDFReal_of_abs_lt_half ha hx
  · rw [stayProb_def, ite_eq_right hx]
    exact zero_lt_one

/-- For `a > 0`, the standard Gaussian expectation of `stayProb a` equals the sparsity threshold
`thresholdG a`. -/
theorem integral_stayProb_gaussianReal {a : ℝ} (ha : 0 < a) :
    ∫ x, stayProb a x ∂gaussianReal 0 1 = thresholdG a := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hcongr :
      (fun x : ℝ ↦ gaussianPDFReal 0 1 x • stayProb a x) =
        (Set.Ioo (-a / 2) (a / 2)).indicator (alternatingGaussian a) := by
    ext x
    rw [smul_eq_mul, mul_comm, stayProb_mul_gaussianPDFReal]
    have habs : |x| < a / 2 ↔ x ∈ Set.Ioo (-a / 2) (a / 2) := by rw [abs_lt, neg_div]; rfl
    by_cases hx : x ∈ Set.Ioo (-a / 2) (a / 2)
    · rw [ite_eq_left (habs.mpr hx), Set.indicator_of_mem hx]
    · rw [ite_eq_right (mt habs.mp hx), Set.indicator_of_notMem hx]
  rw [hcongr, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), ← thresholdG_def]

/-- One-dimensional upward-step probability $\varphi_a(x)$ of the stationary Gaussian step chain,
defined by the alternating tail series
`p(x)⁻¹ ∑' m : ℕ, (-1)^m (1 - stayProb a (x + (m + 1) a)) p(x + (m + 1) a)`. -/
noncomputable def stepUpProb (a x : ℝ) : ℝ :=
  (gaussianPDFReal 0 1 x)⁻¹ *
    ∑' m : ℕ,
      (-1 : ℝ) ^ m * (1 - stayProb a (x + ((m + 1 : ℕ) : ℝ) * a)) *
        gaussianPDFReal 0 1 (x + ((m + 1 : ℕ) : ℝ) * a)

/-- Unfolding identity for `Papers.«arxiv-2408.06166».stepUpProb`. -/
theorem stepUpProb_def (a x : ℝ) :
    stepUpProb a x =
      (gaussianPDFReal 0 1 x)⁻¹ *
        ∑' m : ℕ,
          (-1 : ℝ) ^ m * (1 - stayProb a (x + ((m + 1 : ℕ) : ℝ) * a)) *
            gaussianPDFReal 0 1 (x + ((m + 1 : ℕ) : ℝ) * a) := by
  rfl

private noncomputable def stepUpTerm (a x : ℝ) (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (1 - stayProb a (x + ((m + 1 : ℕ) : ℝ) * a)) *
    gaussianPDFReal 0 1 (x + ((m + 1 : ℕ) : ℝ) * a)

private lemma summable_stepUpTerm {a : ℝ} (ha : 0 < a) (x : ℝ) : Summable (stepUpTerm a x) := by
  refine (summable_shifted_gaussianPDFReal ha.ne' x).of_norm_bounded fun m ↦ ?_
  have h0 : 0 ≤ 1 - stayProb a (x + ((m + 1 : ℕ) : ℝ) * a) :=
    sub_nonneg.mpr (stayProb_lt_one ha _).le
  have h1 : 1 - stayProb a (x + ((m + 1 : ℕ) : ℝ) * a) ≤ 1 :=
    sub_le_self 1 (stayProb_nonneg ha _)
  simp only [stepUpTerm, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg h0, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
  exact mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 1 _) h1

/-- For `a > 0`, the upward-step probability `stepUpProb a` is Borel measurable on `ℝ`. -/
theorem measurable_stepUpProb {a : ℝ} (ha : 0 < a) : Measurable (stepUpProb a) := by
  have hstay := measurable_stayProb ha
  have hterm : ∀ m : ℕ, Measurable (fun x : ℝ ↦ stepUpTerm a x m) := fun m ↦ by
    have hshift : Measurable (fun x : ℝ ↦ x + ((m + 1 : ℕ) : ℝ) * a) :=
      measurable_id.add_const _
    exact ((measurable_const.mul (measurable_const.sub (hstay.comp hshift))).mul
      (continuous_gaussianPDFReal_std_step.measurable.comp hshift))
  have hpartial : ∀ N : ℕ, Measurable (fun x : ℝ ↦ ∑ m ∈ Finset.range N, stepUpTerm a x m) :=
    fun N ↦ Finset.measurable_sum (Finset.range N) fun m _ ↦ hterm m
  have htsum : Measurable (fun x : ℝ ↦ ∑' m : ℕ, stepUpTerm a x m) :=
    measurable_of_tendsto_metrizable hpartial
      (tendsto_pi_nhds.mpr fun x ↦ (summable_stepUpTerm ha x).hasSum.tendsto_sum_nat)
  exact continuous_gaussianPDFReal_std_step.measurable.inv.mul htsum

/-- One-dimensional downward-step probability $1 - \varphi_a(x) - \gamma_a(x)$ of the stationary
Gaussian step chain. -/
noncomputable def stepDownProb (a x : ℝ) : ℝ :=
  1 - stepUpProb a x - stayProb a x

/-- Unfolding identity for `Papers.«arxiv-2408.06166».stepDownProb`. -/
theorem stepDownProb_def (a x : ℝ) :
    stepDownProb a x = 1 - stepUpProb a x - stayProb a x := by
  rfl

private lemma measurable_stepDownProb {a : ℝ} (ha : 0 < a) : Measurable (stepDownProb a) :=
  (measurable_const.sub (measurable_stepUpProb ha)).sub (measurable_stayProb ha)

/-- Detailed balance equation for the one-dimensional step probabilities (`a > 0`):
`stepUpProb a x * p(x) = stepDownProb a (x + a) * p(x + a)`. -/
theorem stepUpProb_mul_gaussianPDFReal {a : ℝ} (ha : 0 < a) (x : ℝ) :
    stepUpProb a x * gaussianPDFReal 0 1 x =
      stepDownProb a (x + a) * gaussianPDFReal 0 1 (x + a) := by
  have hp_ne : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  have hp_shift_ne : gaussianPDFReal 0 1 (x + a) ≠ 0 :=
    (gaussianPDFReal_pos 0 1 (x + a) one_ne_zero).ne'
  have hlhs : stepUpProb a x * gaussianPDFReal 0 1 x = ∑' m : ℕ, stepUpTerm a x m := by
    rw [stepUpProb_def, mul_comm, ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul]; rfl
  rw [hlhs, (summable_stepUpTerm ha x).tsum_eq_zero_add]
  have h0 : stepUpTerm a x 0 = (1 - stayProb a (x + a)) * gaussianPDFReal 0 1 (x + a) := by
    simp [stepUpTerm]
  have htail :
      (∑' m : ℕ, stepUpTerm a x (m + 1)) =
        -(stepUpProb a (x + a) * gaussianPDFReal 0 1 (x + a)) := by
    have hrhs :
        stepUpProb a (x + a) * gaussianPDFReal 0 1 (x + a) = ∑' m : ℕ, stepUpTerm a (x + a) m := by
      rw [stepUpProb_def, mul_comm, ← mul_assoc, mul_inv_cancel₀ hp_shift_ne, one_mul]; rfl
    rw [hrhs, ← tsum_neg]
    refine tsum_congr fun m ↦ ?_
    simp only [stepUpTerm, pow_succ]
    rw [show x + ((m + 1 + 1 : ℕ) : ℝ) * a = x + a + ((m + 1 : ℕ) : ℝ) * a by push_cast; ring]
    ring
  rw [h0, htail, stepDownProb_def]
  ring

private lemma stepUpProb_mul_gaussianPDFReal_of_neg_half_le {a x : ℝ} (ha : 0 < a)
    (hx : -a / 2 ≤ x) :
    stepUpProb a x * gaussianPDFReal 0 1 x =
      ∑' m : ℕ, (-1 : ℝ) ^ m * gaussianPDFReal 0 1 (x + ((m + 1 : ℕ) : ℝ) * a) := by
  have hp_ne : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  rw [stepUpProb_def, mul_comm, ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul]
  refine tsum_congr fun m ↦ ?_
  have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hge : a / 2 ≤ |x + ((m + 1 : ℕ) : ℝ) * a| := (le_abs_self _).trans' (by nlinarith)
  rw [stayProb_of_half_le_abs hge, sub_zero, mul_one]

private lemma alt_pdf_pos_term (a y : ℝ) (m : ℕ) :
    (-1 : ℝ) ^ ((m : ℤ) + 1) * gaussianPDFReal 0 1 (y + (((m : ℤ) + 1 : ℤ) : ℝ) * a) =
      -((-1 : ℝ) ^ m * gaussianPDFReal 0 1 (y + ((m + 1 : ℕ) : ℝ) * a)) := by
  rw [neg_one_zpow_add_one_step, zpow_natCast]
  push_cast
  ring

private lemma alt_pdf_neg_term (a y : ℝ) (m : ℕ) :
    (-1 : ℝ) ^ (-((m : ℤ) + 1)) * gaussianPDFReal 0 1 (y + ((-((m : ℤ) + 1) : ℤ) : ℝ) * a) =
      -((-1 : ℝ) ^ m * gaussianPDFReal 0 1 (-y + ((m + 1 : ℕ) : ℝ) * a)) := by
  rw [neg_one_zpow_neg_step, neg_one_zpow_add_one_step, zpow_natCast]
  have heven : gaussianPDFReal 0 1 (y + ((-((m : ℤ) + 1) : ℤ) : ℝ) * a) =
      gaussianPDFReal 0 1 (-y + ((m + 1 : ℕ) : ℝ) * a) := by
    rw [← gaussianPDFReal_std_step_neg]
    congr 1
    push_cast
    ring
  rw [heven]
  ring

/-- Reflection symmetry between downward-step and upward-step probabilities (`a > 0`):
`stepDownProb a x = stepUpProb a (-x)`. -/
theorem stepDownProb_eq_stepUpProb_neg {a : ℝ} (ha : 0 < a) (x : ℝ) :
    stepDownProb a x = stepUpProb a (-x) := by
  let p : ℝ → ℝ := gaussianPDFReal 0 1
  let Δ : ℝ → ℝ := fun y ↦ stepUpProb a y * p y - stepDownProb a (-y) * p (-y)
  have hanti : ∀ y : ℝ, Δ (y + a) = -Δ y := fun y ↦ by
    have hdb1 : stepUpProb a y * p y = stepDownProb a (y + a) * p (y + a) :=
      stepUpProb_mul_gaussianPDFReal ha y
    have hdb2 : stepDownProb a (-y) * p (-y) = stepUpProb a (-(y + a)) * p (-(y + a)) := by
      simpa [show -(y + a) + a = -y by ring] using
        (stepUpProb_mul_gaussianPDFReal ha (-(y + a))).symm
    dsimp only [Δ, p] at hdb1 hdb2 ⊢
    rw [hdb1, hdb2, gaussianPDFReal_std_step_neg (y + a),
      stepDownProb_def a (y + a), stepDownProb_def a (-(y + a)), stayProb_neg a (y + a)]
    ring
  have hshift_nat : ∀ (n : ℕ) (y : ℝ), Δ (y + (n : ℝ) * a) = (-1 : ℝ) ^ n * Δ y := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, hanti, ih, pow_succ]
      ring
  have hshift_int : ∀ (k : ℤ) (y : ℝ), Δ (y + (k : ℝ) * a) = (-1 : ℝ) ^ k * Δ y := by
    intro k y
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using hshift_nat n y
    · have h := hshift_nat n (y - (n : ℝ) * a)
      rw [sub_add_cancel] at h
      have hpow : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [neg_one_zpow_neg_step, zpow_natCast, Int.cast_neg, Int.cast_natCast,
        show y + -(n : ℝ) * a = y - (n : ℝ) * a by ring]
      calc
        Δ (y - (n : ℝ) * a) = ((-1 : ℝ) ^ n) ^ 2 * Δ (y - (n : ℝ) * a) := by rw [hpow, one_mul]
        _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * Δ (y - (n : ℝ) * a)) := by ring
        _ = (-1 : ℝ) ^ n * Δ y := by rw [← h]
  have hbase : ∀ y : ℝ, -a / 2 ≤ y → y < a / 2 → Δ y = 0 := by
    intro y hy1 hy2
    have hexpand :
        Δ y = stepUpProb a y * p y + stepUpProb a (-y) * p (-y) + stayProb a y * p y - p y := by
      dsimp only [Δ, p]
      rw [stepDownProb_def, stayProb_neg, gaussianPDFReal_std_step_neg]
      ring
    rw [hexpand]
    rcases eq_or_lt_of_le hy1 with rfl | hy_gt
    · have hstay0 : stayProb a (-a / 2) = 0 := by
        refine stayProb_of_half_le_abs ?_
        rw [neg_div, abs_neg, abs_of_pos (half_pos ha)]
      have hup1 := stepUpProb_mul_gaussianPDFReal_of_neg_half_le ha (le_refl (-a / 2))
      have hup2 := stepUpProb_mul_gaussianPDFReal_of_neg_half_le ha
        (show -a / 2 ≤ -(-a / 2) by linarith)
      dsimp only [p] at hup1 hup2 ⊢
      rw [show -(-a / 2) = a / 2 by ring] at hup2 ⊢
      rw [hstay0, zero_mul, add_zero, hup1, hup2,
        (summable_shifted_gaussianPDFReal ha.ne' (-a / 2)).alternating.tsum_eq_zero_add]
      have h0 : (-1 : ℝ) ^ 0 * gaussianPDFReal 0 1 (-a / 2 + ((0 + 1 : ℕ) : ℝ) * a) =
          gaussianPDFReal 0 1 (-a / 2) := by
        rw [pow_zero, one_mul, show -a / 2 + ((0 + 1 : ℕ) : ℝ) * a = -(-a / 2) by push_cast; ring,
          gaussianPDFReal_std_step_neg]
      have htail :
          (∑' m : ℕ, (-1 : ℝ) ^ (m + 1) *
              gaussianPDFReal 0 1 (-a / 2 + ((m + 1 + 1 : ℕ) : ℝ) * a)) =
            -(∑' m : ℕ, (-1 : ℝ) ^ m *
              gaussianPDFReal 0 1 (a / 2 + ((m + 1 : ℕ) : ℝ) * a)) := by
        rw [← tsum_neg]
        refine tsum_congr fun m ↦ ?_
        rw [pow_succ, show -a / 2 + ((m + 1 + 1 : ℕ) : ℝ) * a = a / 2 + ((m + 1 : ℕ) : ℝ) * a by
          push_cast; ring]
        ring
      rw [h0, htail]
      ring
    · have habs : |y| < a / 2 := abs_lt.mpr ⟨by linarith, hy2⟩
      have hup1 := stepUpProb_mul_gaussianPDFReal_of_neg_half_le ha hy_gt.le
      have hup2 := stepUpProb_mul_gaussianPDFReal_of_neg_half_le ha (by linarith : -a / 2 ≤ -y)
      have hstay : stayProb a y * p y = alternatingGaussian a y := by
        dsimp only [p]; rw [stayProb_mul_gaussianPDFReal, ite_eq_left habs]
      let term : ℤ → ℝ := fun k ↦ (-1 : ℝ) ^ k * gaussianPDFReal 0 1 (y + (k : ℝ) * a)
      have hp_pos : Summable (fun m : ℕ ↦ term ((m : ℤ) + 1)) :=
        (summable_shifted_gaussianPDFReal ha.ne' y).alternating.neg.congr fun m ↦
          (alt_pdf_pos_term a y m).symm
      have hp_neg : Summable (fun m : ℕ ↦ term (-((m : ℤ) + 1))) :=
        (summable_shifted_gaussianPDFReal ha.ne' (-y)).alternating.neg.congr fun m ↦
          (alt_pdf_neg_term a y m).symm
      have hsplit : alternatingGaussian a y =
          (∑' m : ℕ, term ((m : ℤ) + 1)) + term 0 + (∑' m : ℕ, term (-((m : ℤ) + 1))) := by
        rw [alternatingGaussian_eq_tsum_gaussianPDFReal]
        exact tsum_of_add_one_of_neg_add_one hp_pos hp_neg
      have ht_pos : (∑' m : ℕ, term ((m : ℤ) + 1)) =
          -(∑' m : ℕ, (-1 : ℝ) ^ m * gaussianPDFReal 0 1 (y + ((m + 1 : ℕ) : ℝ) * a)) := by
        rw [← tsum_neg]; exact tsum_congr (alt_pdf_pos_term a y)
      have ht_neg : (∑' m : ℕ, term (-((m : ℤ) + 1))) =
          -(∑' m : ℕ, (-1 : ℝ) ^ m * gaussianPDFReal 0 1 (-y + ((m + 1 : ℕ) : ℝ) * a)) := by
        rw [← tsum_neg]; exact tsum_congr (alt_pdf_neg_term a y)
      have ht0 : term 0 = p y := by simp [term, p]
      dsimp only [p] at hup1 hup2 ht0 ⊢
      rw [hup1, hup2, hstay, hsplit, ht_pos, ht_neg, ht0]
      ring
  have hΔ_zero : ∀ y : ℝ, Δ y = 0 := fun y ↦ by
    let k : ℤ := ⌊(y + a / 2) / a⌋
    let r : ℝ := y - (k : ℝ) * a
    have hr1 : -a / 2 ≤ r := by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((y + a / 2) / a)) ha.le
      rw [div_mul_cancel₀ _ ha.ne'] at h1
      dsimp only [r, k]; linarith
    have hr2 : r < a / 2 := by
      have h1 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((y + a / 2) / a)) ha
      rw [div_mul_cancel₀ _ ha.ne'] at h1
      dsimp only [r, k]; linarith
    have hy_eq : y = r + (k : ℝ) * a := by simp [r]
    rw [hy_eq, hshift_int k r, hbase r hr1 hr2, mul_zero]
  have hx0 := hΔ_zero (-x)
  dsimp only [Δ, p] at hx0
  rw [neg_neg, gaussianPDFReal_std_step_neg, ← sub_mul] at hx0
  have hsub := (mul_eq_zero.mp hx0).resolve_right (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  linarith

private lemma stepUpProb_pos_of_neg_half_le {a x : ℝ} (ha : 0 < a) (hx : -a / 2 ≤ x) :
    0 < stepUpProb a x := by
  have hp_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hmul := stepUpProb_mul_gaussianPDFReal_of_neg_half_le ha hx
  have htsum_pos := alternating_tsum_pos_of_strictAnti (strictAnti_shifted_gaussianPDFReal ha hx)
    (summable_shifted_gaussianPDFReal ha.ne' x)
  exact pos_of_mul_pos_left (hmul.symm ▸ htsum_pos) hp_pos.le

private lemma stepUpProb_lt_one_of_neg_half_le {a x : ℝ} (ha : 0 < a) (hx : -a / 2 ≤ x) :
    stepUpProb a x < 1 := by
  have hp_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hmul := stepUpProb_mul_gaussianPDFReal_of_neg_half_le ha hx
  have hlt_first := alternating_tsum_lt_first_of_strictAnti
    (strictAnti_shifted_gaussianPDFReal ha hx) (summable_shifted_gaussianPDFReal ha.ne' x)
  have hf0 : gaussianPDFReal 0 1 (x + ((0 + 1 : ℕ) : ℝ) * a) ≤ gaussianPDFReal 0 1 x := by
    rw [show x + ((0 + 1 : ℕ) : ℝ) * a = x + a by push_cast; ring,
      gaussianPDFReal_std_step_eq, gaussianPDFReal_std_step_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hdiff : (x + a) ^ 2 - x ^ 2 = a * (2 * x + a) := by ring
    have hnonneg : 0 ≤ a * (2 * x + a) := mul_nonneg ha.le (by linarith)
    linarith
  exact (mul_lt_iff_lt_one_left hp_pos).mp ((hmul ▸ hlt_first).trans_le hf0)

/-- Strict positivity of `stepUpProb a x` for every `x ∈ ℝ` when `a > 0`. -/
theorem stepUpProb_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < stepUpProb a x := by
  rcases le_or_gt (-a / 2) x with hx | hx
  · exact stepUpProb_pos_of_neg_half_le ha hx
  · have hstay0 : stayProb a x = 0 :=
      stayProb_of_half_le_abs (by rw [abs_of_neg (by linarith)]; linarith)
    have hsym := stepDownProb_eq_stepUpProb_neg ha x
    rw [stepDownProb_def, hstay0, sub_zero] at hsym
    have hlt1 : stepUpProb a (-x) < 1 := stepUpProb_lt_one_of_neg_half_le ha (by linarith)
    linarith

private lemma stepDownProb_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < stepDownProb a x := by
  rw [stepDownProb_eq_stepUpProb_neg ha x]
  exact stepUpProb_pos ha (-x)

/-- For `a > 0` and every `x ∈ ℝ`, `stepUpProb a x + stayProb a x < 1`. -/
theorem stepUpProb_add_stayProb_lt_one {a : ℝ} (ha : 0 < a) (x : ℝ) :
    stepUpProb a x + stayProb a x < 1 := by
  have hpos := stepDownProb_pos ha x
  rw [stepDownProb_def] at hpos
  linarith

/-- Stationary density equation for the standard normal density under the discrete step
probabilities (`a > 0`): `stepUpProb a (x - a) * p(x - a) + stayProb a x * p(x) +
stepDownProb a (x + a) * p(x + a) = p(x)`. -/
theorem stationary_identity_gaussianPDFReal {a : ℝ} (ha : 0 < a) (x : ℝ) :
    stepUpProb a (x - a) * gaussianPDFReal 0 1 (x - a) +
        stayProb a x * gaussianPDFReal 0 1 x +
        stepDownProb a (x + a) * gaussianPDFReal 0 1 (x + a) =
      gaussianPDFReal 0 1 x := by
  have h1 := stepUpProb_mul_gaussianPDFReal ha (x - a)
  rw [sub_add_cancel] at h1
  have h2 := (stepUpProb_mul_gaussianPDFReal ha x).symm
  rw [h1, h2, stepDownProb_def]
  ring

/-! ### 1D Stationary Markov Step Kernel `gaussianStepKernel` -/

private lemma measurable_ofReal_smul_dirac {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x : ℝ ↦ ENNReal.ofReal (f x) • Measure.dirac (g x)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  exact hf.ennreal_ofReal.mul ((measurable_const.indicator hs).comp hg)

/-- One-dimensional stationary Markov step kernel on `ℝ`: for `0 < a`, transitions from `x` to
`x + a`, `x`, and `x - a` with weights `stepUpProb a x`, `stayProb a x`, and `stepDownProb a x`;
for `a ≤ 0`, defaults to `Kernel.id`. -/
noncomputable def gaussianStepKernel (a : ℝ) : Kernel ℝ ℝ :=
  if ha : 0 < a then
    { toFun := fun x ↦
        ENNReal.ofReal (stepUpProb a x) • Measure.dirac (x + a) +
          ENNReal.ofReal (stayProb a x) • Measure.dirac x +
          ENNReal.ofReal (stepDownProb a x) • Measure.dirac (x - a)
      measurable' :=
        ((measurable_ofReal_smul_dirac (measurable_stepUpProb ha)
            (measurable_id.add_const a)).add
          (measurable_ofReal_smul_dirac (measurable_stayProb ha) measurable_id)).add
          (measurable_ofReal_smul_dirac (measurable_stepDownProb ha)
            (measurable_id.sub_const a)) }
  else
    Kernel.id

/-- Pointwise evaluation of `gaussianStepKernel a` for `0 < a`. -/
theorem gaussianStepKernel_of_pos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    gaussianStepKernel a x =
      ENNReal.ofReal (stepUpProb a x) • Measure.dirac (x + a) +
        ENNReal.ofReal (stayProb a x) • Measure.dirac x +
        ENNReal.ofReal (stepDownProb a x) • Measure.dirac (x - a) := by
  simp [gaussianStepKernel, ha]

private lemma ofReal_step_weights_sum_one {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ENNReal.ofReal (stepUpProb a x) + ENNReal.ofReal (stayProb a x) +
        ENNReal.ofReal (stepDownProb a x) = 1 := by
  have h1 : 0 ≤ stepUpProb a x := (stepUpProb_pos ha x).le
  have h2 : 0 ≤ stayProb a x := stayProb_nonneg ha x
  have h3 : 0 ≤ stepDownProb a x := (stepDownProb_pos ha x).le
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3, stepDownProb_def]
  ring_nf
  exact ENNReal.ofReal_one

/-- `gaussianStepKernel a` is a Markov kernel for every `a ∈ ℝ`. -/
instance instIsMarkovKernelGaussianStepKernel (a : ℝ) :
    IsMarkovKernel (gaussianStepKernel a) := by
  by_cases ha : 0 < a
  · refine ⟨fun x ↦ ⟨?_⟩⟩
    rw [gaussianStepKernel_of_pos ha x]
    simp [Measure.dirac_apply_of_mem (Set.mem_univ _), ofReal_step_weights_sum_one ha x]
  · simp only [gaussianStepKernel, dite_eq_right ha]
    infer_instance

/-- For `a > 0` and every `x ∈ ℝ`, `gaussianStepKernel a x` is supported on `{x - a, x, x + a}`. -/
theorem gaussianStepKernel_apply_support {a : ℝ} (ha : 0 < a) (x : ℝ) :
    gaussianStepKernel a x {y | y - x ∈ ({-a, 0, a} : Set ℝ)} = 1 := by
  rw [gaussianStepKernel_of_pos ha x]
  simp [ofReal_step_weights_sum_one ha x]

/-- For `a > 0`, `gaussianStepKernel a` is reversible (satisfies detailed balance) with respect to
`gaussianReal 0 1`. -/
theorem isReversible_gaussianStepKernel {a : ℝ} (ha : 0 < a) :
    (gaussianStepKernel a).IsReversible (gaussianReal 0 1) := by
  have hflux_eq : ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in A, gaussianStepKernel a x B ∂gaussianReal 0 1 =
        (∫⁻ x, A.indicator 1 x * B.indicator 1 (x + a) *
            ENNReal.ofReal (stepUpProb a x * gaussianPDFReal 0 1 x)) +
          (∫⁻ x, A.indicator 1 x * B.indicator 1 x *
            ENNReal.ofReal (stayProb a x * gaussianPDFReal 0 1 x)) +
          (∫⁻ x, A.indicator 1 x * B.indicator 1 (x - a) *
            ENNReal.ofReal (stepDownProb a x * gaussianPDFReal 0 1 x)) := by
    intro A B hA hB
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      setLIntegral_withDensity_eq_setLIntegral_mul volume (measurable_gaussianPDF 0 1)
        ((gaussianStepKernel a).measurable_coe hB) hA,
      ← lintegral_indicator hA]
    have hm1 : Measurable (fun x : ℝ ↦
        A.indicator 1 x * B.indicator 1 (x + a) *
          ENNReal.ofReal (stepUpProb a x * gaussianPDFReal 0 1 x)) :=
      ((measurable_const.indicator hA).mul
        ((measurable_const.indicator hB).comp (measurable_id.add_const a))).mul
        ((measurable_stepUpProb ha).mul
          continuous_gaussianPDFReal_std_step.measurable).ennreal_ofReal
    have hm2 : Measurable (fun x : ℝ ↦
        A.indicator 1 x * B.indicator 1 x *
          ENNReal.ofReal (stayProb a x * gaussianPDFReal 0 1 x)) :=
      ((measurable_const.indicator hA).mul (measurable_const.indicator hB)).mul
        ((measurable_stayProb ha).mul continuous_gaussianPDFReal_std_step.measurable).ennreal_ofReal
    rw [add_assoc, ← lintegral_add_left hm2 _, ← lintegral_add_left hm1 _]
    refine lintegral_congr fun x ↦ ?_
    have hu0 : 0 ≤ stepUpProb a x := (stepUpProb_pos ha x).le
    have hs0 : 0 ≤ stayProb a x := stayProb_nonneg ha x
    have hd0 : 0 ≤ stepDownProb a x := (stepDownProb_pos ha x).le
    by_cases hxA : x ∈ A
    · simp only [Set.indicator_of_mem hxA, Pi.mul_apply, Pi.one_apply, one_mul, gaussianPDF_def,
        gaussianStepKernel_of_pos ha x, add_apply, smul_apply, Measure.dirac_apply' _ hB,
        smul_eq_mul, ENNReal.ofReal_mul hu0, ENNReal.ofReal_mul hs0, ENNReal.ofReal_mul hd0]
      ring
    · simp [Set.indicator_of_notMem hxA]
  have hup_eq_down : ∀ (A B : Set ℝ),
      (∫⁻ x, A.indicator 1 x * B.indicator 1 (x + a) *
          ENNReal.ofReal (stepUpProb a x * gaussianPDFReal 0 1 x)) =
        ∫⁻ y, B.indicator 1 y * A.indicator 1 (y - a) *
          ENNReal.ofReal (stepDownProb a y * gaussianPDFReal 0 1 y) := by
    intro A B
    rw [← lintegral_sub_right_eq_self
      (fun x : ℝ ↦ A.indicator 1 x * B.indicator 1 (x + a) *
        ENNReal.ofReal (stepUpProb a x * gaussianPDFReal 0 1 x)) a]
    refine lintegral_congr fun y ↦ ?_
    rw [stepUpProb_mul_gaussianPDFReal ha (y - a), sub_add_cancel]
    ring
  intro A B hA hB
  rw [hflux_eq hA hB, hflux_eq hB hA, hup_eq_down A B, hup_eq_down B A]
  have hmid :
      (∫⁻ x, A.indicator 1 x * B.indicator 1 x *
          ENNReal.ofReal (stayProb a x * gaussianPDFReal 0 1 x)) =
        ∫⁻ x, B.indicator 1 x * A.indicator 1 x *
          ENNReal.ofReal (stayProb a x * gaussianPDFReal 0 1 x) :=
    lintegral_congr fun x ↦ by rw [mul_comm (A.indicator 1 x)]
  rw [hmid]
  abel

/-- For `a > 0`, `gaussianReal 0 1` is invariant under `gaussianStepKernel a`. -/
theorem invariant_gaussianStepKernel {a : ℝ} (ha : 0 < a) :
    (gaussianStepKernel a).Invariant (gaussianReal 0 1) :=
  (isReversible_gaussianStepKernel ha).invariant

/-- Under the stationary one-step coupling `(gaussianReal 0 1) ⊗ₘ gaussianStepKernel a` (`a > 0`),
the diagonal probability `{p | p.1 = p.2}` equals `thresholdG a`. -/
theorem compProd_gaussianStepKernel_eq_diag {a : ℝ} (ha : 0 < a) :
    ((gaussianReal 0 1) ⊗ₘ gaussianStepKernel a).real {p : ℝ × ℝ | p.1 = p.2} = thresholdG a := by
  have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [measureReal_def, Measure.compProd_apply hdiag_meas]
  have hker : ∀ x : ℝ,
      gaussianStepKernel a x (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) =
        ENNReal.ofReal (stayProb a x) := fun x ↦ by
    have hup : x + a ∉ Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by simp [ha.ne']
    have hstay : x ∈ Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by simp
    have hdown : x - a ∉ Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]; linarith
    simp only [gaussianStepKernel_of_pos ha x, add_apply, smul_apply,
      Measure.dirac_apply' _ (measurable_prodMk_left hdiag_meas), smul_eq_mul,
      Set.indicator_of_notMem hup, Set.indicator_of_mem hstay, Set.indicator_of_notMem hdown,
      Pi.one_apply, mul_zero, mul_one, add_zero, zero_add]
  simp_rw [hker]
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (stayProb_nonneg ha))
    (measurable_stayProb ha).aestronglyMeasurable, integral_stayProb_gaussianReal ha]

end Papers.arxiv_2408_06166

end
