module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Yamamoto, Takashi Bando, Hirokazu
   Yanagawa, Yoshihiro Yamazaki, "Deformation of power law in the double Pareto distribution
   using uniformly distributed observation time", arXiv:2403.12091 (v1),
   https://arxiv.org/abs/2403.12091, DOI: https://doi.org/10.1088/1742-5468/ad3a5c. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12091.Defs
public import PaperLib.Probability.Distributions.DoublePareto

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete-Time Multiplicative Process and Log-Moment Examples (`arXiv:2403.12091` v1, Section 5)

Formalization of Section 5 of Yamamoto, Bando, Yanagawa, and Yamazaki (`arXiv:2403.12091v1`),
comparing uniform-observation-time geometric Brownian motion against the discrete-time
multiplicative process $X_n = M_n X_{n-1}$ observed at a discrete uniform time
$n \in \{1, 2, \ldots, N\}$.

## Main declarations

- `Papers.arxiv_2403_12091.multiplicativeProcess`,
  `Papers.arxiv_2403_12091.multiplicativeProcess_eq_prod`,
  `Papers.arxiv_2403_12091.log_multiplicativeProcess_eq_sum`: recurrence $X_n = M_n X_{n-1}$,
  product representation, and logarithmic sum decomposition (`manuscript.tex`, Eq. (3) and
  Section 5).
- `Papers.arxiv_2403_12091.uniformMultiplierPDF`,
  `Papers.arxiv_2403_12091.uniformMultiplierLogMean`,
  `Papers.arxiv_2403_12091.uniformMultiplierLogVar`,
  `Papers.arxiv_2403_12091.integral_uniformMultiplier_log`,
  `Papers.arxiv_2403_12091.integral_uniformMultiplier_log_sq`,
  `Papers.arxiv_2403_12091.uniformMultiplierLogVar_pos`: log-mean and log-variance for
  $M_i \sim \mathrm{Uniform}[a, b]$ ($0 < a < b$) and benchmark values at $(1/2, 3/2)$
  (`manuscript.tex`, Section 5, lines 511–517).
- `Papers.arxiv_2403_12091.paretoMultiplierPDF`,
  `Papers.arxiv_2403_12091.paretoMultiplierLogMean`,
  `Papers.arxiv_2403_12091.paretoMultiplierLogVar`,
  `Papers.arxiv_2403_12091.integral_Ioi_paretoMultiplierPDF`,
  `Papers.arxiv_2403_12091.integral_Ioi_paretoMultiplier_log`,
  `Papers.arxiv_2403_12091.integral_Ioi_paretoMultiplier_log_sq`: normalization, log-mean, and
  log-variance for power-law multipliers $M_i \sim \mathrm{Pareto}(\nu, m_0)$ ($\nu > 1, m_0 > 0$)
  and benchmark values $(1/2, 1/4)$ at $(\nu, m_0) = (3, 1)$ (`manuscript.tex`, lines 521–531).
- `Papers.arxiv_2403_12091.discreteUniformLogNormalPDF`,
  `Papers.arxiv_2403_12091.discreteUniformLogNormalCCDF`,
  `Papers.arxiv_2403_12091.integral_Ioi_zero_discreteUniformLogNormalPDF`,
  `Papers.arxiv_2403_12091.integral_Ioi_discreteUniformLogNormalPDF_eq_CCDF`,
  `Papers.arxiv_2403_12091.integral_Ioi_zero_pow_mul_discreteUniformLogNormalPDF`: lognormal
  mixture density, CCDF, normalization, tail identity, and $k$-th moment under discrete uniform
  observation time $n \sim \mathrm{Uniform}\{1, \ldots, N\}$.

## Source correspondence

`manuscript.tex` (`arXiv:2403.12091v1`, Section 5, lines 501–552).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2403_12091

/-! ### Discrete-time multiplicative recurrence and logarithmic sum -/

/-- Discrete-time multiplicative stochastic process $X_0 = x_0$, $X_{n+1} = M_n X_n$
(`manuscript.tex`, Eq. (3) and Section 5). -/
def multiplicativeProcess (x0 : ℝ) (M : ℕ → ℝ) : ℕ → ℝ
  | 0 => x0
  | n + 1 => M n * multiplicativeProcess x0 M n

/-- Initial condition $X_0 = x_0$ for `multiplicativeProcess`. -/
@[simp, grind =]
theorem multiplicativeProcess_zero (x0 : ℝ) (M : ℕ → ℝ) :
    multiplicativeProcess x0 M 0 = x0 := by
  simp [multiplicativeProcess]

/-- One-step multiplicative recurrence $X_{n+1} = M_n X_n$. -/
@[simp, grind =]
theorem multiplicativeProcess_succ (x0 : ℝ) (M : ℕ → ℝ) (n : ℕ) :
    multiplicativeProcess x0 M (n + 1) = M n * multiplicativeProcess x0 M n := by
  simp [multiplicativeProcess]

/-- Positivity of `multiplicativeProcess` when `x0 > 0` and every multiplier `M i > 0`. -/
theorem multiplicativeProcess_pos {x0 : ℝ} (hx0 : 0 < x0) {M : ℕ → ℝ} (hM : ∀ i, 0 < M i)
    (n : ℕ) : 0 < multiplicativeProcess x0 M n := by
  induction n with
  | zero => exact hx0
  | succ k ih => exact mul_pos (hM k) ih

/-- Closed-form product representation $X_n = x_0 \prod_{i=0}^{n-1} M_i$. -/
theorem multiplicativeProcess_eq_prod (x0 : ℝ) (M : ℕ → ℝ) (n : ℕ) :
    multiplicativeProcess x0 M n = x0 * ∏ i ∈ Finset.range n, M i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [multiplicativeProcess_succ, ih, Finset.prod_range_succ]
    ring

/-- Logarithmic additive decomposition $\ln X_n = \ln x_0 + \sum_{i=0}^{n-1} \ln M_i$
(`manuscript.tex`, Section 5, line 504). -/
theorem log_multiplicativeProcess_eq_sum {x0 : ℝ} (hx0 : 0 < x0) {M : ℕ → ℝ}
    (hM : ∀ i, 0 < M i) (n : ℕ) :
    Real.log (multiplicativeProcess x0 M n) =
      Real.log x0 + ∑ i ∈ Finset.range n, Real.log (M i) := by
  rw [multiplicativeProcess_eq_prod,
    Real.log_mul hx0.ne' (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hM i).ne'),
    Real.log_prod fun i _ ↦ (hM i).ne']

/-! ### Example 1: Uniform multiplier on `[a, b]` -/

/-- Probability density function of a multiplier $M_i \sim \mathrm{Uniform}[a, b]$. -/
def uniformMultiplierPDF (a b y : ℝ) : ℝ :=
  if y ∈ Set.Icc a b then 1 / (b - a) else 0

/-- Defining formula for `uniformMultiplierPDF`. -/
theorem uniformMultiplierPDF_def (a b y : ℝ) :
    uniformMultiplierPDF a b y = if y ∈ Set.Icc a b then 1 / (b - a) else 0 := by
  simp [uniformMultiplierPDF]

/-- Evaluation of `uniformMultiplierPDF` on `[a, b]`. -/
@[simp, grind =]
theorem uniformMultiplierPDF_of_mem {a b y : ℝ} (hy : y ∈ Set.Icc a b) :
    uniformMultiplierPDF a b y = 1 / (b - a) := by
  simp [uniformMultiplierPDF_def, hy]

/-- Vanishing of `uniformMultiplierPDF` outside `[a, b]`. -/
@[simp, grind =]
theorem uniformMultiplierPDF_of_notMem {a b y : ℝ} (hy : y ∉ Set.Icc a b) :
    uniformMultiplierPDF a b y = 0 := by
  simp [uniformMultiplierPDF_def, hy]

/-- Exact logarithmic mean $\mu = E[\ln M_i] = \frac{b \ln b - a \ln a}{b - a} - 1$ for
$M_i \sim \mathrm{Uniform}[a, b]$ (`manuscript.tex`, Section 5, line 514). -/
def uniformMultiplierLogMean (a b : ℝ) : ℝ :=
  (b * Real.log b - a * Real.log a) / (b - a) - 1

/-- Defining formula for `uniformMultiplierLogMean`. -/
theorem uniformMultiplierLogMean_def (a b : ℝ) :
    uniformMultiplierLogMean a b = (b * Real.log b - a * Real.log a) / (b - a) - 1 := by
  simp [uniformMultiplierLogMean]

/-- Exact logarithmic variance $\sigma^2 = V[\ln M_i] = 1 - ab\left(\frac{\ln b - \ln a}{b - a}
\right)^2$ for $M_i \sim \mathrm{Uniform}[a, b]$ (`manuscript.tex`, Section 5, line 515). -/
def uniformMultiplierLogVar (a b : ℝ) : ℝ :=
  1 - a * b * ((Real.log b - Real.log a) / (b - a)) ^ 2

/-- Defining formula for `uniformMultiplierLogVar`. -/
theorem uniformMultiplierLogVar_def (a b : ℝ) :
    uniformMultiplierLogVar a b = 1 - a * b * ((Real.log b - Real.log a) / (b - a)) ^ 2 := by
  simp [uniformMultiplierLogVar]

private lemma integral_log_interval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, Real.log y) = (b * Real.log b - b) - (a * Real.log a - a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ ↦ y * Real.log y - y) (fun y hy ↦ ?_)
    (Real.continuousOn_log.mono fun y hy ↦ ?_).intervalIntegrable
  · rw [Set.uIcc_of_le hab] at hy
    have hy0 : y ≠ 0 := (lt_of_lt_of_le ha hy.1).ne'
    refine (((hasDerivAt_id y).mul (Real.hasDerivAt_log hy0)).sub (hasDerivAt_id y)).congr_deriv ?_
    dsimp; field_simp [hy0]; ring
  · rw [Set.uIcc_of_le hab] at hy
    exact (lt_of_lt_of_le ha hy.1).ne'

private lemma integral_log_sq_interval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, Real.log y ^ 2) =
      (b * Real.log b ^ 2 - 2 * b * Real.log b + 2 * b) -
        (a * Real.log a ^ 2 - 2 * a * Real.log a + 2 * a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ ↦ y * Real.log y ^ 2 - 2 * y * Real.log y + 2 * y) (fun y hy ↦ ?_)
    ((Real.continuousOn_log.mono fun y hy ↦ ?_).pow 2).intervalIntegrable
  · rw [Set.uIcc_of_le hab] at hy
    have hy0 : y ≠ 0 := (lt_of_lt_of_le ha hy.1).ne'
    have hd := (((hasDerivAt_id y).mul ((Real.hasDerivAt_log hy0).pow 2)).sub
      (((hasDerivAt_id y).const_mul 2).mul (Real.hasDerivAt_log hy0))).add
      ((hasDerivAt_id y).const_mul 2)
    refine hd.congr_deriv ?_
    dsimp; simp only [pow_one]; field_simp [hy0]; ring
  · rw [Set.uIcc_of_le hab] at hy
    exact (lt_of_lt_of_le ha hy.1).ne'

/-- Exact integral formula $\int_a^b \frac{1}{b-a} \ln y\,\mathrm{d}y = \mu$ for
$0 < a < b$ (`manuscript.tex`, Section 5, line 514). -/
theorem integral_uniformMultiplier_log {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ y in a..b, (1 / (b - a)) * Real.log y) = uniformMultiplierLogMean a b := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [intervalIntegral.integral_const_mul, integral_log_interval ha hab.le,
    uniformMultiplierLogMean_def]
  field_simp [hba]
  ring

/-- Exact integral formula $\int_a^b \frac{1}{b-a} (\ln y - \mu)^2\,\mathrm{d}y = \sigma^2$ for
$0 < a < b$ (`manuscript.tex`, Section 5, line 515). -/
theorem integral_uniformMultiplier_log_sq {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ y in a..b, (1 / (b - a)) * (Real.log y - uniformMultiplierLogMean a b) ^ 2) =
      uniformMultiplierLogVar a b := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hcont : ContinuousOn (fun y : ℝ ↦ Real.log y) (Set.uIcc a b) :=
    Real.continuousOn_log.mono fun y hy ↦ by
      rw [Set.uIcc_of_le hab.le] at hy
      exact (lt_of_lt_of_le ha hy.1).ne'
  have h1 : IntervalIntegrable (fun y : ℝ ↦ Real.log y ^ 2) volume a b :=
    (hcont.pow 2).intervalIntegrable
  have h2 : IntervalIntegrable (fun y : ℝ ↦ 2 * uniformMultiplierLogMean a b * Real.log y)
      volume a b :=
    (hcont.const_mul _).intervalIntegrable
  have h3 : IntervalIntegrable (fun _ : ℝ ↦ uniformMultiplierLogMean a b ^ 2) volume a b :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_const_mul]
  have hexp : (∫ y in a..b, (Real.log y - uniformMultiplierLogMean a b) ^ 2) =
      (∫ y in a..b, Real.log y ^ 2) -
        2 * uniformMultiplierLogMean a b * (∫ y in a..b, Real.log y) +
        uniformMultiplierLogMean a b ^ 2 * (b - a) := by
    have hcongr : (∫ y in a..b, (Real.log y - uniformMultiplierLogMean a b) ^ 2) =
        ∫ y in a..b, (Real.log y ^ 2 - 2 * uniformMultiplierLogMean a b * Real.log y +
          uniformMultiplierLogMean a b ^ 2) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      ring
    rw [hcongr, intervalIntegral.integral_add (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)]
  rw [hexp, integral_log_sq_interval ha hab.le, integral_log_interval ha hab.le,
    uniformMultiplierLogMean_def, uniformMultiplierLogVar_def]
  field_simp [hba]
  ring

/-- Strict positivity $\sigma^2 > 0$ of the uniform-multiplier log-variance for $0 < a < b$. -/
theorem uniformMultiplierLogVar_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < uniformMultiplierLogVar a b := by
  let t : ℝ := Real.sqrt (b / a)
  have ht : 1 < t := by
    dsimp [t]
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
    exact (one_lt_div ha).mpr hab
  let g : ℝ → ℝ := fun s ↦ s - s⁻¹ - 2 * Real.log s
  have hg_mono : StrictMonoOn g (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
      exact ((continuousAt_id.sub (continuousAt_id.inv₀ hs0)).sub
        ((Real.continuousAt_log hs0).const_mul 2)).continuousWithinAt
    · rw [interior_Ici] at hs
      have hs0 : s ≠ 0 := (zero_lt_one.trans hs).ne'
      have hd : HasDerivAt g ((1 - s⁻¹) ^ 2) s := by
        refine (((hasDerivAt_id s).sub ((hasDerivAt_id s).inv hs0)).sub
          ((Real.hasDerivAt_log hs0).const_mul 2)).congr_deriv ?_
        dsimp; field_simp [hs0]; ring
      rw [hd.deriv]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt (inv_lt_one_of_one_lt₀ hs)))
  have hg_pos : 0 < g t := by
    have h0 : g 1 = 0 := by simp [g]
    rw [← h0]
    exact hg_mono (by simp) (le_of_lt ht) ht
  have hlog_eq : Real.log b - Real.log a = 2 * Real.log t := by
    rw [← Real.log_div (ha.trans hab).ne' ha.ne', ← Real.sq_sqrt (div_pos (ha.trans hab) ha).le,
      Real.log_pow]
    push_cast; rfl
  have hsub_eq : (b - a) / Real.sqrt (a * b) = t - t⁻¹ := by
    have hba_sq : b / a = t ^ 2 := (Real.sq_sqrt (div_pos (ha.trans hab) ha).le).symm
    have hprod : Real.sqrt (a * b) = a * t := by
      rw [show a * b = a ^ 2 * (b / a) by field_simp [ha.ne'], Real.sqrt_mul (sq_nonneg a),
        Real.sqrt_sq ha.le]
    rw [hprod]
    have hb : b = a * t ^ 2 := by
      have := congrArg (a * ·) hba_sq
      rwa [mul_div_cancel₀ _ ha.ne'] at this
    rw [hb]
    field_simp [ha.ne', (zero_lt_one.trans ht).ne']
  have hlog_nn : 0 ≤ Real.log b - Real.log a :=
    sub_nonneg.mpr (Real.log_le_log ha hab.le)
  have hlt : Real.log b - Real.log a < (b - a) / Real.sqrt (a * b) := by
    dsimp [g] at hg_pos
    linarith [hlog_eq, hsub_eq]
  have hsq : ((Real.log b - Real.log a) / (b - a)) ^ 2 < 1 / (a * b) := by
    have h1 : (Real.log b - Real.log a) ^ 2 < ((b - a) / Real.sqrt (a * b)) ^ 2 :=
      pow_lt_pow_left₀ hlt hlog_nn two_ne_zero
    rw [div_pow, Real.sq_sqrt (mul_pos ha (ha.trans hab)).le] at h1
    rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hab)) (mul_pos ha (ha.trans hab))]
    linarith [(lt_div_iff₀ (mul_pos ha (ha.trans hab))).mp h1]
  rw [uniformMultiplierLogVar_def]
  have hmul : a * b * ((Real.log b - Real.log a) / (b - a)) ^ 2 < 1 := by
    have := mul_lt_mul_of_pos_left hsq (mul_pos ha (ha.trans hab))
    rwa [mul_one_div_cancel (mul_pos ha (ha.trans hab)).ne'] at this
  linarith

/-- Closed-form benchmark log-mean at `(a, b) = (1/2, 3/2)`. -/
theorem uniformMultiplierLogMean_half_three_halves :
    uniformMultiplierLogMean (1 / 2) (3 / 2) = (3 / 2) * Real.log 3 - Real.log 2 - 1 := by
  rw [uniformMultiplierLogMean_def,
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one]
  ring

/-- Closed-form benchmark log-variance at `(a, b) = (1/2, 3/2)`. -/
theorem uniformMultiplierLogVar_half_three_halves :
    uniformMultiplierLogVar (1 / 2) (3 / 2) = 1 - (3 / 4) * Real.log 3 ^ 2 := by
  rw [uniformMultiplierLogVar_def,
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one]
  ring

private lemma log_two_and_three_bounds :
    0.69314 < Real.log 2 ∧ Real.log 2 < 0.69316 ∧
      1.09860 < Real.log 3 ∧ Real.log 3 < 1.09863 := by
  have hb23 := Real.abs_log_sub_add_sum_range_le (x := (1 / 3 : ℝ)) (by norm_num) 11
  have hb89 := Real.abs_log_sub_add_sum_range_le (x := (1 / 9 : ℝ)) (by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hb23 hb89
  norm_num at hb23 hb89
  have hl23 := abs_le.mp hb23
  have hl89 := abs_le.mp hb89
  have h2 : Real.log 2 = -(2 * Real.log (2 / 3)) + Real.log (8 / 9) := by
    have hdiv : Real.log ((2 / 3 : ℝ) ^ (2 : ℕ)) - Real.log (8 / 9) =
        Real.log ((2 / 3 : ℝ) ^ (2 : ℕ) / (8 / 9)) :=
      (Real.log_div (by norm_num) (by norm_num)).symm
    have hval : Real.log ((2 / 3 : ℝ) ^ (2 : ℕ) / (8 / 9)) = -Real.log 2 := by
      rw [← Real.log_inv]; norm_num
    rw [Real.log_pow] at hdiv
    push_cast at hdiv
    linarith
  have h3 : Real.log 3 = -(3 * Real.log (2 / 3)) + Real.log (8 / 9) := by
    have hdiv : Real.log ((2 / 3 : ℝ) ^ (3 : ℕ)) - Real.log (8 / 9) =
        Real.log ((2 / 3 : ℝ) ^ (3 : ℕ) / (8 / 9)) :=
      (Real.log_div (by norm_num) (by norm_num)).symm
    have hval : Real.log ((2 / 3 : ℝ) ^ (3 : ℕ) / (8 / 9)) = -Real.log 3 := by
      rw [← Real.log_inv]; norm_num
    rw [Real.log_pow] at hdiv
    push_cast at hdiv
    linarith
  norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Numerical benchmark bounds $\mu \approx -0.0452$ and $\sigma^2 \approx 0.0948$ at
$(a, b) = (1/2, 3/2)$ (`manuscript.tex`, Section 5, line 517). -/
theorem uniformMultiplier_half_three_halves_bounds :
    (-0.0453 < uniformMultiplierLogMean (1 / 2) (3 / 2) ∧
        uniformMultiplierLogMean (1 / 2) (3 / 2) < -0.0451) ∧
      (0.0947 < uniformMultiplierLogVar (1 / 2) (3 / 2) ∧
        uniformMultiplierLogVar (1 / 2) (3 / 2) < 0.0949) := by
  obtain ⟨hl2_lo, hl2_hi, hl3_lo, hl3_hi⟩ := log_two_and_three_bounds
  rw [uniformMultiplierLogMean_half_three_halves, uniformMultiplierLogVar_half_three_halves]
  norm_num at hl2_lo hl2_hi hl3_lo hl3_hi ⊢
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩⟩
  · nlinarith
  · nlinarith

/-! ### Example 2: Power-law (Pareto) multiplier on `[m0, ∞)` -/

/-- Probability density function $p_{\mathrm{PL}}(y) = \frac{\nu - 1}{m_0}(y / m_0)^{-\nu}$
for $y \ge m_0$ (`manuscript.tex`, Section 5, line 529), extended by `0` for $y < m_0$. -/
def paretoMultiplierPDF (nu m0 y : ℝ) : ℝ :=
  if m0 ≤ y then ((nu - 1) / m0) * (y / m0) ^ (-nu) else 0

/-- Defining formula for `paretoMultiplierPDF`. -/
theorem paretoMultiplierPDF_def (nu m0 y : ℝ) :
    paretoMultiplierPDF nu m0 y =
      if m0 ≤ y then ((nu - 1) / m0) * (y / m0) ^ (-nu) else 0 := by
  simp [paretoMultiplierPDF]

/-- Evaluation of `paretoMultiplierPDF` for `m0 ≤ y`. -/
@[simp, grind =]
theorem paretoMultiplierPDF_of_ge (nu m0 : ℝ) {y : ℝ} (hy : m0 ≤ y) :
    paretoMultiplierPDF nu m0 y = ((nu - 1) / m0) * (y / m0) ^ (-nu) := by
  simp [paretoMultiplierPDF_def, hy]

/-- Vanishing of `paretoMultiplierPDF` for `y < m0`. -/
@[simp, grind =]
theorem paretoMultiplierPDF_of_lt (nu m0 : ℝ) {y : ℝ} (hy : y < m0) :
    paretoMultiplierPDF nu m0 y = 0 := by
  simp [paretoMultiplierPDF_def, not_le.mpr hy]

/-- Exact logarithmic mean $\mu = E[\ln M_i] = \frac{1}{\nu - 1} + \ln m_0$ for a power-law
multiplier (`manuscript.tex`, Section 5, line 524). -/
def paretoMultiplierLogMean (nu m0 : ℝ) : ℝ :=
  1 / (nu - 1) + Real.log m0

/-- Defining formula for `paretoMultiplierLogMean`. -/
theorem paretoMultiplierLogMean_def (nu m0 : ℝ) :
    paretoMultiplierLogMean nu m0 = 1 / (nu - 1) + Real.log m0 := by
  simp [paretoMultiplierLogMean]

/-- Exact logarithmic variance $\sigma^2 = V[\ln M_i] = \frac{1}{(\nu - 1)^2}$ for a power-law
multiplier (`manuscript.tex`, Section 5, line 525). -/
def paretoMultiplierLogVar (nu : ℝ) : ℝ :=
  1 / (nu - 1) ^ 2

/-- Defining formula for `paretoMultiplierLogVar`. -/
theorem paretoMultiplierLogVar_def (nu : ℝ) :
    paretoMultiplierLogVar nu = 1 / (nu - 1) ^ 2 := by
  simp [paretoMultiplierLogVar]

/-- Unit normalization $\int_{m_0}^\infty p_{\mathrm{PL}}(y)\,\mathrm{d}y = 1$ for
$\nu > 1$ and $m_0 > 0$. -/
theorem integral_Ioi_paretoMultiplierPDF {nu m0 : ℝ} (hnu : 1 < nu) (hm0 : 0 < m0) :
    (∫ y in Set.Ioi m0, paretoMultiplierPDF nu m0 y) = 1 := by
  have hα : 0 < nu - 1 := sub_pos.mpr hnu
  have hcongr : Set.EqOn (paretoMultiplierPDF nu m0)
      (fun y : ℝ ↦ ((nu - 1) / m0 ^ (1 - nu)) * y ^ (-nu)) (Set.Ioi m0) := by
    intro y hy
    have hy0 : 0 < y := hm0.trans hy
    rw [paretoMultiplierPDF_of_ge nu m0 hy.le, Real.div_rpow hy0.le hm0.le,
      show 1 - nu = 1 + (-nu) by ring, Real.rpow_add hm0, Real.rpow_one]
    field_simp [hm0.ne', (Real.rpow_pos_of_pos hm0 _).ne']
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hm0,
    show -nu + 1 = 1 - nu by ring]
  field_simp [hα.ne', (sub_ne_zero.mpr hnu.ne), (Real.rpow_pos_of_pos hm0 _).ne']
  ring

private lemma tendsto_rpow_neg_mul_log_pow_atTop {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Tendsto (fun y : ℝ ↦ y ^ (-α) * Real.log y ^ k) atTop (𝓝 0) := by
  induction k with
  | zero =>
    simpa using tendsto_rpow_neg_atTop hα
  | succ m _ =>
    let k : ℕ := m + 1
    let β : ℝ := α / (2 * (k : ℝ))
    have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hβ : 0 < β := div_pos hα (mul_pos two_pos hk)
    refine squeeze_zero_norm' ?_
      (by simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (half_pos hα)).const_mul ((1 / β) ^ k))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hy0 : 0 < y := zero_lt_one.trans_le hy
    have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
    have hlog_le : Real.log y ≤ (1 / β) * y ^ β := by
      have h1 : Real.log (y ^ β) ≤ y ^ β - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy0 β)
      rw [Real.log_rpow hy0] at h1
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hβ]
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hy0 _).le
      (pow_nonneg hlog_nn k))]
    calc
      y ^ (-α) * Real.log y ^ k
        ≤ y ^ (-α) * ((1 / β) * y ^ β) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le k)
            (Real.rpow_pos_of_pos hy0 _).le
      _ = (1 / β) ^ k * y ^ (-(α / 2)) := by
          rw [mul_pow, ← Real.rpow_mul_natCast hy0.le]
          have hexp : -α + β * (k : ℝ) = -(α / 2) := by
            dsimp [β]; field_simp [hk.ne']; ring
          rw [mul_left_comm, ← Real.rpow_add hy0, hexp]

private lemma integrableOn_rpow_neg_mul_log_pow {α : ℝ} (hα : 0 < α) {m0 : ℝ} (hm0 : 0 < m0)
    (k : ℕ) :
    IntegrableOn (fun y : ℝ ↦ y ^ (-α - 1) * Real.log y ^ k) (Set.Ioi m0) := by
  have hint : IntegrableOn (fun y : ℝ ↦ y ^ (-α / 2 - 1)) (Set.Ioi m0) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hm0
  have hlim : Tendsto (fun y : ℝ ↦ y ^ (-α / 2) * Real.log y ^ k) atTop (𝓝 0) := by
    simpa [neg_div] using tendsto_rpow_neg_mul_log_pow_atTop (half_pos hα) k
  obtain ⟨M, hM⟩ := Eventually.exists_forall_of_atTop
    (Metric.tendsto_nhds.mp hlim 1 zero_lt_one)
  let M' : ℝ := max m0 M
  let L : ℝ := max |Real.log m0| |Real.log M'|
  let C : ℝ := max 1 (L ^ k * m0 ^ (-α / 2))
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ y ^ (-α - 1) * Real.log y ^ k)
      (volume.restrict (Set.Ioi m0)) := by
    have h1 : ContinuousOn (fun y : ℝ ↦ y ^ (-α - 1)) (Set.Ioi m0) := fun y hy ↦
      (Real.continuousAt_rpow_const y (-α - 1) (Or.inl (hm0.trans hy).ne')).continuousWithinAt
    have h2 : ContinuousOn (fun y : ℝ ↦ Real.log y ^ k) (Set.Ioi m0) :=
      (Real.continuousOn_log.mono fun y (hy : y ∈ Set.Ioi m0) ↦ (hm0.trans hy).ne').pow k
    exact (h1.mul h2).aestronglyMeasurable measurableSet_Ioi
  refine (hint.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : m0 < y)
  have hy0 : 0 < y := hm0.trans hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy0 _),
    show -α - 1 = (-α / 2 - 1) + (-α / 2) by ring, Real.rpow_add hy0]
  have hbound : |Real.log y ^ k| * y ^ (-α / 2) ≤ C := by
    rcases le_total M' y with hMy | hyM
    · have h1 := hM y ((le_max_right m0 M).trans hMy)
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy0 _),
        mul_comm] at h1
      exact h1.le.trans (le_max_left 1 _)
    · have hlog_le : |Real.log y| ≤ L := by
        rw [abs_le]
        constructor
        · linarith [Real.log_le_log hm0 hy.le, neg_abs_le (Real.log m0),
            le_max_left |Real.log m0| |Real.log M'|]
        · linarith [Real.log_le_log hy0 hyM, le_abs_self (Real.log M'),
            le_max_right |Real.log m0| |Real.log M'|]
      have hpow_le : |Real.log y ^ k| ≤ L ^ k := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hlog_le k
      have hrpow_le : y ^ (-α / 2) ≤ m0 ^ (-α / 2) :=
        Real.rpow_le_rpow_of_nonpos hm0 hy.le (by linarith)
      exact (mul_le_mul hpow_le hrpow_le (Real.rpow_pos_of_pos hy0 _).le
        (pow_nonneg (by positivity) k)).trans (le_max_right 1 _)
  calc
    y ^ (-α / 2 - 1) * y ^ (-α / 2) * |Real.log y ^ k|
      = (|Real.log y ^ k| * y ^ (-α / 2)) * y ^ (-α / 2 - 1) := by ring
    _ ≤ C * y ^ (-α / 2 - 1) :=
      mul_le_mul_of_nonneg_right hbound (Real.rpow_pos_of_pos hy0 _).le

private lemma hasDerivAt_pareto_rpow_neg {α m0 y : ℝ} (hm0 : 0 < m0) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ -(t / m0) ^ (-α)) ((α / m0) * (y / m0) ^ (-α - 1)) y := by
  have harg : HasDerivAt (fun t : ℝ ↦ t / m0) m0⁻¹ y := by
    simpa using (hasDerivAt_id y).div_const m0
  have hrpow := ((Real.hasDerivAt_rpow_const (p := -α)
    (Or.inl (div_pos hy hm0).ne')).comp y harg).neg
  refine hrpow.congr_deriv ?_
  ring

/-- Exact logarithmic mean integral $\int_{m_0}^\infty p_{\mathrm{PL}}(y)\ln y\,\mathrm{d}y =
\frac{1}{\nu - 1} + \ln m_0$ for $\nu > 1$ and $m_0 > 0$ (`manuscript.tex`, line 524). -/
theorem integral_Ioi_paretoMultiplier_log {nu m0 : ℝ} (hnu : 1 < nu) (hm0 : 0 < m0) :
    (∫ y in Set.Ioi m0, paretoMultiplierPDF nu m0 y * Real.log y) =
      paretoMultiplierLogMean nu m0 := by
  let α : ℝ := nu - 1
  have hα : 0 < α := sub_pos.mpr hnu
  let F : ℝ → ℝ := fun y ↦ -(y / m0) ^ (-α) * (Real.log y + 1 / α)
  have hderiv : ∀ y ∈ Set.Ici m0, HasDerivAt F (paretoMultiplierPDF nu m0 y * Real.log y) y := by
    intro y hy
    have hy0 : 0 < y := hm0.trans_le hy
    have hd := (hasDerivAt_pareto_rpow_neg (α := α) hm0 hy0).mul
      ((Real.hasDerivAt_log hy0.ne').add_const (1 / α))
    refine hd.congr_deriv ?_
    rw [paretoMultiplierPDF_of_ge nu m0 hy]
    have hpow : (y / m0) ^ (-α) = (y / m0) * (y / m0) ^ (-α - 1) := by
      conv_lhs => rw [show -α = 1 + (-α - 1) by ring, Real.rpow_add (div_pos hy0 hm0),
        Real.rpow_one]
    dsimp [α] at hpow ⊢
    rw [hpow, show -nu = -(nu - 1) - 1 by ring]
    field_simp [hα.ne', hm0.ne', hy0.ne']
    ring
  have hint : IntegrableOn (fun y : ℝ ↦ paretoMultiplierPDF nu m0 y * Real.log y) (Set.Ioi m0) := by
    have hbase := (integrableOn_rpow_neg_mul_log_pow hα hm0 1).const_mul (α * m0 ^ α)
    refine IntegrableOn.congr_fun hbase (fun y hy ↦ ?_) measurableSet_Ioi
    have hy0 : 0 < y := hm0.trans hy
    rw [paretoMultiplierPDF_of_ge nu m0 hy.le, Real.div_rpow hy0.le hm0.le, pow_one,
      show -nu = -α - 1 by dsimp [α]; ring,
      show -α - 1 = -1 + (-α) by ring, Real.rpow_add hm0, Real.rpow_neg_one, Real.rpow_neg hm0.le]
    dsimp [α]
    field_simp [hm0.ne', (Real.rpow_pos_of_pos hm0 (nu - 1)).ne']
  have htop : Tendsto F atTop (𝓝 0) := by
    have heq : ∀ᶠ y in atTop, F y =
        -(m0 ^ α) * (y ^ (-α) * Real.log y) - (m0 ^ α / α) * y ^ (-α) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      dsimp [F]
      rw [Real.div_rpow hy.le hm0.le, Real.rpow_neg hm0.le]
      field_simp [(Real.rpow_pos_of_pos hm0 α).ne', hα.ne']
      ring
    rw [tendsto_congr' heq]
    simpa using ((tendsto_rpow_neg_mul_log_pow_atTop hα 1).const_mul (-(m0 ^ α))).sub
      ((tendsto_rpow_neg_atTop hα).const_mul (m0 ^ α / α))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop,
    paretoMultiplierLogMean_def]
  dsimp [F, α]
  rw [div_self hm0.ne', Real.one_rpow]
  ring

/-- Exact logarithmic variance integral
$\int_{m_0}^\infty p_{\mathrm{PL}}(y)(\ln y - \mu)^2\,\mathrm{d}y = \frac{1}{(\nu - 1)^2}$ for
$\nu > 1$ and $m_0 > 0$ (`manuscript.tex`, line 525). -/
theorem integral_Ioi_paretoMultiplier_log_sq {nu m0 : ℝ} (hnu : 1 < nu) (hm0 : 0 < m0) :
    (∫ y in Set.Ioi m0,
        paretoMultiplierPDF nu m0 y * (Real.log y - paretoMultiplierLogMean nu m0) ^ 2) =
      paretoMultiplierLogVar nu := by
  let α : ℝ := nu - 1
  have hα : 0 < α := sub_pos.mpr hnu
  let G : ℝ → ℝ := fun y ↦ -(y / m0) ^ (-α) * (Real.log (y / m0) ^ 2 + 1 / α ^ 2)
  have hderiv : ∀ y ∈ Set.Ici m0,
      HasDerivAt G
        (paretoMultiplierPDF nu m0 y * (Real.log y - paretoMultiplierLogMean nu m0) ^ 2) y := by
    intro y hy
    have hy0 : 0 < y := hm0.trans_le hy
    have hlog_div : HasDerivAt (fun t : ℝ ↦ Real.log (t / m0)) y⁻¹ y := by
      have h1 := ((hasDerivAt_id y).div_const m0).log (div_pos hy0 hm0).ne'
      refine h1.congr_deriv ?_
      dsimp; field_simp [hm0.ne', hy0.ne']
    have hd := (hasDerivAt_pareto_rpow_neg (α := α) hm0 hy0).mul
      ((hlog_div.pow 2).add_const (1 / α ^ 2))
    refine hd.congr_deriv ?_
    rw [paretoMultiplierPDF_of_ge nu m0 hy, paretoMultiplierLogMean_def]
    have hpow : (y / m0) ^ (-α) = (y / m0) * (y / m0) ^ (-α - 1) := by
      conv_lhs => rw [show -α = 1 + (-α - 1) by ring, Real.rpow_add (div_pos hy0 hm0),
        Real.rpow_one]
    dsimp [α] at hpow ⊢
    rw [hpow, show -nu = -(nu - 1) - 1 by ring, Real.log_div hy0.ne' hm0.ne']
    simp only [pow_one]
    field_simp [hα.ne', hm0.ne', hy0.ne']
    ring
  have hint : IntegrableOn
      (fun y : ℝ ↦ paretoMultiplierPDF nu m0 y * (Real.log y - paretoMultiplierLogMean nu m0) ^ 2)
      (Set.Ioi m0) := by
    let μ : ℝ := paretoMultiplierLogMean nu m0
    have hi2 := (integrableOn_rpow_neg_mul_log_pow hα hm0 2).const_mul (α * m0 ^ α)
    have hi1 := (integrableOn_rpow_neg_mul_log_pow hα hm0 1).const_mul (2 * μ * (α * m0 ^ α))
    have hi0 := (integrableOn_rpow_neg_mul_log_pow hα hm0 0).const_mul (μ ^ 2 * (α * m0 ^ α))
    refine IntegrableOn.congr_fun ((hi2.sub hi1).add hi0) (fun y hy ↦ ?_) measurableSet_Ioi
    have hy0 : 0 < y := hm0.trans hy
    dsimp only [Pi.add_apply, Pi.sub_apply, μ]
    rw [paretoMultiplierPDF_of_ge nu m0 hy.le, Real.div_rpow hy0.le hm0.le, pow_zero, pow_one,
      show -nu = -α - 1 by dsimp [α]; ring,
      show -α - 1 = -1 + (-α) by ring, Real.rpow_add hm0, Real.rpow_neg_one, Real.rpow_neg hm0.le]
    dsimp [α]
    field_simp [hm0.ne', (Real.rpow_pos_of_pos hm0 (nu - 1)).ne']
    ring
  have htop : Tendsto G atTop (𝓝 0) := by
    have heq : ∀ᶠ y in atTop, G y =
        -(m0 ^ α) * (y ^ (-α) * Real.log y ^ 2) +
          (2 * m0 ^ α * Real.log m0) * (y ^ (-α) * Real.log y) -
          (m0 ^ α * (Real.log m0 ^ 2 + 1 / α ^ 2)) * y ^ (-α) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      dsimp [G]
      rw [Real.div_rpow hy.le hm0.le, Real.rpow_neg hm0.le, Real.log_div hy.ne' hm0.ne']
      field_simp [(Real.rpow_pos_of_pos hm0 α).ne', hα.ne']
      ring
    rw [tendsto_congr' heq]
    have hlim := (((tendsto_rpow_neg_mul_log_pow_atTop hα 2).const_mul (-(m0 ^ α))).add
      ((tendsto_rpow_neg_mul_log_pow_atTop hα 1).const_mul (2 * m0 ^ α * Real.log m0))).sub
      ((tendsto_rpow_neg_atTop hα).const_mul (m0 ^ α * (Real.log m0 ^ 2 + 1 / α ^ 2)))
    simpa [one_div] using hlim
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop,
    paretoMultiplierLogVar_def]
  dsimp [G, α]
  rw [div_self hm0.ne', Real.one_rpow, Real.log_one]
  ring

/-- Benchmark log-mean $\mu = 1/2$ at $(\nu, m_0) = (3, 1)$ (`manuscript.tex`, line 531). -/
theorem paretoMultiplierLogMean_three_one :
    paretoMultiplierLogMean 3 1 = 1 / 2 := by
  rw [paretoMultiplierLogMean_def, Real.log_one]
  norm_num

/-- Benchmark log-variance $\sigma^2 = 1/4$ at $(\nu, m_0) = (3, 1)$
(`manuscript.tex`, line 531). -/
theorem paretoMultiplierLogVar_three_one :
    paretoMultiplierLogVar 3 = 1 / 4 := by
  rw [paretoMultiplierLogVar_def]
  norm_num

/-! ### Discrete uniform observation time on `{1, ..., N}` -/

/-- Lognormal mixture PDF for discrete uniform observation time
$n \sim \mathrm{Uniform}\{1, \ldots, N\}$ (`manuscript.tex`, Section 5, lines 505–508). -/
def discreteUniformLogNormalPDF (x0 mu sigma : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  if 0 < N then
    (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
      ProbabilityTheory.lognormalPDFReal (Real.log x0 + mu * (n : ℝ))
        (sigma * Real.sqrt (n : ℝ)) x
  else 0

/-- Defining formula for `discreteUniformLogNormalPDF`. -/
theorem discreteUniformLogNormalPDF_def (x0 mu sigma : ℝ) (N : ℕ) (x : ℝ) :
    discreteUniformLogNormalPDF x0 mu sigma N x =
      if 0 < N then
        (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
          ProbabilityTheory.lognormalPDFReal (Real.log x0 + mu * (n : ℝ))
            (sigma * Real.sqrt (n : ℝ)) x
      else 0 := by
  simp [discreteUniformLogNormalPDF]

/-- Evaluation of `discreteUniformLogNormalPDF` for `0 < N`. -/
@[simp, grind =]
theorem discreteUniformLogNormalPDF_of_pos (x0 mu sigma : ℝ) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    discreteUniformLogNormalPDF x0 mu sigma N x =
      (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
        ProbabilityTheory.lognormalPDFReal (Real.log x0 + mu * (n : ℝ))
          (sigma * Real.sqrt (n : ℝ)) x := by
  simp [discreteUniformLogNormalPDF_def, hN]

/-- Lognormal mixture CCDF for discrete uniform observation time
$n \sim \mathrm{Uniform}\{1, \ldots, N\}$ (`manuscript.tex`, Section 5, line 508). -/
def discreteUniformLogNormalCCDF (x0 mu sigma : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  if 0 < N then
    (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
      ProbabilityTheory.lognormalCCDFReal (Real.log x0 + mu * (n : ℝ))
        (sigma * Real.sqrt (n : ℝ)) x
  else 1

/-- Defining formula for `discreteUniformLogNormalCCDF`. -/
theorem discreteUniformLogNormalCCDF_def (x0 mu sigma : ℝ) (N : ℕ) (x : ℝ) :
    discreteUniformLogNormalCCDF x0 mu sigma N x =
      if 0 < N then
        (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
          ProbabilityTheory.lognormalCCDFReal (Real.log x0 + mu * (n : ℝ))
            (sigma * Real.sqrt (n : ℝ)) x
      else 1 := by
  simp [discreteUniformLogNormalCCDF]

/-- Evaluation of `discreteUniformLogNormalCCDF` for `0 < N`. -/
@[simp, grind =]
theorem discreteUniformLogNormalCCDF_of_pos (x0 mu sigma : ℝ) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    discreteUniformLogNormalCCDF x0 mu sigma N x =
      (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
        ProbabilityTheory.lognormalCCDFReal (Real.log x0 + mu * (n : ℝ))
          (sigma * Real.sqrt (n : ℝ)) x := by
  simp [discreteUniformLogNormalCCDF_def, hN]

/-- Evaluation of `discreteUniformLogNormalCCDF` for `x ≤ 0` and `0 < N`. -/
theorem discreteUniformLogNormalCCDF_of_nonpos (x0 mu sigma : ℝ) {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : x ≤ 0) :
    discreteUniformLogNormalCCDF x0 mu sigma N x = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [discreteUniformLogNormalCCDF_of_pos, hN, hx, hN0]

private lemma integrableOn_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {A : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert.mpr (Or.inl rfl))).add
      (ih fun j hj ↦ hf j (Finset.mem_insert.mpr (Or.inr hj)))

private lemma setIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {A : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    (∫ x in A, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in A, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa : IntegrableOn (f a) A := hf a (Finset.mem_insert.mpr (Or.inl rfl))
    have hft : IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) A :=
      integrableOn_finset_sum t fun j hj ↦ hf j (Finset.mem_insert.mpr (Or.inr hj))
    have hadd : (∫ x in A, f a x + ∑ i ∈ t, f i x) =
        (∫ x in A, f a x) + ∫ x in A, ∑ i ∈ t, f i x :=
      MeasureTheory.integral_add hfa hft
    simpa [Pi.add_apply] using hadd.trans
      (congrArg ((∫ x in A, f a x) + ·)
        (ih fun j hj ↦ hf j (Finset.mem_insert.mpr (Or.inr hj))))

/-- Unit normalization $\int_0^\infty f_{\mathrm{disc}}(x)\,\mathrm{d}x = 1$ for $\sigma > 0$
and $N \ge 1$. -/
theorem integral_Ioi_zero_discreteUniformLogNormalPDF (x0 mu : ℝ) {sigma : ℝ} (hσ : 0 < sigma)
    {N : ℕ} (hN : 0 < N) :
    (∫ x in Set.Ioi 0, discreteUniformLogNormalPDF x0 mu sigma N x) = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [discreteUniformLogNormalPDF_of_pos x0 mu sigma hN]
  rw [MeasureTheory.integral_const_mul,
    setIntegral_finset_sum (Finset.Icc 1 N) fun n hn ↦ ?_]
  · have hsum : ∑ n ∈ Finset.Icc 1 N,
        (∫ x in Set.Ioi 0,
          ProbabilityTheory.lognormalPDFReal (Real.log x0 + mu * (n : ℝ))
            (sigma * Real.sqrt (n : ℝ)) x) = (N : ℝ) := by
      have hterm : ∀ n ∈ Finset.Icc 1 N,
          (∫ x in Set.Ioi 0,
            ProbabilityTheory.lognormalPDFReal (Real.log x0 + mu * (n : ℝ))
              (sigma * Real.sqrt (n : ℝ)) x) = 1 := by
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hσn : 0 < sigma * Real.sqrt (n : ℝ) :=
          mul_pos hσ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
        exact ProbabilityTheory.integral_Ioi_zero_lognormalPDFReal _ hσn
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
      simp [show N + 1 - 1 = N by omega]
    rw [hsum, one_div_mul_cancel hN0]
  · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hσn : 0 < sigma * Real.sqrt (n : ℝ) :=
      mul_pos hσ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    exact ProbabilityTheory.integrableOn_lognormalPDFReal_Ioi_zero _ hσn

/-- Tail integral relation $\int_x^\infty f_{\mathrm{disc}}(y)\,\mathrm{d}y =
F_{\mathrm{disc}}(x)$ for $\sigma > 0$, $x > 0$, and $N \ge 1$. -/
theorem integral_Ioi_discreteUniformLogNormalPDF_eq_CCDF (x0 mu : ℝ) {sigma x : ℝ} (hσ : 0 < sigma)
    (hx : 0 < x) {N : ℕ} (hN : 0 < N) :
    (∫ y in Set.Ioi x, discreteUniformLogNormalPDF x0 mu sigma N y) =
      discreteUniformLogNormalCCDF x0 mu sigma N x := by
  simp_rw [discreteUniformLogNormalPDF_of_pos x0 mu sigma hN]
  rw [MeasureTheory.integral_const_mul,
    setIntegral_finset_sum (Finset.Icc 1 N) fun n hn ↦ ?_,
    discreteUniformLogNormalCCDF_of_pos x0 mu sigma hN]
  · congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hσn : 0 < sigma * Real.sqrt (n : ℝ) :=
      mul_pos hσ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    exact ProbabilityTheory.integral_Ioi_lognormalPDFReal_eq_lognormalCCDFReal _ hσn hx
  · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hσn : 0 < sigma * Real.sqrt (n : ℝ) :=
      mul_pos hσ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    exact (ProbabilityTheory.integrableOn_lognormalPDFReal_Ioi_zero _ hσn).mono_set
      (Set.Ioi_subset_Ioi hx.le)

private lemma pow_mul_lognormalPDFReal_eq_on_Ioi (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    Set.EqOn (fun x : ℝ ↦ x ^ k * ProbabilityTheory.lognormalPDFReal μ σ x)
      (fun x : ℝ ↦ Real.exp ((k : ℝ) * μ + (k : ℝ) ^ 2 * σ ^ 2 / 2) *
        ProbabilityTheory.lognormalPDFReal (μ + (k : ℝ) * σ ^ 2) σ x) (Set.Ioi 0) := by
  intro x (hx : 0 < x)
  dsimp only
  rw [ProbabilityTheory.lognormalPDFReal_of_pos μ σ hx,
    ProbabilityTheory.lognormalPDFReal_of_pos (μ + (k : ℝ) * σ ^ 2) σ hx,
    ← Real.rpow_natCast x k, Real.rpow_def_of_pos hx]
  have hsq : Real.log x * (k : ℝ) + -((Real.log x - μ) ^ 2 / (2 * σ ^ 2)) =
      ((k : ℝ) * μ + (k : ℝ) ^ 2 * σ ^ 2 / 2) +
        -((Real.log x - (μ + (k : ℝ) * σ ^ 2)) ^ 2 / (2 * σ ^ 2)) := by
    field_simp [hσ.ne']
    ring
  calc
    Real.exp (Real.log x * (k : ℝ)) *
        ((Real.sqrt (2 * Real.pi) * σ * x)⁻¹ * Real.exp (-((Real.log x - μ) ^ 2 / (2 * σ ^ 2))))
      = (Real.sqrt (2 * Real.pi) * σ * x)⁻¹ *
          Real.exp (Real.log x * (k : ℝ) + -((Real.log x - μ) ^ 2 / (2 * σ ^ 2))) := by
        rw [Real.exp_add]; ring
    _ = (Real.sqrt (2 * Real.pi) * σ * x)⁻¹ *
          Real.exp (((k : ℝ) * μ + (k : ℝ) ^ 2 * σ ^ 2 / 2) +
            -((Real.log x - (μ + (k : ℝ) * σ ^ 2)) ^ 2 / (2 * σ ^ 2))) := by
        rw [hsq]
    _ = Real.exp ((k : ℝ) * μ + (k : ℝ) ^ 2 * σ ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi) * σ * x)⁻¹ *
            Real.exp (-((Real.log x - (μ + (k : ℝ) * σ ^ 2)) ^ 2 / (2 * σ ^ 2)))) := by
        rw [Real.exp_add]; ring

private lemma integrableOn_pow_mul_lognormalPDFReal_Ioi_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * ProbabilityTheory.lognormalPDFReal μ σ x) (Set.Ioi 0) :=
  IntegrableOn.congr_fun
    ((ProbabilityTheory.integrableOn_lognormalPDFReal_Ioi_zero (μ + (k : ℝ) * σ ^ 2) hσ).const_mul
      (Real.exp ((k : ℝ) * μ + (k : ℝ) ^ 2 * σ ^ 2 / 2)))
    (pow_mul_lognormalPDFReal_eq_on_Ioi μ hσ k).symm measurableSet_Ioi

/-- Exact $k$-th moment $\int_0^\infty x^k f_{\mathrm{disc}}(x)\,\mathrm{d}x =
\frac{x_0^k}{N} \sum_{n=1}^N \exp\!\left((k\mu + \tfrac{1}{2}k^2\sigma^2)n\right)$ for
$x_0 > 0$, $\sigma > 0$, and $N \ge 1$. -/
theorem integral_Ioi_zero_pow_mul_discreteUniformLogNormalPDF {x0 : ℝ} (hx0 : 0 < x0) (mu : ℝ)
    {sigma : ℝ} (hσ : 0 < sigma) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (∫ x in Set.Ioi 0, x ^ k * discreteUniformLogNormalPDF x0 mu sigma N x) =
      (x0 ^ k / (N : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N,
          Real.exp (((k : ℝ) * mu + (k : ℝ) ^ 2 * sigma ^ 2 / 2) * (n : ℝ)) := by
  have hcongr : (∫ x in Set.Ioi 0, x ^ k * discreteUniformLogNormalPDF x0 mu sigma N x) =
      (1 / (N : ℝ)) * ∫ x in Set.Ioi 0, ∑ n ∈ Finset.Icc 1 N,
        x ^ k * ProbabilityTheory.lognormalPDFReal (Real.log x0 + mu * (n : ℝ))
          (sigma * Real.sqrt (n : ℝ)) x := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [discreteUniformLogNormalPDF_of_pos x0 mu sigma hN]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcongr, setIntegral_finset_sum (Finset.Icc 1 N) fun n hn ↦ ?_]
  · have hterm : ∀ n ∈ Finset.Icc 1 N,
        (∫ x in Set.Ioi 0,
          x ^ k * ProbabilityTheory.lognormalPDFReal (Real.log x0 + mu * (n : ℝ))
            (sigma * Real.sqrt (n : ℝ)) x) =
          x0 ^ k * Real.exp (((k : ℝ) * mu + (k : ℝ) ^ 2 * sigma ^ 2 / 2) * (n : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hσn : 0 < sigma * Real.sqrt (n : ℝ) := mul_pos hσ (Real.sqrt_pos.mpr hn_pos)
      rw [ProbabilityTheory.integral_Ioi_zero_pow_mul_lognormalPDFReal _ hσn k]
      have hsq : (sigma * Real.sqrt (n : ℝ)) ^ 2 = sigma ^ 2 * (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]
      rw [hsq, show (k : ℝ) * (Real.log x0 + mu * (n : ℝ)) +
            (k : ℝ) ^ 2 * (sigma ^ 2 * (n : ℝ)) / 2 =
          Real.log x0 * (k : ℝ) + ((k : ℝ) * mu + (k : ℝ) ^ 2 * sigma ^ 2 / 2) * (n : ℝ) by ring,
        Real.exp_add, ← Real.rpow_def_of_pos hx0, Real.rpow_natCast]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    ring
  · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hσn : 0 < sigma * Real.sqrt (n : ℝ) :=
      mul_pos hσ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    exact integrableOn_pow_mul_lognormalPDFReal_Ioi_zero _ hσn k

end Papers.arxiv_2403_12091
