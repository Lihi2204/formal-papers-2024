module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Kager, Ronald Meester, "On the
   relation between likelihood ratios and p-values for testing success probabilities of
   Bernoulli trials", arXiv:2408.12905, https://arxiv.org/abs/2408.12905. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Uniform Versus Fair Success Probability: Likelihood Ratios and p-Values

Sections 2.1 and 3.1 of Wouter Kager and Ronald Meester (`arXiv:2408.12905v2`), comparing
$H_1 : \theta \sim \mathrm{Unif}(0, 1)$ against $H_2 : \theta = 1/2$ across $n$ Bernoulli trials
with $k$ successes and score $u = (n - 2k)/\sqrt{n}$.

## Main declarations

* `bernoulliLikelihood`, `uniformFairLR`, `uniformFairLR_eq_sequence_ratio`,
  `inv_two_sqrt_div_gaussianPDFReal_eq`, `fairStdDevScore`, `binaryEntropyExcess`,
  `twoSidedNormalPValue`, `millsLower`, `millsUpper`, `millsContCorr`: canonical definitions and
  basic APIs.
* `div_one_add_le_log_one_add`, `log_one_add_le`,
  `sqrt_le_factorial_stirling_ratio_and_le_sqrt_add`, `hasSum_binaryEntropyExcess`,
  `sq_add_pow_four_div_six_le_binaryEntropyExcess`, `binaryEntropyExcess_le_log_two_bound`,
  `binaryEntropyExcess_le_two_ninths_bound`: log, Stirling, and binary-entropy bounds.
* `choose_mul_integral_pow_mul_one_sub_pow`, `uniformFairLR_eq_factorial_ratio`,
  `uniformFairLR_pos`, `uniformFairLR_log_bounds_exact`, `uniformFairLR_log_bounds_repaired`,
  `uniformFairLR_log_upper_bound`, `uniformFairLR_log_bounds_of_abs_eq`,
  `uniformFairLR_literal_lower_bound_counterexample`, `uniformFairLR_witness_100_40`,
  `tendsto_uniformFairLR_div_approx`: factorial form, log-LR bounds, counterexample, and limit.
* `millsLower_lt_integral_exp_neg_sq_div_two`, `integral_exp_neg_sq_div_two_lt_millsUpper`,
  `tendsto_twoSidedNormalPValue_div_approx`,
  `twoSidedNormalPValue_approx_relError_lt_nineteen_percent`,
  `twoSidedNormalPValue_approx_relError_lt_ten_percent`, `log_sub_log_log_lt_lambertW`,
  `lambertW_lt_log_sub_log_sub_log_log`, `sq_lt_lambertW_two_div_pi_mul_sq_twoSidedNormalPValue`,
  `exp_one_lt_two_div_pi_mul_sq_iff`, `tendsto_uniformFairLR_approx_div_pValue_log_pi`,
  `tendsto_uniformFairLR_approx_div_pValue_simple`, `tendsto_twoSidedNormalPValue_div_contCorr`,
  `tendsto_contCorr_LR_approx_div_pValue`, `tendsto_contCorr_exact_LR_approx_div_pValue`: Mills,
  relative-error, Lambert $W_0$, $p$-value, and continuity-corrected limits.

## Source correspondence

`LRvsPvalR2.tex` (`arXiv:2408.12905v2`):
* `\eqref{LR def}`, `\eqref{pv def}`, `\eqref{ln1}`, `\eqref{Stirling}`: `uniformFairLR`,
  `uniformFairLR_def`, `uniformFairLR_eq_sequence_ratio`, `twoSidedNormalPValue`,
  `twoSidedNormalPValue_eq_two_mul_cdf_neg_abs`, `div_one_add_le_log_one_add`, `log_one_add_le`,
  `sqrt_le_factorial_stirling_ratio_and_le_sqrt_add`.
* `\eqref{f(z) lower}`, `\eqref{f(z) upper}`, `\eqref{LRkn}`: `hasSum_binaryEntropyExcess`,
  `sq_add_pow_four_div_six_le_binaryEntropyExcess`, `binaryEntropyExcess_le_log_two_bound`,
  `binaryEntropyExcess_le_two_ninths_bound`, `choose_mul_integral_pow_mul_one_sub_pow`,
  `uniformFairLR_eq_factorial_ratio`.
* `\label{thm: LR bounds}`, `\eqref{LR approx}`: `inv_two_sqrt_div_gaussianPDFReal_eq`,
  `uniformFairLR_log_bounds_exact`, `uniformFairLR_log_bounds_repaired`,
  `uniformFairLR_log_upper_bound`, `uniformFairLR_log_bounds_of_abs_eq`,
  `uniformFairLR_literal_lower_bound_counterexample`, `tendsto_uniformFairLR_div_approx`.
* Section 3.1 ($h_1, h_2$), `\eqref{pv approx}`, `\eqref{W approx}`, `\eqref{LR(p)}`,
  `\eqref{LR(p) simple}`, Remark 1: `millsLower`, `millsUpper`, `millsContCorr`,
  `millsLower_lt_integral_exp_neg_sq_div_two`, `integral_exp_neg_sq_div_two_lt_millsUpper`,
  `tendsto_twoSidedNormalPValue_div_approx`,
  `twoSidedNormalPValue_approx_relError_lt_nineteen_percent`,
  `twoSidedNormalPValue_approx_relError_lt_ten_percent`, `log_sub_log_log_lt_lambertW`,
  `lambertW_lt_log_sub_log_sub_log_log`, `sq_lt_lambertW_two_div_pi_mul_sq_twoSidedNormalPValue`,
  `exp_one_lt_two_div_pi_mul_sq_iff`, `tendsto_uniformFairLR_approx_div_pValue_log_pi`,
  `tendsto_uniformFairLR_approx_div_pValue_simple`, `tendsto_twoSidedNormalPValue_div_contCorr`,
  `tendsto_contCorr_LR_approx_div_pValue`, `tendsto_contCorr_exact_LR_approx_div_pValue`.

## Formalization Notes

In `arXiv:2408.12905v2`, `\label{thm: LR bounds}` writes $-u^2 \varepsilon^2 / 12$ in place of
$-u^2 z^2 / 12 = -u^4 / (12 n)$ in the middle term: the upper bound holds for all
$|u| \le \varepsilon \sqrt{n}$, the literal lower bound fails when $|u| < \varepsilon \sqrt{n}$
(`uniformFairLR_literal_lower_bound_counterexample`), the proof gives the repaired bound
(`uniformFairLR_log_bounds_repaired`), and the literal double bound holds when
$|u| = \varepsilon \sqrt{n}$ (`uniformFairLR_log_bounds_of_abs_eq`).
-/

public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Nat
namespace Papers.arxiv_2408_12905

/-- Binomial likelihood $\binom{n}{k} \theta^k (1 - \theta)^{n - k}$. -/
def bernoulliLikelihood (n k : ℕ) (θ : ℝ) : ℝ := (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - k)
/-- Definitional unfolding of `Papers.arxiv_2408_12905.bernoulliLikelihood`. -/
theorem bernoulliLikelihood_def (n k : ℕ) (θ : ℝ) :
    bernoulliLikelihood n k θ = (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - k) := by rfl
@[simp, grind =] theorem bernoulliLikelihood_of_gt {n k : ℕ} (h : n < k) (θ : ℝ) :
    bernoulliLikelihood n k θ = 0 := by simp [bernoulliLikelihood_def, Nat.choose_eq_zero_of_lt h]
/-- Nonnegativity of `Papers.arxiv_2408_12905.bernoulliLikelihood` for $\theta \in [0, 1]$. -/
theorem bernoulliLikelihood_nonneg {n k : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 ≤ bernoulliLikelihood n k θ := by
  rw [bernoulliLikelihood_def]; have : 0 ≤ 1 - θ := sub_nonneg.mpr h1; positivity
/-- Positivity of `Papers.arxiv_2408_12905.bernoulliLikelihood` for $k \le n$ and
$\theta \in (0, 1)$. -/
theorem bernoulliLikelihood_pos {n k : ℕ} {θ : ℝ} (hk : k ≤ n) (h0 : 0 < θ) (h1 : θ < 1) :
    0 < bernoulliLikelihood n k θ := by
  rw [bernoulliLikelihood_def]; have : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have : 0 < 1 - θ := sub_pos.mpr h1; positivity

/-- Likelihood ratio comparing $H_1 : \theta \sim \mathrm{Unif}(0, 1)$ to $H_2 : \theta = 1/2$. -/
def uniformFairLR (n k : ℕ) : ℝ :=
  ((n.choose k : ℝ) * ∫ θ in (0 : ℝ)..1, θ ^ k * (1 - θ) ^ (n - k)) /
    ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ n)
/-- Definitional unfolding of `Papers.arxiv_2408_12905.uniformFairLR`. -/
theorem uniformFairLR_def (n k : ℕ) :
    uniformFairLR n k = ((n.choose k : ℝ) * ∫ θ in (0 : ℝ)..1, θ ^ k * (1 - θ) ^ (n - k)) /
      ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ n) := by rfl

/-- Sequence-level representation of `Papers.arxiv_2408_12905.uniformFairLR`, cancelling the
binomial factor $\binom{n}{k}$ when $k \le n$. -/
theorem uniformFairLR_eq_sequence_ratio {n k : ℕ} (hk : k ≤ n) :
    uniformFairLR n k =
      (∫ θ in (0 : ℝ)..1, θ ^ k * (1 - θ) ^ (n - k)) / (1 / 2 : ℝ) ^ n := by
  rw [uniformFairLR_def, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')]

/-- Dividing the uniform density $(2\sqrt{n})^{-1}$ on $(-\sqrt{n}, \sqrt{n})$ by the standard
Gaussian density $\varphi(u)$ yields $\sqrt{\pi / (2n)}\, e^{u^2 / 2}$ (`\eqref{LR approx}`). -/
theorem inv_two_sqrt_div_gaussianPDFReal_eq {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    (2 * Real.sqrt n)⁻¹ / gaussianPDFReal 0 1 u =
      Real.sqrt (Real.pi / (2 * (n : ℝ))) * Real.exp (u ^ 2 / 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hrad : (2 * Real.sqrt n)⁻¹ * Real.sqrt (2 * Real.pi) =
      Real.sqrt (Real.pi / (2 * (n : ℝ))) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hn_pos.ne']
  have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, Real.exp_neg, ← hrad]
  field_simp [(Real.sqrt_pos.mpr hn_pos).ne', h2pi, (Real.exp_pos (u ^ 2 / 2)).ne']

/-- Standardized deviation score $u = (n - 2k) / \sqrt{n}$ under the fair-coin hypothesis. -/
def fairStdDevScore (n k : ℕ) : ℝ := ((n : ℝ) - 2 * k) / Real.sqrt n
/-- Definitional unfolding of `Papers.arxiv_2408_12905.fairStdDevScore`. -/
theorem fairStdDevScore_def (n k : ℕ) :
    fairStdDevScore n k = ((n : ℝ) - 2 * k) / Real.sqrt n := by rfl
@[simp, grind =] theorem fairStdDevScore_zero (k : ℕ) : fairStdDevScore 0 k = 0 := by
  simp [fairStdDevScore_def]
/-- Parametrization $k = \frac{1}{2} n - \frac{1}{2} u \sqrt{n}$ for $1 \le n$. -/
theorem eq_half_sub_half_fairStdDevScore_mul_sqrt {n k : ℕ} (hn : 1 ≤ n) :
    (k : ℝ) = (n : ℝ) / 2 - fairStdDevScore n k * Real.sqrt n / 2 := by
  rw [fairStdDevScore_def, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne']; ring
/-- Parametrization $n - k = \frac{1}{2} n + \frac{1}{2} u \sqrt{n}$ for $1 \le n$ and $k \le n$. -/
theorem sub_eq_half_add_half_fairStdDevScore_mul_sqrt {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ((n - k : ℕ) : ℝ) = (n : ℝ) / 2 + fairStdDevScore n k * Real.sqrt n / 2 := by
  rw [Nat.cast_sub hk]; linarith [eq_half_sub_half_fairStdDevScore_mul_sqrt (k := k) hn]

/-- Binary entropy excess $f(z) = (1 - z) \ln(1 - z) + (1 + z) \ln(1 + z)$ on $(-1, 1)$, extended
by $2 \ln 2$ at $z = \pm 1$. -/
def binaryEntropyExcess (z : ℝ) : ℝ :=
  if z = -1 ∨ z = 1 then 2 * Real.log 2 else (1 - z) * Real.log (1 - z) + (1 + z) * Real.log (1 + z)
/-- Definitional unfolding of `Papers.arxiv_2408_12905.binaryEntropyExcess`. -/
theorem binaryEntropyExcess_def (z : ℝ) :
    binaryEntropyExcess z = if z = -1 ∨ z = 1 then 2 * Real.log 2
      else (1 - z) * Real.log (1 - z) + (1 + z) * Real.log (1 + z) := by rfl
@[simp, grind =] theorem binaryEntropyExcess_zero : binaryEntropyExcess 0 = 0 := by
  simp [binaryEntropyExcess_def]
@[simp, grind =] theorem binaryEntropyExcess_one : binaryEntropyExcess 1 = 2 * Real.log 2 := by
  simp [binaryEntropyExcess_def]
@[simp, grind =] theorem binaryEntropyExcess_neg_one :
    binaryEntropyExcess (-1) = 2 * Real.log 2 := by simp [binaryEntropyExcess_def]
/-- Symmetry of `Papers.arxiv_2408_12905.binaryEntropyExcess` under negation. -/
theorem binaryEntropyExcess_neg (z : ℝ) : binaryEntropyExcess (-z) = binaryEntropyExcess z := by
  by_cases h : z = -1 ∨ z = 1
  · rcases h with rfl | rfl <;> simp
  · have hn : ¬(-z = -1 ∨ -z = 1) := fun h1 ↦
      h1.elim (fun h1 ↦ h (Or.inr (by linarith))) (fun h1 ↦ h (Or.inl (by linarith)))
    rw [binaryEntropyExcess_def, binaryEntropyExcess_def]; simp only [hn, h, ↓reduceIte]; ring_nf
/-- Explicit formula for `Papers.arxiv_2408_12905.binaryEntropyExcess` on $(-1, 1)$. -/
theorem binaryEntropyExcess_of_abs_lt_one {z : ℝ} (hz : |z| < 1) :
    binaryEntropyExcess z = (1 - z) * Real.log (1 - z) + (1 + z) * Real.log (1 + z) := by
  have h : ¬(z = -1 ∨ z = 1) := by rintro (rfl | rfl) <;> norm_num at hz
  simp [binaryEntropyExcess_def, h]

/-- Two-sided standard normal $p$-value $2 Q(|u|) = 2 \Phi(-|u|)$. -/
def twoSidedNormalPValue (u : ℝ) : ℝ := 2 * gaussianQ |u|
/-- Definitional unfolding of `Papers.arxiv_2408_12905.twoSidedNormalPValue`. -/
theorem twoSidedNormalPValue_def (u : ℝ) : twoSidedNormalPValue u = 2 * gaussianQ |u| := by rfl
@[simp, grind =] theorem twoSidedNormalPValue_zero : twoSidedNormalPValue 0 = 1 := by
  rw [twoSidedNormalPValue_def, abs_zero, gaussianQ_zero]; norm_num
@[simp, grind =] theorem twoSidedNormalPValue_neg (u : ℝ) :
    twoSidedNormalPValue (-u) = twoSidedNormalPValue u := by
  rw [twoSidedNormalPValue_def, twoSidedNormalPValue_def, abs_neg]
/-- Strict positivity of `Papers.arxiv_2408_12905.twoSidedNormalPValue`. -/
theorem twoSidedNormalPValue_pos (u : ℝ) : 0 < twoSidedNormalPValue u := by
  rw [twoSidedNormalPValue_def]; exact mul_pos two_pos (gaussianQ_pos |u|)
/-- Nonnegativity of `Papers.arxiv_2408_12905.twoSidedNormalPValue`. -/
theorem twoSidedNormalPValue_nonneg (u : ℝ) : 0 ≤ twoSidedNormalPValue u :=
  (twoSidedNormalPValue_pos u).le
/-- Representation $p(u) = 2 \Phi(-|u|)$ in terms of the standard Gaussian CDF. -/
theorem twoSidedNormalPValue_eq_two_mul_cdf_neg_abs (u : ℝ) :
    twoSidedNormalPValue u = 2 * cdf (gaussianReal 0 1) (-|u|) := by
  rw [twoSidedNormalPValue_def, gaussianQ_eq_cdf_neg]

/-- Lower Mills-ratio envelope $h_1(u) = \frac{u^2}{u^2 + 1} \frac{1}{u} e^{-u^2 / 2}$. -/
def millsLower (u : ℝ) : ℝ := (u ^ 2 / (u ^ 2 + 1)) * (1 / u) * Real.exp (-(u ^ 2 / 2))
/-- Definitional unfolding of `Papers.arxiv_2408_12905.millsLower`. -/
theorem millsLower_def (u : ℝ) :
    millsLower u = (u ^ 2 / (u ^ 2 + 1)) * (1 / u) * Real.exp (-(u ^ 2 / 2)) := by rfl
/-- Strict positivity of `Papers.arxiv_2408_12905.millsLower` on $(0, \infty)$. -/
theorem millsLower_pos {u : ℝ} (hu : 0 < u) : 0 < millsLower u := by rw [millsLower_def]; positivity
/-- Nonnegativity of `Papers.arxiv_2408_12905.millsLower` on $[0, \infty)$. -/
theorem millsLower_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ millsLower u := by
  rw [millsLower_def]; positivity

/-- Upper Mills-ratio envelope $h_2(u) = \frac{u^2 + 2}{u^2 + 3} \frac{1}{u} e^{-u^2 / 2}$. -/
def millsUpper (u : ℝ) : ℝ := ((u ^ 2 + 2) / (u ^ 2 + 3)) * (1 / u) * Real.exp (-(u ^ 2 / 2))
/-- Definitional unfolding of `Papers.arxiv_2408_12905.millsUpper`. -/
theorem millsUpper_def (u : ℝ) :
    millsUpper u = ((u ^ 2 + 2) / (u ^ 2 + 3)) * (1 / u) * Real.exp (-(u ^ 2 / 2)) := by rfl
/-- Strict positivity of `Papers.arxiv_2408_12905.millsUpper` on $(0, \infty)$. -/
theorem millsUpper_pos {u : ℝ} (hu : 0 < u) : 0 < millsUpper u := by rw [millsUpper_def]; positivity
/-- Nonnegativity of `Papers.arxiv_2408_12905.millsUpper` on $[0, \infty)$. -/
theorem millsUpper_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ millsUpper u := by
  rw [millsUpper_def]; positivity

/-- Lower logarithm bound $\frac{x}{1 + x} \le \ln(1 + x)$ for all $x > -1$. -/
theorem div_one_add_le_log_one_add {x : ℝ} (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [h1x.ne']; ring
  linarith [Real.one_sub_inv_le_log_of_pos h1x]
/-- Upper logarithm bound $\ln(1 + x) \le x$ for all $x > -1$. -/
theorem log_one_add_le {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]

/-- Double-sided Stirling bound valid for all $n \in \mathbb{N}$ (including $n = 0$ with $0^0 = 1$):
$\sqrt{n} \le \frac{n!}{\sqrt{2\pi}} \frac{e^n}{n^n} \le \sqrt{n + 1/5}$. -/
theorem sqrt_le_factorial_stirling_ratio_and_le_sqrt_add (n : ℕ) :
    Real.sqrt n ≤ (n ! : ℝ) / Real.sqrt (2 * Real.pi) * (Real.exp n / (n : ℝ) ^ n) ∧
      (n ! : ℝ) / Real.sqrt (2 * Real.pi) * (Real.exp n / (n : ℝ) ^ n) ≤
        Real.sqrt ((n : ℝ) + 1 / 5) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, Real.sqrt_zero, Nat.factorial_zero, Nat.cast_one, Real.exp_zero,
      pow_zero, div_self one_ne_zero, mul_one, zero_add]; refine ⟨by positivity, ?_⟩
    rw [one_div, Real.le_sqrt (by positivity) (by norm_num), inv_pow, Real.sq_sqrt (by positivity),
      inv_le_comm₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hlow := Real.stirling_robbins_lt_factorial hn
    have hhigh := Real.factorial_lt_stirling_robbins hn
    have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hratio_eq : (n ! : ℝ) / Real.sqrt (2 * Real.pi) * (Real.exp n / (n : ℝ) ^ n) =
        (n ! : ℝ) / (Real.sqrt (2 * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) := by
      rw [div_pow, show Real.exp n = (Real.exp 1) ^ n by rw [← Real.exp_nat_mul, mul_one]]
      field_simp [h2pi_pos.ne', (pow_pos hn_pos n).ne', (Real.exp_pos (n : ℝ)).ne']
    have hden_pos : 0 < Real.sqrt (2 * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
    rw [hratio_eq]; refine ⟨(le_div_iff₀ hden_pos).mpr ?_, (div_le_iff₀ hden_pos).mpr ?_⟩
    · have h1 : Real.sqrt n * (Real.sqrt (2 * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) =
          Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n := by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]; ring
      calc Real.sqrt n * (Real.sqrt (2 * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n)
          = Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n * 1 := by rw [h1, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by positivity)
        _ ≤ (n ! : ℝ) := hlow.le
    · have hln := div_one_add_le_log_one_add
        (by linarith [show (0 : ℝ) < 1 / (5 * n) by positivity] : (-1 : ℝ) < 1 / (5 * n))
      rw [show (1 / (5 * (n : ℝ))) / (1 + 1 / (5 * (n : ℝ))) = 1 / (5 * (n : ℝ) + 1) by
        field_simp [hn_pos.ne']] at hln
      have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h12 : (1 : ℝ) / (12 * (n : ℝ)) ≤ (1 / 2) * (1 / (5 * (n : ℝ) + 1)) := by
        rw [div_mul_div_comm, one_mul]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hexp_le : Real.exp (1 / (12 * (n : ℝ))) ≤ Real.sqrt (1 + 1 / (5 * (n : ℝ))) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
        exact Real.exp_le_exp.mpr (by linarith)
      have hsqrt_prod : Real.sqrt (2 * Real.pi * n) * Real.sqrt (1 + 1 / (5 * (n : ℝ))) =
          Real.sqrt ((n : ℝ) + 1 / 5) * Real.sqrt (2 * Real.pi) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [hn_pos.ne']
      calc (n ! : ℝ) ≤ _ := hhigh.le
        _ ≤ Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n *
            Real.sqrt (1 + 1 / (5 * (n : ℝ))) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = _ := by linear_combination ((n : ℝ) / Real.exp 1) ^ n * hsqrt_prod

private lemma hasSum_log_one_add_mul_one_sub {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ ↦ -(2 : ℝ) * z ^ (2 * (k + 1)) / (2 * (k + 1) : ℝ))
      (Real.log (1 - z) + Real.log (1 + z)) := by
  have hz2 : |z ^ 2| < 1 := by rw [abs_of_nonneg (sq_nonneg z)]; nlinarith [sq_abs z, abs_nonneg z]
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one hz2).neg
  rw [neg_neg, show 1 - z ^ 2 = (1 - z) * (1 + z) by ring,
    Real.log_mul (by linarith [(abs_lt.mp hz).2]) (by linarith [(abs_lt.mp hz).1])] at h
  exact h.congr_fun fun k ↦ by rw [← pow_mul]; field_simp [(by positivity : ((k : ℝ) + 1) ≠ 0)]

/-- Maclaurin power series for `Papers.arxiv_2408_12905.binaryEntropyExcess` on $(-1, 1)$. -/
theorem hasSum_binaryEntropyExcess {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ ↦ 2 * z ^ (2 * (k + 1)) / ((2 * (k + 1) : ℝ) * (2 * (k + 1) - 1)))
      (binaryEntropyExcess z) := by
  have hsum := (hasSum_log_one_add_mul_one_sub hz).add
    ((Real.hasSum_log_sub_log_of_abs_lt_one hz).mul_left z)
  rw [show Real.log (1 - z) + Real.log (1 + z) + z * (Real.log (1 + z) - Real.log (1 - z)) =
      binaryEntropyExcess z by rw [binaryEntropyExcess_of_abs_lt_one hz]; ring] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [show z * (2 * (1 / (2 * (k : ℝ) + 1)) * z ^ (2 * k + 1)) =
      2 * (z * z ^ (2 * k + 1)) / (2 * (k : ℝ) + 1) by ring,
    show z * z ^ (2 * k + 1) = z ^ (2 * (k + 1)) by
      rw [← pow_succ', show 2 * k + 1 + 1 = 2 * (k + 1) by omega],
    show 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 by ring]
  field_simp [(by positivity : (2 * ((k : ℝ) + 1)) ≠ 0), (by positivity : (2 * (k : ℝ) + 1) ≠ 0)]
  ring

/-- Polynomial lower bound $z^2 + \frac{1}{6} z^4 \le f(z)$ for all $|z| \le 1$. -/
theorem sq_add_pow_four_div_six_le_binaryEntropyExcess {z : ℝ} (hz : |z| ≤ 1) :
    z ^ 2 + z ^ 4 / 6 ≤ binaryEntropyExcess z := by
  rcases eq_or_lt_of_le hz with h1 | hlt
  · rcases (abs_eq zero_le_one).mp h1 with rfl | rfl <;>
    · simp only [binaryEntropyExcess_one, binaryEntropyExcess_neg_one, one_pow, neg_one_sq,
        show (-1 : ℝ) ^ 4 = 1 by norm_num]; linarith [Real.log_two_gt_d9]
  · have hsum := hasSum_binaryEntropyExcess hlt
    have hle := hsum.summable.sum_le_tsum (Finset.range 2) fun k _ ↦ by
      have hpow : 0 ≤ z ^ (2 * (k + 1)) := Even.pow_nonneg ⟨k + 1, by ring⟩ z
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_nonneg (by positivity) (by nlinarith)
    rw [hsum.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hle; norm_num at hle; linarith

private lemma tendsto_binaryEntropyExcess_nhdsLT_one :
    Tendsto binaryEntropyExcess (𝓝[<] 1) (𝓝 (2 * Real.log 2)) := by
  have hc : Continuous (fun z : ℝ ↦ 1 - z) := continuous_const.sub continuous_id
  have hsub : Tendsto (fun z : ℝ ↦ 1 - z) (𝓝[<] 1) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with z (hz : z < 1) using sub_pos.mpr hz⟩
  have h1 : Tendsto (fun z : ℝ ↦ (1 - z) * Real.log (1 - z)) (𝓝[<] 1) (𝓝 0) :=
    (by simpa [mul_comm, Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one :
      Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0)).comp hsub
  have hc2 : ContinuousAt (fun z : ℝ ↦ (1 + z) * Real.log (1 + z)) 1 :=
    (continuousAt_const.add continuousAt_id).mul
      ((continuousAt_const.add continuousAt_id).log (by norm_num))
  have h2 : Tendsto (fun z : ℝ ↦ (1 + z) * Real.log (1 + z)) (𝓝[<] 1) (𝓝 (2 * Real.log 2)) := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hc2.tendsto.mono_left nhdsWithin_le_nhds
  have hadd := h1.add h2; rw [zero_add] at hadd; refine hadd.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with z hz
  exact (binaryEntropyExcess_of_abs_lt_one (abs_lt.mpr hz)).symm

private lemma hasSum_binaryEntropyExcess_tail_at_one :
    HasSum (fun k : ℕ ↦ (2 : ℝ) / ((2 * (k + 3) : ℝ) * (2 * (k + 3) - 1)))
      (2 * Real.log 2 - 1 - 1 / 6) := by
  have hsumm : Summable (fun k : ℕ ↦ (2 : ℝ) / ((2 * (k + 1) : ℝ) * (2 * (k + 1) - 1))) := by
    have h2 := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).congr fun k ↦ by
      rw [Real.rpow_two]
    have hshift2 : Summable (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
      (((summable_nat_add_iff 1).mpr h2).mul_left 2).congr fun k ↦ by push_cast; rw [div_eq_mul_inv]
    refine hshift2.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) <;>
    · have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      first | exact div_nonneg zero_le_two (by nlinarith) |
        exact div_le_div_of_nonneg_left zero_le_two (by positivity) (by nlinarith)
  have hcont : ContinuousOn (fun r : ℝ ↦ ∑' k : ℕ, 2 * r ^ (2 * (k + 1)) /
      ((2 * (k + 1) : ℝ) * (2 * (k + 1) - 1))) (Icc (0 : ℝ) 1) := by
    refine continuousOn_tsum (fun k ↦ by fun_prop) hsumm fun k r hr ↦ ?_
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hden : 0 < (2 * (k + 1) : ℝ) * (2 * (k + 1) - 1) := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg zero_le_two (pow_nonneg hr.1 _))
      hden.le)]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right zero_le_two (pow_le_one₀ hr.1 hr.2)) hden.le
  have h1 := hcont 1 ⟨zero_le_one, le_rfl⟩; rw [ContinuousWithinAt] at h1
  simp only [one_pow, mul_one] at h1
  have htend_sum := h1.mono_left (nhdsWithin_le_iff.mpr <| by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using ⟨hr.1.le, hr.2.le⟩)
  have hcongr : (fun r : ℝ ↦ ∑' k : ℕ, 2 * r ^ (2 * (k + 1)) /
      ((2 * (k + 1) : ℝ) * (2 * (k + 1) - 1))) =ᶠ[𝓝[<] 1] binaryEntropyExcess := by
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with r hr
    exact (hasSum_binaryEntropyExcess (abs_lt.mpr hr)).tsum_eq
  have hfull : HasSum (fun k : ℕ ↦ (2 : ℝ) / ((2 * (k + 1) : ℝ) * (2 * (k + 1) - 1)))
      (2 * Real.log 2) :=
    tendsto_nhds_unique htend_sum (tendsto_binaryEntropyExcess_nhdsLT_one.congr' hcongr.symm) ▸
      hsumm.hasSum
  have hshift := (hasSum_nat_add_iff' (f := fun k : ℕ ↦
      (2 : ℝ) / ((2 * (k + 1) : ℝ) * (2 * (k + 1) - 1))) 2).mpr hfull
  rw [Finset.sum_range_succ, Finset.sum_range_one, show 2 * Real.log 2 -
      ((2 : ℝ) / (2 * ((0 : ℕ) + 1) * (2 * ((0 : ℕ) + 1) - 1)) +
        (2 : ℝ) / (2 * ((1 : ℕ) + 1) * (2 * ((1 : ℕ) + 1) - 1))) = 2 * Real.log 2 - 1 - 1 / 6 by
    norm_num; ring] at hshift
  exact hshift.congr_fun fun k ↦ by push_cast; ring_nf

/-- Sharp polynomial upper bound $f(z) \le z^2 + \frac{1}{6} z^4 + (2 \ln 2 - 1 - \frac{1}{6}) z^6$
for $|z| \le 1$. -/
theorem binaryEntropyExcess_le_log_two_bound {z : ℝ} (hz : |z| ≤ 1) :
    binaryEntropyExcess z ≤ z ^ 2 + z ^ 4 / 6 + (2 * Real.log 2 - 1 - 1 / 6) * z ^ 6 := by
  rcases eq_or_lt_of_le hz with h1 | hlt
  · rcases (abs_eq zero_le_one).mp h1 with rfl | rfl <;>
    · simp only [binaryEntropyExcess_one, binaryEntropyExcess_neg_one, one_pow, neg_one_sq,
        show (-1 : ℝ) ^ 4 = 1 by norm_num, show (-1 : ℝ) ^ 6 = 1 by norm_num]; linarith
  · have hshift := (hasSum_nat_add_iff' (f := fun k : ℕ ↦
        2 * z ^ (2 * (k + 1)) / ((2 * (k + 1) : ℝ) * (2 * (k + 1) - 1))) 2).mpr
      (hasSum_binaryEntropyExcess hlt)
    rw [Finset.sum_range_succ, Finset.sum_range_one, show binaryEntropyExcess z -
        (2 * z ^ (2 * (0 + 1)) / ((2 * ((0 : ℕ) + 1) : ℝ) * (2 * ((0 : ℕ) + 1) - 1)) +
          2 * z ^ (2 * (1 + 1)) / ((2 * ((1 : ℕ) + 1) : ℝ) * (2 * ((1 : ℕ) + 1) - 1))) =
        binaryEntropyExcess z - (z ^ 2 + z ^ 4 / 6) by norm_num; ring] at hshift
    have hdiff := (hasSum_binaryEntropyExcess_tail_at_one.mul_right (z ^ 6)).sub hshift
    have htsum_nn : 0 ≤ (2 * Real.log 2 - 1 - 1 / 6) * z ^ 6 -
        (binaryEntropyExcess z - (z ^ 2 + z ^ 4 / 6)) := by
      rw [← hdiff.tsum_eq]; refine tsum_nonneg fun k ↦ sub_nonneg.mpr ?_
      have hz2 : z ^ 2 ≤ 1 := by nlinarith [sq_abs z, abs_nonneg z, hlt]
      have hpow_le : z ^ (2 * (k + 2 + 1)) ≤ z ^ 6 := by
        rw [show 2 * (k + 2 + 1) = 6 + 2 * k by omega, pow_add, pow_mul]
        exact mul_le_of_le_one_right (Even.pow_nonneg ⟨3, by ring⟩ z)
          (pow_le_one₀ (sq_nonneg z) hz2)
      have hk : (1 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hden : 0 < (2 * ((k : ℝ) + 3)) * (2 * ((k : ℝ) + 3) - 1) := by nlinarith
      rw [show (2 * ((k + 2 : ℕ) + 1) : ℝ) * (2 * ((k + 2 : ℕ) + 1) - 1) =
          (2 * ((k : ℝ) + 3)) * (2 * ((k : ℝ) + 3) - 1) by push_cast; ring,
        show (2 : ℝ) / ((2 * (k + 3) : ℝ) * (2 * (k + 3) - 1)) * z ^ 6 =
          2 * z ^ 6 / ((2 * ((k : ℝ) + 3)) * (2 * ((k : ℝ) + 3) - 1)) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le zero_le_two) hden.le
    linarith

/-- Rational polynomial bound $f(z) \le z^2 + \frac{1}{6} z^4 + \frac{2}{9} z^6$ on $[-1, 1]$. -/
theorem binaryEntropyExcess_le_two_ninths_bound {z : ℝ} (hz : |z| ≤ 1) :
    binaryEntropyExcess z ≤ z ^ 2 + z ^ 4 / 6 + 2 / 9 * z ^ 6 := by
  have h1 := binaryEntropyExcess_le_log_two_bound hz
  have hconst : 2 * Real.log 2 - 1 - 1 / 6 ≤ 2 / 9 := by linarith [Real.log_two_lt_d9]
  nlinarith [Even.pow_nonneg (⟨3, by ring⟩ : Even 6) z]

private lemma cast_choose_eq_factorial_div {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) = (n ! : ℝ) / ((k ! : ℝ) * ((n - k)! : ℝ)) := by
  rw [eq_div_iff (by positivity : ((k ! : ℝ) * ((n - k)! : ℝ)) ≠ 0)]
  exact_mod_cast (mul_assoc (n.choose k) (k !) ((n - k)!) ▸
    Nat.choose_mul_factorial_mul_factorial hk)
/-- Under $H_1 : \theta \sim \mathrm{Unif}(0, 1)$, every $k \le n$ has probability $1 / (n + 1)$. -/
theorem choose_mul_integral_pow_mul_one_sub_pow {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) * ∫ θ in (0 : ℝ)..1, θ ^ k * (1 - θ) ^ (n - k) = 1 / ((n : ℝ) + 1) := by
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow
    (a := (k : ℝ) + 1) (b := ((n - k : ℕ) : ℝ) + 1) (by positivity) (by positivity)
  rw [show ∫ θ in (0 : ℝ)..1, θ ^ k * (1 - θ) ^ (n - k) =
      ∫ θ in (0 : ℝ)..1, θ ^ ((k : ℝ) + 1 - 1) * (1 - θ) ^ (((n - k : ℕ) : ℝ) + 1 - 1) from
      intervalIntegral.integral_congr fun θ _ ↦ by
        rw [add_sub_cancel_right, add_sub_cancel_right, Real.rpow_natCast, Real.rpow_natCast],
    hbeta, ProbabilityTheory.beta,
    show ((k : ℝ) + 1) + (((n - k : ℕ) : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) + 1 by
      rw [Nat.cast_sub hk]; push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    cast_choose_eq_factorial_div hk, Nat.factorial_succ]; push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), (by positivity : ((n : ℝ) + 1) ≠ 0)]
/-- Exact factorial closed form $\mathrm{LR}(n, k) = \frac{k!\,(n - k)!}{n!} \frac{2^n}{n + 1}$. -/
theorem uniformFairLR_eq_factorial_ratio {n k : ℕ} (hk : k ≤ n) :
    uniformFairLR n k =
      ((k ! : ℝ) * ((n - k)! : ℝ) / (n ! : ℝ)) * ((2 : ℝ) ^ n / ((n : ℝ) + 1)) := by
  rw [uniformFairLR_def, choose_mul_integral_pow_mul_one_sub_pow hk,
    cast_choose_eq_factorial_div hk, one_div_pow]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    (by positivity : ((n : ℝ) + 1) ≠ 0), (by positivity : (2 : ℝ) ^ n ≠ 0)]
/-- Strict positivity of `Papers.arxiv_2408_12905.uniformFairLR` for all $k \le n$. -/
theorem uniformFairLR_pos {n k : ℕ} (hk : k ≤ n) : 0 < uniformFairLR n k := by
  rw [uniformFairLR_eq_factorial_ratio hk]
  have : (0 : ℝ) < k ! := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have : (0 : ℝ) < (n - k)! := Nat.cast_pos.mpr (Nat.factorial_pos (n - k))
  have : (0 : ℝ) < n ! := Nat.cast_pos.mpr (Nat.factorial_pos n); positivity

private lemma cast_eq_half_mul_one_sub_score {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (k : ℝ) = (n : ℝ) / 2 * (1 - fairStdDevScore n k / Real.sqrt n) ∧
      ((n - k : ℕ) : ℝ) = (n : ℝ) / 2 * (1 + fairStdDevScore n k / Real.sqrt n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmul : fairStdDevScore n k / Real.sqrt n * (n : ℝ) = fairStdDevScore n k * Real.sqrt n := by
    rw [div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hn_pos).ne', mul_assoc,
      Real.mul_self_sqrt hn_pos.le]
  have hk_eq : (k : ℝ) = (n : ℝ) / 2 * (1 - fairStdDevScore n k / Real.sqrt n) := by
    linarith [eq_half_sub_half_fairStdDevScore_mul_sqrt (k := k) hn]
  exact ⟨hk_eq, by rw [Nat.cast_sub hk]; linarith⟩
private lemma pow_mul_pow_eq_exp_binaryEntropyExcess {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ((2 : ℝ) ^ n / (n : ℝ) ^ n) * (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) =
      Real.exp ((n : ℝ) / 2 * binaryEntropyExcess (fairStdDevScore n k / Real.sqrt n)) := by
  set z := fairStdDevScore n k / Real.sqrt n; have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hk_eq, hnk_eq⟩ := cast_eq_half_mul_one_sub_score hn hk
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hz1 : z = 1 := by
      have : (n : ℝ) / 2 * (1 - z) = 0 := by simpa using hk_eq.symm
      nlinarith
    rw [hz1, binaryEntropyExcess_one]; simp only [Nat.cast_zero, pow_zero, mul_one, Nat.sub_zero]
    rw [div_mul_cancel₀ _ (pow_ne_zero n hn_pos.ne'), show (n : ℝ) / 2 * (2 * Real.log 2) =
      (n : ℕ) * Real.log 2 by ring, Real.exp_nat_mul, Real.exp_log two_pos]
  · rcases eq_or_lt_of_le hk with rfl | hk_lt
    · have hz1 : z = -1 := by
        have : (k : ℝ) / 2 * (1 + z) = 0 := by simpa using hnk_eq.symm
        nlinarith
      rw [hz1, binaryEntropyExcess_neg_one]; simp only [Nat.sub_self, Nat.cast_zero, pow_zero,
        mul_one]
      rw [div_mul_cancel₀ _ (pow_ne_zero k hn_pos.ne'), show (k : ℝ) / 2 * (2 * Real.log 2) =
        (k : ℕ) * Real.log 2 by ring, Real.exp_nat_mul, Real.exp_log two_pos]
    · have hk_rpos : (0 : ℝ) < k := by exact_mod_cast hk_pos
      have hnk_rpos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk_lt
      have h1m_pos : 0 < 1 - z := by nlinarith
      have h1p_pos : 0 < 1 + z := by nlinarith
      have hlhs_pos : 0 < ((2 : ℝ) ^ n / (n : ℝ) ^ n) * (k : ℝ) ^ k *
          ((n - k : ℕ) : ℝ) ^ (n - k) := by positivity
      rw [binaryEntropyExcess_of_abs_lt_one (abs_lt.mpr ⟨by linarith, by linarith⟩),
        ← Real.exp_log hlhs_pos]; congr 1
      have h2n : ((2 : ℝ) ^ n / (n : ℝ) ^ n) * (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) =
          (1 - z) ^ k * (1 + z) ^ (n - k) := by
        rw [hk_eq, hnk_eq, mul_pow, mul_pow, show (2 : ℝ) ^ n / (n : ℝ) ^ n *
            (((n : ℝ) / 2) ^ k * (1 - z) ^ k) * (((n : ℝ) / 2) ^ (n - k) * (1 + z) ^ (n - k)) =
          (2 : ℝ) ^ n / (n : ℝ) ^ n * (((n : ℝ) / 2) ^ k * ((n : ℝ) / 2) ^ (n - k)) *
            ((1 - z) ^ k * (1 + z) ^ (n - k)) by ring, ← pow_add, Nat.add_sub_of_le hk, div_pow]
        field_simp [pow_ne_zero n hn_pos.ne', (by positivity : (2 : ℝ) ^ n ≠ 0)]
      rw [h2n, Real.log_mul (pow_pos h1m_pos k).ne' (pow_pos h1p_pos (n - k)).ne',
        Real.log_pow, Real.log_pow, hk_eq, hnk_eq]; ring
private lemma stirling_lr_sandwich {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    let z := fairStdDevScore n k / Real.sqrt n
    Real.sqrt (Real.pi / (2 * (n : ℝ))) *
        Real.sqrt ((1 - z ^ 2) / ((1 + 1 / (n : ℝ)) ^ 2 * (1 + 1 / (5 * (n : ℝ))))) *
        Real.exp ((n : ℝ) / 2 * binaryEntropyExcess z) ≤ uniformFairLR n k ∧
      uniformFairLR n k ≤ Real.sqrt (Real.pi / (2 * (n : ℝ))) *
        Real.sqrt (((1 + 2 / (5 * (n : ℝ))) ^ 2 - z ^ 2) / (1 + 1 / (n : ℝ)) ^ 2) *
        Real.exp ((n : ℝ) / 2 * binaryEntropyExcess z) := by
  intro z; have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk_st := sqrt_le_factorial_stirling_ratio_and_le_sqrt_add k
  have hnk_st := sqrt_le_factorial_stirling_ratio_and_le_sqrt_add (n - k)
  have hn_st := sqrt_le_factorial_stirling_ratio_and_le_sqrt_add n
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hpow_exp := pow_mul_pow_eq_exp_binaryEntropyExcess hn hk
  have hfac_id : uniformFairLR n k = (Real.sqrt (2 * Real.pi) / ((n : ℝ) + 1)) *
      ((((k ! : ℝ) / Real.sqrt (2 * Real.pi) * (Real.exp k / (k : ℝ) ^ k)) *
        (((n - k)! : ℝ) / Real.sqrt (2 * Real.pi) *
          (Real.exp ((n - k : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) ^ (n - k)))) /
        ((n ! : ℝ) / Real.sqrt (2 * Real.pi) * (Real.exp n / (n : ℝ) ^ n))) *
      (((2 : ℝ) ^ n / (n : ℝ) ^ n) * (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) := by
    rw [uniformFairLR_eq_factorial_ratio hk]
    have hkk_ne : (k : ℝ) ^ k ≠ 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hkp; · simp
      · exact pow_ne_zero k (by exact_mod_cast hkp.ne')
    have hnk_ne : ((n - k : ℕ) : ℝ) ^ (n - k) ≠ 0 := by
      rcases Nat.eq_zero_or_pos (n - k) with h0 | hnkp; · rw [h0]; simp
      · exact pow_ne_zero (n - k) (by exact_mod_cast hnkp.ne')
    have hfac_n : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    calc ((k ! : ℝ) * ((n - k)! : ℝ) / (n ! : ℝ)) * ((2 : ℝ) ^ n / ((n : ℝ) + 1))
        = ((k ! : ℝ) * ((n - k)! : ℝ) * (2 : ℝ) ^ n *
            (Real.exp (k : ℝ) * Real.exp ((n - k : ℕ) : ℝ))) /
            ((n ! : ℝ) * ((n : ℝ) + 1) * Real.exp n) := by
          rw [← Real.exp_add, Nat.cast_sub hk, add_sub_cancel]
          field_simp [hfac_n, hn1_ne, (Real.exp_pos (n : ℝ)).ne']
      _ = _ := by field_simp [h2pi_pos.ne', hkk_ne, hnk_ne, pow_ne_zero n hn_pos.ne', hfac_n,
          hn1_ne, (Real.exp_pos (k : ℝ)).ne', (Real.exp_pos ((n - k : ℕ) : ℝ)).ne',
          (Real.exp_pos (n : ℝ)).ne']
  obtain ⟨hk_eq, hnk_eq⟩ := cast_eq_half_mul_one_sub_score hn hk
  have hratio_id : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (Real.sqrt (2 * Real.pi) / ((n : ℝ) + 1)) *
        (Real.sqrt ((k : ℝ) + a) * Real.sqrt (((n - k : ℕ) : ℝ) + a) / Real.sqrt ((n : ℝ) + b)) =
      Real.sqrt (Real.pi / (2 * (n : ℝ))) * Real.sqrt (((1 + 2 * a / (n : ℝ)) ^ 2 - z ^ 2) /
        ((1 + 1 / (n : ℝ)) ^ 2 * (1 + b / (n : ℝ)))) := by
    intro a b ha hb
    have hka : (0 : ℝ) ≤ (k : ℝ) + a := by positivity
    have hnka : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) + a := by positivity
    have hnb : (0 : ℝ) < (n : ℝ) + b := by positivity
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hprod_eq : ((k : ℝ) + a) * (((n - k : ℕ) : ℝ) + a) =
        ((n : ℝ) / 2) ^ 2 * ((1 + 2 * a / (n : ℝ)) ^ 2 - z ^ 2) := by
      rw [hk_eq, hnk_eq]; change ((n : ℝ) / 2 * (1 - z) + a) * ((n : ℝ) / 2 * (1 + z) + a) = _
      field_simp [hn_pos.ne']; ring
    have hnum_nn : 0 ≤ (1 + 2 * a / (n : ℝ)) ^ 2 - z ^ 2 :=
      nonneg_of_mul_nonneg_right (hprod_eq ▸ mul_nonneg hka hnka) (by positivity)
    have hden_pos : 0 < (1 + 1 / (n : ℝ)) ^ 2 * (1 + b / (n : ℝ)) := by positivity
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hka, Real.sq_sqrt hnka, Real.sq_sqrt hnb.le, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (div_nonneg hnum_nn hden_pos.le), hprod_eq]
    field_simp [hn_pos.ne', hn1.ne', hnb.ne', hden_pos.ne']
  have hS_pos : 0 < (n ! : ℝ) / Real.sqrt (2 * Real.pi) * (Real.exp n / (n : ℝ) ^ n) := by
    have : (0 : ℝ) < n ! := Nat.cast_pos.mpr (Nat.factorial_pos n); positivity
  have hSk_nn : 0 ≤ (k ! : ℝ) / Real.sqrt (2 * Real.pi) * (Real.exp k / (k : ℝ) ^ k) := by
    have : (0 : ℝ) < k ! := Nat.cast_pos.mpr (Nat.factorial_pos k); positivity
  have hSnk_nn : 0 ≤ ((n - k)! : ℝ) / Real.sqrt (2 * Real.pi) *
      (Real.exp ((n - k : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) ^ (n - k)) := by
    have : (0 : ℝ) < (n - k)! := Nat.cast_pos.mpr (Nat.factorial_pos (n - k)); positivity
  constructor
  · have hlow_fac := div_le_div₀ (mul_nonneg hSk_nn hSnk_nn)
      (mul_le_mul hk_st.1 hnk_st.1 (Real.sqrt_nonneg _) hSk_nn) hS_pos hn_st.2
    have hcoeff := hratio_id 0 (1 / 5) le_rfl (by norm_num)
    simp only [add_zero, mul_zero, zero_div, one_pow,
      show (1 / 5 : ℝ) / (n : ℝ) = 1 / (5 * (n : ℝ)) by ring] at hcoeff
    rw [hfac_id, hpow_exp, ← hcoeff]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlow_fac (by positivity)) (Real.exp_pos _).le
  · have hhigh_fac := div_le_div₀ (by positivity)
      (mul_le_mul hk_st.2 hnk_st.2 hSnk_nn (Real.sqrt_nonneg _)) (Real.sqrt_pos.mpr hn_pos) hn_st.1
    have hcoeff := hratio_id (1 / 5) 0 (by norm_num) le_rfl
    simp only [add_zero, zero_div, mul_one,
      show 2 * (1 / 5 : ℝ) / (n : ℝ) = 2 / (5 * (n : ℝ)) by ring] at hcoeff
    rw [hfac_id, hpow_exp, ← hcoeff]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hhigh_fac (by positivity)) (Real.exp_pos _).le

/-- Exact proof-level double inequality for the log likelihood ratio ($1 \le n$, $k \le n$,
$u = \mathrm{fairStdDevScore}\; n\; k$, $z = u / \sqrt{n}$, $|z| < 1$). -/
theorem uniformFairLR_log_bounds_exact {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (hz : |fairStdDevScore n k / Real.sqrt n| < 1) :
    let u := fairStdDevScore n k; let z := u / Real.sqrt n
    (-(1 / 2) * (z ^ 2 / (1 - z ^ 2)) - 11 / (10 * (n : ℝ)) ≤
        Real.log (uniformFairLR n k * Real.sqrt (2 * (n : ℝ) / Real.pi)) - u ^ 2 / 2 -
          u ^ 2 * z ^ 2 / 12) ∧
      (Real.log (uniformFairLR n k * Real.sqrt (2 * (n : ℝ) / Real.pi)) - u ^ 2 / 2 -
          u ^ 2 * z ^ 2 / 12 ≤ u ^ 2 * z ^ 4 / 9) := by
  intro u z; have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsand := stirling_lr_sandwich hn hk
  have h1mz2 : 0 < 1 - z ^ 2 := sub_pos.mpr (by rw [← sq_abs]; nlinarith [abs_nonneg z, hz])
  have hcancel : Real.sqrt (Real.pi / (2 * (n : ℝ))) * Real.sqrt (2 * (n : ℝ) / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show Real.pi / (2 * (n : ℝ)) * (2 * (n : ℝ) / Real.pi) = 1
      by field_simp [Real.pi_pos.ne', hn_pos.ne'], Real.sqrt_one]
  have hnz2 : (n : ℝ) * z ^ 2 = u ^ 2 := by
    dsimp only [z]; rw [div_pow, Real.sq_sqrt hn_pos.le, mul_div_cancel₀ _ hn_pos.ne']
  have hlr_pos : 0 < uniformFairLR n k * Real.sqrt (2 * (n : ℝ) / Real.pi) :=
    mul_pos (uniformFairLR_pos hk) (Real.sqrt_pos.mpr (by positivity))
  constructor
  · have hlow_mul : Real.sqrt ((1 - z ^ 2) / ((1 + 1 / (n : ℝ)) ^ 2 * (1 + 1 / (5 * (n : ℝ))))) *
        Real.exp ((n : ℝ) / 2 * binaryEntropyExcess z) ≤
        uniformFairLR n k * Real.sqrt (2 * (n : ℝ) / Real.pi) := by
      have h := mul_le_mul_of_nonneg_right hsand.1 (Real.sqrt_nonneg (2 * (n : ℝ) / Real.pi))
      have hlhs : Real.sqrt (Real.pi / (2 * (n : ℝ))) *
            Real.sqrt ((1 - z ^ 2) / ((1 + 1 / (n : ℝ)) ^ 2 * (1 + 1 / (5 * (n : ℝ))))) *
            Real.exp ((n : ℝ) / 2 * binaryEntropyExcess z) * Real.sqrt (2 * (n : ℝ) / Real.pi) =
          Real.sqrt ((1 - z ^ 2) / ((1 + 1 / (n : ℝ)) ^ 2 * (1 + 1 / (5 * (n : ℝ))))) *
            Real.exp ((n : ℝ) / 2 * binaryEntropyExcess z) := by
        linear_combination Real.sqrt ((1 - z ^ 2) / ((1 + 1 / (n : ℝ)) ^ 2 *
          (1 + 1 / (5 * (n : ℝ))))) * Real.exp ((n : ℝ) / 2 * binaryEntropyExcess z) * hcancel
      linarith
    have harg_pos := div_pos h1mz2 (by positivity :
      0 < (1 + 1 / (n : ℝ)) ^ 2 * (1 + 1 / (5 * (n : ℝ))))
    have hlog := Real.log_le_log (mul_pos (Real.sqrt_pos.mpr harg_pos) (Real.exp_pos _)) hlow_mul
    rw [Real.log_mul (Real.sqrt_pos.mpr harg_pos).ne' (Real.exp_pos _).ne',
      Real.log_sqrt harg_pos.le, Real.log_exp, Real.log_div h1mz2.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    have hln1 := div_one_add_le_log_one_add (x := -(z ^ 2)) (by linarith)
    rw [show (1 : ℝ) + -(z ^ 2) = 1 - z ^ 2 by ring, neg_div] at hln1
    have hln2 := log_one_add_le (x := 1 / (n : ℝ))
      (by linarith [show (0 : ℝ) < 1 / n by positivity])
    have hln3 := log_one_add_le (x := 1 / (5 * (n : ℝ)))
      (by linarith [show (0 : ℝ) < 1 / (5 * n) by positivity])
    have hmain : (n : ℝ) / 2 * (z ^ 2 + z ^ 4 / 6) = u ^ 2 / 2 + u ^ 2 * z ^ 2 / 12 := by
      linear_combination (1 / 2 + z ^ 2 / 12) * hnz2
    have hnf := mul_le_mul_of_nonneg_left (sq_add_pow_four_div_six_le_binaryEntropyExcess hz.le)
      (by positivity : 0 ≤ (n : ℝ) / 2)
    push_cast at hlog
    have h11 : 11 / (10 * (n : ℝ)) = 1 / (n : ℝ) + (1 / 2) * (1 / (5 * (n : ℝ))) := by
      field_simp [hn_pos.ne']; ring
    linarith
  · have hsqrt_le :
        Real.sqrt (((1 + 2 / (5 * (n : ℝ))) ^ 2 - z ^ 2) / (1 + 1 / (n : ℝ)) ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr <| (div_le_one (by positivity)).mpr <| by
        have : 2 / (5 * (n : ℝ)) ≤ 1 / (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hn_pos]; linarith
        nlinarith [sq_nonneg z, show 0 ≤ 1 + 2 / (5 * (n : ℝ)) by positivity]
    have hhigh_mul : uniformFairLR n k * Real.sqrt (2 * (n : ℝ) / Real.pi) ≤
        Real.exp ((n : ℝ) / 2 * binaryEntropyExcess z) := by
      have h := mul_le_mul_of_nonneg_right hsand.2 (Real.sqrt_nonneg (2 * (n : ℝ) / Real.pi))
      have hrhs : Real.sqrt (Real.pi / (2 * (n : ℝ))) *
            Real.sqrt (((1 + 2 / (5 * (n : ℝ))) ^ 2 - z ^ 2) / (1 + 1 / (n : ℝ)) ^ 2) *
            Real.exp ((n : ℝ) / 2 * binaryEntropyExcess z) * Real.sqrt (2 * (n : ℝ) / Real.pi) =
          Real.sqrt (((1 + 2 / (5 * (n : ℝ))) ^ 2 - z ^ 2) / (1 + 1 / (n : ℝ)) ^ 2) *
            Real.exp ((n : ℝ) / 2 * binaryEntropyExcess z) := by
        linear_combination Real.sqrt (((1 + 2 / (5 * (n : ℝ))) ^ 2 - z ^ 2) /
          (1 + 1 / (n : ℝ)) ^ 2) * Real.exp ((n : ℝ) / 2 * binaryEntropyExcess z) * hcancel
      calc uniformFairLR n k * Real.sqrt (2 * (n : ℝ) / Real.pi) ≤ _ := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos _).le
        _ = _ := one_mul _
    have hlog := Real.log_le_log hlr_pos hhigh_mul; rw [Real.log_exp] at hlog
    have hnf := mul_le_mul_of_nonneg_left (binaryEntropyExcess_le_two_ninths_bound hz.le)
      (by positivity : 0 ≤ (n : ℝ) / 2)
    have hmain : (n : ℝ) / 2 * (z ^ 2 + z ^ 4 / 6 + 2 / 9 * z ^ 6) =
        u ^ 2 / 2 + u ^ 2 * z ^ 2 / 12 + u ^ 2 * z ^ 4 / 9 := by
      linear_combination (1 / 2 + z ^ 2 / 12 + z ^ 4 / 9) * hnz2
    linarith

/-- Repaired double-sided bound in terms of $\varepsilon \in (0, 1)$, keeping the exact middle
term $-u^4 / (12 n) = -u^2 z^2 / 12$ ($1 \le n$, $k \le n$, $|u| \le \varepsilon \sqrt{n}$). -/
theorem uniformFairLR_log_bounds_repaired {n k : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hk : k ≤ n)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hu : |fairStdDevScore n k| ≤ ε * Real.sqrt n) :
    let u := fairStdDevScore n k
    (-(1 / 2) * (ε ^ 2 / (1 - ε ^ 2)) - 11 / (10 * (n : ℝ)) ≤
        Real.log (uniformFairLR n k * Real.sqrt (2 * (n : ℝ) / Real.pi)) - u ^ 2 / 2 -
          u ^ 4 / (12 * (n : ℝ))) ∧
      (Real.log (uniformFairLR n k * Real.sqrt (2 * (n : ℝ) / Real.pi)) - u ^ 2 / 2 -
          u ^ 4 / (12 * (n : ℝ)) ≤ u ^ 2 * ε ^ 4 / 9) := by
  intro u; set z := u / Real.sqrt n; have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hz_le_ε : |z| ≤ ε := by
    dsimp only [z]; rw [abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]; exact hu
  have hex := uniformFairLR_log_bounds_exact hn hk (lt_of_le_of_lt hz_le_ε hε1)
  have hz2_le : z ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs z, ← sq_abs ε, abs_of_pos hε0]
    exact sq_le_sq' (by linarith [abs_nonneg z]) hz_le_ε
  have hz4_le : z ^ 4 ≤ ε ^ 4 := by
    rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, show ε ^ 4 = (ε ^ 2) ^ 2 by ring]
    exact sq_le_sq' (by linarith [sq_nonneg z, sq_nonneg ε]) hz2_le
  have hfrac_le : z ^ 2 / (1 - z ^ 2) ≤ ε ^ 2 / (1 - ε ^ 2) := by
    rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
  have hmid_eq : u ^ 2 * (u / Real.sqrt n) ^ 2 / 12 = u ^ 4 / (12 * (n : ℝ)) := by
    rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
  dsimp only at hex; rw [show fairStdDevScore n k = u from rfl, hmid_eq] at hex
  refine ⟨by linarith [hex.1], ?_⟩
  have hup := mul_le_mul_of_nonneg_left hz4_le (sq_nonneg u)
  dsimp only [z] at hup; linarith [hex.2]
/-- Upper bound for the log likelihood ratio ($1 \le n$, $k \le n$, $\varepsilon \in (0, 1)$,
$|u| \le \varepsilon \sqrt{n}$). -/
theorem uniformFairLR_log_upper_bound {n k : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hk : k ≤ n)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hu : |fairStdDevScore n k| ≤ ε * Real.sqrt n) :
    let u := fairStdDevScore n k
    Real.log (uniformFairLR n k * Real.sqrt (2 * (n : ℝ) / Real.pi)) - u ^ 2 / 2 -
      u ^ 2 * ε ^ 2 / 12 ≤ u ^ 2 * ε ^ 4 / 9 := by
  intro u; have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hrep := (uniformFairLR_log_bounds_repaired hn hk hε0 hε1 hu).2
  have hu2_le : u ^ 2 ≤ ε ^ 2 * (n : ℝ) := by
    have hsq := sq_le_sq' (by linarith [abs_nonneg u, mul_nonneg hε0.le (Real.sqrt_nonneg n)]) hu
    rwa [sq_abs, mul_pow, Real.sq_sqrt hn_pos.le] at hsq
  have hmid_le : u ^ 4 / (12 * (n : ℝ)) ≤ u ^ 2 * ε ^ 2 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg u]
  linarith
/-- Exact boundary equality specialization of the double-sided log likelihood ratio bound when
$|u| = \varepsilon \sqrt{n}$ ($1 \le n$, $k \le n$, $\varepsilon \in (0, 1)$). -/
theorem uniformFairLR_log_bounds_of_abs_eq {n k : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hk : k ≤ n)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hu : |fairStdDevScore n k| = ε * Real.sqrt n) :
    let u := fairStdDevScore n k
    (-(1 / 2) * (ε ^ 2 / (1 - ε ^ 2)) - 11 / (10 * (n : ℝ)) ≤
        Real.log (uniformFairLR n k * Real.sqrt (2 * (n : ℝ) / Real.pi)) - u ^ 2 / 2 -
          u ^ 2 * ε ^ 2 / 12) ∧
      (Real.log (uniformFairLR n k * Real.sqrt (2 * (n : ℝ) / Real.pi)) - u ^ 2 / 2 -
          u ^ 2 * ε ^ 2 / 12 ≤ u ^ 2 * ε ^ 4 / 9) := by
  intro u; have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hrep := uniformFairLR_log_bounds_repaired hn hk hε0 hε1 hu.le; dsimp only at hrep
  have hu2_eq : u ^ 2 = ε ^ 2 * (n : ℝ) := by
    have hsq := congrArg (· ^ 2) hu; rwa [sq_abs, mul_pow, Real.sq_sqrt hn_pos.le] at hsq
  have hmid_eq : (fairStdDevScore n k) ^ 4 / (12 * (n : ℝ)) = u ^ 2 * ε ^ 2 / 12 := by
    change u ^ 4 / (12 * (n : ℝ)) = u ^ 2 * ε ^ 2 / 12
    rw [show u ^ 4 = u ^ 2 * (ε ^ 2 * (n : ℝ)) by rw [← hu2_eq]; ring]; field_simp [hn_pos.ne']
  rwa [hmid_eq] at hrep
/-- Counterexample showing that replacing $-u^4 / (12 n)$ with $-u^2 \varepsilon^2 / 12$ in the
lower bound fails for $|u| < \varepsilon \sqrt{n}$ ($n = 10000$, $k = 4500$,
$\varepsilon = 1/2$). -/
theorem uniformFairLR_literal_lower_bound_counterexample :
    let n : ℕ := 10000; let k : ℕ := 4500; let ε : ℝ := 1 / 2; let u : ℝ := fairStdDevScore n k
    0 < ε ∧ ε < 1 ∧ |u| ≤ ε * Real.sqrt n ∧
      Real.log (uniformFairLR n k * Real.sqrt (2 * (n : ℝ) / Real.pi)) - u ^ 2 / 2 -
        u ^ 2 * ε ^ 2 / 12 < -(1 / 2) * (ε ^ 2 / (1 - ε ^ 2)) - 11 / (10 * (n : ℝ)) := by
  intro n k ε u
  have hsqrt : Real.sqrt (10000 : ℝ) = 100 := by
    rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hu_eq : u = 10 := by
    dsimp only [u, n, k]; rw [fairStdDevScore_def]; push_cast; rw [hsqrt]; norm_num
  have hu_le : |u| ≤ ε * Real.sqrt n := by
    dsimp only [n, ε]; rw [hu_eq]; push_cast; rw [hsqrt]; norm_num
  refine ⟨by norm_num [ε], by norm_num [ε], hu_le, ?_⟩
  have hz : |fairStdDevScore n k / Real.sqrt n| < 1 := by
    change |u / Real.sqrt n| < 1; dsimp only [n]; rw [hu_eq]; push_cast; rw [hsqrt]; norm_num
  have hup := (uniformFairLR_log_bounds_exact (n := n) (k := k) (by norm_num) (by norm_num) hz).2
  rw [show fairStdDevScore n k / Real.sqrt n = 1 / 10 by
    change u / Real.sqrt n = _; dsimp only [n]; rw [hu_eq]; push_cast; rw [hsqrt]; norm_num] at hup
  have hup' : Real.log (uniformFairLR n k * Real.sqrt (2 * (n : ℝ) / Real.pi)) - u ^ 2 / 2 ≤
      100 * (1 / 10 : ℝ) ^ 2 / 12 + 100 * (1 / 10 : ℝ) ^ 4 / 9 := by
    change _ - fairStdDevScore n k ^ 2 / 2 ≤ _; rw [show fairStdDevScore n k = u from rfl, hu_eq]
      at hup ⊢; linarith
  rw [show u ^ 2 * ε ^ 2 / 12 = 25 / 12 by dsimp only [ε]; rw [hu_eq]; norm_num,
    show -(1 / 2) * (ε ^ 2 / (1 - ε ^ 2)) - 11 / (10 * (n : ℝ)) = -1 / 6 - 11 / 100000 by
      dsimp only [ε, n]; push_cast; norm_num]; linarith
/-- Concrete intended-domain witness at $n = 100$, $k = 40$, $\varepsilon = 1/5$. -/
theorem uniformFairLR_witness_100_40 :
    let n : ℕ := 100; let k : ℕ := 40; let ε : ℝ := 1 / 5; let u : ℝ := fairStdDevScore n k
    u = 2 ∧ |u| = ε * Real.sqrt n ∧
      (-(1 / 2) * (ε ^ 2 / (1 - ε ^ 2)) - 11 / (10 * (n : ℝ)) ≤
        Real.log (uniformFairLR n k * Real.sqrt (2 * (n : ℝ) / Real.pi)) - u ^ 2 / 2 -
          u ^ 2 * ε ^ 2 / 12) ∧
      (Real.log (uniformFairLR n k * Real.sqrt (2 * (n : ℝ) / Real.pi)) - u ^ 2 / 2 -
          u ^ 2 * ε ^ 2 / 12 ≤ u ^ 2 * ε ^ 4 / 9) := by
  intro n k ε u
  have hsqrt : Real.sqrt (100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hu_eq : u = 2 := by
    dsimp only [u, n, k]; rw [fairStdDevScore_def]; push_cast; rw [hsqrt]; norm_num
  have habs : |u| = ε * Real.sqrt n := by
    dsimp only [n, ε]; rw [hu_eq]; push_cast; rw [hsqrt]; norm_num
  exact ⟨hu_eq, habs, uniformFairLR_log_bounds_of_abs_eq (n := n) (k := k) (ε := ε)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) habs⟩
/-- Asymptotic formula $\mathrm{LR}(n, k(n)) / \bigl(\sqrt{\pi / (2n)}\, e^{u_n^2 / 2}\bigr) \to 1$
as $n \to \infty$ when $k(n) \le n$ eventually and $u_n \to u_0$. -/
theorem tendsto_uniformFairLR_div_approx {k : ℕ → ℕ} {u₀ : ℝ} (hk : ∀ᶠ n in atTop, k n ≤ n)
    (hu : Tendsto (fun n ↦ fairStdDevScore n (k n)) atTop (𝓝 u₀)) :
    Tendsto (fun n ↦ uniformFairLR n (k n) /
      (Real.sqrt (Real.pi / (2 * (n : ℝ))) * Real.exp ((fairStdDevScore n (k n)) ^ 2 / 2)))
      atTop (𝓝 1) := by
  set u : ℕ → ℝ := fun n ↦ fairStdDevScore n (k n); set z : ℕ → ℝ := fun n ↦ u n / Real.sqrt n
  have hz_zero : Tendsto z atTop (𝓝 0) :=
    hu.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hz2_zero : Tendsto (fun n ↦ (z n) ^ 2) atTop (𝓝 0) := by simpa using hz_zero.pow 2
  have hz4_zero : Tendsto (fun n ↦ (z n) ^ 4) atTop (𝓝 0) := by simpa using hz_zero.pow 4
  have hu2 : Tendsto (fun n ↦ (u n) ^ 2) atTop (𝓝 (u₀ ^ 2)) := hu.pow 2
  have h12 : Tendsto (fun n : ℕ ↦ (u n) ^ 2 * (z n) ^ 2 / 12) atTop (𝓝 0) := by
    simpa using (hu2.mul hz2_zero).div_const 12
  have hden : Tendsto (fun n ↦ 1 - (z n) ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hz2_zero
  have h2 : Tendsto (fun n ↦ (1 / 2 : ℝ) * ((z n) ^ 2 / (1 - (z n) ^ 2))) atTop (𝓝 0) := by
    simpa using (hz2_zero.div hden one_ne_zero).const_mul (1 / 2 : ℝ)
  have h3 : Tendsto (fun n : ℕ ↦ (11 : ℝ) / (10 * (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 10))
  have hlow_lim : Tendsto (fun n : ℕ ↦ (u n) ^ 2 * (z n) ^ 2 / 12 -
      (1 / 2) * ((z n) ^ 2 / (1 - (z n) ^ 2)) - 11 / (10 * (n : ℝ))) atTop (𝓝 0) := by
    simpa using (h12.sub h2).sub h3
  have hhigh_lim : Tendsto (fun n : ℕ ↦ (u n) ^ 2 * (z n) ^ 2 / 12 + (u n) ^ 2 * (z n) ^ 4 / 9)
      atTop (𝓝 0) := by simpa using h12.add (by simpa using (hu2.mul hz4_zero).div_const 9)
  have hlog_lim : Tendsto (fun n : ℕ ↦
      Real.log (uniformFairLR n (k n) * Real.sqrt (2 * (n : ℝ) / Real.pi)) - (u n) ^ 2 / 2)
      atTop (𝓝 0) := by
    have hev_z : ∀ᶠ n in atTop, |z n| < 1 := by
      have h := hz_zero.abs; rw [abs_zero] at h; exact h.eventually (Iio_mem_nhds zero_lt_one)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, hk, hev_z] with n hn hkn hzn
      have hex := (uniformFairLR_log_bounds_exact hn hkn hzn).1
      dsimp only [u, z] at hex ⊢; linarith
    · filter_upwards [eventually_ge_atTop 1, hk, hev_z] with n hn hkn hzn
      have hex := (uniformFairLR_log_bounds_exact hn hkn hzn).2
      dsimp only [u, z] at hex ⊢; linarith
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp
      (Real.log (uniformFairLR n (k n) * Real.sqrt (2 * (n : ℝ) / Real.pi)) - (u n) ^ 2 / 2))
      atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hlog_lim
  refine hexp_lim.congr' ?_; filter_upwards [eventually_ge_atTop 1, hk] with n hn hkn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos := mul_pos (uniformFairLR_pos hkn)
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * (n : ℝ) / Real.pi))
  rw [Real.exp_sub, Real.exp_log hpos, show Real.sqrt (2 * (n : ℝ) / Real.pi) =
    (Real.sqrt (Real.pi / (2 * (n : ℝ))))⁻¹ by rw [← Real.sqrt_inv, inv_div]]
  have hs_ne : Real.sqrt (Real.pi / (2 * (n : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have he_ne : Real.exp ((u n) ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
  dsimp only [u] at he_ne ⊢; field_simp [hs_ne, he_ne]

/-- Strict rational lower bound $h_1(u) < \int_u^\infty e^{-x^2 / 2}\,\mathrm{d}x$ for $u > 0$. -/
theorem millsLower_lt_integral_exp_neg_sq_div_two {u : ℝ} (hu : 0 < u) :
    millsLower u < ∫ x in Set.Ioi u, Real.exp (-(x ^ 2 / 2)) := by
  have hg := div_add_one_lt_millsRatio u; rw [millsRatio_eq_exp_mul_integral] at hg
  have hmul := mul_lt_mul_of_pos_right hg (Real.exp_pos (-(u ^ 2 / 2)))
  have h1 : Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcancel : Real.exp (u ^ 2 / 2) * (∫ x in Set.Ioi u, Real.exp (-x ^ 2 / 2)) *
      Real.exp (-(u ^ 2 / 2)) = ∫ x in Set.Ioi u, Real.exp (-(x ^ 2 / 2)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [neg_div]]
    linear_combination (∫ x in Set.Ioi u, Real.exp (-(x ^ 2 / 2))) * h1
  rw [hcancel] at hmul; refine lt_of_eq_of_lt ?_ hmul
  rw [millsLower_def]; field_simp [hu.ne', (by positivity : u ^ 2 + 1 ≠ 0)]
/-- Strict rational upper bound $\int_u^\infty e^{-x^2 / 2}\,\mathrm{d}x < h_2(u)$ for $u > 0$. -/
theorem integral_exp_neg_sq_div_two_lt_millsUpper {u : ℝ} (hu : 0 < u) :
    ∫ x in Set.Ioi u, Real.exp (-(x ^ 2 / 2)) < millsUpper u := by
  let g : ℝ → ℝ := fun t ↦ millsUpper t - ∫ x in Set.Ioi t, Real.exp (-(x ^ 2 / 2))
  have hint_eq : ∀ t : ℝ, ∫ x in Set.Ioi t, Real.exp (-(x ^ 2 / 2)) =
      Real.sqrt (2 * Real.pi) * gaussianQ t := fun t ↦ by
    rw [gaussianQ_def, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne',
      one_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [neg_div]
  have hg_deriv : ∀ t > 0, HasDerivAt g
      ((-6 / (t ^ 2 * (t ^ 2 + 3) ^ 2)) * Real.exp (-(t ^ 2 / 2))) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 + 2) / (x * (x ^ 2 + 3)))
        ((2 * t * (t * (t ^ 2 + 3)) - (t ^ 2 + 2) * (3 * t ^ 2 + 3)) / (t * (t ^ 2 + 3)) ^ 2) t :=
      (by simpa using (hasDerivAt_pow 2 t).add_const 2 : HasDerivAt _ (2 * t) t).div
        (((hasDerivAt_id' t).mul ((hasDerivAt_pow 2 t).add_const 3)).congr_deriv (by ring))
        (by positivity)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)))
        (-t * Real.exp (-(t ^ 2 / 2))) t := by
      have harg : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-t) t :=
        ((hasDerivAt_pow 2 t).div_const 2).neg.congr_deriv
          (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
      exact harg.exp.congr_deriv (by ring)
    have hmU := (h1.mul h2).congr_of_eventuallyEq (f₁ := millsUpper) (by
      filter_upwards [eventually_gt_nhds ht] with x hx; simp only [Pi.mul_apply, millsUpper_def]
      field_simp [hx.ne', (by positivity : x ^ 2 + 3 ≠ 0)])
    have hQ : HasDerivAt (fun x : ℝ ↦ ∫ y in Set.Ioi x, Real.exp (-(y ^ 2 / 2)))
        (-Real.exp (-(t ^ 2 / 2))) t := by
      rw [funext hint_eq]
      refine ((hasDerivAt_gaussianQ t).const_mul (Real.sqrt (2 * Real.pi))).congr_deriv ?_
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      field_simp [(Real.sqrt_pos.mpr (by positivity) : 0 < Real.sqrt (2 * Real.pi)).ne']
    exact (hmU.sub hQ).congr_deriv (by field_simp [ht.ne', (by positivity : t ^ 2 + 3 ≠ 0)]; ring)
  have hanti : StrictAntiOn g (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioi] at ht; rw [(hg_deriv t ht).deriv]; have ht_pos : 0 < t := ht
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (by positivity))
      (Real.exp_pos _)
  have hg_zero : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto millsUpper atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (millsUpper_nonneg ht.le), millsUpper_def]
      have hf : (t ^ 2 + 2) / (t ^ 2 + 3) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have he : Real.exp (-(t ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      calc (t ^ 2 + 2) / (t ^ 2 + 3) * (1 / t) * Real.exp (-(t ^ 2 / 2))
          ≤ 1 * (1 / t) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hf (by positivity)) he
              (Real.exp_pos _).le (by positivity)
        _ = 1 / t := by ring
    have h2 : Tendsto (fun t : ℝ ↦ ∫ x in Set.Ioi t, Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
      rw [funext hint_eq]; simpa using tendsto_gaussianQ_atTop.const_mul (Real.sqrt (2 * Real.pi))
    simpa using h1.sub h2
  have hu1 : u + 1 ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
  have hg_ge : 0 ≤ g (u + 1) := le_of_tendsto hg_zero (eventually_atTop.mpr ⟨u + 1, fun y hy ↦
    hanti.antitoneOn hu1 (mem_Ioi.mpr (by linarith)) hy⟩)
  exact sub_pos.mp (lt_of_le_of_lt hg_ge (hanti (mem_Ioi.mpr hu) hu1 (lt_add_one u)))
/-- Asymptotic equivalence $2 Q(|u|) / \bigl(\sqrt{2 / (\pi u^2)}\, e^{-u^2 / 2}\bigr) \to 1$ as
$u \to +\infty$. -/
theorem tendsto_twoSidedNormalPValue_div_approx :
    Tendsto (fun u : ℝ ↦ twoSidedNormalPValue u /
      (Real.sqrt (2 / (Real.pi * u ^ 2)) * Real.exp (-(u ^ 2 / 2)))) atTop (𝓝 1) := by
  refine tendsto_mul_millsRatio_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [twoSidedNormalPValue_def, abs_of_pos hu, gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
    TauCeti.Probability.gaussianPDFReal_zero_one, show Real.sqrt (2 / (Real.pi * u ^ 2)) =
      Real.sqrt (2 / Real.pi) / u by rw [Real.sqrt_div zero_le_two, Real.sqrt_mul Real.pi_pos.le,
        Real.sqrt_sq hu.le, Real.sqrt_div zero_le_two, div_div]]
  have hconst : 2 * (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 / Real.pi) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_pos.ne']
  have hsp : Real.sqrt (2 / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp : Real.exp (-(u ^ 2 / 2)) ≠ 0 := (Real.exp_pos _).ne'
  rw [show 2 * (millsRatio u * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)))) =
      (2 * (Real.sqrt (2 * Real.pi))⁻¹) * millsRatio u * Real.exp (-(u ^ 2 / 2)) by ring, hconst]
  field_simp [hu.ne', hsp, hexp]

/-- Strict lower bound $\ln x - \ln(\ln x) < W_0(x)$ for $x > e$. -/
theorem log_sub_log_log_lt_lambertW {x : ℝ} (hx : Real.exp 1 < x) :
    Real.log x - Real.log (Real.log x) < Real.lambertW x := by
  have hx_pos : 0 < x := (Real.exp_pos 1).trans hx
  have hlog_gt : 1 < Real.log x := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hx
  have hlog_pos : 0 < Real.log x := zero_lt_one.trans hlog_gt
  have hloglog_pos : 0 < Real.log (Real.log x) := Real.log_pos hlog_gt
  have hmul_lt : (Real.log x - Real.log (Real.log x)) *
      Real.exp (Real.log x - Real.log (Real.log x)) < x := by
    rw [Real.exp_sub, Real.exp_log hx_pos, Real.exp_log hlog_pos]
    have hpos : 0 < x * (Real.log (Real.log x) / Real.log x) := by positivity
    have hid : (Real.log x - Real.log (Real.log x)) * (x / Real.log x) =
        x - x * (Real.log (Real.log x) / Real.log x) := by field_simp [hlog_pos.ne']
    linarith
  refine lt_of_le_of_ne (Real.log_sub_log_log_le_lambertW hx.le) fun heq ↦ ?_
  have hwew := Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1)] : -Real.exp (-1) ≤ x)
  rw [← heq] at hwew; linarith
/-- Strict upper bound $W_0(x) < \ln x - \ln(\ln x - \ln(\ln x))$ for $x > e$. -/
theorem lambertW_lt_log_sub_log_sub_log_log {x : ℝ} (hx : Real.exp 1 < x) :
    Real.lambertW x < Real.log x - Real.log (Real.log x - Real.log (Real.log x)) := by
  have hx_pos : 0 < x := (Real.exp_pos 1).trans hx
  have hlog_pos : 0 < Real.log x :=
    zero_lt_one.trans (by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hx)
  have hdiff_pos : 0 < Real.log x - Real.log (Real.log x) := by
    linarith [Real.log_le_sub_one_of_pos hlog_pos]
  linarith [Real.log_lt_log hdiff_pos (log_sub_log_log_lt_lambertW hx),
    Real.lambertW_add_log_eq_log hx_pos]

private lemma millsFifthLower_lt_integral_exp_neg_sq_div_two {u : ℝ} (hu : 0 < u) :
    ((u ^ 5 + 14 * u ^ 3 + 33 * u) / (u ^ 6 + 15 * u ^ 4 + 45 * u ^ 2 + 15)) *
        Real.exp (-(u ^ 2 / 2)) <
      ∫ x in Set.Ioi u, Real.exp (-(x ^ 2 / 2)) := by
  let P : ℝ → ℝ := fun t ↦ t ^ 5 + 14 * t ^ 3 + 33 * t
  let Q : ℝ → ℝ := fun t ↦ t ^ 6 + 15 * t ^ 4 + 45 * t ^ 2 + 15
  let g : ℝ → ℝ := fun t ↦ (∫ x in Set.Ioi t, Real.exp (-(x ^ 2 / 2))) -
    (P t / Q t) * Real.exp (-(t ^ 2 / 2))
  have hQ_pos : ∀ t : ℝ, 0 < Q t := fun t ↦ by dsimp only [Q]; positivity
  have hint_eq : ∀ t : ℝ, ∫ x in Set.Ioi t, Real.exp (-(x ^ 2 / 2)) =
      Real.sqrt (2 * Real.pi) * gaussianQ t := fun t ↦ by
    rw [gaussianQ_def, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne',
      one_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [neg_div]
  have hg_deriv : ∀ t > 0, HasDerivAt g ((-720 / (Q t) ^ 2) * Real.exp (-(t ^ 2 / 2))) t := by
    intro t _
    have hP : HasDerivAt P (5 * t ^ 4 + 42 * t ^ 2 + 33) t := by
      dsimp only [P]
      refine (((hasDerivAt_pow 5 t).add ((hasDerivAt_pow 3 t).const_mul 14)).add
        ((hasDerivAt_id' t).const_mul 33)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
    have hQ : HasDerivAt Q (6 * t ^ 5 + 60 * t ^ 3 + 90 * t) t := by
      dsimp only [Q]
      refine ((((hasDerivAt_pow 6 t).add ((hasDerivAt_pow 4 t).const_mul 15)).add
        ((hasDerivAt_pow 2 t).const_mul 45)).add_const 15).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)))
        (-t * Real.exp (-(t ^ 2 / 2))) t := by
      have harg : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-t) t :=
        ((hasDerivAt_pow 2 t).div_const 2).neg.congr_deriv
          (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
      exact harg.exp.congr_deriv (by ring)
    have hI : HasDerivAt (fun x : ℝ ↦ ∫ y in Set.Ioi x, Real.exp (-(y ^ 2 / 2)))
        (-Real.exp (-(t ^ 2 / 2))) t := by
      rw [funext hint_eq]
      refine ((hasDerivAt_gaussianQ t).const_mul (Real.sqrt (2 * Real.pi))).congr_deriv ?_
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      field_simp [(Real.sqrt_pos.mpr (by positivity) : 0 < Real.sqrt (2 * Real.pi)).ne']
    refine (hI.sub ((hP.div hQ (hQ_pos t).ne').mul hexp)).congr_deriv ?_
    have hQi := (hQ_pos t).ne'
    simp only [Pi.div_apply, P, Q] at hQi ⊢
    field_simp [hQi]; ring
  have hanti : StrictAntiOn g (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioi] at ht; rw [(hg_deriv t ht).deriv]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (pow_pos (hQ_pos t) 2))
      (Real.exp_pos _)
  have hg_zero : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ ∫ x in Set.Ioi t, Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
      rw [funext hint_eq]; simpa using tendsto_gaussianQ_atTop.const_mul (Real.sqrt (2 * Real.pi))
    have h2 : Tendsto (fun t : ℝ ↦ (P t / Q t) * Real.exp (-(t ^ 2 / 2))) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const two_pos))
      refine squeeze_zero_norm' ?_ hexp0
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hPt_nn : 0 ≤ P t := by dsimp only [P]; positivity
      have hPQ_le : P t / Q t ≤ 1 := (div_le_one (hQ_pos t)).mpr (by
        dsimp only [P, Q]
        nlinarith [pow_le_pow_right₀ ht (by omega : 5 ≤ 6),
          pow_le_pow_right₀ ht (by omega : 3 ≤ 4), pow_le_pow_right₀ ht (by omega : 1 ≤ 2)])
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hPt_nn (hQ_pos t).le) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le hPQ_le
    simpa using h1.sub h2
  have hu1 : u + 1 ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
  have hg_ge : 0 ≤ g (u + 1) := le_of_tendsto hg_zero (eventually_atTop.mpr ⟨u + 1, fun y hy ↦
    hanti.antitoneOn hu1 (mem_Ioi.mpr (by linarith)) hy⟩)
  exact sub_pos.mp (lt_of_le_of_lt hg_ge (hanti (mem_Ioi.mpr hu) hu1 (lt_add_one u)))

private lemma twoSidedNormalPValue_approx_div_bounds {u : ℝ} (hu : u ≠ 0) :
    1 < (Real.sqrt (2 / (Real.pi * u ^ 2)) * Real.exp (-(u ^ 2 / 2))) /
        twoSidedNormalPValue u ∧
      (Real.sqrt (2 / (Real.pi * u ^ 2)) * Real.exp (-(u ^ 2 / 2))) /
        twoSidedNormalPValue u <
        (u ^ 6 + 15 * u ^ 4 + 45 * u ^ 2 + 15) / (u ^ 6 + 14 * u ^ 4 + 33 * u ^ 2) := by
  set a : ℝ := |u|
  have ha : 0 < a := abs_pos.mpr hu
  have ha2 : a ^ 2 = u ^ 2 := sq_abs u
  have hp_int : twoSidedNormalPValue u =
      Real.sqrt (2 / Real.pi) * ∫ x in Set.Ioi a, Real.exp (-(x ^ 2 / 2)) := by
    rw [twoSidedNormalPValue_def, gaussianQ_def]
    have hconst : 2 * (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 / Real.pi) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_pos.ne']
    rw [← mul_assoc, hconst]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [neg_div]
  have hnum : Real.sqrt (2 / (Real.pi * u ^ 2)) * Real.exp (-(u ^ 2 / 2)) =
      Real.sqrt (2 / Real.pi) * ((1 / a) * Real.exp (-(a ^ 2 / 2))) := by
    rw [← ha2, Real.sqrt_div zero_le_two, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq ha.le,
      Real.sqrt_div zero_le_two]
    field_simp [ha.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hup := integral_exp_neg_sq_div_two_lt_millsUpper ha
  have hlo := millsFifthLower_lt_integral_exp_neg_sq_div_two ha
  have hsp : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hint_pos : 0 < ∫ x in Set.Ioi a, Real.exp (-(x ^ 2 / 2)) :=
    lt_trans (millsLower_pos ha) (millsLower_lt_integral_exp_neg_sq_div_two ha)
  rw [hnum, hp_int, mul_div_mul_left _ _ hsp.ne']
  constructor
  · rw [one_lt_div hint_pos]
    refine hup.trans ?_
    rw [millsUpper_def]
    have : (a ^ 2 + 2) / (a ^ 2 + 3) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith [show 0 < (1 / a) * Real.exp (-(a ^ 2 / 2)) by positivity]
  · rw [div_lt_iff₀ hint_pos]
    have hpos_den : 0 < u ^ 6 + 14 * u ^ 4 + 33 * u ^ 2 := by
      rw [← ha2, show u ^ 6 = (a ^ 2) ^ 3 by rw [ha2]; ring,
        show u ^ 4 = (a ^ 2) ^ 2 by rw [ha2]; ring]; positivity
    have hpos_num : 0 < u ^ 6 + 15 * u ^ 4 + 45 * u ^ 2 + 15 := by positivity
    rw [← div_lt_iff₀' (div_pos hpos_num hpos_den)]
    refine lt_of_le_of_lt ?_ hlo
    apply le_of_eq
    have ha6 : u ^ 6 = a ^ 6 := by rw [show u ^ 6 = (u ^ 2) ^ 3 by ring, ← ha2]; ring
    have ha4 : u ^ 4 = a ^ 4 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← ha2]; ring
    rw [ha6, ha4, ← ha2]
    field_simp [ha.ne', (by positivity : a ^ 6 + 15 * a ^ 4 + 45 * a ^ 2 + 15 ≠ 0),
      (by positivity : a ^ 6 + 14 * a ^ 4 + 33 * a ^ 2 ≠ 0)]

/-- For $|u| \ge 2$, the relative error of the Gaussian tail approximation `\eqref{pv approx}` is
strictly positive and less than $19\%$ (`LRvsPvalR2.tex`, lines 879–883). -/
theorem twoSidedNormalPValue_approx_relError_lt_nineteen_percent {u : ℝ} (hu : 2 ≤ |u|) :
    0 < (Real.sqrt (2 / (Real.pi * u ^ 2)) * Real.exp (-(u ^ 2 / 2)) - twoSidedNormalPValue u) /
          twoSidedNormalPValue u ∧
      (Real.sqrt (2 / (Real.pi * u ^ 2)) * Real.exp (-(u ^ 2 / 2)) - twoSidedNormalPValue u) /
          twoSidedNormalPValue u < 19 / 100 := by
  have hu_ne : u ≠ 0 := abs_pos.mp (lt_of_lt_of_le two_pos hu)
  obtain ⟨hgt, hlt⟩ := twoSidedNormalPValue_approx_div_bounds hu_ne
  rw [sub_div, div_self (twoSidedNormalPValue_pos u).ne']
  refine ⟨by linarith, ?_⟩
  have hw : 0 ≤ u ^ 2 - 4 := by
    have := sq_le_sq.mpr (by rwa [abs_of_pos two_pos] : |2| ≤ |u|)
    linarith
  have hrat : (u ^ 6 + 15 * u ^ 4 + 45 * u ^ 2 + 15) / (u ^ 6 + 14 * u ^ 4 + 33 * u ^ 2) - 1 <
      19 / 100 := by
    have hu2_pos : 0 < u ^ 2 := sq_pos_of_ne_zero hu_ne
    have hden : 0 < u ^ 6 + 14 * u ^ 4 + 33 * u ^ 2 := by positivity
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hden]
    have hid : (19 / 100 + 1) * (u ^ 6 + 14 * u ^ 4 + 33 * u ^ 2) -
        (u ^ 6 + 15 * u ^ 4 + 45 * u ^ 2 + 15) =
        (19 * (u ^ 2 - 4) ^ 3 + 394 * (u ^ 2 - 4) ^ 2 + 1667 * (u ^ 2 - 4) + 80) / 100 := by ring
    have hpos_r : 0 < (19 * (u ^ 2 - 4) ^ 3 + 394 * (u ^ 2 - 4) ^ 2 + 1667 * (u ^ 2 - 4) + 80) /
        100 := by positivity
    linarith
  linarith

/-- For $|u| \ge 3$, the relative error of the Gaussian tail approximation `\eqref{pv approx}` is
strictly positive and less than $10\%$ (`LRvsPvalR2.tex`, lines 879–883). -/
theorem twoSidedNormalPValue_approx_relError_lt_ten_percent {u : ℝ} (hu : 3 ≤ |u|) :
    0 < (Real.sqrt (2 / (Real.pi * u ^ 2)) * Real.exp (-(u ^ 2 / 2)) - twoSidedNormalPValue u) /
          twoSidedNormalPValue u ∧
      (Real.sqrt (2 / (Real.pi * u ^ 2)) * Real.exp (-(u ^ 2 / 2)) - twoSidedNormalPValue u) /
          twoSidedNormalPValue u < 10 / 100 := by
  have hu_ne : u ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) hu)
  obtain ⟨hgt, hlt⟩ := twoSidedNormalPValue_approx_div_bounds hu_ne
  rw [sub_div, div_self (twoSidedNormalPValue_pos u).ne']
  refine ⟨by linarith, ?_⟩
  have hw : 0 ≤ u ^ 2 - 9 := by
    have := sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 3)] : |3| ≤ |u|)
    linarith
  have hrat : (u ^ 6 + 15 * u ^ 4 + 45 * u ^ 2 + 15) / (u ^ 6 + 14 * u ^ 4 + 33 * u ^ 2) - 1 <
      10 / 100 := by
    have hu2_pos : 0 < u ^ 2 := sq_pos_of_ne_zero hu_ne
    have hden : 0 < u ^ 6 + 14 * u ^ 4 + 33 * u ^ 2 := by positivity
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hden]
    have hid : (10 / 100 + 1) * (u ^ 6 + 14 * u ^ 4 + 33 * u ^ 2) -
        (u ^ 6 + 15 * u ^ 4 + 45 * u ^ 2 + 15) =
        (10 * (u ^ 2 - 9) ^ 3 + 310 * (u ^ 2 - 9) ^ 2 + 2280 * (u ^ 2 - 9) + 1200) / 100 := by
      ring
    have hpos_r : 0 < (10 * (u ^ 2 - 9) ^ 3 + 310 * (u ^ 2 - 9) ^ 2 + 2280 * (u ^ 2 - 9) +
        1200) / 100 := by positivity
    linarith
  linarith

/-- For $u \ne 0$ and $p = 2\Phi(-|u|)$, we have the strict inequality
$u^2 e^{u^2} < \frac{2}{\pi p^2}$ and hence $u^2 < W_0\bigl(\frac{2}{\pi p^2}\bigr)$
(`LRvsPvalR2.tex`, lines 885–895). -/
theorem sq_lt_lambertW_two_div_pi_mul_sq_twoSidedNormalPValue {u : ℝ} (hu : u ≠ 0) :
    let p := twoSidedNormalPValue u
    u ^ 2 * Real.exp (u ^ 2) < 2 / (Real.pi * p ^ 2) ∧
      u ^ 2 < Real.lambertW (2 / (Real.pi * p ^ 2)) := by
  intro p
  have hp_pos : 0 < p := twoSidedNormalPValue_pos u
  have hgt := (twoSidedNormalPValue_approx_div_bounds hu).1
  have hlt_p : p < Real.sqrt (2 / (Real.pi * u ^ 2)) * Real.exp (-(u ^ 2 / 2)) :=
    (one_lt_div hp_pos).mp hgt
  have hsq : p ^ 2 < (2 / (Real.pi * u ^ 2)) * Real.exp (-(u ^ 2)) := by
    have hpow := pow_lt_pow_left₀ hlt_p hp_pos.le (by norm_num : 2 ≠ 0)
    rwa [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
      show (2 : ℕ) * -(u ^ 2 / 2) = -(u ^ 2) by push_cast; ring] at hpow
  have hu2_pos : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  have hexp_lt : u ^ 2 * Real.exp (u ^ 2) < 2 / (Real.pi * p ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hsq
      (mul_pos Real.pi_pos (mul_pos hu2_pos (Real.exp_pos (u ^ 2))))
    have hrhs : 2 / (Real.pi * u ^ 2) * Real.exp (-u ^ 2) *
        (Real.pi * (u ^ 2 * Real.exp (u ^ 2))) = 2 := by
      rw [Real.exp_neg]; field_simp [Real.pi_pos.ne', hu2_pos.ne', (Real.exp_pos (u ^ 2)).ne']
    rw [hrhs] at hmul; linarith
  refine ⟨hexp_lt, ?_⟩
  have hnn : 0 ≤ u ^ 2 * Real.exp (u ^ 2) := by positivity
  have hdom1 : -Real.exp (-1) ≤ u ^ 2 * Real.exp (u ^ 2) := by linarith [Real.exp_pos (-1)]
  have hdom2 : -Real.exp (-1) ≤ 2 / (Real.pi * p ^ 2) := by linarith
  have hw := Real.lambertW_strictMonoOn hdom1 hdom2 hexp_lt
  rwa [Real.lambertW_mul_exp_self (by linarith : -1 ≤ u ^ 2)] at hw

/-- Equivalence $\frac{2}{\pi p^2} > e \iff p < \sqrt{\frac{2}{\pi e}}$ for $p > 0$, giving the
validity threshold for applying `\eqref{W approx}` to $x = \frac{2}{\pi p^2}$ (`LRvsPvalR2.tex`,
line 910). -/
theorem exp_one_lt_two_div_pi_mul_sq_iff {p : ℝ} (hp : 0 < p) :
    Real.exp 1 < 2 / (Real.pi * p ^ 2) ↔ p < Real.sqrt (2 / (Real.pi * Real.exp 1)) := by
  rw [lt_div_iff₀ (by positivity), show Real.exp 1 * (Real.pi * p ^ 2) =
    (Real.pi * Real.exp 1) * p ^ 2 by ring, ← lt_div_iff₀' (by positivity),
    Real.lt_sqrt hp.le]

/-- Asymptotic relation between $\sqrt{\pi / 2}\,e^{u^2 / 2}$ and
$\bigl(p(u) \sqrt{-\ln(\pi p(u)^2 / 2)}\bigr)^{-1}$ where $p(u) = 2 Q(|u|)$ as $u \to +\infty$. -/
theorem tendsto_uniformFairLR_approx_div_pValue_log_pi :
    Tendsto (fun u : ℝ ↦ (Real.sqrt (Real.pi / 2) * Real.exp (u ^ 2 / 2)) /
      (1 / (twoSidedNormalPValue u *
        Real.sqrt (-Real.log (Real.pi * (twoSidedNormalPValue u) ^ 2 / 2))))) atTop (𝓝 1) := by
  set p : ℝ → ℝ := twoSidedNormalPValue; have hp_ratio := tendsto_twoSidedNormalPValue_div_approx
  have hsq_ratio : Tendsto (fun u : ℝ ↦ (Real.pi * (p u) ^ 2 / 2) * (u ^ 2 * Real.exp (u ^ 2)))
      atTop (𝓝 1) := by
    have h := hp_ratio.pow 2; rw [one_pow] at h; refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    dsimp only [p]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
      show (2 : ℕ) * -(u ^ 2 / 2) = -(u ^ 2) by push_cast; ring, Real.exp_neg]
    field_simp [Real.pi_pos.ne', hu.ne', (Real.exp_pos (u ^ 2)).ne']
  have hlog_err : Tendsto (fun u : ℝ ↦ Real.log ((Real.pi * (p u) ^ 2 / 2) *
      (u ^ 2 * Real.exp (u ^ 2)))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hsq_ratio
  have hu2_top : Tendsto (fun u : ℝ ↦ u ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hlog_ratio : Tendsto (fun u : ℝ ↦ (-Real.log (Real.pi * (p u) ^ 2 / 2)) / u ^ 2)
      atTop (𝓝 1) := by
    have hlim : Tendsto (fun u : ℝ ↦ 1 + Real.log (u ^ 2) / u ^ 2 -
        Real.log ((Real.pi * (p u) ^ 2 / 2) * (u ^ 2 * Real.exp (u ^ 2))) / u ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.add ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
        hu2_top)).sub (hlog_err.div_atTop hu2_top)
    refine hlim.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hpp : 0 < Real.pi * (p u) ^ 2 / 2 := by
      have := twoSidedNormalPValue_pos u; dsimp only [p]; positivity
    rw [Real.log_mul hpp.ne' (by positivity), Real.log_mul (pow_pos hu 2).ne' (Real.exp_pos _).ne',
      Real.log_exp]; field_simp [hu.ne']; ring
  have hsqrt_log_ratio : Tendsto
      (fun u : ℝ ↦ Real.sqrt (-Real.log (Real.pi * (p u) ^ 2 / 2)) / u) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hlog_ratio; rw [Real.sqrt_one] at h
    refine h.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    dsimp only [Function.comp_apply]; rw [Real.sqrt_div' _ (sq_nonneg u), Real.sqrt_sq hu.le]
  have hprod : Tendsto (fun u : ℝ ↦ (p u / (Real.sqrt (2 / (Real.pi * u ^ 2)) *
      Real.exp (-(u ^ 2 / 2)))) * (Real.sqrt (-Real.log (Real.pi * (p u) ^ 2 / 2)) / u))
      atTop (𝓝 1) := by simpa using hp_ratio.mul hsqrt_log_ratio
  refine hprod.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hsq_eq : Real.sqrt (2 / (Real.pi * u ^ 2)) = (Real.sqrt (Real.pi / 2) * u)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have h2 : Real.sqrt (2 / (Real.pi * u ^ 2)) * Real.sqrt (Real.pi / 2) = u⁻¹ := by
      rw [← Real.sqrt_mul (by positivity), show 2 / (Real.pi * u ^ 2) * (Real.pi / 2) = (u⁻¹) ^ 2
        by field_simp [Real.pi_pos.ne', hu.ne'], Real.sqrt_sq (by positivity)]
    linear_combination u * h2 + inv_mul_cancel₀ hu.ne'
  rw [hsq_eq, Real.exp_neg]; dsimp only [p]
  field_simp [hu.ne', (Real.sqrt_pos.mpr (by positivity) : 0 < Real.sqrt (Real.pi / 2)).ne',
    (Real.exp_pos (u ^ 2 / 2)).ne']
/-- Simplified asymptotic relation between $\sqrt{\pi / 2}\,e^{u^2 / 2}$ and
$\bigl(p(u) \sqrt{-2 \ln p(u)}\bigr)^{-1}$ where $p(u) = 2 Q(|u|)$ as $u \to +\infty$. -/
theorem tendsto_uniformFairLR_approx_div_pValue_simple :
    Tendsto (fun u : ℝ ↦ (Real.sqrt (Real.pi / 2) * Real.exp (u ^ 2 / 2)) /
      (1 / (twoSidedNormalPValue u * Real.sqrt (-2 * Real.log (twoSidedNormalPValue u)))))
      atTop (𝓝 1) := by
  set p : ℝ → ℝ := twoSidedNormalPValue
  have hp_zero : Tendsto p atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by have h := tendsto_gaussianQ_atTop.const_mul 2; rw [mul_zero] at h; refine h.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        dsimp only [p]; rw [twoSidedNormalPValue_def, abs_of_pos hu],
      Eventually.of_forall fun u ↦ twoSidedNormalPValue_pos u⟩
  have hneg_log_top : Tendsto (fun u : ℝ ↦ -2 * Real.log (p u)) atTop atTop := by
    simpa [neg_mul] using (tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp hp_zero)).const_mul_atTop two_pos
  have hev_big := hneg_log_top.eventually_gt_atTop (max 1 (|Real.log (Real.pi / 2)| + 1))
  have hlog_exp_all : ∀ u : ℝ, -Real.log (Real.pi * (p u) ^ 2 / 2) =
      -2 * Real.log (p u) - Real.log (Real.pi / 2) := fun u ↦ by
    rw [show Real.pi * (p u) ^ 2 / 2 = (Real.pi / 2) * (p u) ^ 2 by ring,
      Real.log_mul (by positivity) (pow_pos (twoSidedNormalPValue_pos u) 2).ne', Real.log_pow]
    push_cast; ring
  have hlog_ratio : Tendsto
      (fun u : ℝ ↦ (-2 * Real.log (p u)) / (-Real.log (Real.pi * (p u) ^ 2 / 2))) atTop (𝓝 1) := by
    have hinv : Tendsto (fun u : ℝ ↦ 1 - Real.log (Real.pi / 2) / (-2 * Real.log (p u)))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hneg_log_top)
    have hinv' := hinv.inv₀ one_ne_zero; rw [inv_one] at hinv'; refine hinv'.congr' ?_
    filter_upwards [hev_big] with u hu
    set A : ℝ := -2 * Real.log (p u); set B : ℝ := Real.log (Real.pi / 2)
    have hpos_m2 : 0 < A := zero_lt_one.trans (lt_of_le_of_lt (le_max_left 1 _) hu)
    have hden_pos : 0 < A - B := by linarith [le_max_right (1 : ℝ) (|B| + 1), le_abs_self B]
    change (1 - B / A)⁻¹ = A / -Real.log (Real.pi * (p u) ^ 2 / 2)
    rw [hlog_exp_all u]; change (1 - B / A)⁻¹ = A / (A - B); field_simp [hpos_m2.ne', hden_pos.ne']
  have hsqrt_ratio : Tendsto (fun u : ℝ ↦ Real.sqrt (-2 * Real.log (p u)) /
      Real.sqrt (-Real.log (Real.pi * (p u) ^ 2 / 2))) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hlog_ratio; rw [Real.sqrt_one] at h
    refine h.congr' ?_; filter_upwards [hev_big] with u hu; dsimp only [Function.comp_apply]
    exact Real.sqrt_div (zero_lt_one.trans (lt_of_le_of_lt (le_max_left 1 _) hu)).le _
  have hprod : Tendsto (fun u : ℝ ↦ ((Real.sqrt (Real.pi / 2) * Real.exp (u ^ 2 / 2)) /
        (1 / (p u * Real.sqrt (-Real.log (Real.pi * (p u) ^ 2 / 2))))) *
      (Real.sqrt (-2 * Real.log (p u)) / Real.sqrt (-Real.log (Real.pi * (p u) ^ 2 / 2))))
      atTop (𝓝 1) := by simpa using tendsto_uniformFairLR_approx_div_pValue_log_pi.mul hsqrt_ratio
  refine hprod.congr' ?_; filter_upwards [hev_big] with u hu
  have hden_pos : 0 < -Real.log (Real.pi * (p u) ^ 2 / 2) := by
    rw [hlog_exp_all u]; linarith [le_abs_self (Real.log (Real.pi / 2)),
      le_max_right (1 : ℝ) (|Real.log (Real.pi / 2)| + 1)]
  have hs_ne : Real.sqrt (-Real.log (Real.pi * (p u) ^ 2 / 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr hden_pos).ne'
  dsimp only [p] at hs_ne ⊢; field_simp [hs_ne]

/-- Continuity-corrected Mills-ratio approximation
$\frac{v^2 + 1}{v^2 + 2} \frac{1}{v} e^{-v^2 / 2}$ from Remark 1 of `arXiv:2408.12905`. -/
def millsContCorr (v : ℝ) : ℝ := ((v ^ 2 + 1) / (v ^ 2 + 2)) * (1 / v) * Real.exp (-(v ^ 2 / 2))

/-- Definitional unfolding of `Papers.arxiv_2408_12905.millsContCorr`. -/
theorem millsContCorr_def (v : ℝ) :
    millsContCorr v = ((v ^ 2 + 1) / (v ^ 2 + 2)) * (1 / v) * Real.exp (-(v ^ 2 / 2)) := by rfl

/-- For `v > 0`, the continuity-corrected Mills approximation lies strictly between the lower and
upper Mills envelopes `millsLower v < millsContCorr v < millsUpper v`. -/
theorem millsLower_lt_millsContCorr_and_lt_millsUpper {v : ℝ} (hv : 0 < v) :
    millsLower v < millsContCorr v ∧ millsContCorr v < millsUpper v := by
  rw [millsLower_def, millsContCorr_def, millsUpper_def, mul_assoc, mul_assoc, mul_assoc]
  have h1 : v ^ 2 / (v ^ 2 + 1) < (v ^ 2 + 1) / (v ^ 2 + 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h2 : (v ^ 2 + 1) / (v ^ 2 + 2) < (v ^ 2 + 2) / (v ^ 2 + 3) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hpos : 0 < (1 / v) * Real.exp (-(v ^ 2 / 2)) := by positivity
  exact ⟨mul_lt_mul_of_pos_right h1 hpos, mul_lt_mul_of_pos_right h2 hpos⟩

/-- Asymptotic equivalence of `twoSidedNormalPValue v` and its continuity-corrected approximation
$\sqrt{2 / (\pi v^2)} \frac{v^2 + 1}{v^2 + 2} e^{-v^2 / 2}$ as `v → +∞`. -/
theorem tendsto_twoSidedNormalPValue_div_contCorr :
    Tendsto (fun v : ℝ ↦ twoSidedNormalPValue v /
      (Real.sqrt (2 / (Real.pi * v ^ 2)) * ((v ^ 2 + 1) / (v ^ 2 + 2)) *
        Real.exp (-(v ^ 2 / 2)))) atTop (𝓝 1) := by
  have hrat : Tendsto (fun v : ℝ ↦ (v ^ 2 + 2) / (v ^ 2 + 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun v : ℝ ↦ 1 + 1 / (v ^ 2 + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    refine hinv.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with v _
    field_simp [(by positivity : v ^ 2 + 1 ≠ 0)]; ring
  have hprod := tendsto_twoSidedNormalPValue_div_approx.mul hrat; rw [mul_one] at hprod
  refine hprod.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  have hs : Real.sqrt (2 / (Real.pi * v ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have he : Real.exp (-(v ^ 2 / 2)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hs, he, (by positivity : v ^ 2 + 1 ≠ 0), (by positivity : v ^ 2 + 2 ≠ 0)]

/-- Asymptotic equivalence of the continuity-corrected likelihood-ratio approximation
$\sqrt{\pi / (2n)}\, e^{(v + n^{-1/2})^2 / 2} \cdot e^{-1/(2n)}$ and
$\exp\bigl(\sqrt{-\ln(\pi p(v)^2 / 2) / n}\bigr) / \bigl(p(v) \sqrt{-n \ln(\pi p(v)^2 / 2)}\bigr)$
as $v \to +\infty$ for any fixed $n \ge 1$ (Remark 1 of `arXiv:2408.12905`). -/
theorem tendsto_contCorr_LR_approx_div_pValue {n : ℕ} (hn : 1 ≤ n) :
    let p := twoSidedNormalPValue
    Tendsto (fun v : ℝ ↦
      (Real.sqrt (Real.pi / (2 * (n : ℝ))) * Real.exp (v ^ 2 / 2 + v / Real.sqrt n)) /
        (Real.exp (Real.sqrt (-Real.log (Real.pi * (p v) ^ 2 / 2) / (n : ℝ))) /
          (p v * Real.sqrt (-(n : ℝ) * Real.log (Real.pi * (p v) ^ 2 / 2))))) atTop (𝓝 1) := by
  intro p; have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hp_zero : Tendsto p atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by have h := tendsto_gaussianQ_atTop.const_mul 2; rw [mul_zero] at h; refine h.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
        dsimp only [p]; rw [twoSidedNormalPValue_def, abs_of_pos hv],
      Eventually.of_forall fun v ↦ twoSidedNormalPValue_pos v⟩
  have hL_top : Tendsto (fun v : ℝ ↦ -Real.log (Real.pi * (p v) ^ 2 / 2)) atTop atTop := by
    have h1 : Tendsto (fun v : ℝ ↦ 2 * (-Real.log (p v)) + (-Real.log (Real.pi / 2)))
        atTop atTop :=
      ((tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hp_zero)).const_mul_atTop
        two_pos).atTop_add (tendsto_const_nhds (x := -Real.log (Real.pi / 2)))
    refine h1.congr fun v ↦ ?_
    rw [show Real.pi * (p v) ^ 2 / 2 = (Real.pi / 2) * (p v) ^ 2 by ring,
      Real.log_mul (by positivity) (pow_pos (twoSidedNormalPValue_pos v) 2).ne', Real.log_pow]
    push_cast; ring
  have hev_L := hL_top.eventually_gt_atTop (1 : ℝ)
  have hsq_ratio : Tendsto (fun v : ℝ ↦ (Real.pi * (p v) ^ 2 / 2) * (v ^ 2 * Real.exp (v ^ 2)))
      atTop (𝓝 1) := by
    have h := tendsto_twoSidedNormalPValue_div_approx.pow 2; rw [one_pow] at h; refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    dsimp only [p]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
      show (2 : ℕ) * -(v ^ 2 / 2) = -(v ^ 2) by push_cast; ring, Real.exp_neg]
    field_simp [Real.pi_pos.ne', hv.ne', (Real.exp_pos (v ^ 2)).ne']
  have hlog_err : Tendsto (fun v : ℝ ↦ Real.log ((Real.pi * (p v) ^ 2 / 2) *
      (v ^ 2 * Real.exp (v ^ 2)))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hsq_ratio
  have hnum_div : Tendsto (fun v : ℝ ↦ (Real.log (v ^ 2) -
      Real.log ((Real.pi * (p v) ^ 2 / 2) * (v ^ 2 * Real.exp (v ^ 2)))) / v) atTop (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ ↦ 2 * (Real.log v / v)) atTop (𝓝 0) := by
      simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 2
    have h2 : Tendsto (fun v : ℝ ↦ Real.log ((Real.pi * (p v) ^ 2 / 2) *
        (v ^ 2 * Real.exp (v ^ 2))) / v) atTop (𝓝 0) := hlog_err.div_atTop tendsto_id
    have h3 := h1.sub h2; rw [sub_zero] at h3
    refine h3.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with v _
    rw [Real.log_pow]; push_cast; ring
  have hdiff_zero : Tendsto (fun v : ℝ ↦ v - Real.sqrt (-Real.log (Real.pi * (p v) ^ 2 / 2)))
      atTop (𝓝 0) := by
    have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp hnum_div
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm)
    filter_upwards [eventually_gt_atTop (1 : ℝ), hev_L] with v hv hLv
    have hpv : 0 < p v := twoSidedNormalPValue_pos v
    set L : ℝ := -Real.log (Real.pi * (p v) ^ 2 / 2)
    have hsum_pos : 0 < v + Real.sqrt L := by positivity
    have hprod_eq : (v - Real.sqrt L) * (v + Real.sqrt L) =
        -(Real.log (v ^ 2) -
          Real.log ((Real.pi * (p v) ^ 2 / 2) * (v ^ 2 * Real.exp (v ^ 2)))) := by
      have hsq : v ^ 2 - L = (v - Real.sqrt L) * (v + Real.sqrt L) := by
        linear_combination Real.sq_sqrt (zero_lt_one.trans hLv).le
      rw [← hsq, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (pow_pos (by linarith) 2).ne' (Real.exp_pos _).ne', Real.log_exp]
      dsimp only [L]; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < v),
      le_div_iff₀ (by linarith : 0 < v)]
    have habs_eq : |v - Real.sqrt L| * (v + Real.sqrt L) = |Real.log (v ^ 2) -
        Real.log ((Real.pi * (p v) ^ 2 / 2) * (v ^ 2 * Real.exp (v ^ 2)))| := by
      rw [← abs_of_pos hsum_pos, ← abs_mul, hprod_eq, abs_neg]
    rw [← habs_eq]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg L]) (abs_nonneg _)
  have hexp_lim : Tendsto (fun v : ℝ ↦ Real.exp
      ((v - Real.sqrt (-Real.log (Real.pi * (p v) ^ 2 / 2))) / Real.sqrt n)) atTop (𝓝 1) := by
    have hd : Tendsto (fun v : ℝ ↦
        (v - Real.sqrt (-Real.log (Real.pi * (p v) ^ 2 / 2))) / Real.sqrt n) atTop (𝓝 0) := by
      simpa [zero_div] using hdiff_zero.div_const (Real.sqrt n)
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hd
  have hprod := tendsto_uniformFairLR_approx_div_pValue_log_pi.mul hexp_lim; rw [mul_one] at hprod
  refine hprod.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ), hev_L] with v hv hLv
  set L : ℝ := -Real.log (Real.pi * (p v) ^ 2 / 2)
  have hL_pos : 0 < L := zero_lt_one.trans hLv
  have hsqrt_pi :
      Real.sqrt (Real.pi / (2 * (n : ℝ))) = Real.sqrt (Real.pi / 2) / Real.sqrt n := by
    rw [show Real.pi / (2 * (n : ℝ)) = (Real.pi / 2) / (n : ℝ) by ring,
      Real.sqrt_div (by positivity)]
  have hsqrt_nL : Real.sqrt ((n : ℝ) * L) = Real.sqrt n * Real.sqrt L :=
    Real.sqrt_mul hn_pos.le L
  have hsqrt_div : Real.sqrt (L / (n : ℝ)) = Real.sqrt L / Real.sqrt n := Real.sqrt_div hL_pos.le n
  have hexp_eq : Real.exp (v ^ 2 / 2 + v / Real.sqrt n) /
      Real.exp (Real.sqrt (L / (n : ℝ))) =
      Real.exp (v ^ 2 / 2) * Real.exp ((v - Real.sqrt L) / Real.sqrt n) := by
    rw [Real.exp_add, mul_div_assoc, ← Real.exp_sub, hsqrt_div, sub_div]
  have hp_ne : twoSidedNormalPValue v ≠ 0 := (twoSidedNormalPValue_pos v).ne'
  have hsL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
  have hexpL_ne : Real.exp (Real.sqrt (L / (n : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
  dsimp only [p]
  rw [show -(n : ℝ) * Real.log (Real.pi * (twoSidedNormalPValue v) ^ 2 / 2) = (n : ℝ) * L by
      dsimp only [L]; ring,
    hsqrt_pi, hsqrt_nL]
  symm
  calc
    (Real.sqrt (Real.pi / 2) / Real.sqrt n * Real.exp (v ^ 2 / 2 + v / Real.sqrt n)) /
        (Real.exp (Real.sqrt (L / (n : ℝ))) /
          (twoSidedNormalPValue v * (Real.sqrt n * Real.sqrt L)))
      = Real.sqrt (Real.pi / 2) * (twoSidedNormalPValue v * Real.sqrt L) *
          (Real.exp (v ^ 2 / 2 + v / Real.sqrt n) / Real.exp (Real.sqrt (L / (n : ℝ)))) := by
          field_simp [hsn.ne', hp_ne, hsL_ne, hexpL_ne]
    _ = ((Real.sqrt (Real.pi / 2) * Real.exp (v ^ 2 / 2)) /
          (1 / (twoSidedNormalPValue v * Real.sqrt L))) *
          Real.exp ((v - Real.sqrt L) / Real.sqrt n) := by
          rw [hexp_eq]; field_simp [hp_ne, hsL_ne]

/-- Exact squared-score continuity-corrected limit: retaining the $+1/(2n)$ term in
$(v + n^{-1/2})^2 / 2$ yields limit $e^{1/(2n)}$ as $v \to +\infty$ for fixed $n \ge 1$ (which
itself converges to $1$ as $n \to \infty$, matching Remark 1 of `arXiv:2408.12905v2`). -/
theorem tendsto_contCorr_exact_LR_approx_div_pValue {n : ℕ} (hn : 1 ≤ n) :
    let p := twoSidedNormalPValue
    Tendsto (fun v : ℝ ↦
      (Real.sqrt (Real.pi / (2 * (n : ℝ))) * Real.exp ((v + (Real.sqrt n)⁻¹) ^ 2 / 2)) /
        (Real.exp (Real.sqrt (-Real.log (Real.pi * (p v) ^ 2 / 2) / (n : ℝ))) /
          (p v * Real.sqrt (-(n : ℝ) * Real.log (Real.pi * (p v) ^ 2 / 2)))))
      atTop (𝓝 (Real.exp (1 / (2 * (n : ℝ))))) := by
  intro p
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmul := (tendsto_contCorr_LR_approx_div_pValue hn).const_mul (Real.exp (1 / (2 * (n : ℝ))))
  rw [mul_one] at hmul
  refine hmul.congr fun v ↦ ?_
  have hsq : (v + (Real.sqrt n)⁻¹) ^ 2 / 2 =
      (v ^ 2 / 2 + v / Real.sqrt n) + 1 / (2 * (n : ℝ)) := by
    rw [add_sq, inv_pow, Real.sq_sqrt hn_pos.le]; ring
  dsimp only [p]
  rw [hsq, Real.exp_add (v ^ 2 / 2 + v / Real.sqrt n) (1 / (2 * (n : ℝ)))]; ring

end Papers.arxiv_2408_12905
end
