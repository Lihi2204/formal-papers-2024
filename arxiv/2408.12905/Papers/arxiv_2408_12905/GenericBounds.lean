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

public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Generic Likelihood Ratio Bounds, Normal Priors, and the Edwards Bound

This module formalizes the generic likelihood-ratio approximation and bounds for Bernoulli
trials under general prior densities, normal priors, the Edwards bound, the comparison with the
Sellke–Bayarri–Berger bound, and the Bayesian interpretation of the one-sided $p$-value via
one-sided uniform priors.

## Main declarations

- `Papers.arxiv_2408_12905.densityLikelihoodRatio`, `Papers.arxiv_2408_12905.gaussianApproxLR`,
  `Papers.arxiv_2408_12905.normalPriorLRApprox`, `Papers.arxiv_2408_12905.edwardsBound`,
  `Papers.arxiv_2408_12905.edwardsBoundOfPValue`,
  `Papers.arxiv_2408_12905.sellkeBayarriBergerBound`: the exact likelihood ratio for a prior
  density $f$, its Gaussian integral approximation, the normal-prior approximation, the Edwards
  bound, its asymptotic $p$-value expression, and the Sellke–Bayarri–Berger bound.
- `Papers.arxiv_2408_12905.integral_exp_gaussianApprox_eq_gaussianApproxLR`: change-of-variables
  formula passing from the $\theta$-integral to the standardized $x$-integral.
- `Papers.arxiv_2408_12905.gaussianApproxLR_indicator_Ioo_zero_one`,
  `Papers.arxiv_2408_12905.mul_exp_mul_integral_exp_neg_sq_div_two`,
  `Papers.arxiv_2408_12905.gaussianApproxLR_const_one`,
  `Papers.arxiv_2408_12905.tendsto_integral_Ioo_exp_neg_sq_div_two`: uniform prior evaluation and
  large-$n$ limit.
- `Papers.arxiv_2408_12905.gaussianApproxLR_le_of_local_mass_bound`,
  `Papers.arxiv_2408_12905.gaussianApproxLR_le_of_local_density_bound`: generic upper bound for
  locally bounded densities.
- `Papers.arxiv_2408_12905.gaussianApproxLR_gaussianPDFReal`,
  `Papers.arxiv_2408_12905.normalPriorLRApprox_le_edwardsBound`,
  `Papers.arxiv_2408_12905.normalPriorLRApprox_sqrt_sq_sub_one`,
  `Papers.arxiv_2408_12905.isGreatest_normalPriorLRApprox_edwardsBound`,
  `Papers.arxiv_2408_12905.normalPriorLRApprox_lt_one_of_abs_le_one`,
  `Papers.arxiv_2408_12905.normalPriorLRApprox_le_one_of_abs_le_one`,
  `Papers.arxiv_2408_12905.tendsto_normalPriorLRApprox_nhdsWithin_zero`: Gaussian integration for
  normal priors and maximization over the prior scale parameter.
- `Papers.arxiv_2408_12905.tendsto_edwardsBoundOfPValue_div_sellkeBayarriBergerBound`,
  `Papers.arxiv_2408_12905.tendsto_edwardsBound_div_edwardsBoundOfPValue`,
  `Papers.arxiv_2408_12905.eventually_edwardsBoundOfPValue_lt_sellkeBayarriBergerBound`:
  asymptotic Edwards bound in terms of the two-sided $p$-value and comparison with the
  Sellke–Bayarri–Berger bound.
- `Papers.arxiv_2408_12905.oneSidedUniform_intervals_subset_Ioo`,
  `Papers.arxiv_2408_12905.gaussianApproxLR_uniform_right`,
  `Papers.arxiv_2408_12905.gaussianApproxLR_uniform_left`,
  `Papers.arxiv_2408_12905.tendsto_oneSidedUniform_integral_ratio`,
  `Papers.arxiv_2408_12905.tendsto_oneSidedUniform_gaussianApproxLR_ratio`,
  `Papers.arxiv_2408_12905.exists_nat_seq_tendsto_stdDevScore`: one-sided uniform priors,
  convergence of their likelihood-ratio approximation to $Q(u)/(1 - Q(u))$, and non-vacuity.

## Source correspondence

`LRvsPvalR2.tex` (`arXiv:2408.12905v2`, Sections `s: Hf vs H0` and
`s: proofs Hf vs H0`):
- `\label{LRf approx}`: `Papers.arxiv_2408_12905.gaussianApproxLR`,
  `Papers.arxiv_2408_12905.integral_exp_gaussianApprox_eq_gaussianApproxLR`.
- `\label{LR uniform}`: `Papers.arxiv_2408_12905.gaussianApproxLR_indicator_Ioo_zero_one`,
  `Papers.arxiv_2408_12905.mul_exp_mul_integral_exp_neg_sq_div_two`,
  `Papers.arxiv_2408_12905.gaussianApproxLR_const_one`,
  `Papers.arxiv_2408_12905.tendsto_integral_Ioo_exp_neg_sq_div_two`.
- `\label{LRf bounds}`: `Papers.arxiv_2408_12905.gaussianApproxLR_le_of_local_mass_bound`,
  `Papers.arxiv_2408_12905.gaussianApproxLR_le_of_local_density_bound`.
- `\label{LR normal}`: `Papers.arxiv_2408_12905.normalPriorLRApprox`,
  `Papers.arxiv_2408_12905.gaussianApproxLR_gaussianPDFReal`.
- `\label{Edwards}`: `Papers.arxiv_2408_12905.edwardsBound`,
  `Papers.arxiv_2408_12905.normalPriorLRApprox_le_edwardsBound`,
  `Papers.arxiv_2408_12905.normalPriorLRApprox_sqrt_sq_sub_one`,
  `Papers.arxiv_2408_12905.isGreatest_normalPriorLRApprox_edwardsBound`,
  `Papers.arxiv_2408_12905.normalPriorLRApprox_lt_one_of_abs_le_one`,
  `Papers.arxiv_2408_12905.normalPriorLRApprox_le_one_of_abs_le_one`,
  `Papers.arxiv_2408_12905.tendsto_normalPriorLRApprox_nhdsWithin_zero`.
- `\label{EB(p)}`: `Papers.arxiv_2408_12905.edwardsBoundOfPValue`,
  `Papers.arxiv_2408_12905.sellkeBayarriBergerBound`,
  `Papers.arxiv_2408_12905.tendsto_edwardsBoundOfPValue_div_sellkeBayarriBergerBound`,
  `Papers.arxiv_2408_12905.tendsto_edwardsBound_div_edwardsBoundOfPValue`,
  `Papers.arxiv_2408_12905.eventually_edwardsBoundOfPValue_lt_sellkeBayarriBergerBound`.
- `\label{LRalpha}`: `Papers.arxiv_2408_12905.oneSidedUniform_intervals_subset_Ioo`,
  `Papers.arxiv_2408_12905.gaussianApproxLR_uniform_right`,
  `Papers.arxiv_2408_12905.gaussianApproxLR_uniform_left`,
  `Papers.arxiv_2408_12905.tendsto_oneSidedUniform_integral_ratio`,
  `Papers.arxiv_2408_12905.tendsto_oneSidedUniform_gaussianApproxLR_ratio`,
  `Papers.arxiv_2408_12905.exists_nat_seq_tendsto_stdDevScore`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set Real
open scoped Topology NNReal

namespace Papers.arxiv_2408_12905

/-! ### Definitions and basic API -/

/-- Exact likelihood ratio for a prior density `f` on `(0, 1)` against the point null
hypothesis `θ = θ₀`, given `k` successes in `n` Bernoulli trials. -/
def densityLikelihoodRatio (θ₀ : ℝ) (n k : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ θ in Set.Ioo (0 : ℝ) 1, f θ * (θ / θ₀) ^ k * ((1 - θ) / (1 - θ₀)) ^ (n - k)

/-- Defining integral formula for `Papers.arxiv_2408_12905.densityLikelihoodRatio`. -/
theorem densityLikelihoodRatio_def (θ₀ : ℝ) (n k : ℕ) (f : ℝ → ℝ) :
    densityLikelihoodRatio θ₀ n k f =
      ∫ θ in Set.Ioo (0 : ℝ) 1, f θ * (θ / θ₀) ^ k * ((1 - θ) / (1 - θ₀)) ^ (n - k) := by
  rfl

/-- Gaussian integral approximation to the likelihood ratio for a prior density `f` against
the point null hypothesis `θ = θ₀`, given `k` successes in `n` Bernoulli trials. -/
def gaussianApproxLR (θ₀ : ℝ) (n k : ℕ) (f : ℝ → ℝ) : ℝ :=
  (Real.sqrt (θ₀ * (1 - θ₀)) / Real.sqrt n) *
    Real.exp (((θ₀ * n - k) / (Real.sqrt (θ₀ * (1 - θ₀)) * Real.sqrt n)) ^ 2 / 2) *
    ∫ x : ℝ, f ((k : ℝ) / n - x * (Real.sqrt (θ₀ * (1 - θ₀)) / Real.sqrt n)) *
      Real.exp (-(x ^ 2 / 2))

/-- Defining integral formula for `Papers.arxiv_2408_12905.gaussianApproxLR`. -/
theorem gaussianApproxLR_def (θ₀ : ℝ) (n k : ℕ) (f : ℝ → ℝ) :
    gaussianApproxLR θ₀ n k f =
      (Real.sqrt (θ₀ * (1 - θ₀)) / Real.sqrt n) *
        Real.exp (((θ₀ * n - k) / (Real.sqrt (θ₀ * (1 - θ₀)) * Real.sqrt n)) ^ 2 / 2) *
        ∫ x : ℝ, f ((k : ℝ) / n - x * (Real.sqrt (θ₀ * (1 - θ₀)) / Real.sqrt n)) *
          Real.exp (-(x ^ 2 / 2)) := by
  rfl

/-- Gaussian likelihood-ratio approximation under a normal prior centered at the null value,
as a function of the standardized deviation `u` and dimensionless prior scale `τ`. -/
def normalPriorLRApprox (u τ : ℝ) : ℝ :=
  (Real.sqrt (1 + τ ^ 2))⁻¹ * Real.exp ((u ^ 2 / 2) * (τ ^ 2 / (1 + τ ^ 2)))

/-- Defining formula for `Papers.arxiv_2408_12905.normalPriorLRApprox`. -/
theorem normalPriorLRApprox_def (u τ : ℝ) :
    normalPriorLRApprox u τ =
      (Real.sqrt (1 + τ ^ 2))⁻¹ * Real.exp ((u ^ 2 / 2) * (τ ^ 2 / (1 + τ ^ 2))) := by
  rfl

/-- At `τ = 0`, the normal-prior likelihood-ratio approximation equals `1`. -/
@[simp, grind =]
theorem normalPriorLRApprox_zero (u : ℝ) : normalPriorLRApprox u 0 = 1 := by
  simp [normalPriorLRApprox_def]

/-- `normalPriorLRApprox` is strictly positive for all `u, τ ∈ ℝ`. -/
theorem normalPriorLRApprox_pos (u τ : ℝ) : 0 < normalPriorLRApprox u τ := by
  rw [normalPriorLRApprox_def]; positivity

/-- The Edwards upper bound `(√(e u²))⁻¹ e^{u²/2}` on normal-prior likelihood ratios. -/
def edwardsBound (u : ℝ) : ℝ :=
  (Real.sqrt (Real.exp 1 * u ^ 2))⁻¹ * Real.exp (u ^ 2 / 2)

/-- Defining formula for `Papers.arxiv_2408_12905.edwardsBound`. -/
theorem edwardsBound_def (u : ℝ) :
    edwardsBound u = (Real.sqrt (Real.exp 1 * u ^ 2))⁻¹ * Real.exp (u ^ 2 / 2) := by
  rfl

/-- `edwardsBound` is strictly positive whenever `u ≠ 0`. -/
theorem edwardsBound_pos {u : ℝ} (hu : u ≠ 0) : 0 < edwardsBound u := by
  rw [edwardsBound_def]; positivity

/-- Asymptotic expression `-(p ln(π p² / 2) √(π e / 2))⁻¹` for the Edwards bound in terms of
the two-sided $p$-value `p`. -/
def edwardsBoundOfPValue (p : ℝ) : ℝ :=
  -(1 / (p * Real.log (Real.pi * p ^ 2 / 2) * Real.sqrt (Real.pi * Real.exp 1 / 2)))

/-- Defining formula for `Papers.arxiv_2408_12905.edwardsBoundOfPValue`. -/
theorem edwardsBoundOfPValue_def (p : ℝ) :
    edwardsBoundOfPValue p =
      -(1 / (p * Real.log (Real.pi * p ^ 2 / 2) * Real.sqrt (Real.pi * Real.exp 1 / 2))) := by
  rfl

/-- The Sellke–Bayarri–Berger (Vovk–Sellke) upper bound `-(e p ln p)⁻¹` in terms of the
$p$-value `p`. -/
def sellkeBayarriBergerBound (p : ℝ) : ℝ :=
  -(1 / (Real.exp 1 * p * Real.log p))

/-- Defining formula for `Papers.arxiv_2408_12905.sellkeBayarriBergerBound`. -/
theorem sellkeBayarriBergerBound_def (p : ℝ) :
    sellkeBayarriBergerBound p = -(1 / (Real.exp 1 * p * Real.log p)) := by
  rfl

/-! ### Private auxiliary lemmas -/

private lemma integral_exp_neg_sq_div_two :
    ∫ x : ℝ, Real.exp (-(x ^ 2 / 2)) = Real.sqrt (2 * Real.pi) := by
  have h : (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) = fun x : ℝ ↦ Real.exp (-(1 / 2) * x ^ 2) :=
    funext fun x ↦ by congr 1; ring
  rw [h, integral_gaussian (1 / 2)]
  congr 1; ring

private lemma integrable_exp_neg_sq_div_two :
    Integrable fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)) := by
  have h : (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) = fun x : ℝ ↦ Real.exp (-(1 / 2) * x ^ 2) :=
    funext fun x ↦ by congr 1; ring
  rw [h]; exact integrable_exp_neg_mul_sq (by positivity)

private lemma setIntegral_Ioo_eq_intervalIntegral_of_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma setIntegral_Iic_exp_neg_sq_div_two (t : ℝ) :
    ∫ x in Set.Iic t, Real.exp (-(x ^ 2 / 2)) = Real.sqrt (2 * Real.pi) * gaussianQ (-t) := by
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hfun : (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) =
      fun x : ℝ ↦ Real.sqrt (2 * Real.pi) * gaussianPDFReal 0 1 x :=
    funext fun x ↦ by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, ← mul_assoc,
        mul_inv_cancel₀ hpos.ne', one_mul]
  have hq : cdf (gaussianReal 0 1) t = gaussianQ (-t) := by rw [gaussianQ_eq_cdf_neg, neg_neg]
  rw [hfun, integral_const_mul, TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero t,
    ← TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero t, hq]

private lemma setIntegral_Ioi_exp_neg_sq_div_two (t : ℝ) :
    ∫ x in Set.Ioi t, Real.exp (-(x ^ 2 / 2)) = Real.sqrt (2 * Real.pi) * gaussianQ t := by
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hfun : (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) = fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) :=
    funext fun x ↦ by congr 1; ring
  rw [hfun, gaussianQ_def, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

private lemma c₀_pos_of_mem_Ioo {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.sqrt (θ₀ * (1 - θ₀)) :=
  Real.sqrt_pos.mpr (mul_pos hθ₀.1 (sub_pos.mpr hθ₀.2))

private lemma sqrt_natCast_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < Real.sqrt n :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega)))

private lemma empiricalMean_eq {θ₀ : ℝ} {n k : ℕ}
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n) :
    let c₀ := Real.sqrt (θ₀ * (1 - θ₀))
    let u := (θ₀ * n - k) / (c₀ * Real.sqrt n)
    (k : ℝ) / n = θ₀ - u * (c₀ / Real.sqrt n) := by
  intro c₀ u
  have hc₀ : 0 < c₀ := c₀_pos_of_mem_Ioo hθ₀
  have hsn : 0 < Real.sqrt n := sqrt_natCast_pos hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  dsimp only [u]; field_simp [hc₀.ne', hsn.ne', hn_pos.ne']; rw [hsn_sq]; ring

private lemma gaussianApproxLR_indicator_Ioo {θ₀ a b v : ℝ} {n k : ℕ}
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n) :
    let c₀ := Real.sqrt (θ₀ * (1 - θ₀))
    let u := (θ₀ * n - k) / (c₀ * Real.sqrt n)
    gaussianApproxLR θ₀ n k (Set.indicator (Set.Ioo a b) (fun _ ↦ v)) =
      v * (c₀ / Real.sqrt n) * Real.exp (u ^ 2 / 2) *
        ∫ x in Set.Ioo (-u + (θ₀ - b) * Real.sqrt n / c₀) (-u + (θ₀ - a) * Real.sqrt n / c₀),
          Real.exp (-(x ^ 2 / 2)) := by
  intro c₀ u
  have hc₀ : 0 < c₀ := c₀_pos_of_mem_Ioo hθ₀
  have hsn : 0 < Real.sqrt n := sqrt_natCast_pos hn
  have ha_pos : 0 < c₀ / Real.sqrt n := div_pos hc₀ hsn
  have hkn : (k : ℝ) / n = θ₀ - u * (c₀ / Real.sqrt n) := empiricalMean_eq hθ₀ hn
  have hset : ∀ x : ℝ, ((k : ℝ) / n - x * (c₀ / Real.sqrt n) ∈ Set.Ioo a b) ↔
      x ∈ Set.Ioo (-u + (θ₀ - b) * Real.sqrt n / c₀) (-u + (θ₀ - a) * Real.sqrt n / c₀) := by
    intro x
    simp only [Set.mem_Ioo, hkn]
    have hl : a < θ₀ - u * (c₀ / Real.sqrt n) - x * (c₀ / Real.sqrt n) ↔
        x < -u + (θ₀ - a) * Real.sqrt n / c₀ := by
      have hrew : (θ₀ - u * (c₀ / Real.sqrt n) - x * (c₀ / Real.sqrt n)) - a =
          (c₀ / Real.sqrt n) * ((-u + (θ₀ - a) * Real.sqrt n / c₀) - x) := by
        field_simp [hc₀.ne', hsn.ne']; ring
      rw [← sub_pos, hrew, mul_pos_iff_of_pos_left ha_pos, sub_pos]
    have hr : θ₀ - u * (c₀ / Real.sqrt n) - x * (c₀ / Real.sqrt n) < b ↔
        -u + (θ₀ - b) * Real.sqrt n / c₀ < x := by
      have hrew : b - (θ₀ - u * (c₀ / Real.sqrt n) - x * (c₀ / Real.sqrt n)) =
          (c₀ / Real.sqrt n) * (x - (-u + (θ₀ - b) * Real.sqrt n / c₀)) := by
        field_simp [hc₀.ne', hsn.ne']; ring
      rw [← sub_pos, hrew, mul_pos_iff_of_pos_left ha_pos, sub_pos]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hr.mp h2, hl.mp h1⟩, fun ⟨h1, h2⟩ ↦ ⟨hl.mpr h2, hr.mpr h1⟩⟩
  have hind : (fun x : ℝ ↦ Set.indicator (Set.Ioo a b) (fun _ ↦ v)
        ((k : ℝ) / n - x * (c₀ / Real.sqrt n)) * Real.exp (-(x ^ 2 / 2))) =
      Set.indicator
        (Set.Ioo (-u + (θ₀ - b) * Real.sqrt n / c₀) (-u + (θ₀ - a) * Real.sqrt n / c₀))
        (fun x : ℝ ↦ v * Real.exp (-(x ^ 2 / 2))) := by
    ext x
    by_cases hx :
        x ∈ Set.Ioo (-u + (θ₀ - b) * Real.sqrt n / c₀) (-u + (θ₀ - a) * Real.sqrt n / c₀)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hset x).mpr hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hset x).mp hx), zero_mul]
  rw [gaussianApproxLR_def]
  change (c₀ / Real.sqrt n) * Real.exp (u ^ 2 / 2) *
      (∫ x : ℝ, Set.indicator (Set.Ioo a b) (fun _ ↦ v) ((k : ℝ) / n - x * (c₀ / Real.sqrt n)) *
        Real.exp (-(x ^ 2 / 2))) = _
  rw [hind, integral_indicator measurableSet_Ioo, integral_const_mul]; ring

/-! ### Change of variables and uniform prior evaluation -/

/-- Change-of-variables formula relating the parameter-space Gaussian likelihood-ratio integral
to `Papers.arxiv_2408_12905.gaussianApproxLR`. -/
theorem integral_exp_gaussianApprox_eq_gaussianApproxLR {θ₀ : ℝ} {n k : ℕ} {f : ℝ → ℝ}
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n) :
    ∫ θ : ℝ, f θ *
        Real.exp
          ((((θ₀ * n - k) / (Real.sqrt (θ₀ * (1 - θ₀)) * Real.sqrt n)) ^ 2 -
            (((k : ℝ) - n * θ) / (Real.sqrt (θ₀ * (1 - θ₀)) * Real.sqrt n)) ^ 2) / 2) =
      gaussianApproxLR θ₀ n k f := by
  set c₀ : ℝ := Real.sqrt (θ₀ * (1 - θ₀))
  set sn : ℝ := Real.sqrt n
  set σ : ℝ := c₀ * sn
  set u : ℝ := (θ₀ * n - k) / σ
  set a : ℝ := c₀ / sn
  have hc₀ : 0 < c₀ := c₀_pos_of_mem_Ioo hθ₀
  have hsn : 0 < sn := sqrt_natCast_pos hn
  have hσ : 0 < σ := mul_pos hc₀ hsn
  have ha : 0 < a := div_pos hc₀ hsn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_sq : sn ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hna : (n : ℝ) * a = σ := by
    dsimp only [a, σ]; field_simp [hsn.ne']; rw [hsn_sq]
  rw [gaussianApproxLR_def]
  change (∫ θ : ℝ, f θ * Real.exp ((u ^ 2 - (((k : ℝ) - n * θ) / σ) ^ 2) / 2)) =
    a * Real.exp (u ^ 2 / 2) * ∫ x : ℝ, f ((k : ℝ) / n - x * a) * Real.exp (-(x ^ 2 / 2))
  let g : ℝ → ℝ := fun θ ↦ f θ * Real.exp (-((((k : ℝ) - n * θ) / σ) ^ 2 / 2))
  have hsplit : (fun θ : ℝ ↦ f θ * Real.exp ((u ^ 2 - (((k : ℝ) - n * θ) / σ) ^ 2) / 2)) =
      fun θ : ℝ ↦ Real.exp (u ^ 2 / 2) * g θ :=
    funext fun θ ↦ by
      dsimp only [g]
      rw [show (u ^ 2 - (((k : ℝ) - n * θ) / σ) ^ 2) / 2 =
          u ^ 2 / 2 + -((((k : ℝ) - n * θ) / σ) ^ 2 / 2) by ring, Real.exp_add]
      ring
  rw [hsplit, integral_const_mul]
  have hchg : ∫ x : ℝ, g ((k : ℝ) / n - x * a) = a⁻¹ * ∫ θ : ℝ, g θ := by
    have h1 : (fun x : ℝ ↦ g ((k : ℝ) / n - x * a)) =
        fun x : ℝ ↦ (fun y : ℝ ↦ g ((k : ℝ) / n - y)) (x * a) := rfl
    rw [h1, Measure.integral_comp_mul_right (fun y : ℝ ↦ g ((k : ℝ) / n - y)) a,
      smul_eq_mul, abs_of_pos (inv_pos.mpr ha), integral_sub_left_eq_self g volume ((k : ℝ) / n)]
  have hgeval : (fun x : ℝ ↦ g ((k : ℝ) / n - x * a)) =
      fun x : ℝ ↦ f ((k : ℝ) / n - x * a) * Real.exp (-(x ^ 2 / 2)) :=
    funext fun x ↦ by
      dsimp only [g]
      have hinner : ((k : ℝ) - n * ((k : ℝ) / n - x * a)) / σ = x := by
        rw [mul_sub, mul_div_cancel₀ _ hn_pos.ne', sub_sub_cancel, ← mul_assoc, mul_comm (n : ℝ) x,
          mul_assoc, hna, mul_div_cancel_right₀ _ hσ.ne']
      rw [hinner]
  rw [← hgeval, hchg]
  calc
    Real.exp (u ^ 2 / 2) * ∫ θ : ℝ, g θ
      = (a * a⁻¹) * (Real.exp (u ^ 2 / 2) * ∫ θ : ℝ, g θ) := by rw [mul_inv_cancel₀ ha.ne', one_mul]
    _ = a * Real.exp (u ^ 2 / 2) * (a⁻¹ * ∫ θ : ℝ, g θ) := by ring

/-- Exact interval-integral representation of `Papers.arxiv_2408_12905.gaussianApproxLR` for the
uniform prior `1_{(0, 1)}`. -/
theorem gaussianApproxLR_indicator_Ioo_zero_one {θ₀ : ℝ} {n k : ℕ}
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n) :
    let c₀ := Real.sqrt (θ₀ * (1 - θ₀))
    let u := (θ₀ * n - k) / (c₀ * Real.sqrt n)
    gaussianApproxLR θ₀ n k (Set.indicator (Set.Ioo (0 : ℝ) 1) 1) =
      (c₀ / Real.sqrt n) * Real.exp (u ^ 2 / 2) *
        ∫ x in Set.Ioo (-u - (1 - θ₀) * Real.sqrt n / c₀) (-u + θ₀ * Real.sqrt n / c₀),
          Real.exp (-(x ^ 2 / 2)) := by
  intro c₀ u
  have hone : (1 : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := rfl
  rw [hone, gaussianApproxLR_indicator_Ioo hθ₀ hn]
  have hl : -u + (θ₀ - 1) * Real.sqrt n / c₀ = -u - (1 - θ₀) * Real.sqrt n / c₀ := by ring
  rw [hl, sub_zero, one_mul]

/-- Evaluation of the constant-prior Gaussian likelihood-ratio integral
`(c₀ / √n) e^{u²/2} ∫ e^{-x²/2} dx = c₀ √(2π / n) e^{u²/2}`. -/
theorem mul_exp_mul_integral_exp_neg_sq_div_two (θ₀ : ℝ) (n k : ℕ) :
    let c₀ := Real.sqrt (θ₀ * (1 - θ₀))
    let u := (θ₀ * n - k) / (c₀ * Real.sqrt n)
    (c₀ / Real.sqrt n) * Real.exp (u ^ 2 / 2) * (∫ x : ℝ, Real.exp (-(x ^ 2 / 2))) =
      c₀ * Real.sqrt (2 * Real.pi / n) * Real.exp (u ^ 2 / 2) := by
  intro c₀ u
  rw [integral_exp_neg_sq_div_two, Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]; ring

/-- Full-line evaluation of `Papers.arxiv_2408_12905.gaussianApproxLR` for the constant
function `1`. -/
theorem gaussianApproxLR_const_one (θ₀ : ℝ) (n k : ℕ) :
    let c₀ := Real.sqrt (θ₀ * (1 - θ₀))
    let u := (θ₀ * n - k) / (c₀ * Real.sqrt n)
    gaussianApproxLR θ₀ n k (fun _ ↦ 1) =
      c₀ * Real.sqrt (2 * Real.pi / n) * Real.exp (u ^ 2 / 2) := by
  intro c₀ u
  rw [gaussianApproxLR_def]
  simp only [one_mul]
  exact mul_exp_mul_integral_exp_neg_sq_div_two θ₀ n k

/-- As `n → ∞` with `u` and `θ₀ ∈ (0, 1)` fixed, the truncated Gaussian integral in the
uniform-prior likelihood-ratio approximation converges to `√(2π)`. -/
theorem tendsto_integral_Ioo_exp_neg_sq_div_two {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (u : ℝ) :
    let c₀ := Real.sqrt (θ₀ * (1 - θ₀))
    Tendsto
      (fun n : ℕ ↦
        ∫ x in Set.Ioo (-u - (1 - θ₀) * Real.sqrt n / c₀) (-u + θ₀ * Real.sqrt n / c₀),
          Real.exp (-(x ^ 2 / 2)))
      atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
  intro c₀
  have hc₀ : 0 < c₀ := c₀_pos_of_mem_Ioo hθ₀
  have h0 : 0 < θ₀ := hθ₀.1
  have hq : 0 < 1 - θ₀ := sub_pos.mpr hθ₀.2
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n : ℕ ↦ -u - (1 - θ₀) * Real.sqrt n / c₀) atTop atBot := by
    have h1 := Tendsto.const_mul_atTop (div_pos hq hc₀) hsqrt
    have h2 := tendsto_atBot_add_const_right atTop (-u) (tendsto_neg_atTop_atBot.comp h1)
    exact h2.congr fun n ↦ by dsimp only [Function.comp_def]; ring
  have hb : Tendsto (fun n : ℕ ↦ -u + θ₀ * Real.sqrt n / c₀) atTop atTop := by
    have h1 := Tendsto.const_mul_atTop (div_pos h0 hc₀) hsqrt
    have h2 := tendsto_atTop_add_const_right atTop (-u) h1
    exact h2.congr fun n ↦ by ring
  have hlim := intervalIntegral_tendsto_integral integrable_exp_neg_sq_div_two ha hb
  rw [integral_exp_neg_sq_div_two] at hlim
  refine hlim.congr' ?_
  filter_upwards with n
  have hsn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  have hnn1 : 0 ≤ (1 - θ₀) * Real.sqrt n / c₀ := div_nonneg (mul_nonneg hq.le hsn) hc₀.le
  have hnn2 : 0 ≤ θ₀ * Real.sqrt n / c₀ := div_nonneg (mul_nonneg h0.le hsn) hc₀.le
  exact (setIntegral_Ioo_eq_intervalIntegral_of_le (by linarith)).symm

/-! ### Generic locally-bounded-density bounds -/

/-- Generic upper bound on `Papers.arxiv_2408_12905.gaussianApproxLR` for any nonnegative
integrable sub-probability density whose mass in `[k/n - |u| c₀ / √n, k/n + |u| c₀ / √n]` is
bounded above by `C |u| / √n`. -/
theorem gaussianApproxLR_le_of_local_mass_bound {θ₀ C : ℝ} {n k : ℕ} {f : ℝ → ℝ}
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n)
    (hf_nonneg : ∀ θ, 0 ≤ f θ) (hf_int : Integrable f volume) (hf_mass : ∫ θ, f θ ≤ 1)
    (hlocal :
      let c₀ := Real.sqrt (θ₀ * (1 - θ₀))
      let u := (θ₀ * n - k) / (c₀ * Real.sqrt n)
      ∫ θ in Set.Icc ((k : ℝ) / n - |u| * c₀ / Real.sqrt n)
          ((k : ℝ) / n + |u| * c₀ / Real.sqrt n), f θ ≤ C * |u| / Real.sqrt n) :
    let c₀ := Real.sqrt (θ₀ * (1 - θ₀))
    let u := (θ₀ * n - k) / (c₀ * Real.sqrt n)
    gaussianApproxLR θ₀ n k f ≤ 1 + C * (|u| / Real.sqrt n) * Real.exp (u ^ 2 / 2) := by
  intro c₀ u
  set sn : ℝ := Real.sqrt n
  set σ : ℝ := c₀ * sn
  set S : Set ℝ := Set.Icc ((k : ℝ) / n - |u| * c₀ / sn) ((k : ℝ) / n + |u| * c₀ / sn)
  have hc₀ : 0 < c₀ := c₀_pos_of_mem_Ioo hθ₀
  have hsn : 0 < sn := sqrt_natCast_pos hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_sq : sn ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  let w : ℝ → ℝ := fun θ ↦ Real.exp ((u ^ 2 - (((k : ℝ) - n * θ) / σ) ^ 2) / 2)
  have hw_cont : Continuous w := by dsimp only [w]; fun_prop
  have hw_le_exp : ∀ θ, w θ ≤ Real.exp (u ^ 2 / 2) := fun θ ↦ by
    dsimp only [w]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (((k : ℝ) - n * θ) / σ)])
  have hw_nonneg : ∀ θ, 0 ≤ w θ := fun θ ↦ (Real.exp_pos _).le
  have hfw_int : Integrable (fun θ ↦ f θ * w θ) volume := by
    refine Integrable.mono' (hf_int.const_mul (Real.exp (u ^ 2 / 2)))
      (hf_int.aestronglyMeasurable.mul hw_cont.aestronglyMeasurable) (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nonneg θ) (hw_nonneg θ)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hw_le_exp θ) (hf_nonneg θ)
  have hmem_S : ∀ θ : ℝ, θ ∈ S ↔ |((k : ℝ) - n * θ) / σ| ≤ |u| := by
    intro θ
    have hdiv : ((k : ℝ) - n * θ) / σ = ((k : ℝ) / n - θ) / (c₀ / sn) := by
      dsimp only [σ]; field_simp [hc₀.ne', hsn.ne', hn_pos.ne']; rw [hsn_sq]; ring
    have ha : 0 < c₀ / sn := div_pos hc₀ hsn
    rw [hdiv, abs_div, abs_of_pos ha, div_le_iff₀ ha, abs_le]
    simp only [S, Set.mem_Icc]
    rw [show |u| * (c₀ / sn) = |u| * c₀ / sn by ring]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have houter : ∫ θ in Sᶜ, f θ * w θ ≤ 1 := by
    have hle1 : ∫ θ in Sᶜ, f θ * w θ ≤ ∫ θ in Sᶜ, f θ := by
      refine setIntegral_mono_on hfw_int.integrableOn hf_int.integrableOn
        measurableSet_Icc.compl fun θ hθ ↦ ?_
      have hgt : |u| < |((k : ℝ) - n * θ) / σ| := not_le.mp (mt (hmem_S θ).mpr hθ)
      have hsq : u ^ 2 ≤ (((k : ℝ) - n * θ) / σ) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) hgt.le 2
      have hw1 : w θ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [hf_nonneg θ]
    exact (hle1.trans (setIntegral_le_integral hf_int (ae_of_all _ hf_nonneg))).trans hf_mass
  have hinner : ∫ θ in S, f θ * w θ ≤ C * (|u| / sn) * Real.exp (u ^ 2 / 2) := by
    have hle1 : ∫ θ in S, f θ * w θ ≤ ∫ θ in S, Real.exp (u ^ 2 / 2) * f θ := by
      refine setIntegral_mono_on hfw_int.integrableOn (hf_int.const_mul _).integrableOn
        measurableSet_Icc fun θ _ ↦ ?_
      rw [mul_comm (Real.exp (u ^ 2 / 2))]
      exact mul_le_mul_of_nonneg_left (hw_le_exp θ) (hf_nonneg θ)
    rw [integral_const_mul] at hle1
    calc
      ∫ θ in S, f θ * w θ
        ≤ Real.exp (u ^ 2 / 2) * (C * |u| / sn) :=
          hle1.trans (mul_le_mul_of_nonneg_left hlocal (Real.exp_pos _).le)
      _ = C * (|u| / sn) * Real.exp (u ^ 2 / 2) := by ring
  rw [← integral_exp_gaussianApprox_eq_gaussianApproxLR hθ₀ hn]
  change ∫ θ, f θ * w θ ≤ 1 + C * (|u| / sn) * Real.exp (u ^ 2 / 2)
  have hsplit := integral_add_compl (s := S) measurableSet_Icc hfw_int
  linarith

/-- Sufficient local-density condition for the generic likelihood-ratio upper bound: if `f` is
bounded above by `C / (2 c₀)` on `[k/n - |u| c₀ / √n, k/n + |u| c₀ / √n]`, then its mass on
that interval is at most `C |u| / √n` and the generic bound follows. -/
theorem gaussianApproxLR_le_of_local_density_bound {θ₀ C : ℝ} {n k : ℕ} {f : ℝ → ℝ}
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n)
    (hf_nonneg : ∀ θ, 0 ≤ f θ) (hf_int : Integrable f volume) (hf_mass : ∫ θ, f θ ≤ 1)
    (hbd :
      let c₀ := Real.sqrt (θ₀ * (1 - θ₀))
      let u := (θ₀ * n - k) / (c₀ * Real.sqrt n)
      ∀ θ ∈ Set.Icc ((k : ℝ) / n - |u| * c₀ / Real.sqrt n)
          ((k : ℝ) / n + |u| * c₀ / Real.sqrt n), f θ ≤ C / (2 * c₀)) :
    let c₀ := Real.sqrt (θ₀ * (1 - θ₀))
    let u := (θ₀ * n - k) / (c₀ * Real.sqrt n)
    gaussianApproxLR θ₀ n k f ≤ 1 + C * (|u| / Real.sqrt n) * Real.exp (u ^ 2 / 2) := by
  intro c₀ u
  have hc₀ : 0 < c₀ := c₀_pos_of_mem_Ioo hθ₀
  have hsn : 0 < Real.sqrt n := sqrt_natCast_pos hn
  refine gaussianApproxLR_le_of_local_mass_bound hθ₀ hn hf_nonneg hf_int hf_mass ?_
  set r : ℝ := |u| * c₀ / Real.sqrt n
  have hr : 0 ≤ r := by positivity
  have hle : (k : ℝ) / n - r ≤ (k : ℝ) / n + r := by linarith
  calc
    ∫ θ in Set.Icc ((k : ℝ) / n - r) ((k : ℝ) / n + r), f θ
      ≤ ∫ _ in Set.Icc ((k : ℝ) / n - r) ((k : ℝ) / n + r), (C / (2 * c₀)) :=
        setIntegral_mono_on hf_int.integrableOn (integrableOn_const measure_Icc_lt_top.ne)
          measurableSet_Icc hbd
    _ = volume.real (Set.Icc ((k : ℝ) / n - r) ((k : ℝ) / n + r)) * (C / (2 * c₀)) := by
        rw [setIntegral_const, smul_eq_mul]
    _ = (2 * r) * (C / (2 * c₀)) := by rw [Real.volume_real_Icc_of_le hle]; ring
    _ = C * |u| / Real.sqrt n := by dsimp only [r]; field_simp [hc₀.ne', hsn.ne']

/-! ### Normal prior integration and maximization (Edwards bound) -/

/-- Closed-form Gaussian evaluation of `Papers.arxiv_2408_12905.gaussianApproxLR` under a normal
prior `N(θ₀, s²)` centered at the null value `θ₀`. -/
theorem gaussianApproxLR_gaussianPDFReal {θ₀ s : ℝ} {n k : ℕ}
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n) (hs : 0 < s) :
    let c₀ := Real.sqrt (θ₀ * (1 - θ₀))
    let u := (θ₀ * n - k) / (c₀ * Real.sqrt n)
    let τ := Real.sqrt n * s / c₀
    gaussianApproxLR θ₀ n k (gaussianPDFReal θ₀ ⟨s ^ 2, sq_nonneg s⟩) =
      normalPriorLRApprox u τ := by
  intro c₀ u τ
  have hc₀ : 0 < c₀ := c₀_pos_of_mem_Ioo hθ₀
  have hsn : 0 < Real.sqrt n := sqrt_natCast_pos hn
  have hτ : 0 < τ := by positivity
  have hkn_base : (k : ℝ) / n = θ₀ - u * (c₀ / Real.sqrt n) := empiricalMean_eq hθ₀ hn
  have hkn : (k : ℝ) / n - θ₀ = -u * (c₀ / Real.sqrt n) := by linarith [hkn_base]
  have harg : ∀ x : ℝ, (((k : ℝ) / n - x * (c₀ / Real.sqrt n) - θ₀) ^ 2) / (2 * s ^ 2) =
      (x + u) ^ 2 / (2 * τ ^ 2) := fun x ↦ by
    have hdiff : (k : ℝ) / n - x * (c₀ / Real.sqrt n) - θ₀ = -(x + u) * (c₀ / Real.sqrt n) := by
      linarith [hkn]
    rw [hdiff]; dsimp only [τ]; field_simp [hc₀.ne', hsn.ne', hs.ne']
  have hcomplete : ∀ x : ℝ, -(x + u) ^ 2 / (2 * τ ^ 2) + -(x ^ 2 / 2) =
      -(u ^ 2 / 2) + (u ^ 2 / 2) * (τ ^ 2 / (1 + τ ^ 2)) -
        ((1 + τ ^ 2) / (2 * τ ^ 2)) * (x + u / (1 + τ ^ 2)) ^ 2 := fun x ↦ by
    have h1τ : (1 : ℝ) + τ ^ 2 ≠ 0 := by positivity
    field_simp [hτ.ne', h1τ]; ring
  set v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  set b : ℝ := (1 + τ ^ 2) / (2 * τ ^ 2)
  have hfun : (fun x : ℝ ↦ gaussianPDFReal θ₀ v ((k : ℝ) / n - x * (c₀ / Real.sqrt n)) *
        Real.exp (-(x ^ 2 / 2))) =
      fun x : ℝ ↦ ((Real.sqrt (2 * Real.pi * s ^ 2))⁻¹ *
            Real.exp (-(u ^ 2 / 2) + (u ^ 2 / 2) * (τ ^ 2 / (1 + τ ^ 2)))) *
          Real.exp (-b * (x + u / (1 + τ ^ 2)) ^ 2) :=
    funext fun x ↦ by
      rw [gaussianPDFReal_def]
      have hv_coe : (v : ℝ) = s ^ 2 := rfl
      rw [hv_coe, mul_assoc, ← Real.exp_add, neg_div, harg x, ← neg_div, hcomplete x,
        sub_eq_add_neg, Real.exp_add, neg_mul]
      ring
  rw [gaussianApproxLR_def, normalPriorLRApprox_def]
  change (c₀ / Real.sqrt n) * Real.exp (u ^ 2 / 2) *
      (∫ x : ℝ, gaussianPDFReal θ₀ v ((k : ℝ) / n - x * (c₀ / Real.sqrt n)) *
        Real.exp (-(x ^ 2 / 2))) = _
  rw [hfun, integral_const_mul,
    integral_add_right_eq_self (fun y : ℝ ↦ Real.exp (-b * y ^ 2)) (u / (1 + τ ^ 2)),
    integral_gaussian b]
  have hsqrt_prod : (c₀ / Real.sqrt n) * (Real.sqrt (2 * Real.pi * s ^ 2))⁻¹ *
      Real.sqrt (Real.pi / b) = (Real.sqrt (1 + τ ^ 2))⁻¹ := by
    have h1 : Real.sqrt (2 * Real.pi * s ^ 2) = Real.sqrt (2 * Real.pi) * s := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
    have h2 : Real.sqrt (Real.pi / b) =
        Real.sqrt (2 * Real.pi) * τ / Real.sqrt (1 + τ ^ 2) := by
      have hdiv : Real.pi / b = (2 * Real.pi) * τ ^ 2 / (1 + τ ^ 2) := by
        dsimp only [b]; field_simp [hτ.ne', (by positivity : (1 : ℝ) + τ ^ 2 ≠ 0)]
      rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hτ.le]
    rw [h1, h2]
    have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h1τ : Real.sqrt (1 + τ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [τ]; field_simp [hc₀.ne', hsn.ne', hs.ne', h2pi, h1τ]
  have hexp_cancel : Real.exp (u ^ 2 / 2) *
      Real.exp (-(u ^ 2 / 2) + (u ^ 2 / 2) * (τ ^ 2 / (1 + τ ^ 2))) =
      Real.exp ((u ^ 2 / 2) * (τ ^ 2 / (1 + τ ^ 2))) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    (c₀ / Real.sqrt n) * Real.exp (u ^ 2 / 2) *
        ((Real.sqrt (2 * Real.pi * s ^ 2))⁻¹ *
          Real.exp (-(u ^ 2 / 2) + (u ^ 2 / 2) * (τ ^ 2 / (1 + τ ^ 2))) *
          Real.sqrt (Real.pi / b))
      = ((c₀ / Real.sqrt n) * (Real.sqrt (2 * Real.pi * s ^ 2))⁻¹ *
            Real.sqrt (Real.pi / b)) *
          (Real.exp (u ^ 2 / 2) *
            Real.exp (-(u ^ 2 / 2) + (u ^ 2 / 2) * (τ ^ 2 / (1 + τ ^ 2)))) := by ring
    _ = (Real.sqrt (1 + τ ^ 2))⁻¹ * Real.exp ((u ^ 2 / 2) * (τ ^ 2 / (1 + τ ^ 2))) := by
        rw [hsqrt_prod, hexp_cancel]

/-- For `1 < u²` and any `τ ∈ ℝ`, the normal-prior likelihood-ratio approximation is bounded
above by the Edwards bound `edwardsBound u`. -/
theorem normalPriorLRApprox_le_edwardsBound {u : ℝ} (hu : 1 < u ^ 2) (τ : ℝ) :
    normalPriorLRApprox u τ ≤ edwardsBound u := by
  have hu2 : 0 < u ^ 2 := by linarith
  have h1τ : 0 < 1 + τ ^ 2 := by positivity
  have hratio_pos : 0 < u ^ 2 / (1 + τ ^ 2) := div_pos hu2 h1τ
  have hexp_le : u ^ 2 / (1 + τ ^ 2) ≤ Real.exp (u ^ 2 / (1 + τ ^ 2) - 1) := by
    have := Real.exp_le_exp.mpr (Real.log_le_sub_one_of_pos hratio_pos)
    rwa [Real.exp_log hratio_pos] at this
  have hsqrt_le : Real.sqrt (u ^ 2 / (1 + τ ^ 2)) ≤
      Real.exp ((u ^ 2 / (1 + τ ^ 2) - 1) / 2) := by
    have := Real.sqrt_le_sqrt hexp_le
    rwa [← Real.exp_half] at this
  have hsub : (u ^ 2 / 2) * (τ ^ 2 / (1 + τ ^ 2)) + (u ^ 2 / (1 + τ ^ 2) - 1) / 2 =
      u ^ 2 / 2 - 1 / 2 := by field_simp [h1τ.ne']; ring
  rw [normalPriorLRApprox_def, edwardsBound_def]
  have hlhs_eq : (Real.sqrt (1 + τ ^ 2))⁻¹ * Real.exp ((u ^ 2 / 2) * (τ ^ 2 / (1 + τ ^ 2))) =
      (Real.sqrt (Real.exp 1 * u ^ 2))⁻¹ * Real.exp (u ^ 2 / 2) *
        (Real.sqrt (u ^ 2 / (1 + τ ^ 2)) *
          Real.exp (-((u ^ 2 / (1 + τ ^ 2) - 1) / 2))) := by
    have hsqrt_rewrite : (Real.sqrt (Real.exp 1 * u ^ 2))⁻¹ * Real.sqrt (u ^ 2 / (1 + τ ^ 2)) =
        (Real.sqrt (Real.exp 1))⁻¹ * (Real.sqrt (1 + τ ^ 2))⁻¹ := by
      rw [Real.sqrt_mul (Real.exp_pos 1).le, mul_inv, Real.sqrt_div hu2.le]
      field_simp [(Real.sqrt_pos.mpr hu2).ne', (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne',
        (Real.sqrt_pos.mpr h1τ).ne']
    have hexp_rewrite : (Real.sqrt (Real.exp 1))⁻¹ * Real.exp (u ^ 2 / 2) *
        Real.exp (-((u ^ 2 / (1 + τ ^ 2) - 1) / 2)) =
        Real.exp ((u ^ 2 / 2) * (τ ^ 2 / (1 + τ ^ 2))) := by
      rw [← Real.exp_half, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      congr 1; linarith [hsub]
    calc
      (Real.sqrt (1 + τ ^ 2))⁻¹ * Real.exp ((u ^ 2 / 2) * (τ ^ 2 / (1 + τ ^ 2)))
        = (Real.sqrt (1 + τ ^ 2))⁻¹ * ((Real.sqrt (Real.exp 1))⁻¹ * Real.exp (u ^ 2 / 2) *
            Real.exp (-((u ^ 2 / (1 + τ ^ 2) - 1) / 2))) := by rw [hexp_rewrite]
      _ = ((Real.sqrt (Real.exp 1))⁻¹ * (Real.sqrt (1 + τ ^ 2))⁻¹) *
            Real.exp (u ^ 2 / 2) * Real.exp (-((u ^ 2 / (1 + τ ^ 2) - 1) / 2)) := by ring
      _ = ((Real.sqrt (Real.exp 1 * u ^ 2))⁻¹ * Real.sqrt (u ^ 2 / (1 + τ ^ 2))) *
            Real.exp (u ^ 2 / 2) * Real.exp (-((u ^ 2 / (1 + τ ^ 2) - 1) / 2)) := by
            rw [← hsqrt_rewrite]
      _ = (Real.sqrt (Real.exp 1 * u ^ 2))⁻¹ * Real.exp (u ^ 2 / 2) *
            (Real.sqrt (u ^ 2 / (1 + τ ^ 2)) *
              Real.exp (-((u ^ 2 / (1 + τ ^ 2) - 1) / 2))) := by ring
  rw [hlhs_eq]
  have hfactor :
      Real.sqrt (u ^ 2 / (1 + τ ^ 2)) * Real.exp (-((u ^ 2 / (1 + τ ^ 2) - 1) / 2)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact hsqrt_le
  have hED_nonneg : 0 ≤ (Real.sqrt (Real.exp 1 * u ^ 2))⁻¹ * Real.exp (u ^ 2 / 2) := by
    positivity
  nlinarith

/-- For `1 < u²`, the normal-prior likelihood-ratio approximation attains the Edwards bound at
`τ = √(u² - 1)`. -/
theorem normalPriorLRApprox_sqrt_sq_sub_one {u : ℝ} (hu : 1 < u ^ 2) :
    normalPriorLRApprox u (Real.sqrt (u ^ 2 - 1)) = edwardsBound u := by
  have hu2 : 0 < u ^ 2 := by linarith
  have hsq : Real.sqrt (u ^ 2 - 1) ^ 2 = u ^ 2 - 1 := Real.sq_sqrt (by linarith)
  rw [normalPriorLRApprox_def, edwardsBound_def, hsq, show 1 + (u ^ 2 - 1) = u ^ 2 by ring]
  have harg : (u ^ 2 / 2) * ((u ^ 2 - 1) / u ^ 2) = -(1 / 2 : ℝ) + u ^ 2 / 2 := by
    rw [← sub_eq_zero]
    have hmul : ((u ^ 2 / 2) * ((u ^ 2 - 1) / u ^ 2) - (-(1 / 2 : ℝ) + u ^ 2 / 2)) * u ^ 2 = 0 := by
      calc
        ((u ^ 2 / 2) * ((u ^ 2 - 1) / u ^ 2) - (-(1 / 2 : ℝ) + u ^ 2 / 2)) * u ^ 2
          = (u ^ 2 / 2) * (((u ^ 2 - 1) / u ^ 2) * u ^ 2) -
              (-(1 / 2 : ℝ) + u ^ 2 / 2) * u ^ 2 := by ring
        _ = (u ^ 2 / 2) * (u ^ 2 - 1) - (-(1 / 2 : ℝ) + u ^ 2 / 2) * u ^ 2 := by
            rw [div_mul_cancel₀ _ hu2.ne']
        _ = 0 := by ring
    exact (mul_eq_zero.mp hmul).resolve_right hu2.ne'
  have hexp_eq : Real.exp ((u ^ 2 / 2) * ((u ^ 2 - 1) / u ^ 2)) =
      (Real.sqrt (Real.exp 1))⁻¹ * Real.exp (u ^ 2 / 2) := by
    rw [← Real.exp_half, ← Real.exp_neg, ← Real.exp_add, harg]
  rw [hexp_eq, Real.sqrt_mul (Real.exp_pos 1).le, mul_inv]; ring

/-- For `1 < u²`, `edwardsBound u` is the greatest value of `normalPriorLRApprox u` on
`(0, ∞)`. -/
theorem isGreatest_normalPriorLRApprox_edwardsBound {u : ℝ} (hu : 1 < u ^ 2) :
    IsGreatest (normalPriorLRApprox u '' Set.Ioi 0) (edwardsBound u) := by
  refine ⟨⟨Real.sqrt (u ^ 2 - 1), Real.sqrt_pos.mpr (by linarith),
      normalPriorLRApprox_sqrt_sq_sub_one hu⟩, ?_⟩
  rintro _ ⟨τ, _, rfl⟩
  exact normalPriorLRApprox_le_edwardsBound hu τ

/-- For `|u| ≤ 1` and every `τ > 0`, `normalPriorLRApprox u τ < 1`. -/
theorem normalPriorLRApprox_lt_one_of_abs_le_one {u τ : ℝ} (hu : |u| ≤ 1) (hτ : 0 < τ) :
    normalPriorLRApprox u τ < 1 := by
  have hu2 : u ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hinv_ne : (1 + τ ^ 2)⁻¹ ≠ 1 := fun h ↦ by linarith [inv_eq_one.mp h]
  have hlog : Real.log (1 + τ ^ 2)⁻¹ < (1 + τ ^ 2)⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.mpr (by linarith)) hinv_ne
  have hneg : τ ^ 2 / (1 + τ ^ 2) < Real.log (1 + τ ^ 2) := by
    rw [Real.log_inv] at hlog
    have hsub : (1 + τ ^ 2)⁻¹ - 1 = -(τ ^ 2 / (1 + τ ^ 2)) := by
      field_simp [(by linarith : (1 : ℝ) + τ ^ 2 ≠ 0)]; ring
    linarith
  have hexp_arg : (u ^ 2 / 2) * (τ ^ 2 / (1 + τ ^ 2)) < Real.log (1 + τ ^ 2) / 2 := by
    nlinarith [(by positivity : 0 ≤ τ ^ 2 / (1 + τ ^ 2))]
  rw [normalPriorLRApprox_def, inv_mul_lt_one₀ (Real.sqrt_pos.mpr (by linarith))]
  have hsqrt_eq : Real.sqrt (1 + τ ^ 2) = Real.exp (Real.log (1 + τ ^ 2) / 2) := by
    symm; rw [Real.exp_half, Real.exp_log (by linarith)]
  rw [hsqrt_eq]; exact Real.exp_lt_exp.mpr hexp_arg

/-- For `|u| ≤ 1` and every `τ > 0`, `normalPriorLRApprox u τ ≤ 1`. -/
theorem normalPriorLRApprox_le_one_of_abs_le_one {u τ : ℝ} (hu : |u| ≤ 1) (hτ : 0 < τ) :
    normalPriorLRApprox u τ ≤ 1 :=
  (normalPriorLRApprox_lt_one_of_abs_le_one hu hτ).le

/-- As `τ → 0+`, `normalPriorLRApprox u τ → 1` for every `u ∈ ℝ`. -/
theorem tendsto_normalPriorLRApprox_nhdsWithin_zero (u : ℝ) :
    Tendsto (normalPriorLRApprox u) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (normalPriorLRApprox u) := by
    rw [funext (normalPriorLRApprox_def u)]
    refine Continuous.mul (Continuous.inv₀ (by fun_prop)
      fun τ ↦ (Real.sqrt_pos.mpr (by positivity)).ne') ?_
    exact Real.continuous_exp.comp (continuous_const.mul
      (Continuous.div (by fun_prop) (by fun_prop) fun τ ↦ by positivity))
  have hlim := (hcont.continuousAt (x := (0 : ℝ))).tendsto
  rw [normalPriorLRApprox_zero] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

/-! ### Asymptotic Edwards bound in terms of the $p$-value and comparison with Vovk–Sellke -/

private lemma edwards_pValue_domain {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) (min 1 (Real.sqrt (2 / Real.pi)))) :
    0 < p ∧ p < 1 ∧ Real.pi * p ^ 2 / 2 < 1 := by
  have hp_pos : 0 < p := hp.1
  have hp_lt1 : p < 1 := lt_of_lt_of_le hp.2 (min_le_left _ _)
  have hp_lt_sqrt : p < Real.sqrt (2 / Real.pi) := lt_of_lt_of_le hp.2 (min_le_right _ _)
  have hsq : p ^ 2 < 2 / Real.pi := by
    have := pow_lt_pow_left₀ hp_lt_sqrt hp_pos.le (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at this
  have hmul : Real.pi * p ^ 2 < 2 := by linarith [(lt_div_iff₀' Real.pi_pos).mp hsq]
  exact ⟨hp_pos, hp_lt1, by linarith⟩

/-- As `p → 0+`, the ratio of the asymptotic Edwards bound to the Sellke–Bayarri–Berger bound
converges to `√(e / (2π))`. -/
theorem tendsto_edwardsBoundOfPValue_div_sellkeBayarriBergerBound :
    Tendsto (fun p ↦ edwardsBoundOfPValue p / sellkeBayarriBergerBound p)
      (𝓝[>] 0) (𝓝 (Real.sqrt (Real.exp 1 / (2 * Real.pi)))) := by
  have hinv_log : Tendsto (fun p : ℝ ↦ (Real.log p)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  have hquot_log :
      Tendsto (fun p : ℝ ↦ Real.log (Real.pi * p ^ 2 / 2) / Real.log p) (𝓝[>] 0) (𝓝 2) := by
    have hlim : Tendsto (fun p : ℝ ↦ Real.log (Real.pi / 2) * (Real.log p)⁻¹ + 2)
        (𝓝[>] 0) (𝓝 (Real.log (Real.pi / 2) * 0 + 2)) :=
      (hinv_log.const_mul (Real.log (Real.pi / 2))).add tendsto_const_nhds
    rw [mul_zero, zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with p hp
    have hlogp_ne : Real.log p ≠ 0 := (Real.log_neg hp.1 hp.2).ne
    have hsplit : Real.log (Real.pi * p ^ 2 / 2) = Real.log (Real.pi / 2) + 2 * Real.log p := by
      rw [show Real.pi * p ^ 2 / 2 = (Real.pi / 2) * p ^ 2 by ring,
        Real.log_mul (by positivity) (pow_pos hp.1 2).ne', Real.log_pow]
      push_cast; ring
    rw [hsplit]; field_simp [hlogp_ne]
  have hconst : Real.exp 1 / (2 * Real.sqrt (Real.pi * Real.exp 1 / 2)) =
      Real.sqrt (Real.exp 1 / (2 * Real.pi)) := by
    have hsq : (Real.exp 1 / (2 * Real.sqrt (Real.pi * Real.exp 1 / 2))) ^ 2 =
        Real.exp 1 / (2 * Real.pi) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne']
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hlim_ratio : Tendsto (fun p : ℝ ↦ Real.exp 1 /
        ((Real.log (Real.pi * p ^ 2 / 2) / Real.log p) * Real.sqrt (Real.pi * Real.exp 1 / 2)))
      (𝓝[>] 0) (𝓝 (Real.exp 1 / (2 * Real.sqrt (Real.pi * Real.exp 1 / 2)))) :=
    tendsto_const_nhds.div (hquot_log.mul tendsto_const_nhds) (by positivity)
  rw [hconst] at hlim_ratio
  refine hlim_ratio.congr' ?_
  have hsmall : (0 : ℝ) < min 1 (Real.sqrt (2 / Real.pi)) :=
    lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hsmall] with p hp
  obtain ⟨hp_pos, hp_lt1, harg_lt1⟩ := edwards_pValue_domain hp
  have hlogp_ne : Real.log p ≠ 0 := (Real.log_neg hp_pos hp_lt1).ne
  have hlog2_ne : Real.log (Real.pi * p ^ 2 / 2) ≠ 0 := (Real.log_neg (by positivity) harg_lt1).ne
  have hsqrt_ne : Real.sqrt (Real.pi * Real.exp 1 / 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [edwardsBoundOfPValue_def, sellkeBayarriBergerBound_def]
  field_simp [hp_pos.ne', hlogp_ne, hlog2_ne, hsqrt_ne, (Real.exp_pos 1).ne']

/-- Asymptotic equivalence of `edwardsBound u` and `edwardsBoundOfPValue (2 * gaussianQ u)` as
`u → +∞`. -/
theorem tendsto_edwardsBound_div_edwardsBoundOfPValue :
    Tendsto (fun u ↦ edwardsBound u / edwardsBoundOfPValue (2 * gaussianQ u)) atTop (𝓝 1) := by
  have hmills : Tendsto (fun u : ℝ ↦ u * millsRatio u) atTop (𝓝 1) := tendsto_mul_millsRatio_atTop
  have hlog_u_div_sq : Tendsto (fun u : ℝ ↦ Real.log u / u ^ 2) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero).comp
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have h2 : Tendsto (fun u : ℝ ↦ (Real.log (u ^ 2) / u ^ 2) / 2) atTop (𝓝 (0 / 2)) :=
      (h1.congr fun u ↦ by simp).div_const 2
    rw [zero_div] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
    rw [Real.log_pow]; push_cast; ring
  have hlog_umills : Tendsto (fun u : ℝ ↦ Real.log (u * millsRatio u)) atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hmills
    rwa [Real.log_one] at this
  have hlog_umills_div_sq :
      Tendsto (fun u : ℝ ↦ Real.log (u * millsRatio u) / u ^ 2) atTop (𝓝 0) := by
    have hinv_sq : Tendsto (fun u : ℝ ↦ (u ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa only [div_eq_mul_inv, mul_zero] using hlog_umills.mul hinv_sq
  have hlog_ratio :
      Tendsto (fun u : ℝ ↦ -Real.log (Real.pi * (2 * gaussianQ u) ^ 2 / 2) / u ^ 2)
        atTop (𝓝 1) := by
    have hlim : Tendsto
        (fun u : ℝ ↦ 1 + 2 * (Real.log u / u ^ 2) - 2 * (Real.log (u * millsRatio u) / u ^ 2))
        atTop (𝓝 (1 + 2 * 0 - 2 * 0)) :=
      (tendsto_const_nhds.add (hlog_u_div_sq.const_mul 2)).sub (hlog_umills_div_sq.const_mul 2)
    simp only [mul_zero, add_zero, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hq_eq : 2 * gaussianQ u =
        Real.sqrt (2 / Real.pi) * (u * millsRatio u) * u⁻¹ * Real.exp (-(u ^ 2 / 2)) := by
      rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
        TauCeti.Probability.gaussianPDFReal_zero_one]
      have hconst : 2 * (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 / Real.pi) := by
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two]
        field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
        linarith
      calc
        2 * (millsRatio u * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2))))
          = (2 * (Real.sqrt (2 * Real.pi))⁻¹) * millsRatio u * Real.exp (-(u ^ 2 / 2)) := by ring
        _ = Real.sqrt (2 / Real.pi) * (u * millsRatio u) * u⁻¹ * Real.exp (-(u ^ 2 / 2)) := by
              rw [hconst]; field_simp [hu.ne']
    have hinner : Real.pi * (2 * gaussianQ u) ^ 2 / 2 =
        (u * millsRatio u) ^ 2 * (u ^ 2)⁻¹ * Real.exp (-(u ^ 2)) := by
      rw [hq_eq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      rw [show (2 : ℕ) * -(u ^ 2 / 2) = -(u ^ 2) by push_cast; ring, inv_pow]
      field_simp [Real.pi_pos.ne']
    have hum_pos : 0 < u * millsRatio u := mul_pos hu (millsRatio_pos u)
    have hlog_eq : Real.log (Real.pi * (2 * gaussianQ u) ^ 2 / 2) =
        2 * Real.log (u * millsRatio u) - 2 * Real.log u - u ^ 2 := by
      rw [hinner, Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (pow_pos hum_pos 2).ne' (inv_pos.mpr (pow_pos hu 2)).ne',
        Real.log_exp, Real.log_inv, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hlog_eq]; field_simp [hu.ne']; ring
  have hprod : Tendsto (fun u : ℝ ↦
      (u * millsRatio u) * (-Real.log (Real.pi * (2 * gaussianQ u) ^ 2 / 2) / u ^ 2))
      atTop (𝓝 (1 * 1)) := hmills.mul hlog_ratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [edwardsBound_def, edwardsBoundOfPValue_def, gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp_cancel : Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsqrt_cancel : (Real.sqrt (Real.exp 1 * u ^ 2))⁻¹ * (2 * (Real.sqrt (2 * Real.pi))⁻¹) *
      Real.sqrt (Real.pi * Real.exp 1 / 2) = u⁻¹ := by
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [Real.sqrt_mul he_pos.le, Real.sqrt_sq hu.le, Real.sqrt_mul zero_le_two,
      Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [hu.ne', (Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.sqrt_pos.mpr he_pos).ne']
    linarith
  have hdiv_neg : ∀ a b : ℝ, a / -(1 / b) = -(a * b) := fun a b ↦ by
    rw [div_neg, one_div, div_inv_eq_mul]
  rw [hdiv_neg]
  set qTerm : ℝ := 2 * (millsRatio u * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2))))
  set L : ℝ := Real.log (Real.pi * qTerm ^ 2 / 2)
  calc
    u * millsRatio u * (-L / u ^ 2) = -(millsRatio u * u⁻¹ * L) := by field_simp [hu.ne']
    _ = -(millsRatio u * ((Real.sqrt (Real.exp 1 * u ^ 2))⁻¹ * (2 * (Real.sqrt (2 * Real.pi))⁻¹) *
          Real.sqrt (Real.pi * Real.exp 1 / 2)) * L *
          (Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2)))) := by
        rw [hsqrt_cancel, hexp_cancel, mul_one]
    _ = -((Real.sqrt (Real.exp 1 * u ^ 2))⁻¹ * Real.exp (u ^ 2 / 2) *
          (qTerm * L * Real.sqrt (Real.pi * Real.exp 1 / 2))) := by
        dsimp only [qTerm]; ring

/-- For sufficiently small `p > 0`, the asymptotic Edwards bound is strictly positive and
strictly smaller than the Sellke–Bayarri–Berger bound. -/
theorem eventually_edwardsBoundOfPValue_lt_sellkeBayarriBergerBound :
    ∀ᶠ p in 𝓝[>] (0 : ℝ),
      0 < edwardsBoundOfPValue p ∧ edwardsBoundOfPValue p < sellkeBayarriBergerBound p := by
  have hlt1 : Real.sqrt (Real.exp 1 / (2 * Real.pi)) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by positivity)]
    linarith [Real.exp_one_lt_three, Real.pi_gt_three]
  have hev_ratio :=
    tendsto_edwardsBoundOfPValue_div_sellkeBayarriBergerBound.eventually (Iio_mem_nhds hlt1)
  have hsmall : (0 : ℝ) < min 1 (Real.sqrt (2 / Real.pi)) :=
    lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  filter_upwards [hev_ratio, Ioo_mem_nhdsGT hsmall] with p hratio hp
  obtain ⟨hp_pos, hp_lt1, harg_lt1⟩ := edwards_pValue_domain hp
  have hEB_pos : 0 < edwardsBoundOfPValue p := by
    rw [edwardsBoundOfPValue_def, neg_pos, one_div, inv_lt_zero]
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hp_pos (Real.log_neg (by positivity) harg_lt1))
      (Real.sqrt_pos.mpr (by positivity))
  have hSBB_pos : 0 < sellkeBayarriBergerBound p := by
    rw [sellkeBayarriBergerBound_def, neg_pos, one_div, inv_lt_zero]
    exact mul_neg_of_pos_of_neg (mul_pos (Real.exp_pos 1) hp_pos) (Real.log_neg hp_pos hp_lt1)
  exact ⟨hEB_pos, (div_lt_one hSBB_pos).mp hratio⟩

/-! ### One-sided uniform priors and Bayesian interpretation of the 1-sided $p$-value -/

/-- For `θ₀ ∈ (0, 1)` and `α < 1 - max θ₀ (1 - θ₀)`, both one-sided intervals
`(θ₀, θ₀ + α)` and `(θ₀ - α, θ₀)` lie inside `(0, 1)`. -/
theorem oneSidedUniform_intervals_subset_Ioo {θ₀ α : ℝ}
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hα_lt : α < 1 - max θ₀ (1 - θ₀)) :
    Set.Ioo θ₀ (θ₀ + α) ⊆ Set.Ioo (0 : ℝ) 1 ∧ Set.Ioo (θ₀ - α) θ₀ ⊆ Set.Ioo (0 : ℝ) 1 := by
  have h1 : θ₀ ≤ max θ₀ (1 - θ₀) := le_max_left _ _
  have h2 : 1 - θ₀ ≤ max θ₀ (1 - θ₀) := le_max_right _ _
  exact ⟨fun _ hx ↦ ⟨hθ₀.1.trans hx.1, by linarith [hx.2]⟩,
    fun _ hx ↦ ⟨by linarith [hx.1], hx.2.trans hθ₀.2⟩⟩

/-- Exact Gaussian-integral representation of `Papers.arxiv_2408_12905.gaussianApproxLR` for the
right-sided uniform prior on `(θ₀, θ₀ + α)`. -/
theorem gaussianApproxLR_uniform_right {θ₀ α : ℝ} {n k : ℕ}
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n) :
    let c₀ := Real.sqrt (θ₀ * (1 - θ₀))
    let u := (θ₀ * n - k) / (c₀ * Real.sqrt n)
    gaussianApproxLR θ₀ n k (Set.indicator (Set.Ioo θ₀ (θ₀ + α)) (fun _ ↦ α⁻¹)) =
      (c₀ / (α * Real.sqrt n)) * Real.exp (u ^ 2 / 2) *
        ∫ x in Set.Ioo (-u - α * Real.sqrt n / c₀) (-u), Real.exp (-(x ^ 2 / 2)) := by
  intro c₀ u
  rw [gaussianApproxLR_indicator_Ioo hθ₀ hn]
  rw [show -u + (θ₀ - (θ₀ + α)) * Real.sqrt n / c₀ = -u - α * Real.sqrt n / c₀ by ring,
    show -u + (θ₀ - θ₀) * Real.sqrt n / c₀ = -u by ring,
    show α⁻¹ * (c₀ / Real.sqrt n) = c₀ / (α * Real.sqrt n) by ring]

/-- Exact Gaussian-integral representation of `Papers.arxiv_2408_12905.gaussianApproxLR` for the
left-sided uniform prior on `(θ₀ - α, θ₀)`. -/
theorem gaussianApproxLR_uniform_left {θ₀ α : ℝ} {n k : ℕ}
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n) :
    let c₀ := Real.sqrt (θ₀ * (1 - θ₀))
    let u := (θ₀ * n - k) / (c₀ * Real.sqrt n)
    gaussianApproxLR θ₀ n k (Set.indicator (Set.Ioo (θ₀ - α) θ₀) (fun _ ↦ α⁻¹)) =
      (c₀ / (α * Real.sqrt n)) * Real.exp (u ^ 2 / 2) *
        ∫ x in Set.Ioo (-u) (-u + α * Real.sqrt n / c₀), Real.exp (-(x ^ 2 / 2)) := by
  intro c₀ u
  rw [gaussianApproxLR_indicator_Ioo hθ₀ hn]
  rw [show -u + (θ₀ - θ₀) * Real.sqrt n / c₀ = -u by ring,
    show -u + (θ₀ - (θ₀ - α)) * Real.sqrt n / c₀ = -u + α * Real.sqrt n / c₀ by ring,
    show α⁻¹ * (c₀ / Real.sqrt n) = c₀ / (α * Real.sqrt n) by ring]

/-- For fixed `θ₀ ∈ (0, 1)`, `α > 0`, and `u ∈ ℝ`, the ratio of the right-sided and left-sided
uniform-prior Gaussian integrals converges to `gaussianQ u / (1 - gaussianQ u)` as `n → ∞`. -/
theorem tendsto_oneSidedUniform_integral_ratio {θ₀ α : ℝ}
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hα_pos : 0 < α) (u : ℝ) :
    let c₀ := Real.sqrt (θ₀ * (1 - θ₀))
    Tendsto
      (fun n : ℕ ↦
        (∫ x in Set.Ioo (-u - α * Real.sqrt n / c₀) (-u), Real.exp (-(x ^ 2 / 2))) /
          (∫ x in Set.Ioo (-u) (-u + α * Real.sqrt n / c₀), Real.exp (-(x ^ 2 / 2))))
      atTop (𝓝 (gaussianQ u / (1 - gaussianQ u))) := by
  intro c₀
  have hc₀ : 0 < c₀ := c₀_pos_of_mem_Ioo hθ₀
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hscale : Tendsto (fun n : ℕ ↦ (α / c₀) * Real.sqrt n) atTop atTop :=
    Tendsto.const_mul_atTop (div_pos hα_pos hc₀) hsqrt
  have hleft_lim : Tendsto
      (fun n : ℕ ↦ ∫ x in Set.Ioo (-u - α * Real.sqrt n / c₀) (-u), Real.exp (-(x ^ 2 / 2)))
      atTop (𝓝 (Real.sqrt (2 * Real.pi) * gaussianQ u)) := by
    have ha : Tendsto (fun n : ℕ ↦ -u - α * Real.sqrt n / c₀) atTop atBot :=
      (tendsto_atBot_add_const_right atTop (-u) (tendsto_neg_atTop_atBot.comp hscale)).congr
        fun n ↦ by dsimp only [Function.comp_def]; ring
    have hlim :=
      intervalIntegral_tendsto_integral_Iic (-u) integrable_exp_neg_sq_div_two.integrableOn ha
    rw [setIntegral_Iic_exp_neg_sq_div_two (-u), neg_neg] at hlim
    refine hlim.congr fun n ↦ ?_
    have hnn : 0 ≤ α * Real.sqrt n / c₀ :=
      div_nonneg (mul_nonneg hα_pos.le (Real.sqrt_nonneg n)) hc₀.le
    exact (setIntegral_Ioo_eq_intervalIntegral_of_le (by linarith)).symm
  have hright_lim : Tendsto
      (fun n : ℕ ↦ ∫ x in Set.Ioo (-u) (-u + α * Real.sqrt n / c₀), Real.exp (-(x ^ 2 / 2)))
      atTop (𝓝 (Real.sqrt (2 * Real.pi) * (1 - gaussianQ u))) := by
    have hb : Tendsto (fun n : ℕ ↦ -u + α * Real.sqrt n / c₀) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-u) hscale).congr fun n ↦ by ring
    have hlim :=
      intervalIntegral_tendsto_integral_Ioi (-u) integrable_exp_neg_sq_div_two.integrableOn hb
    rw [setIntegral_Ioi_exp_neg_sq_div_two (-u), gaussianQ_neg] at hlim
    refine hlim.congr fun n ↦ ?_
    have hnn : 0 ≤ α * Real.sqrt n / c₀ :=
      div_nonneg (mul_nonneg hα_pos.le (Real.sqrt_nonneg n)) hc₀.le
    exact (setIntegral_Ioo_eq_intervalIntegral_of_le (by linarith)).symm
  have hden_pos : 0 < Real.sqrt (2 * Real.pi) * (1 - gaussianQ u) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (sub_pos.mpr (gaussianQ_lt_one u))
  have hdiv := hleft_lim.div hright_lim hden_pos.ne'
  rwa [mul_div_mul_left _ _ (Real.sqrt_pos.mpr (by positivity)).ne'] at hdiv

private lemma setIntegral_Ioo_exp_neg_sq_div_two {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, Real.exp (-(x ^ 2 / 2)) =
      Real.sqrt (2 * Real.pi) * (gaussianQ a - gaussianQ b) := by
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hfun : (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) = fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) :=
    funext fun x ↦ by congr 1; ring
  have hsplit : (∫ x in (0 : ℝ)..a, Real.exp (-x ^ 2 / 2)) +
      (∫ x in a..b, Real.exp (-x ^ 2 / 2)) = ∫ x in (0 : ℝ)..b, Real.exp (-x ^ 2 / 2) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hfun ▸ integrable_exp_neg_sq_div_two).intervalIntegrable)
      ((hfun ▸ integrable_exp_neg_sq_div_two).intervalIntegrable)
  rw [setIntegral_Ioo_eq_intervalIntegral_of_le hab, hfun,
    gaussianQ_eq_half_sub_intervalIntegral a, gaussianQ_eq_half_sub_intervalIntegral b]
  have hdiff :
      (1 / 2 - (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..a, Real.exp (-u ^ 2 / 2)) -
        (1 / 2 - (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..b, Real.exp (-u ^ 2 / 2)) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x in a..b, Real.exp (-x ^ 2 / 2) := by
    rw [← hsplit]; ring
  rw [hdiff, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Ratio of the Gaussian likelihood-ratio approximations for the right-sided uniform prior
`Unif(θ₀, θ₀ + α)` and left-sided uniform prior `Unif(θ₀ - α, θ₀)` along any integer sequence
`k n` whose standardized deviation converges to `u`, converging as `n → ∞` to
`gaussianQ u / (1 - gaussianQ u) = Φ(-u) / (1 - Φ(-u))`. -/
theorem tendsto_oneSidedUniform_gaussianApproxLR_ratio {θ₀ α : ℝ}
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hα_pos : 0 < α) (k : ℕ → ℕ) (u : ℝ)
    (hk : Tendsto (fun n : ℕ ↦
      (θ₀ * (n : ℝ) - (k n : ℝ)) / (Real.sqrt (θ₀ * (1 - θ₀)) * Real.sqrt n)) atTop (𝓝 u)) :
    Tendsto
      (fun n : ℕ ↦
        gaussianApproxLR θ₀ n (k n) (Set.indicator (Set.Ioo θ₀ (θ₀ + α)) (fun _ ↦ α⁻¹)) /
          gaussianApproxLR θ₀ n (k n) (Set.indicator (Set.Ioo (θ₀ - α) θ₀) (fun _ ↦ α⁻¹)))
      atTop (𝓝 (gaussianQ u / (1 - gaussianQ u))) := by
  set c₀ : ℝ := Real.sqrt (θ₀ * (1 - θ₀))
  set uSeq : ℕ → ℝ := fun n ↦ (θ₀ * (n : ℝ) - (k n : ℝ)) / (c₀ * Real.sqrt n)
  have hc₀ : 0 < c₀ := c₀_pos_of_mem_Ioo hθ₀
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hscale : Tendsto (fun n : ℕ ↦ (α / c₀) * Real.sqrt n) atTop atTop :=
    Tendsto.const_mul_atTop (div_pos hα_pos hc₀) hsqrt
  have hneg_u : Tendsto (fun n : ℕ ↦ -uSeq n) atTop (𝓝 (-u)) := hk.neg
  have ha_bot : Tendsto (fun n : ℕ ↦ -uSeq n - α * Real.sqrt n / c₀) atTop atBot := by
    have h1 : Tendsto (fun n : ℕ ↦ -uSeq n + -((α / c₀) * Real.sqrt n)) atTop atBot :=
      Tendsto.add_atBot hneg_u (tendsto_neg_atTop_atBot.comp hscale)
    exact h1.congr fun n ↦ by ring
  have hc_top : Tendsto (fun n : ℕ ↦ -uSeq n + α * Real.sqrt n / c₀) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ -uSeq n + (α / c₀) * Real.sqrt n) atTop atTop :=
      Tendsto.add_atTop hneg_u hscale
    exact h1.congr fun n ↦ by ring
  have hQ_a : Tendsto (fun n : ℕ ↦ gaussianQ (-uSeq n - α * Real.sqrt n / c₀)) atTop (𝓝 1) :=
    tendsto_gaussianQ_atBot.comp ha_bot
  have hQ_b : Tendsto (fun n : ℕ ↦ gaussianQ (-uSeq n)) atTop (𝓝 (1 - gaussianQ u)) := by
    have h := (continuous_gaussianQ.tendsto (-u)).comp hneg_u
    rwa [gaussianQ_neg] at h
  have hQ_c : Tendsto (fun n : ℕ ↦ gaussianQ (-uSeq n + α * Real.sqrt n / c₀)) atTop (𝓝 0) :=
    tendsto_gaussianQ_atTop.comp hc_top
  have hnum : Tendsto (fun n : ℕ ↦
      gaussianQ (-uSeq n - α * Real.sqrt n / c₀) - gaussianQ (-uSeq n))
      atTop (𝓝 (gaussianQ u)) := by
    simpa only [sub_sub_cancel] using hQ_a.sub hQ_b
  have hden : Tendsto (fun n : ℕ ↦
      gaussianQ (-uSeq n) - gaussianQ (-uSeq n + α * Real.sqrt n / c₀))
      atTop (𝓝 (1 - gaussianQ u)) := by
    simpa only [sub_zero] using hQ_b.sub hQ_c
  have hden_ne : 1 - gaussianQ u ≠ 0 := (sub_pos.mpr (gaussianQ_lt_one u)).ne'
  refine (hnum.div hden hden_ne).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsn : 0 < Real.sqrt n := sqrt_natCast_pos hn
  have hnn : 0 ≤ α * Real.sqrt n / c₀ :=
    div_nonneg (mul_nonneg hα_pos.le hsn.le) hc₀.le
  have hpref : (c₀ / (α * Real.sqrt n)) * Real.exp (uSeq n ^ 2 / 2) ≠ 0 := by positivity
  have hsqrt2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [gaussianApproxLR_uniform_right hθ₀ hn, gaussianApproxLR_uniform_left hθ₀ hn]
  change (gaussianQ (-uSeq n - α * Real.sqrt n / c₀) - gaussianQ (-uSeq n)) /
      (gaussianQ (-uSeq n) - gaussianQ (-uSeq n + α * Real.sqrt n / c₀)) =
    ((c₀ / (α * Real.sqrt n)) * Real.exp (uSeq n ^ 2 / 2) *
      ∫ x in Set.Ioo (-uSeq n - α * Real.sqrt n / c₀) (-uSeq n), Real.exp (-(x ^ 2 / 2))) /
    ((c₀ / (α * Real.sqrt n)) * Real.exp (uSeq n ^ 2 / 2) *
      ∫ x in Set.Ioo (-uSeq n) (-uSeq n + α * Real.sqrt n / c₀), Real.exp (-(x ^ 2 / 2)))
  rw [mul_div_mul_left _ _ hpref,
    setIntegral_Ioo_exp_neg_sq_div_two (by linarith),
    setIntegral_Ioo_exp_neg_sq_div_two (by linarith),
    mul_div_mul_left _ _ hsqrt2pi]

/-- Non-vacuity witness for
`Papers.arxiv_2408_12905.tendsto_oneSidedUniform_gaussianApproxLR_ratio`: for every
`θ₀ ∈ (0, 1)` and `u ∈ ℝ`, there exists an integer sequence `k : ℕ → ℕ` (eventually satisfying
`k n ≤ n`) whose standardized deviation converges to `u`. -/
theorem exists_nat_seq_tendsto_stdDevScore {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (u : ℝ) :
    ∃ k : ℕ → ℕ, (∀ᶠ n in atTop, k n ≤ n) ∧
      Tendsto (fun n : ℕ ↦
        (θ₀ * (n : ℝ) - (k n : ℝ)) / (Real.sqrt (θ₀ * (1 - θ₀)) * Real.sqrt n))
        atTop (𝓝 u) := by
  set c₀ : ℝ := Real.sqrt (θ₀ * (1 - θ₀))
  have hc₀ : 0 < c₀ := c₀_pos_of_mem_Ioo hθ₀
  let x : ℕ → ℝ := fun n ↦ θ₀ * (n : ℝ) - u * c₀ * Real.sqrt n
  refine ⟨fun n ↦ Nat.floor (x n), ?_, ?_⟩
  · have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n : ℕ ↦ (u * c₀) / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    have hlim : Tendsto (fun n : ℕ ↦ θ₀ - (u * c₀) / Real.sqrt n) atTop (𝓝 θ₀) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    have hlt1 : ∀ᶠ n : ℕ in atTop, θ₀ - (u * c₀) / Real.sqrt n < 1 :=
      hlim.eventually (Iio_mem_nhds hθ₀.2)
    filter_upwards [eventually_ge_atTop 1, hlt1] with n hn h1
    have hsn : 0 < Real.sqrt n := sqrt_natCast_pos hn
    have hsn_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hx_le : x n ≤ (n : ℝ) := by
      have hmul : (θ₀ - (u * c₀) / Real.sqrt n) * (n : ℝ) ≤ 1 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h1.le (Nat.cast_nonneg n)
      have hrew : (θ₀ - (u * c₀) / Real.sqrt n) * (n : ℝ) = x n := by
        dsimp only [x]
        field_simp [hsn.ne']
        linear_combination u * c₀ * hsn_sq
      linarith
    exact Nat.floor_le_of_le hx_le
  · have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n : ℕ ↦ (u * c₀) / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    have hlim : Tendsto (fun n : ℕ ↦ θ₀ - (u * c₀) / Real.sqrt n) atTop (𝓝 θ₀) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < θ₀ - (u * c₀) / Real.sqrt n :=
      hlim.eventually (Ioi_mem_nhds hθ₀.1)
    have hden_top : Tendsto (fun n : ℕ ↦ c₀ * Real.sqrt n) atTop atTop :=
      Tendsto.const_mul_atTop hc₀ hsqrt_top
    have herr_hi : Tendsto (fun n : ℕ ↦ u + 1 / (c₀ * Real.sqrt n)) atTop (𝓝 u) := by
      simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_hi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, hpos] with n hn h0
      have hsn : 0 < Real.sqrt n := sqrt_natCast_pos hn
      have hden : 0 < c₀ * Real.sqrt n := mul_pos hc₀ hsn
      have hsn_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      have hx_nn : 0 ≤ x n := by
        have hrew : (θ₀ - (u * c₀) / Real.sqrt n) * (n : ℝ) = x n := by
          dsimp only [x]
          field_simp [hsn.ne']
          linear_combination u * c₀ * hsn_sq
        rw [← hrew]
        exact mul_nonneg h0.le (Nat.cast_nonneg n)
      have hfl : (Nat.floor (x n) : ℝ) ≤ x n := Nat.floor_le hx_nn
      rw [le_div_iff₀ hden]
      dsimp only [x] at hfl
      linarith
    · filter_upwards [eventually_ge_atTop 1, hpos] with n hn _
      have hsn : 0 < Real.sqrt n := sqrt_natCast_pos hn
      have hden : 0 < c₀ * Real.sqrt n := mul_pos hc₀ hsn
      have hfl : x n < (Nat.floor (x n) : ℝ) + 1 := Nat.lt_floor_add_one (x n)
      rw [div_le_iff₀ hden, add_mul, div_mul_cancel₀ _ hden.ne']
      dsimp only [x] at hfl
      linarith

end Papers.arxiv_2408_12905
