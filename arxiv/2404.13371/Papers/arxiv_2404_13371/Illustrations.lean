module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, Yi-Shan Wong, "On
   Risk-Sensitive Decision Making Under Uncertainty", arXiv:2404.13371,
   https://arxiv.org/abs/2404.13371v1, DOI: https://doi.org/10.23919/ACC63710.2025.11108105.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chung-Han Hsieh and Yi-Shan Wong, "On Risk-Sensitive Decision Making Under Uncertainty",
arXiv:2404.13371 (v1), https://arxiv.org/abs/2404.13371v1, DOI:
https://doi.org/10.23919/ACC63710.2025.11108105. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2404_13371/README.md.
-/

public import Papers.arxiv_2404_13371.Optimality
public import Papers.arxiv_2404_13371.Appendix

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration

/-!
# Illustrative Applications: Optimal Betting and Retail Inventory (`arXiv:2404.13371` Section IV)

This module formalizes Section IV of Chung-Han Hsieh and
Yi-Shan Wong, *"On Risk-Sensitive Decision Making Under Uncertainty"* (`arXiv:2404.13371v1`),
analyzing the two-alternative optimal betting model (Subsection IV-A) and the two-category retail
inventory management model (Subsection IV-B):

1. **Two-asset simplex parameterization**:
   - `twoAssetGain`: simplex weight vector $(1 - K_2, K_2) \in \mathbb{R}^2$, with membership
     characterization `isProbDist_twoAssetGain_iff` ($0 \le K_2 \le 1$).

2. **Subsection IV-A — Optimal Betting**:
   - `bernoulliBetMeasure` and `bernoulliBetPayoff`: two-alternative Bernoulli betting process
     with riskless zero-interest option $X_1(k) = 0$ and risky option $X_2(k) \in \{-1/2, 1/2\}$
     with $\mathbb{P}(X_2(k) = 1/2) = p$.
   - `bernoulliBetLogVariance`, `bernoulliBetLogVariance_eq_sq_log_div`, and
     `variance_bernoulliBet_eq`: closed-form log-variance
     $v(K_2) = p(1 - p)\left(\log \frac{2 + K_2}{2 - K_2}\right)^2$.
   - `bernoulliBetLogVarianceDeriv`, `bernoulliBetLogVarianceSecondDeriv`,
     `hasDerivAt_bernoulliBetLogVariance`, `hasDerivAt_bernoulliBetLogVarianceDeriv`,
     `bernoulliBetLogVarianceSecondDeriv_nonneg`, `convexOn_bernoulliBetLogVariance`, and
     `concaveOn_riskSensitiveObjective_bernoulliBet`: exact second derivative
     $\frac{\partial^2 v}{\partial K_2^2}
       = \frac{16 p(1 - p)(2 + K_2 \log\frac{2 + K_2}{2 - K_2})}{(K_2^2 - 4)^2} \ge 0$,
     convexity of $v(K_2)$, and concavity of $U_1^\rho(K; X)$ on the simplex.
   - `bernoulliBetOptimalityLhs`, `riskSensitiveKKTLhs_bernoulliBet_sub_one`,
     `kellyBetOptimalGain_optimal`, and `kellyBetOptimalGain_at_three_fourths`: exact first-order
     stationarity condition for $X_2 \in \{-1/2, 1/2\}$ and optimality of Kelly's solution
     $K_2^* = 2(2p - 1)$ at $\rho = 0$ for $p \in (1/2, 3/4)$ (and $K_2^* = 1$ at $p = 3/4$),
     alongside `displayedBettingFormula_ne_zero_at_kelly` documenting the sign/denominator typo in
     the displayed equation at lines 398–401 of `main.tex`.

3. **Subsection IV-B — Retail Inventory Management**:
   - `inventoryPayoff` and `variance_inventory_eq_intervalIntegral`: interval-integral
     representation of the log-variance against `erlangCompoundReturnPdf` over
     $(-1, (1 + X_{\max})^n - 1)$ for uniform demand fluctuations
     $X_2(k) \sim \mathrm{Uniform}(-1, X_{\max})$.
   - `inventory_corner_kkt_optimal_at_symmetric_uniform`: verification of the KKT optimality
     conditions for the pure category-1 policy $K^* = (1, 0)$ under symmetric uniform demand
     $X_{\max} = 1$ (covering $n = 5$, $\rho = 1/2$).

## Main declarations

* `Papers.arxiv_2404_13371.twoAssetGain`,
  `Papers.arxiv_2404_13371.isProbDist_twoAssetGain_iff`
* `Papers.arxiv_2404_13371.bernoulliBetLogVariance`,
  `Papers.arxiv_2404_13371.variance_bernoulliBet_eq`,
  `Papers.arxiv_2404_13371.bernoulliBetLogVarianceSecondDeriv`,
  `Papers.arxiv_2404_13371.convexOn_bernoulliBetLogVariance`,
  `Papers.arxiv_2404_13371.concaveOn_riskSensitiveObjective_bernoulliBet`
* `Papers.arxiv_2404_13371.bernoulliBetOptimalityLhs`,
  `Papers.arxiv_2404_13371.kellyBetOptimalGain_optimal`,
  `Papers.arxiv_2404_13371.displayedBettingFormula_ne_zero_at_kelly`
* `Papers.arxiv_2404_13371.variance_inventory_eq_intervalIntegral`,
  `Papers.arxiv_2404_13371.inventory_corner_kkt_optimal_at_symmetric_uniform`

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.13371v1`):
* Subsection IV-A (Optimal Betting, lines 370–442):
  `twoAssetGain`, `bernoulliBetMeasure`, `bernoulliBetPayoff`, `bernoulliBetLogVariance`,
  `bernoulliBetLogVariance_eq_sq_log_div`, `variance_bernoulliBet_eq`,
  `bernoulliBetLogVarianceDeriv`, `bernoulliBetLogVarianceSecondDeriv`,
  `hasDerivAt_bernoulliBetLogVariance`, `hasDerivAt_bernoulliBetLogVarianceDeriv`,
  `bernoulliBetLogVarianceSecondDeriv_nonneg`, `convexOn_bernoulliBetLogVariance`,
  `concaveOn_riskSensitiveObjective_bernoulliBet`, `bernoulliBetOptimalityLhs`,
  `riskSensitiveKKTLhs_bernoulliBet_sub_one`, `kellyBetOptimalGain_optimal`,
  `kellyBetOptimalGain_at_three_fourths`, `displayedBettingFormula`,
  `displayedBettingFormula_ne_zero_at_kelly`.
* Subsection IV-B (Retail Inventory Management, lines 444–477):
  `inventoryPayoff`, `variance_inventory_eq_intervalIntegral`,
  `inventory_corner_kkt_optimal_at_symmetric_uniform`.

## Formalization Notes

In `main.tex` lines 398–401 of `arXiv:2404.13371v1`, the displayed formula for the first-order
stationarity function $f(p, K_2, \rho)$ substitutes the expression for payoffs in $\{-1, 1\}$
rather than the specified model $X_2(k) \in \{-1/2, 1/2\}$. At $p = 3/5$, $\rho = 0$, and the
optimal gain $K_2^* = 2(2p - 1) = 2/5$, the displayed expression evaluates to $-1/7 \ne 0$
(`displayedBettingFormula_ne_zero_at_kelly`), whereas the exact stationarity condition derived
from Lemma 3.2 (`bernoulliBetOptimalityLhs`) vanishes (`kellyBetOptimalGain_optimal`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Interval

namespace Papers.arxiv_2404_13371

/-! ### Two-asset simplex parameterization -/

section TwoAssetSimplex

/-- Two-asset portfolio allocation vector $(1 - K_2, K_2) \in \mathbb{R}^2$ parameterized by the
fraction $K_2 \in \mathbb{R}$ allocated to the second alternative. -/
def twoAssetGain (K₂ : ℝ) : Fin 2 → ℝ := ![1 - K₂, K₂]

/-- Functional definitional identity for `twoAssetGain`. -/
lemma twoAssetGain_def (K₂ : ℝ) : twoAssetGain K₂ = ![1 - K₂, K₂] := rfl

@[simp, grind =]
lemma twoAssetGain_zero (K₂ : ℝ) : twoAssetGain K₂ 0 = 1 - K₂ := rfl

@[simp, grind =]
lemma twoAssetGain_one (K₂ : ℝ) : twoAssetGain K₂ 1 = K₂ := rfl

/-- `twoAssetGain K₂` belongs to the unit simplex `ProbabilityTheory.IsProbDist` if and only if
$0 \le K_2 \le 1$. -/
theorem isProbDist_twoAssetGain_iff {K₂ : ℝ} :
    IsProbDist (twoAssetGain K₂) ↔ 0 ≤ K₂ ∧ K₂ ≤ 1 := by
  rw [isProbDist_iff]
  constructor
  · rintro ⟨hnonneg, _⟩
    have h0 := hnonneg 0
    have h1 := hnonneg 1
    simp only [twoAssetGain_zero, twoAssetGain_one] at h0 h1
    exact ⟨h1, by linarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [twoAssetGain_zero, twoAssetGain_one] <;> linarith
    · simp [Fin.sum_univ_two, twoAssetGain_zero, twoAssetGain_one]

/-- Every simplex vector $K : \mathrm{Fin}\,2 \to \mathbb{R}$ equals `twoAssetGain (K 1)`. -/
lemma twoAssetGain_eq_self_of_isProbDist {K : Fin 2 → ℝ} (hK : IsProbDist K) :
    twoAssetGain (K 1) = K := by
  have hsum := hK.sum_eq_one
  rw [Fin.sum_univ_two] at hsum
  ext i
  fin_cases i
  · simp [twoAssetGain_zero]; linarith
  · simp [twoAssetGain_one]

end TwoAssetSimplex

/-! ### Subsection IV-A: Optimal Betting -/

section OptimalBetting

/-- Bernoulli probability measure on `Bool` assigning probability $p \in [0, 1]$ to `true`
(the $+1/2$ payoff state) and $1 - p$ to `false` (the $-1/2$ payoff state). -/
noncomputable def bernoulliBetMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure Bool :=
  bernoulliMeasure true false ⟨p, hp0, hp1⟩

instance instIsProbabilityMeasureBernoulliBet (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBetMeasure p hp0 hp1) := by
  unfold bernoulliBetMeasure
  infer_instance

/-- Two-alternative optimal betting payoff process: $X_1(k) = 0$ identically and
$X_2(k) \in \{-1/2, 1/2\}$. -/
noncomputable def bernoulliBetPayoff : ℕ → Bool → Fin 2 → ℝ :=
  fun _ b i ↦ if i = 0 then 0 else if b then 1 / 2 else -1 / 2

lemma dotProduct_twoAssetGain_bernoulliBetPayoff (K₂ : ℝ) (b : Bool) :
    twoAssetGain K₂ ⬝ᵥ compoundedReturn bernoulliBetPayoff 1 b =
      if b then 1 + K₂ / 2 else 1 - K₂ / 2 := by
  cases b <;> simp [dotProduct, Fin.sum_univ_two, bernoulliBetPayoff] <;> ring

/-- Closed-form log-variance function $v(K_2)$ of the two-alternative Bernoulli betting model
with $X_2 \in \{-1/2, 1/2\}$ and $\mathbb{P}(X_2 = 1/2) = p$. -/
noncomputable def bernoulliBetLogVariance (p K₂ : ℝ) : ℝ :=
  p * (Real.log (1 + K₂ / 2)) ^ 2 + (1 - p) * (Real.log (1 - K₂ / 2)) ^ 2 -
    (p * Real.log (1 + K₂ / 2) + (1 - p) * Real.log (1 - K₂ / 2)) ^ 2

/-- Definitional unfolding of `bernoulliBetLogVariance`. -/
lemma bernoulliBetLogVariance_def (p K₂ : ℝ) :
    bernoulliBetLogVariance p K₂ =
      p * (Real.log (1 + K₂ / 2)) ^ 2 + (1 - p) * (Real.log (1 - K₂ / 2)) ^ 2 -
        (p * Real.log (1 + K₂ / 2) + (1 - p) * Real.log (1 - K₂ / 2)) ^ 2 := rfl

/-- Compact factorization $v(K_2) = p(1 - p)\left(\log\frac{2 + K_2}{2 - K_2}\right)^2$ on
$(-2, 2)$. -/
theorem bernoulliBetLogVariance_eq_sq_log_div (p : ℝ) {K₂ : ℝ} (hK₂ : K₂ ∈ Set.Ioo (-2) 2) :
    bernoulliBetLogVariance p K₂ = p * (1 - p) * (Real.log ((2 + K₂) / (2 - K₂))) ^ 2 := by
  have h1 : 0 < 1 + K₂ / 2 := by linarith [hK₂.1]
  have h2 : 0 < 1 - K₂ / 2 := by linarith [hK₂.2]
  have hquot : (2 + K₂) / (2 - K₂) = (1 + K₂ / 2) / (1 - K₂ / 2) := by
    field_simp [h2.ne', (by linarith [hK₂.2] : (2 - K₂ : ℝ) ≠ 0)]
  rw [bernoulliBetLogVariance_def, hquot, Real.log_div h1.ne' h2.ne']
  ring

private lemma integral_bernoulliBet (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ b, f b ∂(bernoulliBetMeasure p hp0 hp1) = p * f true + (1 - p) * f false := by
  unfold bernoulliBetMeasure
  rw [integral_bernoulliMeasure]
  simp [sub_eq_add_neg]

/-- Measure-theoretic variance of $\log\langle (1 - K_2, K_2), \mathcal{R}_1 \rangle$ under
`bernoulliBetMeasure p` equals `bernoulliBetLogVariance p K₂`. -/
theorem variance_bernoulliBet_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K₂ : ℝ) :
    variance (fun b ↦ Real.log (twoAssetGain K₂ ⬝ᵥ compoundedReturn bernoulliBetPayoff 1 b))
      (bernoulliBetMeasure p hp0 hp1) = bernoulliBetLogVariance p K₂ := by
  have hLp : MemLp (fun b ↦ Real.log (twoAssetGain K₂ ⬝ᵥ compoundedReturn bernoulliBetPayoff 1 b))
      2 (bernoulliBetMeasure p hp0 hp1) :=
    MemLp.of_discrete
  rw [variance_eq_sub hLp]
  change (∫ b, (Real.log (twoAssetGain K₂ ⬝ᵥ compoundedReturn bernoulliBetPayoff 1 b)) ^ 2
      ∂(bernoulliBetMeasure p hp0 hp1)) -
    (∫ b, Real.log (twoAssetGain K₂ ⬝ᵥ compoundedReturn bernoulliBetPayoff 1 b)
      ∂(bernoulliBetMeasure p hp0 hp1)) ^ 2 = bernoulliBetLogVariance p K₂
  rw [integral_bernoulliBet, integral_bernoulliBet]
  simp only [dotProduct_twoAssetGain_bernoulliBetPayoff, ↓reduceIte, Bool.false_eq_true,
    bernoulliBetLogVariance_def]

/-- First derivative of `bernoulliBetLogVariance p` on $(-2, 2)$:
$$\frac{\partial v}{\partial K_2}(p, K_2)
  = \frac{8p(1 - p)\log\frac{2 + K_2}{2 - K_2}}{4 - K_2^2}.$$ -/
noncomputable def bernoulliBetLogVarianceDeriv (p K₂ : ℝ) : ℝ :=
  8 * p * (1 - p) * Real.log ((2 + K₂) / (2 - K₂)) / (4 - K₂ ^ 2)

/-- Second derivative of `bernoulliBetLogVariance p` on $(-2, 2)$ (`main.tex` line 388):
$$\frac{\partial^2 v}{\partial K_2^2}(p, K_2)
  = \frac{16p(1 - p)\left(2 + K_2 \log\frac{2 + K_2}{2 - K_2}\right)}{(K_2^2 - 4)^2}.$$ -/
noncomputable def bernoulliBetLogVarianceSecondDeriv (p K₂ : ℝ) : ℝ :=
  16 * p * (1 - p) * (2 + K₂ * Real.log ((2 + K₂) / (2 - K₂))) / (K₂ ^ 2 - 4) ^ 2

private lemma hasDerivAt_log_ratio {K₂ : ℝ} (hK₂ : K₂ ∈ Set.Ioo (-2) 2) :
    HasDerivAt (fun x : ℝ ↦ Real.log ((2 + x) / (2 - x))) (4 / (4 - K₂ ^ 2)) K₂ := by
  have h1 : 0 < 2 + K₂ := by linarith [hK₂.1]
  have h2 : 0 < 2 - K₂ := by linarith [hK₂.2]
  have h4 : (4 - K₂ ^ 2 : ℝ) ≠ 0 := by nlinarith [hK₂.1, hK₂.2]
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (2 + x)) (1 / (2 + K₂)) K₂ := by
    simpa using ((hasDerivAt_id' K₂).const_add 2).log h1.ne'
  have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (2 - x)) (-1 / (2 - K₂)) K₂ := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 2 - x) (-1) K₂ := by
      simpa using (hasDerivAt_id' K₂).const_sub 2
    simpa [div_eq_mul_inv] using hsub.log h2.ne'
  have hdiff : HasDerivAt (fun x : ℝ ↦ Real.log (2 + x) - Real.log (2 - x))
      (4 / (4 - K₂ ^ 2)) K₂ := by
    convert hd1.sub hd2 using 1
    field_simp [h1.ne', h2.ne', h4]
    ring
  refine hdiff.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hK₂.1 hK₂.2] with x hx
  exact Real.log_div (by linarith [hx.1]) (by linarith [hx.2])

/-- First derivative formula for `bernoulliBetLogVariance p` on $(-2, 2)$. -/
theorem hasDerivAt_bernoulliBetLogVariance (p : ℝ) {K₂ : ℝ} (hK₂ : K₂ ∈ Set.Ioo (-2) 2) :
    HasDerivAt (bernoulliBetLogVariance p) (bernoulliBetLogVarianceDeriv p K₂) K₂ := by
  have h4 : (4 - K₂ ^ 2 : ℝ) ≠ 0 := by nlinarith [hK₂.1, hK₂.2]
  have hd : HasDerivAt
      (fun x : ℝ ↦ p * (1 - p) * (Real.log ((2 + x) / (2 - x))) ^ 2)
      (bernoulliBetLogVarianceDeriv p K₂) K₂ := by
    have hsq := ((hasDerivAt_log_ratio hK₂).pow 2).const_mul (p * (1 - p))
    convert hsq using 1
    unfold bernoulliBetLogVarianceDeriv
    field_simp [h4]
    ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hK₂.1 hK₂.2] with x hx
  exact bernoulliBetLogVariance_eq_sq_log_div p hx

/-- Second derivative formula for `bernoulliBetLogVariance p` on $(-2, 2)$, matching line 388 of
`main.tex`. -/
theorem hasDerivAt_bernoulliBetLogVarianceDeriv (p : ℝ) {K₂ : ℝ} (hK₂ : K₂ ∈ Set.Ioo (-2) 2) :
    HasDerivAt (bernoulliBetLogVarianceDeriv p)
      (bernoulliBetLogVarianceSecondDeriv p K₂) K₂ := by
  have h4 : (4 - K₂ ^ 2 : ℝ) ≠ 0 := by nlinarith [hK₂.1, hK₂.2]
  have hden : HasDerivAt (fun x : ℝ ↦ 4 - x ^ 2) (-2 * K₂) K₂ := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * K₂) K₂ := by
      simpa using hasDerivAt_pow 2 K₂
    convert hpow.const_sub 4 using 1
    ring
  have hquot := ((hasDerivAt_log_ratio hK₂).div hden h4).const_mul (8 * p * (1 - p))
  have heq : bernoulliBetLogVarianceDeriv p =
      fun x : ℝ ↦ 8 * p * (1 - p) * (Real.log ((2 + x) / (2 - x)) / (4 - x ^ 2)) := by
    ext x
    unfold bernoulliBetLogVarianceDeriv
    ring
  rw [heq]
  convert hquot using 1
  unfold bernoulliBetLogVarianceSecondDeriv
  have hsq_eq : (K₂ ^ 2 - 4) ^ 2 = (4 - K₂ ^ 2) ^ 2 := by ring
  rw [hsq_eq]
  field_simp [h4]
  ring

/-- Nonnegativity of the second derivative $\frac{\partial^2 v}{\partial K_2^2} \ge 0$ on
$(-2, 2)$ for all $p \in [0, 1]$ (`main.tex` line 388). -/
theorem bernoulliBetLogVarianceSecondDeriv_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {K₂ : ℝ} (hK₂ : K₂ ∈ Set.Ioo (-2) 2) :
    0 ≤ bernoulliBetLogVarianceSecondDeriv p K₂ := by
  unfold bernoulliBetLogVarianceSecondDeriv
  have h1 : 0 < 2 + K₂ := by linarith [hK₂.1]
  have h2 : 0 < 2 - K₂ := by linarith [hK₂.2]
  have hprod_nonneg : 0 ≤ K₂ * Real.log ((2 + K₂) / (2 - K₂)) := by
    rcases le_or_gt 0 K₂ with hge | hlt
    · have hratio : 1 ≤ (2 + K₂) / (2 - K₂) := (one_le_div h2).mpr (by linarith)
      exact mul_nonneg hge (Real.log_nonneg hratio)
    · have hratio_pos : 0 < (2 + K₂) / (2 - K₂) := div_pos h1 h2
      have hratio_le : (2 + K₂) / (2 - K₂) ≤ 1 := (div_le_one h2).mpr (by linarith)
      exact mul_nonneg_of_nonpos_of_nonpos hlt.le (Real.log_nonpos hratio_pos.le hratio_le)
  have hnum : 0 ≤ 16 * p * (1 - p) * (2 + K₂ * Real.log ((2 + K₂) / (2 - K₂))) := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  exact div_nonneg hnum (sq_nonneg _)

/-- Convexity of $K_2 \mapsto v(K_2)$ on $(-2, 2)$ for any $p \in [0, 1]$ (`main.tex` line 390). -/
theorem convexOn_bernoulliBetLogVariance {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ConvexOn ℝ (Set.Ioo (-2) 2) (bernoulliBetLogVariance p) := by
  have hderiv_eq : ∀ x ∈ Set.Ioo (-2) 2,
      deriv (bernoulliBetLogVariance p) x = bernoulliBetLogVarianceDeriv p x :=
    fun x hx ↦ (hasDerivAt_bernoulliBetLogVariance p hx).deriv
  have hd2 : ∀ x ∈ Set.Ioo (-2) 2,
      HasDerivAt (deriv (bernoulliBetLogVariance p))
        (bernoulliBetLogVarianceSecondDeriv p x) x := by
    intro x hx
    refine (hasDerivAt_bernoulliBetLogVarianceDeriv p hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hderiv_eq y hy
  refine convexOn_of_deriv2_nonneg (convex_Ioo (-2) 2) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_bernoulliBetLogVariance p hx).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    intro x hx
    exact (hasDerivAt_bernoulliBetLogVariance p hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro x hx
    exact (hd2 x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_one, (hd2 x hx).deriv]
    exact bernoulliBetLogVarianceSecondDeriv_nonneg hp0 hp1 hx

private lemma aemeasurable_bernoulliBetPayoff (P : Measure Bool) (k : ℕ) (i : Fin 2) :
    AEMeasurable (fun b ↦ bernoulliBetPayoff k b i) P := by
  fun_prop

private lemma ae_bounds_bernoulliBetPayoff (P : Measure Bool) (k : ℕ) (i : Fin 2) :
    ∀ᵐ b ∂P, (-1 / 2 : ℝ) ≤ bernoulliBetPayoff k b i ∧ bernoulliBetPayoff k b i ≤ (1 / 2 : ℝ) := by
  refine Eventually.of_forall fun b ↦ ?_
  fin_cases i <;> cases b <;> dsimp [bernoulliBetPayoff] <;> norm_num

/-- Concavity of the risk-sensitive objective $K \mapsto U_1^\rho(K; X)$ on the unit simplex
`{K : Fin 2 → ℝ | IsProbDist K}` for all $p \in [0, 1]$, $\rho \ge 0$, and $V_0 > 0$ (`main.tex`
line 390). -/
theorem concaveOn_riskSensitiveObjective_bernoulliBet {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {V₀ : ℝ} (hV₀ : 0 < V₀) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ConcaveOn ℝ {K : Fin 2 → ℝ | IsProbDist K}
      (fun K ↦ riskSensitiveObjective (bernoulliBetMeasure p hp0 hp1) V₀ ρ 1 K
        bernoulliBetPayoff) := by
  let P := bernoulliBetMeasure p hp0 hp1
  have hXmin : ∀ i : Fin 2, (-1 : ℝ) < (-1 / 2 : ℝ) := fun _ ↦ by norm_num
  have hconc0 := concaveOn_riskSensitiveObjective_zero (P := P) hV₀ (n := 1)
    (fun k _ i ↦ aemeasurable_bernoulliBetPayoff P k i) hXmin
    (fun k _ i ↦ ae_bounds_bernoulliBetPayoff P k i)
  have hconv_v : ConvexOn ℝ {K : Fin 2 → ℝ | IsProbDist K}
      (fun K ↦ bernoulliBetLogVariance p (K 1)) := by
    refine ⟨convex_setOf_isProbDist_fin, fun K₁ hK₁ K₂ hK₂ a b ha hb hab ↦ ?_⟩
    have hK₁_mem : K₁ 1 ∈ Set.Ioo (-2) 2 := ⟨by linarith [hK₁.nonneg 1], by linarith [hK₁.le_one 1]⟩
    have hK₂_mem : K₂ 1 ∈ Set.Ioo (-2) 2 := ⟨by linarith [hK₂.nonneg 1], by linarith [hK₂.le_one 1]⟩
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (convexOn_bernoulliBetLogVariance hp0 hp1).2 hK₁_mem hK₂_mem ha hb hab
  have hconc_scaled : ConcaveOn ℝ {K : Fin 2 → ℝ | IsProbDist K}
      (fun K ↦ (-(ρ / 2)) * bernoulliBetLogVariance p (K 1)) := by
    simpa [Pi.smul_apply, smul_eq_mul] using hconv_v.neg.smul (div_nonneg hρ (by norm_num))
  have hsum_conc := hconc0.add hconc_scaled
  refine hsum_conc.congr fun K hK ↦ ?_
  have hKeq : twoAssetGain (K 1) = K := twoAssetGain_eq_self_of_isProbDist hK
  dsimp only [Pi.add_apply]
  rw [riskSensitiveObjective_eq_of_pos_initial P hV₀ ρ 1 K bernoulliBetPayoff,
    riskSensitiveObjective_eq_of_pos_initial P hV₀ 0 1 K bernoulliBetPayoff,
    ← hKeq, variance_bernoulliBet_eq p hp0 hp1]
  norm_num
  ring

/-- Exact first-order stationarity function for $X_2 \in \{-1/2, 1/2\}$ at $n = 1$ derived from
Lemma 3.2:
$$\Psi_2((1 - K_2, K_2)) - 1
  = \frac{3p}{2 + K_2} + \frac{1 - p}{2 - K_2} - 1
    + \frac{4p(1 - p)\rho(K_2 - 1)}{4 - K_2^2}\log\frac{2 + K_2}{2 - K_2}.$$ -/
noncomputable def bernoulliBetOptimalityLhs (p K₂ ρ : ℝ) : ℝ :=
  3 * p / (2 + K₂) + (1 - p) / (2 - K₂) - 1 +
    4 * p * (1 - p) * ρ * (K₂ - 1) / (4 - K₂ ^ 2) * Real.log ((2 + K₂) / (2 - K₂))

/-- Exact evaluation of `riskSensitiveKKTLhs` for alternative 2 ($i = 1$) in the Bernoulli betting
model on $K_2 \in (-2, 2)$. -/
theorem riskSensitiveKKTLhs_bernoulliBet_sub_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : ℝ) {K₂ : ℝ} (hK₂ : K₂ ∈ Set.Ioo (-2) 2) :
    riskSensitiveKKTLhs (bernoulliBetMeasure p hp0 hp1) ρ 1 (twoAssetGain K₂)
      bernoulliBetPayoff 1 - 1 = bernoulliBetOptimalityLhs p K₂ ρ := by
  have h1 : 0 < 2 + K₂ := by linarith [hK₂.1]
  have h2 : 0 < 2 - K₂ := by linarith [hK₂.2]
  have h4 : (4 - K₂ ^ 2 : ℝ) ≠ 0 := by nlinarith [hK₂.1, hK₂.2]
  have h1h : 0 < 1 + K₂ / 2 := by linarith
  have h2h : 0 < 1 - K₂ / 2 := by linarith
  rw [riskSensitiveKKTLhs_def, integral_bernoulliBet, integral_bernoulliBet, integral_bernoulliBet]
  simp only [Nat.cast_one, div_one, dotProduct_twoAssetGain_bernoulliBetPayoff, ↓reduceIte,
    Bool.false_eq_true, compoundedReturn_one, bernoulliBetPayoff, one_ne_zero]
  have hquot : (2 + K₂) / (2 - K₂) = (1 + K₂ / 2) / (1 - K₂ / 2) := by
    field_simp [h2h.ne', h2.ne']
  unfold bernoulliBetOptimalityLhs
  rw [hquot, Real.log_div h1h.ne' h2h.ne']
  field_simp [h1.ne', h2.ne', h1h.ne', h2h.ne', h4]
  ring

/-- Classical Kelly optimality at $\rho = 0$ (`main.tex` line 403): for $p \in (1/2, 3/4)$ and
$\rho = 0$, the optimal risky allocation is $K_2^* = 2(2p - 1) \in (0, 1)$, making
`twoAssetGain (2 * (2 * p - 1))` globally optimal on the unit simplex. -/
theorem kellyBetOptimalGain_optimal {p : ℝ} (hp_lo : 1 / 2 < p) (hp_hi : p < 3 / 4)
    {V₀ : ℝ} (hV₀ : 0 < V₀) :
    let K₂star : ℝ := 2 * (2 * p - 1)
    0 < K₂star ∧ K₂star < 1 ∧
      bernoulliBetOptimalityLhs p K₂star 0 = 0 ∧
      IsRiskSensitiveOptimal (bernoulliBetMeasure p (by linarith) (by linarith)) V₀ 0 1
        (twoAssetGain K₂star) bernoulliBetPayoff := by
  intro K₂star
  have hK_lo : 0 < K₂star := by dsimp [K₂star]; linarith
  have hK_hi : K₂star < 1 := by dsimp [K₂star]; linarith
  have hK_mem : K₂star ∈ Set.Ioo (-2) 2 := ⟨by linarith, by linarith⟩
  have hlhs : bernoulliBetOptimalityLhs p K₂star 0 = 0 := by
    unfold bernoulliBetOptimalityLhs
    dsimp [K₂star]
    have hsum1 : (2 + 2 * (2 * p - 1) : ℝ) = 4 * p := by ring
    have hsum2 : (2 - 2 * (2 * p - 1) : ℝ) = 4 * (1 - p) := by ring
    have hp0 : p ≠ 0 := by linarith
    have hp1 : (1 - p : ℝ) ≠ 0 := by linarith
    rw [hsum1, hsum2]
    field_simp [hp0, hp1]
    ring
  refine ⟨hK_lo, hK_hi, hlhs, ?_⟩
  let P := bernoulliBetMeasure p (by linarith) (by linarith)
  have hKstar_dist : IsProbDist (twoAssetGain K₂star) :=
    isProbDist_twoAssetGain_iff.mpr ⟨hK_lo.le, hK_hi.le⟩
  have hXmin : ∀ i : Fin 2, (-1 : ℝ) < (-1 / 2 : ℝ) := fun _ ↦ by norm_num
  have hXm := fun k (_ : k < 1) i ↦ aemeasurable_bernoulliBetPayoff P k i
  have hX := fun k (_ : k < 1) i ↦ ae_bounds_bernoulliBetPayoff P k i
  have hpsi1 : riskSensitiveKKTLhs P 0 1 (twoAssetGain K₂star) bernoulliBetPayoff 1 = 1 := by
    have := riskSensitiveKKTLhs_bernoulliBet_sub_one p (by linarith) (by linarith) 0 hK_mem
    linarith
  have hsum := sum_mul_riskSensitiveKKTLhs_eq_one (P := P) hKstar_dist hXm hXmin hX 0
  rw [Fin.sum_univ_two, twoAssetGain_zero, twoAssetGain_one, hpsi1] at hsum
  have hpsi0 : riskSensitiveKKTLhs P 0 1 (twoAssetGain K₂star) bernoulliBetPayoff 0 = 1 := by
    have h1K : (1 - K₂star : ℝ) ≠ 0 := by linarith
    nlinarith
  refine sufficient_optimality_of_concaveOn hV₀ 0 le_rfl hKstar_dist hXm hXmin hX
    (concaveOn_riskSensitiveObjective_bernoulliBet (by linarith) (by linarith) hV₀ le_rfl) ?_
  intro i
  fin_cases i
  · exact ⟨fun _ ↦ hpsi0, fun h0 ↦ by simp [twoAssetGain_zero] at h0; linarith⟩
  · exact ⟨fun _ ↦ hpsi1, fun h0 ↦ by simp [twoAssetGain_one] at h0; linarith⟩

/-- Extreme-case Kelly allocation at $p = 3/4$ and $\rho = 0$ (`main.tex` line 407):
$K_2^* = 1$ (`twoAssetGain 1 = ![0, 1]`) is globally optimal on the unit simplex. -/
theorem kellyBetOptimalGain_at_three_fourths {V₀ : ℝ} (hV₀ : 0 < V₀) :
    IsRiskSensitiveOptimal (bernoulliBetMeasure (3 / 4) (by norm_num) (by norm_num)) V₀ 0 1
      (twoAssetGain 1) bernoulliBetPayoff := by
  let P := bernoulliBetMeasure (3 / 4) (by norm_num) (by norm_num)
  have hKstar_dist : IsProbDist (twoAssetGain 1) :=
    isProbDist_twoAssetGain_iff.mpr ⟨zero_le_one, le_rfl⟩
  have hXmin : ∀ i : Fin 2, (-1 : ℝ) < (-1 / 2 : ℝ) := fun _ ↦ by norm_num
  have hXm := fun k (_ : k < 1) i ↦ aemeasurable_bernoulliBetPayoff P k i
  have hX := fun k (_ : k < 1) i ↦ ae_bounds_bernoulliBetPayoff P k i
  have hpsi1 : riskSensitiveKKTLhs P 0 1 (twoAssetGain 1) bernoulliBetPayoff 1 = 1 := by
    rw [riskSensitiveKKTLhs_zero, integral_bernoulliBet]
    simp [bernoulliBetPayoff]
    norm_num
  have hpsi0 : riskSensitiveKKTLhs P 0 1 (twoAssetGain 1) bernoulliBetPayoff 0 ≤ 1 := by
    rw [riskSensitiveKKTLhs_zero, integral_bernoulliBet]
    simp [bernoulliBetPayoff]
    norm_num
  refine sufficient_optimality_of_concaveOn hV₀ 0 le_rfl hKstar_dist hXm hXmin hX
    (concaveOn_riskSensitiveObjective_bernoulliBet (by norm_num) (by norm_num) hV₀ le_rfl) ?_
  intro i
  fin_cases i
  · exact ⟨fun hpos ↦ by simp [twoAssetGain_zero] at hpos, fun _ ↦ hpsi0⟩
  · exact ⟨fun _ ↦ hpsi1, fun h0 ↦ by simp [twoAssetGain_one] at h0⟩

/-- Displayed stationarity expression $f(p, K_2, \rho)$ from `main.tex` lines 398–401 (which
inadvertently uses the $\{-1, 1\}$ payoff formula rather than $\{-1/2, 1/2\}$). -/
noncomputable def displayedBettingFormula (p K₂ ρ : ℝ) : ℝ :=
  -1 + 2 * p / (1 + K₂) - 2 * p * ρ * Real.log (1 + K₂) / (1 + K₂) +
    2 * p * ρ * (p * Real.log (1 + K₂) + (1 - p) * Real.log (1 - K₂)) / (1 + K₂)

/-- At $p = 3/5 = 0.6$, $\rho = 0$, and the optimal Kelly gain $K_2^* = 2(2p - 1) = 2/5 = 0.4$,
`displayedBettingFormula` evaluates to $-1/7 \ne 0$, whereas `bernoulliBetOptimalityLhs`
vanishes. -/
theorem displayedBettingFormula_ne_zero_at_kelly :
    displayedBettingFormula (3 / 5) (2 / 5) 0 = -1 / 7 ∧
      displayedBettingFormula (3 / 5) (2 / 5) 0 ≠ 0 ∧
      bernoulliBetOptimalityLhs (3 / 5) (2 / 5) 0 = 0 := by
  have h1 : displayedBettingFormula (3 / 5) (2 / 5) 0 = -1 / 7 := by
    unfold displayedBettingFormula
    norm_num
  have h2 : bernoulliBetOptimalityLhs (3 / 5) (2 / 5) 0 = 0 := by
    unfold bernoulliBetOptimalityLhs
    norm_num
  exact ⟨h1, by rw [h1]; norm_num, h2⟩

end OptimalBetting

/-! ### Subsection IV-B: Retail Inventory Management -/

section RetailInventory

variable {Ω : Type*}

/-- Two-category retail inventory payoff process: deterministic category $X_1(k) = 0$ and
stochastic demand category $X_2(k)$. -/
def inventoryPayoff (X₂ : ℕ → Ω → ℝ) : ℕ → Ω → Fin 2 → ℝ :=
  fun k ω i ↦ if i = 0 then 0 else X₂ k ω

lemma compoundedReturn_inventoryPayoff_zero (X₂ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    compoundedReturn (inventoryPayoff X₂) n ω 0 = 1 := by
  simp [compoundedReturn_apply, inventoryPayoff]

lemma compoundedReturn_inventoryPayoff_one (X₂ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    compoundedReturn (inventoryPayoff X₂) n ω 1 = 1 + inducedCompoundPayoff X₂ n ω := by
  simp [compoundedReturn_apply, inducedCompoundPayoff_apply, inventoryPayoff]

lemma dotProduct_twoAssetGain_inventoryPayoff (K₂ : ℝ) (X₂ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    twoAssetGain K₂ ⬝ᵥ compoundedReturn (inventoryPayoff X₂) n ω =
      1 + K₂ * inducedCompoundPayoff X₂ n ω := by
  rw [dotProduct, Fin.sum_univ_two, twoAssetGain_zero, twoAssetGain_one,
    compoundedReturn_inventoryPayoff_zero, compoundedReturn_inventoryPayoff_one]
  ring

/-- Interval-integral representation of the log-variance in Subsection IV-B (`main.tex`
lines 451–458): for $n \ge 1$, $X_{\max} > 0$, independent returns $X_2(k)$ uniformly
distributed on $[-1, X_{\max}]$, and $K_2 \in [0, 1)$,
$$\mathrm{var}_P\!\left(\log\frac{V(n; (1 - K_2, K_2))}{V_0}\right)
  = \int_{-1}^{(1 + X_{\max})^n - 1} (\log(1 + K_2 x))^2 f_{\mathcal{X}_n}(x)\,\mathrm{d}x
    - \left(\int_{-1}^{(1 + X_{\max})^n - 1}
      \log(1 + K_2 x) f_{\mathcal{X}_n}(x)\,\mathrm{d}x\right)^2.$$ -/
theorem variance_inventory_eq_intervalIntegral [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₂ : ℕ → Ω → ℝ} {Xmax : ℝ} {n : ℕ} (hn : 1 ≤ n) (hXmax : 0 < Xmax)
    (hindep : iIndepFun X₂ P)
    (hX₂ : ∀ k < n, MeasureTheory.pdf.IsUniform (X₂ k) (Set.Icc (-1) Xmax) P)
    {K₂ : ℝ} (hK₂_lo : 0 ≤ K₂) (hK₂_hi : K₂ < 1) :
    variance (fun ω ↦ Real.log (twoAssetGain K₂ ⬝ᵥ compoundedReturn (inventoryPayoff X₂) n ω)) P =
      (∫ x in (-1)..((1 + Xmax) ^ n - 1),
        (Real.log (1 + K₂ * x)) ^ 2 * erlangCompoundReturnPdf Xmax n x) -
      (∫ x in (-1)..((1 + Xmax) ^ n - 1),
        Real.log (1 + K₂ * x) * erlangCompoundReturnPdf Xmax n x) ^ 2 := by
  have hab : (-1 : ℝ) < Xmax := by linarith
  have h1Xmax : 0 < 1 + Xmax := by linarith
  have hKstar : IsProbDist (twoAssetGain K₂) :=
    isProbDist_twoAssetGain_iff.mpr ⟨hK₂_lo, hK₂_hi.le⟩
  have hae_Ioc : ∀ k < n, ∀ᵐ ω ∂P, X₂ k ω ∈ Set.Ioc (-1) Xmax := by
    intro k hk
    have hLaw := (isUniform_Icc_iff_hasLaw_uniformMeasure hab).mp (hX₂ k hk)
    have hmem : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure (-1) Xmax, x ∈ Set.Ioc (-1) Xmax := by
      rw [TauCeti.Probability.uniformMeasure_eq_smul]
      exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _
    exact (hLaw.ae_iff measurableSet_Ioc.mem).mpr hmem
  have hXm : ∀ k < n, ∀ i : Fin 2, AEMeasurable (fun ω ↦ inventoryPayoff X₂ k ω i) P := by
    intro k hk i
    fin_cases i
    · simp [inventoryPayoff]
    · simpa [inventoryPayoff] using
        ((isUniform_Icc_iff_hasLaw_uniformMeasure hab).mp (hX₂ k hk)).aemeasurable
  have hae_all : ∀ m ≤ n, ∀ᵐ ω ∂P, ∀ k < m, X₂ k ω ∈ Set.Ioc (-1) Xmax := by
    intro m
    induction m with
    | zero => intro _; exact Eventually.of_forall fun _ k hk ↦ absurd hk (Nat.not_lt_zero k)
    | succ m ih =>
      intro hm
      filter_upwards [ih (by omega), hae_Ioc m (by omega)] with ω hlt heq k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
      · exact hlt k hkm
      · exact heq
  have hLp : MemLp
      (fun ω ↦ Real.log (twoAssetGain K₂ ⬝ᵥ compoundedReturn (inventoryPayoff X₂) n ω)) 2 P := by
    have hK_pos : 0 < 1 - K₂ := by linarith
    let c : ℝ := 1 - K₂
    let M : ℝ := max c (1 + K₂ * (1 + Xmax) ^ n)
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ Real.log (twoAssetGain K₂ ⬝ᵥ compoundedReturn (inventoryPayoff X₂) n ω)) P :=
      (Real.measurable_log.comp_aemeasurable
        (aemeasurable_dotProduct_compoundedReturn (twoAssetGain K₂) hXm)).aestronglyMeasurable
    refine MemLp.of_bound hmeas (max |Real.log c| |Real.log M|) ?_
    filter_upwards [hae_all n le_rfl] with ω hω
    rw [dotProduct_twoAssetGain_inventoryPayoff, inducedCompoundPayoff_apply]
    have hprod_pos : 0 < ∏ k ∈ Finset.range n, (1 + X₂ k ω) :=
      Finset.prod_pos fun k hk ↦ by linarith [(hω k (Finset.mem_range.mp hk)).1]
    have hprod_le : ∏ k ∈ Finset.range n, (1 + X₂ k ω) ≤ (1 + Xmax) ^ n := by
      have := compoundedReturn_le_pow (X := fun k ω (_ : Fin 1) ↦ X₂ k ω)
        (Xmax := fun _ ↦ Xmax) (n := n) (ω := ω) (i := 0)
        fun k hk ↦ ⟨(hω k hk).1.le, (hω k hk).2⟩
      simpa [compoundedReturn_apply] using this
    have harg_lo : c ≤ 1 + K₂ * ((∏ k ∈ Finset.range n, (1 + X₂ k ω)) - 1) := by
      dsimp [c]; nlinarith
    have harg_hi : 1 + K₂ * ((∏ k ∈ Finset.range n, (1 + X₂ k ω)) - 1) ≤ M := by
      have : 1 + K₂ * ((∏ k ∈ Finset.range n, (1 + X₂ k ω)) - 1) ≤ 1 + K₂ * (1 + Xmax) ^ n := by
        nlinarith
      exact this.trans (le_max_right _ _)
    have harg_pos : 0 < 1 + K₂ * ((∏ k ∈ Finset.range n, (1 + X₂ k ω)) - 1) :=
      hK_pos.trans_le harg_lo
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [Real.log_le_log hK_pos harg_lo, neg_abs_le (Real.log c),
        le_max_left |Real.log c| |Real.log M|]
    · linarith [Real.log_le_log harg_pos harg_hi, le_abs_self (Real.log M),
        le_max_right |Real.log c| |Real.log M|]
  rw [variance_eq_sub hLp]
  simp_rw [dotProduct_twoAssetGain_inventoryPayoff]
  have hlog_meas : Measurable (fun x : ℝ ↦ Real.log (1 + K₂ * x)) :=
    Real.measurable_log.comp (measurable_const.add (measurable_const.mul measurable_id))
  have hg1 : AEStronglyMeasurable (fun x : ℝ ↦ (Real.log (1 + K₂ * x)) ^ 2) :=
    (hlog_meas.pow_const 2).aestronglyMeasurable
  have hg2 : AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + K₂ * x)) :=
    hlog_meas.aestronglyMeasurable
  change (∫ ω, (Real.log (1 + K₂ * inducedCompoundPayoff X₂ n ω)) ^ 2 ∂P) -
      (∫ ω, Real.log (1 + K₂ * inducedCompoundPayoff X₂ n ω) ∂P) ^ 2 = _
  rw [integral_comp_inducedCompoundPayoff_eq_intervalIntegral hn hXmax hindep hX₂ hg1,
    integral_comp_inducedCompoundPayoff_eq_intervalIntegral hn hXmax hindep hX₂ hg2]

/-- Corner optimality verification in Subsection IV-B (`main.tex` line 463): for symmetric uniform
demand $X_{\max} = 1$ (where $\mathbb{E}[1 + X_2(k)] = 1$), any horizon $n \ge 1$ (in particular
$n = 5$), and any risk aversion $\rho \ge 0$ (in particular $\rho = 1/2$), the focused pure
category-1 allocation $K^* = (1, 0)$ (`twoAssetGain 0`) satisfies the Karush–Kuhn–Tucker
optimality conditions of Lemma 3.2. -/
theorem inventory_corner_kkt_optimal_at_symmetric_uniform [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₂ : ℕ → Ω → ℝ} {n : ℕ} (hindep : iIndepFun X₂ P)
    (hX₂ : ∀ k < n, MeasureTheory.pdf.IsUniform (X₂ k) (Set.Icc (-1) (1 : ℝ)) P)
    (ρ : ℝ) :
    riskSensitiveKKTLhs P ρ n (twoAssetGain 0) (inventoryPayoff X₂) 0 = 1 ∧
      riskSensitiveKKTLhs P ρ n (twoAssetGain 0) (inventoryPayoff X₂) 1 = 1 ∧
      riskSensitiveKKTLhs P ρ n (twoAssetGain 0) (inventoryPayoff X₂) 1 ≤ 1 := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hdot : ∀ ω, twoAssetGain 0 ⬝ᵥ compoundedReturn (inventoryPayoff X₂) n ω = 1 := by
    intro ω
    rw [dotProduct_twoAssetGain_inventoryPayoff, zero_mul, add_zero]
  have hpsi0 : riskSensitiveKKTLhs P ρ n (twoAssetGain 0) (inventoryPayoff X₂) 0 = 1 := by
    simp [riskSensitiveKKTLhs_def, hdot, inventoryPayoff]
  have hmean_each : ∀ k ∈ Finset.range n, ∫ ω, (1 + X₂ k ω) ∂P = 1 := by
    intro k hk
    have hLaw := (isUniform_Icc_iff_hasLaw_uniformMeasure hab).mp
      (hX₂ k (Finset.mem_range.mp hk))
    have hid : (fun ω ↦ 1 + X₂ k ω) = (fun x : ℝ ↦ 1 + x) ∘ X₂ k := rfl
    rw [hid, hLaw.integral_comp (by fun_prop), TauCeti.Probability.uniformMeasure_eq_smul,
      integral_smul_measure, ← intervalIntegral.integral_of_le hab.le]
    have hprim : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t + t ^ 2 / 2) (1 + x) x := by
      intro x _
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (2 * x / 2) x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      have hd : HasDerivAt (fun t : ℝ ↦ t + t ^ 2 / 2) (1 + 2 * x / 2) x :=
        (hasDerivAt_id' x).add hpow
      convert hd using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      (Continuous.intervalIntegrable (by fun_prop) (-1) 1)]
    norm_num
  have hindep_fin : iIndepFun (fun k : Fin n ↦ fun ω ↦ 1 + X₂ k ω) P :=
    (hindep.precomp Fin.val_injective).comp (fun _ (x : ℝ) ↦ 1 + x) (fun _ ↦ by fun_prop)
  have haes_fin : ∀ k : Fin n, AEStronglyMeasurable (fun ω ↦ 1 + X₂ k ω) P := by
    intro k
    have hae := ((isUniform_Icc_iff_hasLaw_uniformMeasure hab).mp (hX₂ k k.isLt)).aemeasurable
    exact (aemeasurable_const.add hae).aestronglyMeasurable
  have hprod_int : ∫ ω, ∏ k ∈ Finset.range n, (1 + inventoryPayoff X₂ k ω 1) ∂P = 1 := by
    have heq : (fun ω ↦ ∏ k ∈ Finset.range n, (1 + inventoryPayoff X₂ k ω 1)) =
        fun ω ↦ ∏ k : Fin n, (1 + X₂ k ω) := by
      ext ω
      simp only [inventoryPayoff, one_ne_zero, ↓reduceIte]
      exact (Fin.prod_univ_eq_prod_range (fun k ↦ 1 + X₂ k ω) n).symm
    rw [heq, hindep_fin.integral_fun_prod_eq_prod_integral haes_fin]
    exact Finset.prod_eq_one fun k _ ↦ hmean_each k (Finset.mem_range.mpr k.isLt)
  have hpsi1 : riskSensitiveKKTLhs P ρ n (twoAssetGain 0) (inventoryPayoff X₂) 1 = 1 := by
    simp [riskSensitiveKKTLhs_def, hdot, hprod_int]
  exact ⟨hpsi0, hpsi1, hpsi1.le⟩

end RetailInventory

end Papers.arxiv_2404_13371
