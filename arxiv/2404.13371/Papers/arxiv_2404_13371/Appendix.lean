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
arXiv:2404.13371 (v1), https://arxiv.org/abs/2404.13371v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2404_13371/README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gamma.Sum

/-!
# Appendix: Probability Density of Induced Compound Payoffs

This module formalizes the appendix of Chung-Han Hsieh and Yi-Shan Wong,
*"On Risk-Sensitive Decision Making Under Uncertainty"* (`arXiv:2404.13371v1`), deriving the
exact distribution, cumulative distribution function, Lebesgue probability density function, and
expectation transfer formulas for the multi-stage induced compound payoff
$\mathcal{X}_n = \prod_{k=0}^{n-1} (1 + X_k) - 1$ driven by independent uniformly distributed
stage returns $X_k$ on $[-1, X_{\max}]$ with $X_{\max} > 0$.

## Main declarations

- `Papers.arxiv_2404_13371.isUniform_Icc_iff_hasLaw_uniformMeasure`: equivalence between uniform
  distribution on the closed interval $[-1, X_{\max}]$ (or general $[a, b]$ with $a < b$) and
  `HasLaw` against `TauCeti.Probability.uniformMeasure a b`.
- `Papers.arxiv_2404_13371.cdf_neg_log_uniform_eq` and
  `Papers.arxiv_2404_13371.hasLaw_neg_log_uniform_expMeasure`: negative-logarithm transformation
  sending a uniform random variable on $[-1, X_{\max}]$ to a unit-rate exponential law
  `expMeasure 1`.
- `Papers.arxiv_2404_13371.hasLaw_sum_neg_log_uniform_gammaMeasure`: Erlang law
  `gammaMeasure n 1` for the finite sum of independent negative-log uniform returns.
- `Papers.arxiv_2404_13371.inducedCompoundPayoff` and
  `Papers.arxiv_2404_13371.erlangCompoundReturnPdf`: the induced compound payoff
  $\prod_{k=0}^{n-1} (1 + X_k) - 1$ and its closed-form density on $(-1, (1 + X_{\max})^n - 1)$.
- `Papers.arxiv_2404_13371.hasLaw_inducedCompoundPayoff_withDensity`,
  `Papers.arxiv_2404_13371.map_inducedCompoundPayoff_eq_withDensity`,
  `Papers.arxiv_2404_13371.hasPDF_inducedCompoundPayoff`, and
  `Papers.arxiv_2404_13371.pdf_inducedCompoundPayoff_ae_eq`: law and Lebesgue density of
  `inducedCompoundPayoff`.
- `Papers.arxiv_2404_13371.integral_comp_inducedCompoundPayoff_eq_setIntegral` and
  `Papers.arxiv_2404_13371.integral_comp_inducedCompoundPayoff_eq_intervalIntegral`: expectation
  identities rewriting integrals of functions of $\mathcal{X}_n$ as set and interval integrals
  against `erlangCompoundReturnPdf`.
- `Papers.arxiv_2404_13371.cdf_inducedCompoundPayoff_eq`,
  `Papers.arxiv_2404_13371.exists_iid_uniform_process`, and
  `Papers.arxiv_2404_13371.cdf_inducedCompoundPayoff_at_upper_eq_one_ne_zero`: complete piecewise
  cumulative distribution function of $\mathcal{X}_n$, explicit infinite-product realization of an
  independent identically distributed uniform sequence, and evaluation at the upper support
  endpoint.

## Source correspondence

- `main.tex` Appendix:
  - `\label{lemma: auxiliary lemma}` (Lemma A.2, lines 513–541):
    `hasLaw_neg_log_uniform_expMeasure`, `cdf_neg_log_uniform_eq`.
  - Intermediate Erlang sum law (line 569): `hasLaw_sum_neg_log_uniform_gammaMeasure`.
  - `\label{proposition: Erlang compound return}` (Proposition A.1, lines 501–507 and 544–595):
    `inducedCompoundPayoff`, `erlangCompoundReturnPdf`,
    `hasLaw_inducedCompoundPayoff_withDensity`, `map_inducedCompoundPayoff_eq_withDensity`,
    `hasPDF_inducedCompoundPayoff`, `pdf_inducedCompoundPayoff_ae_eq`,
    `integral_comp_inducedCompoundPayoff_eq_setIntegral`,
    `integral_comp_inducedCompoundPayoff_eq_intervalIntegral`.
  - Cumulative distribution function display (lines 587–591):
    `cdf_inducedCompoundPayoff_eq`, `exists_iid_uniform_process`,
    `cdf_inducedCompoundPayoff_at_upper_eq_one_ne_zero`.

## Formalization Notes

In the proof of Proposition A.1 at `main.tex`
lines 587–591 of `arXiv:2404.13371v1`, the piecewise display for the cumulative distribution
function $F_{\mathcal{X}_n}(z)$ writes "otherwise, $F_{\mathcal{X}_n}(z) = 0$" outside
$-1 < z < (1 + X_{\max})^n - 1$. While $F_{\mathcal{X}_n}(z) = 0$ holds for $z \le -1$, on the
upper tail $z \ge (1 + X_{\max})^n - 1$ the event $\mathcal{X}_n \le z$ has probability $1$, so
$F_{\mathcal{X}_n}(z) = 1$ there (`cdf_inducedCompoundPayoff_eq`, instantiated on an explicit
product probability space at $n = 1$, $X_{\max} = 1$, $z = 1$ in
`cdf_inducedCompoundPayoff_at_upper_eq_one_ne_zero`). Because a constant cumulative distribution
function differentiates to $0$ on $((1 + X_{\max})^n - 1, \infty)$, the probability density
function statement in Proposition A.1 itself holds verbatim
(`hasLaw_inducedCompoundPayoff_withDensity`, `pdf_inducedCompoundPayoff_ae_eq`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2404_13371

/-! ### 1. Closed vs. half-open uniform law bridge -/

private lemma cond_volume_Icc_eq_uniformMeasure {a b : ℝ} (hab : a < b) :
    volume[|Set.Icc a b] = TauCeti.Probability.uniformMeasure a b := by
  let _ : IsProbabilityMeasure (volume[|Set.Icc a b]) :=
    cond_isProbabilityMeasure_of_finite
      (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have h1 : Set.Icc a b ∩ Set.Iic x = Set.Icc a (min b x) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic, le_min_iff]; tauto
  have h2 : Set.Iic x ∩ Set.Ioc a b = Set.Ioc a (min b x) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff]; tauto
  rw [cond_apply measurableSet_Icc, TauCeti.Probability.uniformMeasure_apply,
    h1, h2, Real.volume_Icc, Real.volume_Icc, Real.volume_Ioc]

/-- On a nondegenerate real interval $[a, b]$ with $a < b$, `MeasureTheory.pdf.IsUniform` on the
closed interval `Set.Icc a b` is equivalent to `HasLaw` against
`TauCeti.Probability.uniformMeasure a b` (normalized Lebesgue measure on `Set.Ioc a b`), since the
left endpoint `{a}` has Lebesgue measure zero. -/
theorem isUniform_Icc_iff_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b : ℝ} (hab : a < b) :
    MeasureTheory.pdf.IsUniform X (Set.Icc a b) P ↔
      HasLaw X (TauCeti.Probability.uniformMeasure a b) P := by
  unfold MeasureTheory.pdf.IsUniform
  rw [cond_volume_Icc_eq_uniformMeasure hab]

/-! ### 2. Negative-logarithm transformation of a uniform return -/

private lemma ae_mem_Ioc_uniformMeasure {a b : ℝ} :
    ∀ᵐ x ∂TauCeti.Probability.uniformMeasure a b, x ∈ Set.Ioc a b := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _

/-- Cumulative distribution function of $Y = -\log((1 + X)/(1 + X_{\max}))$ when $X$ is uniformly
distributed on $[-1, X_{\max}]$ with $X_{\max} > 0$: $F_Y(y) = 1 - e^{-y}$ for $y \ge 0$ and $0$
otherwise. -/
theorem cdf_neg_log_uniform_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {Xmax : ℝ} (hXmax : 0 < Xmax)
    (hX : MeasureTheory.pdf.IsUniform X (Set.Icc (-1) Xmax) P) (y : ℝ) :
    cdf (P.map (fun ω ↦ -Real.log ((1 + X ω) / (1 + Xmax)))) y =
      if 0 ≤ y then 1 - Real.exp (-y) else 0 := by
  have hab : (-1 : ℝ) < Xmax := by linarith
  have h1Xmax : 0 < 1 + Xmax := by linarith
  have hLawX : HasLaw X (TauCeti.Probability.uniformMeasure (-1) Xmax) P :=
    (isUniform_Icc_iff_hasLaw_uniformMeasure hab).mp hX
  let μ := TauCeti.Probability.uniformMeasure (-1) Xmax
  let _ : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  let _ : IsProbabilityMeasure P := hLawX.isProbabilityMeasure
  let φ : ℝ → ℝ := fun x ↦ -Real.log ((1 + x) / (1 + Xmax))
  have hφ_meas : Measurable φ := by fun_prop
  have hmap : P.map (fun ω ↦ φ (X ω)) = μ.map φ := by
    rw [← Function.comp_def,
      ← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable hLawX.aemeasurable,
      hLawX.map_eq]
  change cdf (P.map (fun ω ↦ φ (X ω))) y = _
  rw [hmap, Measure.cdf_map μ φ hφ_meas.aemeasurable y]
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left hy]
    set t : ℝ := (1 + Xmax) * Real.exp (-y) - 1
    have ht_lo : -1 ≤ t := by
      have : 0 < (1 + Xmax) * Real.exp (-y) := by positivity
      linarith
    have ht_hi : t ≤ Xmax := by
      have hexp : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
    have hpre : φ ⁻¹' Set.Iic y =ᵐ[μ] Set.Ici t := by
      filter_upwards [ae_mem_Ioc_uniformMeasure (a := -1) (b := Xmax)] with x hx
      have hx1 : 0 < 1 + x := by linarith [hx.1]
      have hdiv_pos : 0 < (1 + x) / (1 + Xmax) := div_pos hx1 h1Xmax
      simp only [φ, Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
      rw [neg_le, Real.le_log_iff_exp_le hdiv_pos, le_div_iff₀ h1Xmax]
      constructor <;> intro h <;> linarith
    rw [measureReal_congr hpre, measureReal_def,
      TauCeti.Probability.uniformMeasure_Ici hab ht_lo,
      ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith))]
    have hsub : Xmax - -1 = 1 + Xmax := by ring
    rw [hsub]
    field_simp [h1Xmax.ne']
    ring
  · rw [ite_eq_right hy, ← measureReal_empty (μ := μ)]
    refine measureReal_congr ?_
    filter_upwards [ae_mem_Ioc_uniformMeasure (a := -1) (b := Xmax)] with x hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hdiv_pos : 0 < (1 + x) / (1 + Xmax) := div_pos hx1 h1Xmax
    have hdiv_le : (1 + x) / (1 + Xmax) ≤ 1 :=
      (div_le_one h1Xmax).mpr (by linarith [hx.2])
    have hφ_nonneg : 0 ≤ φ x :=
      neg_nonneg.mpr (Real.log_nonpos hdiv_pos.le hdiv_le)
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
    linarith

/-- If $X$ is uniformly distributed on $[-1, X_{\max}]$ with $X_{\max} > 0$, then
$Y = -\log((1 + X)/(1 + X_{\max}))$ has the unit-rate exponential distribution `expMeasure 1`. -/
theorem hasLaw_neg_log_uniform_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {Xmax : ℝ} (hXmax : 0 < Xmax)
    (hX : MeasureTheory.pdf.IsUniform X (Set.Icc (-1) Xmax) P) :
    HasLaw (fun ω ↦ -Real.log ((1 + X ω) / (1 + Xmax))) (expMeasure 1) P := by
  have hab : (-1 : ℝ) < Xmax := by linarith
  have hLawX : HasLaw X (TauCeti.Probability.uniformMeasure (-1) Xmax) P :=
    (isUniform_Icc_iff_hasLaw_uniformMeasure hab).mp hX
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) Xmax) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  let _ : IsProbabilityMeasure P := hLawX.isProbabilityMeasure
  have hmeas : Measurable (fun x : ℝ ↦ -Real.log ((1 + x) / (1 + Xmax))) := by fun_prop
  have hae : AEMeasurable (fun ω ↦ -Real.log ((1 + X ω) / (1 + Xmax))) P :=
    hmeas.comp_aemeasurable hLawX.aemeasurable
  let _ : IsProbabilityMeasure (P.map (fun ω ↦ -Real.log ((1 + X ω) / (1 + Xmax)))) :=
    (hasLaw_map hae).isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  refine ⟨hae, Measure.eq_of_cdf _ _ ?_⟩
  ext y
  rw [cdf_neg_log_uniform_eq hXmax hX y, cdf_expMeasure_eq zero_lt_one y]
  simp only [one_mul]

/-! ### 3. Erlang law for the sum of independent negative-log uniform returns -/

/-- For $n \ge 1$ and an independent family $X$ whose first $n$ coordinates are uniformly
distributed on $[-1, X_{\max}]$ with $X_{\max} > 0$, the sum
$\sum_{k=0}^{n-1} -\log((1 + X_k)/(1 + X_{\max}))$ has the Erlang law `gammaMeasure n 1`. -/
theorem hasLaw_sum_neg_log_uniform_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {Xmax : ℝ} {n : ℕ} (hn : 1 ≤ n) (hXmax : 0 < Xmax) (hindep : iIndepFun X P)
    (hX : ∀ k < n, MeasureTheory.pdf.IsUniform (X k) (Set.Icc (-1) Xmax) P) :
    HasLaw (fun ω ↦ ∑ k ∈ Finset.range n, -Real.log ((1 + X k ω) / (1 + Xmax)))
      (gammaMeasure (n : ℝ) 1) P := by
  let φ : ℝ → ℝ := fun x ↦ -Real.log ((1 + x) / (1 + Xmax))
  have hφ_meas : Measurable φ := by fun_prop
  have hindepY : iIndepFun (fun k ω ↦ φ (X k ω)) P :=
    hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hs : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hsum := hindepY.hasLaw_sum_gammaMeasure (s := Finset.range n)
    (a := fun _ : ℕ ↦ (1 : ℝ)) (r := 1) zero_lt_one hs (fun _ _ ↦ zero_lt_one)
    (fun k hk ↦ hasLaw_neg_log_uniform_expMeasure hXmax (hX k (Finset.mem_range.mp hk)))
  simpa only [φ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hsum

/-! ### 4. Induced compound payoff and Erlang-based return density -/

/-- Multi-stage induced compound payoff
$\mathcal{X}_n(\omega) = \prod_{k=0}^{n-1} (1 + X_k(\omega)) - 1$. -/
def inducedCompoundPayoff {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∏ k ∈ Finset.range n, (1 + X k ω)) - 1

/-- Function-level unfolding of `inducedCompoundPayoff`. -/
theorem inducedCompoundPayoff_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) :
    inducedCompoundPayoff X n = fun ω ↦ (∏ k ∈ Finset.range n, (1 + X k ω)) - 1 :=
  rfl

@[simp, grind =]
theorem inducedCompoundPayoff_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    inducedCompoundPayoff X n ω = (∏ k ∈ Finset.range n, (1 + X k ω)) - 1 :=
  rfl

/-- Probability density function of the induced compound payoff $\prod_{k=0}^{n-1} (1 + X_k) - 1$
for independent returns uniformly distributed on $[-1, X_{\max}]$, supported on the open interval
$(-1, (1 + X_{\max})^n - 1)$. -/
noncomputable def erlangCompoundReturnPdf (Xmax : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  if -1 < z ∧ z < (1 + Xmax) ^ n - 1 then
    1 / ((1 + Xmax) ^ n * ((n - 1).factorial : ℝ)) *
      (Real.log ((1 + Xmax) ^ n / (1 + z))) ^ (n - 1)
  else 0

/-- Unfolding identity for `erlangCompoundReturnPdf`. -/
theorem erlangCompoundReturnPdf_def (Xmax : ℝ) (n : ℕ) (z : ℝ) :
    erlangCompoundReturnPdf Xmax n z =
      if -1 < z ∧ z < (1 + Xmax) ^ n - 1 then
        1 / ((1 + Xmax) ^ n * ((n - 1).factorial : ℝ)) *
          (Real.log ((1 + Xmax) ^ n / (1 + z))) ^ (n - 1)
      else 0 :=
  rfl

/-- Inside the open support $(-1, (1 + X_{\max})^n - 1)$, `erlangCompoundReturnPdf` is given by
its logarithmic power formula. -/
theorem erlangCompoundReturnPdf_of_mem_Ioo {Xmax : ℝ} {n : ℕ} {z : ℝ}
    (hz : z ∈ Set.Ioo (-1) ((1 + Xmax) ^ n - 1)) :
    erlangCompoundReturnPdf Xmax n z =
      1 / ((1 + Xmax) ^ n * ((n - 1).factorial : ℝ)) *
        (Real.log ((1 + Xmax) ^ n / (1 + z))) ^ (n - 1) :=
  ite_eq_left hz

@[simp]
theorem erlangCompoundReturnPdf_of_le_neg_one {Xmax : ℝ} {n : ℕ} {z : ℝ} (hz : z ≤ -1) :
    erlangCompoundReturnPdf Xmax n z = 0 :=
  ite_eq_right fun h ↦ not_lt_of_ge hz h.1

@[simp]
theorem erlangCompoundReturnPdf_of_ge {Xmax : ℝ} {n : ℕ} {z : ℝ}
    (hz : (1 + Xmax) ^ n - 1 ≤ z) :
    erlangCompoundReturnPdf Xmax n z = 0 :=
  ite_eq_right fun h ↦ not_lt_of_ge hz h.2

/-- When $X_{\max} > 0$, `erlangCompoundReturnPdf Xmax n` is nonnegative everywhere on
$\mathbb{R}$. -/
theorem erlangCompoundReturnPdf_nonneg {Xmax : ℝ} {n : ℕ} {z : ℝ} (hXmax : 0 < Xmax) :
    0 ≤ erlangCompoundReturnPdf Xmax n z := by
  rw [erlangCompoundReturnPdf_def]
  split_ifs with hz
  · have h1Xmax : 0 < 1 + Xmax := by linarith
    have h1z : 0 < 1 + z := by linarith [hz.1]
    have hdiv : 1 ≤ (1 + Xmax) ^ n / (1 + z) :=
      (one_le_div h1z).mpr (by linarith [hz.2])
    have hlog : 0 ≤ Real.log ((1 + Xmax) ^ n / (1 + z)) := Real.log_nonneg hdiv
    positivity
  · exact le_rfl

/-- `erlangCompoundReturnPdf Xmax n` is Borel measurable on $\mathbb{R}$. -/
@[fun_prop]
theorem measurable_erlangCompoundReturnPdf (Xmax : ℝ) (n : ℕ) :
    Measurable (erlangCompoundReturnPdf Xmax n) := by
  have heq : erlangCompoundReturnPdf Xmax n =
      fun z ↦ if z ∈ Set.Ioo (-1) ((1 + Xmax) ^ n - 1) then
        1 / ((1 + Xmax) ^ n * ((n - 1).factorial : ℝ)) *
          (Real.log ((1 + Xmax) ^ n / (1 + z))) ^ (n - 1)
      else 0 := rfl
  rw [heq]
  exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

/-! ### 5. Almost-sure representation and Jacobian pushforward of the Erlang law -/

private lemma inducedCompoundPayoff_ae_eq_exp_neg_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {Xmax : ℝ} {n : ℕ} (hXmax : 0 < Xmax)
    (hX : ∀ k < n, MeasureTheory.pdf.IsUniform (X k) (Set.Icc (-1) Xmax) P) :
    inducedCompoundPayoff X n =ᵐ[P]
      fun ω ↦ (1 + Xmax) ^ n *
        Real.exp (-(∑ k ∈ Finset.range n, -Real.log ((1 + X k ω) / (1 + Xmax)))) - 1 := by
  have hab : (-1 : ℝ) < Xmax := by linarith
  have h1Xmax : 0 < 1 + Xmax := by linarith
  have hae_each : ∀ k ∈ Finset.range n, ∀ᵐ ω ∂P, -1 < X k ω := by
    intro k hk
    have hLaw : HasLaw (X k) (TauCeti.Probability.uniformMeasure (-1) Xmax) P :=
      (isUniform_Icc_iff_hasLaw_uniformMeasure hab).mp (hX k (Finset.mem_range.mp hk))
    have hmem : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure (-1) Xmax, -1 < x := by
      filter_upwards [ae_mem_Ioc_uniformMeasure (a := -1) (b := Xmax)] with x hx using hx.1
    exact (hLaw.ae_iff measurableSet_Ioi.mem).mpr hmem
  have hae_all : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range n, -1 < X k ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hae_each
  filter_upwards [hae_all] with ω hω
  simp only [inducedCompoundPayoff_apply]
  have hneg : -(∑ k ∈ Finset.range n, -Real.log ((1 + X k ω) / (1 + Xmax))) =
      ∑ k ∈ Finset.range n, Real.log ((1 + X k ω) / (1 + Xmax)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ neg_neg _
  rw [hneg, Real.exp_sum]
  have hprod : ∏ k ∈ Finset.range n, Real.exp (Real.log ((1 + X k ω) / (1 + Xmax))) =
      (∏ k ∈ Finset.range n, (1 + X k ω)) / (1 + Xmax) ^ n := by
    have hcongr : ∏ k ∈ Finset.range n, Real.exp (Real.log ((1 + X k ω) / (1 + Xmax))) =
        ∏ k ∈ Finset.range n, ((1 + X k ω) / (1 + Xmax)) := by
      refine Finset.prod_congr rfl fun k hk ↦ Real.exp_log ?_
      exact div_pos (by linarith [hω k hk]) h1Xmax
    rw [hcongr, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod, mul_div_cancel₀ _ (pow_ne_zero n h1Xmax.ne')]

private lemma hasLaw_inducedCompoundPayoff_map_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {Xmax : ℝ} {n : ℕ} (hn : 1 ≤ n) (hXmax : 0 < Xmax)
    (hindep : iIndepFun X P)
    (hX : ∀ k < n, MeasureTheory.pdf.IsUniform (X k) (Set.Icc (-1) Xmax) P) :
    HasLaw (inducedCompoundPayoff X n)
      ((gammaMeasure (n : ℝ) 1).map (fun y ↦ (1 + Xmax) ^ n * Real.exp (-y) - 1)) P := by
  have hLawE := hasLaw_sum_neg_log_uniform_gammaMeasure hn hXmax hindep hX
  let ψ : ℝ → ℝ := fun y ↦ (1 + Xmax) ^ n * Real.exp (-y) - 1
  have hψ_meas : Measurable ψ := by fun_prop
  have hcomp : HasLaw (fun ω ↦ ψ (∑ k ∈ Finset.range n, -Real.log ((1 + X k ω) / (1 + Xmax))))
      ((gammaMeasure (n : ℝ) 1).map ψ) P :=
    (hasLaw_map hψ_meas.aemeasurable).fun_comp hLawE
  exact hcomp.congr (inducedCompoundPayoff_ae_eq_exp_neg_sum hXmax hX)

private lemma map_gammaMeasure_exp_sub_one_eq_withDensity {Xmax : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hXmax : 0 < Xmax) :
    (gammaMeasure (n : ℝ) 1).map (fun y ↦ (1 + Xmax) ^ n * Real.exp (-y) - 1) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (erlangCompoundReturnPdf Xmax n z)) := by
  set C : ℝ := (1 + Xmax) ^ n
  have h1Xmax : 0 < 1 + Xmax := by linarith
  have hC_pos : 0 < C := pow_pos h1Xmax n
  let ψ : ℝ → ℝ := fun y ↦ C * Real.exp (-y) - 1
  let h : ℝ → ℝ := fun z ↦ Real.log (C / (1 + z))
  have hψ_meas : Measurable ψ := by fun_prop
  have hψ_inv : ∀ y > 0, ψ y ∈ Set.Ioo (-1) (C - 1) ∧ h (ψ y) = y := by
    intro y hy
    have hexp_pos : 0 < Real.exp (-y) := Real.exp_pos _
    have hexp_lt : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hlo : -1 < ψ y := by dsimp only [ψ]; nlinarith
    have hhi : ψ y < C - 1 := by dsimp only [ψ]; nlinarith
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    dsimp only [h, ψ]
    have hden : 1 + (C * Real.exp (-y) - 1) = C * Real.exp (-y) := by ring
    have hquot : C / (C * Real.exp (-y)) = Real.exp y := by
      rw [div_mul_eq_div_div, div_self hC_pos.ne', one_div, ← Real.exp_neg, neg_neg]
    rw [hden, hquot, Real.log_exp]
  have hh_inv : ∀ z ∈ Set.Ioo (-1) (C - 1), 0 < h z ∧ ψ (h z) = z := by
    intro z hz
    have h1z : 0 < 1 + z := by linarith [hz.1]
    have hgt1 : 1 < C / (1 + z) := (one_lt_div h1z).mpr (by linarith [hz.2])
    have hh_pos : 0 < h z := Real.log_pos hgt1
    refine ⟨hh_pos, ?_⟩
    dsimp only [ψ, h]
    rw [Real.exp_neg, Real.exp_log (div_pos hC_pos h1z), inv_div,
      mul_div_cancel₀ _ hC_pos.ne']
    ring
  have hh_inj : InjOn h (Set.Ioo (-1) (C - 1)) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have := congrArg ψ heq
    rwa [(hh_inv z₁ hz₁).2, (hh_inv z₂ hz₂).2] at this
  have hh_deriv : ∀ z ∈ Set.Ioo (-1) (C - 1), HasDerivAt h (-(1 + z)⁻¹) z := by
    intro z hz
    have h1z : 0 < 1 + z := by linarith [hz.1]
    have hdl : HasDerivAt (fun w : ℝ ↦ Real.log (1 + w)) (1 / (1 + z)) z :=
      ((hasDerivAt_id' z).const_add 1).log h1z.ne'
    have hdlog : HasDerivAt (fun w : ℝ ↦ Real.log C - Real.log (1 + w)) (-(1 + z)⁻¹) z := by
      rw [← one_div]
      exact hdl.const_sub (Real.log C)
    refine hdlog.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz.1] with w hw
    have h1w : 0 < 1 + w := by linarith [mem_Ioi.mp hw]
    exact Real.log_div hC_pos.ne' h1w.ne'
  have himg : ∀ s : Set ℝ, h '' (s ∩ Set.Ioo (-1) (C - 1)) = ψ ⁻¹' s ∩ Set.Ioi 0 := by
    intro s
    ext y
    constructor
    · rintro ⟨z, ⟨hzs, hzI⟩, rfl⟩
      exact ⟨by rwa [Set.mem_preimage, (hh_inv z hzI).2], (hh_inv z hzI).1⟩
    · rintro ⟨hys, hy0⟩
      exact ⟨ψ y, ⟨hys, (hψ_inv y hy0).1⟩, (hψ_inv y hy0).2⟩
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi]
  ext s hs
  rw [Measure.map_apply hψ_meas hs, withDensity_apply _ (hψ_meas hs), withDensity_apply _ hs,
    Measure.restrict_restrict (hψ_meas hs), ← himg s,
    lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ioo)
      (fun z hz ↦ (hh_deriv z hz.2).hasDerivWithinAt) (hh_inj.mono inter_subset_right)]
  have hunion : (s ∩ Set.Ioo (-1) (C - 1)) ∪ (s \ Set.Ioo (-1) (C - 1)) = s :=
    inter_union_sdiff s _
  conv_rhs =>
    rw [← hunion, lintegral_union (hs.diff measurableSet_Ioo)
      (disjoint_sdiff_self_right.mono_left inter_subset_right)]
  have hcompl : ∫⁻ z in s \ Set.Ioo (-1) (C - 1),
      ENNReal.ofReal (erlangCompoundReturnPdf Xmax n z) = 0 := by
    refine setLIntegral_eq_zero (hs.diff measurableSet_Ioo) fun z hz ↦ ?_
    have hnot : ¬ (-1 < z ∧ z < C - 1) := hz.2
    rw [erlangCompoundReturnPdf_def, ite_eq_right hnot, ENNReal.ofReal_zero, Pi.zero_apply]
  rw [hcompl, add_zero]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioo) fun z hz ↦ ?_
  have hzI : z ∈ Set.Ioo (-1) (C - 1) := hz.2
  have h1z : 0 < 1 + z := by linarith [hzI.1]
  have hh_pos : 0 < h z := (hh_inv z hzI).1
  change ENNReal.ofReal |-(1 + z)⁻¹| * ENNReal.ofReal (gammaPDFReal (n : ℝ) 1 (h z)) = _
  rw [TauCeti.Probability.gammaPDFReal_nat_eq hn hh_pos.le,
    ← ENNReal.ofReal_mul (abs_nonneg _), erlangCompoundReturnPdf_of_mem_Ioo hzI]
  congr 1
  have habs : |-(1 + z)⁻¹| = (1 + z)⁻¹ := by
    rw [abs_neg, abs_of_pos (inv_pos.mpr h1z)]
  have hexp_h : Real.exp (-(1 * h z)) = (1 + z) / C := by
    dsimp only [h]
    rw [one_mul, Real.exp_neg, Real.exp_log (div_pos hC_pos h1z), inv_div]
  rw [habs, hexp_h, one_pow]
  have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h1z.ne', hC_pos.ne', hfac_ne]
  dsimp only [h, C]
  ring

/-- For $n \ge 1$ and an independent family $X$ whose first $n$ coordinates are uniformly
distributed on $[-1, X_{\max}]$ with $X_{\max} > 0$, the induced compound payoff
$\mathcal{X}_n = \prod_{k=0}^{n-1} (1 + X_k) - 1$ has law weighted by `erlangCompoundReturnPdf`
with respect to Lebesgue measure. -/
theorem hasLaw_inducedCompoundPayoff_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {Xmax : ℝ} {n : ℕ} (hn : 1 ≤ n) (hXmax : 0 < Xmax)
    (hindep : iIndepFun X P)
    (hX : ∀ k < n, MeasureTheory.pdf.IsUniform (X k) (Set.Icc (-1) Xmax) P) :
    HasLaw (inducedCompoundPayoff X n)
      (volume.withDensity (fun z ↦ ENNReal.ofReal (erlangCompoundReturnPdf Xmax n z))) P := by
  rw [← map_gammaMeasure_exp_sub_one_eq_withDensity hn hXmax]
  exact hasLaw_inducedCompoundPayoff_map_gammaMeasure hn hXmax hindep hX

/-- Pushforward measure identity for $\omega \mapsto \prod_{k=0}^{n-1} (1 + X_k(\omega)) - 1$
under independent uniform returns on $[-1, X_{\max}]$ with $X_{\max} > 0$ and $n \ge 1$. -/
theorem map_inducedCompoundPayoff_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {Xmax : ℝ} {n : ℕ} (hn : 1 ≤ n) (hXmax : 0 < Xmax)
    (hindep : iIndepFun X P)
    (hX : ∀ k < n, MeasureTheory.pdf.IsUniform (X k) (Set.Icc (-1) Xmax) P) :
    P.map (fun ω ↦ (∏ k ∈ Finset.range n, (1 + X k ω)) - 1) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (erlangCompoundReturnPdf Xmax n z)) :=
  (hasLaw_inducedCompoundPayoff_withDensity hn hXmax hindep hX).map_eq

/-- Under independent uniform returns on $[-1, X_{\max}]$ with $X_{\max} > 0$ and $n \ge 1$,
`inducedCompoundPayoff X n` admits a probability density function with respect to Lebesgue
measure. -/
theorem hasPDF_inducedCompoundPayoff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {Xmax : ℝ} {n : ℕ} (hn : 1 ≤ n) (hXmax : 0 < Xmax)
    (hindep : iIndepFun X P)
    (hX : ∀ k < n, MeasureTheory.pdf.IsUniform (X k) (Set.Icc (-1) Xmax) P) :
    MeasureTheory.HasPDF (inducedCompoundPayoff X n) P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_erlangCompoundReturnPdf Xmax n).ennreal_ofReal.aemeasurable
    (hasLaw_inducedCompoundPayoff_withDensity hn hXmax hindep hX)

/-- Almost-everywhere identification of `MeasureTheory.pdf (inducedCompoundPayoff X n) P volume`
with `ENNReal.ofReal (erlangCompoundReturnPdf Xmax n ·)` for $n \ge 1$ and $X_{\max} > 0$. -/
theorem pdf_inducedCompoundPayoff_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {Xmax : ℝ} {n : ℕ} (hn : 1 ≤ n) (hXmax : 0 < Xmax)
    (hindep : iIndepFun X P)
    (hX : ∀ k < n, MeasureTheory.pdf.IsUniform (X k) (Set.Icc (-1) Xmax) P) :
    MeasureTheory.pdf (inducedCompoundPayoff X n) P volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (erlangCompoundReturnPdf Xmax n z) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_erlangCompoundReturnPdf Xmax n).ennreal_ofReal.aemeasurable
    (hasLaw_inducedCompoundPayoff_withDensity hn hXmax hindep hX)

/-! ### 6. Expectation and integration transfer formulas -/

/-- Expectation of an a.e. strongly measurable function `g` of `inducedCompoundPayoff X n`
equals the set integral of `x ↦ g x * erlangCompoundReturnPdf Xmax n x` over the open support
$(-1, (1 + X_{\max})^n - 1)$. When `g` is not integrable against the compound return law, both
sides vanish. -/
theorem integral_comp_inducedCompoundPayoff_eq_setIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {Xmax : ℝ} {n : ℕ} (hn : 1 ≤ n) (hXmax : 0 < Xmax)
    (hindep : iIndepFun X P)
    (hX : ∀ k < n, MeasureTheory.pdf.IsUniform (X k) (Set.Icc (-1) Xmax) P)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g) :
    ∫ ω, g (inducedCompoundPayoff X n ω) ∂P =
      ∫ x in Set.Ioo (-1) ((1 + Xmax) ^ n - 1), g x * erlangCompoundReturnPdf Xmax n x := by
  have hLaw := hasLaw_inducedCompoundPayoff_withDensity hn hXmax hindep hX
  have hg_ac : AEStronglyMeasurable g
      (volume.withDensity (fun z ↦ ENNReal.ofReal (erlangCompoundReturnPdf Xmax n z))) :=
    hg.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [show (fun ω ↦ g (inducedCompoundPayoff X n ω)) = g ∘ inducedCompoundPayoff X n from rfl,
    hLaw.integral_comp hg_ac,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_erlangCompoundReturnPdf Xmax n).aemeasurable
      (ae_of_all _ fun z ↦ erlangCompoundReturnPdf_nonneg hXmax) g]
  have hzero : ∀ x ∉ Set.Ioo (-1) ((1 + Xmax) ^ n - 1),
      erlangCompoundReturnPdf Xmax n x • g x = 0 := by
    intro x hx
    have hnot : ¬ (-1 < x ∧ x < (1 + Xmax) ^ n - 1) := hx
    rw [erlangCompoundReturnPdf_def, ite_eq_right hnot, zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Expectation of an a.e. strongly measurable function `g` of `inducedCompoundPayoff X n`
equals the oriented interval integral of `x ↦ g x * erlangCompoundReturnPdf Xmax n x` from
$-1$ to $(1 + X_{\max})^n - 1$. -/
theorem integral_comp_inducedCompoundPayoff_eq_intervalIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {Xmax : ℝ} {n : ℕ} (hn : 1 ≤ n) (hXmax : 0 < Xmax)
    (hindep : iIndepFun X P)
    (hX : ∀ k < n, MeasureTheory.pdf.IsUniform (X k) (Set.Icc (-1) Xmax) P)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g) :
    ∫ ω, g (inducedCompoundPayoff X n ω) ∂P =
      ∫ x in (-1)..((1 + Xmax) ^ n - 1), g x * erlangCompoundReturnPdf Xmax n x := by
  have hgt1 : 1 < (1 + Xmax) ^ n := one_lt_pow₀ (by linarith) (by omega)
  have hle : (-1 : ℝ) ≤ (1 + Xmax) ^ n - 1 := by linarith
  rw [integral_comp_inducedCompoundPayoff_eq_setIntegral hn hXmax hindep hX hg,
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]

/-! ### 7. Cumulative distribution function and upper-tail evaluation -/

/-- Piecewise closed-form cumulative distribution function of `inducedCompoundPayoff X n` for
$n \ge 1$ and $X_{\max} > 0$: $0$ on $(-\infty, -1]$, the Erlang survival polynomial sum on
$(-1, (1 + X_{\max})^n - 1)$, and $1$ on $[(1 + X_{\max})^n - 1, \infty)$. -/
theorem cdf_inducedCompoundPayoff_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {Xmax : ℝ} {n : ℕ} (hn : 1 ≤ n) (hXmax : 0 < Xmax)
    (hindep : iIndepFun X P)
    (hX : ∀ k < n, MeasureTheory.pdf.IsUniform (X k) (Set.Icc (-1) Xmax) P) (z : ℝ) :
    cdf (P.map (inducedCompoundPayoff X n)) z =
      if z ≤ -1 then 0
      else if z < (1 + Xmax) ^ n - 1 then
        ((1 + z) / (1 + Xmax) ^ n) *
          ∑ k ∈ Finset.range n,
            (Real.log ((1 + Xmax) ^ n / (1 + z))) ^ k / (k.factorial : ℝ)
      else 1 := by
  have hLaw := hasLaw_inducedCompoundPayoff_map_gammaMeasure hn hXmax hindep hX
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let μ := gammaMeasure (n : ℝ) 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hn_pos zero_lt_one
  set C : ℝ := (1 + Xmax) ^ n
  have h1Xmax : 0 < 1 + Xmax := by linarith
  have hC_pos : 0 < C := pow_pos h1Xmax n
  let ψ : ℝ → ℝ := fun y ↦ C * Real.exp (-y) - 1
  have hψ_meas : Measurable ψ := by fun_prop
  rw [hLaw.map_eq, Measure.cdf_map μ ψ hψ_meas.aemeasurable z]
  split_ifs with hz_le hz_lt
  · rw [← measureReal_empty (μ := μ)]
    refine measureReal_congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (n : ℝ) 1] with y hy
    have hgt : -1 < ψ y := by
      have : 0 < C * Real.exp (-y) := mul_pos hC_pos (Real.exp_pos _)
      dsimp only [ψ]; linarith
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
    linarith
  · have hz_gt : -1 < z := not_le.mp hz_le
    have h1z : 0 < 1 + z := by linarith
    set t : ℝ := Real.log (C / (1 + z))
    have ht_pos : 0 < t := Real.log_pos ((one_lt_div h1z).mpr (by linarith))
    have hpre : ψ ⁻¹' Set.Iic z =ᵐ[μ] Set.Ici t := by
      refine Eventually.of_forall fun y ↦ ?_
      simp only [ψ, Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
      have hstep : C * Real.exp (-y) - 1 ≤ z ↔ Real.exp (-y) ≤ (1 + z) / C := by
        rw [le_div_iff₀ hC_pos]; constructor <;> intro h <;> linarith
      rw [hstep, ← Real.le_log_iff_exp_le (div_pos h1z hC_pos)]
      have hlog_inv : Real.log ((1 + z) / C) = -t := by
        dsimp only [t]
        rw [Real.log_div h1z.ne' hC_pos.ne', Real.log_div hC_pos.ne' h1z.ne']
        ring
      rw [hlog_inv, neg_le_neg_iff]
    rw [measureReal_congr hpre, measureReal_congr Ioi_ae_eq_Ici.symm,
      TauCeti.Probability.measureReal_Ioi_gammaMeasure hn_pos zero_lt_one t, one_mul,
      TauCeti.regularizedGamma_natCast (by omega : n ≠ 0) ht_pos.le]
    have hexp_t : Real.exp (-t) = (1 + z) / C := by
      dsimp only [t]
      rw [Real.exp_neg, Real.exp_log (div_pos hC_pos h1z), inv_div]
    rw [hexp_t]
    ring
  · rw [← probReal_univ (μ := μ)]
    refine measureReal_congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (n : ℝ) 1] with y hy
    have hexp_lt : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hlt : ψ y < C - 1 := by dsimp only [ψ]; nlinarith
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
    linarith [not_lt.mp hz_lt]

/-- Explicit countable-product construction of a probability space carrying an independent
sequence of random variables uniformly distributed on $[-1, X_{\max}]$ for any $X_{\max} > 0$. -/
theorem exists_iid_uniform_process {Xmax : ℝ} (hXmax : 0 < Xmax) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (hP : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      iIndepFun X P ∧ ∀ k, MeasureTheory.pdf.IsUniform (X k) (Set.Icc (-1) Xmax) P := by
  have hab : (-1 : ℝ) < Xmax := by linarith
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) Xmax
  let _ : IsProbabilityMeasure ν := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  refine ⟨ℕ → ℝ, inferInstance, Measure.infinitePi (fun _ : ℕ ↦ ν), inferInstance,
    fun k ω ↦ ω k, ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ (x : ℝ) ↦ x)
      (fun _ ↦ measurable_id)
  · intro k
    rw [isUniform_Icc_iff_hasLaw_uniformMeasure hab]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) k).hasLaw

/-- Concrete probability-space witness showing that at the upper support endpoint
$z = (1 + X_{\max})^n - 1$ (with $n = 1$ and $X_{\max} = 1$, so $z = 1$), the cumulative
distribution function of `inducedCompoundPayoff X 1` equals $1$ and is nonzero. -/
theorem cdf_inducedCompoundPayoff_at_upper_eq_one_ne_zero :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (hP : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      iIndepFun X P ∧
      (∀ k, MeasureTheory.pdf.IsUniform (X k) (Set.Icc (-1) (1 : ℝ)) P) ∧
      cdf (P.map (inducedCompoundPayoff X 1)) ((1 + (1 : ℝ)) ^ 1 - 1) = 1 ∧
      cdf (P.map (inducedCompoundPayoff X 1)) ((1 + (1 : ℝ)) ^ 1 - 1) ≠ 0 := by
  obtain ⟨Ω, mΩ, P, hP, X, hindep, hX⟩ := exists_iid_uniform_process (Xmax := 1) zero_lt_one
  refine ⟨Ω, mΩ, P, hP, X, hindep, hX, ?_⟩
  have hcdf : cdf (P.map (inducedCompoundPayoff X 1)) ((1 + (1 : ℝ)) ^ 1 - 1) = 1 := by
    rw [cdf_inducedCompoundPayoff_eq le_rfl zero_lt_one hindep (fun k _ ↦ hX k)]
    norm_num
  exact ⟨hcdf, by rw [hcdf]; exact one_ne_zero⟩

end Papers.arxiv_2404_13371
