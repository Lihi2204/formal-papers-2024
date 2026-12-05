module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipayan Banerjee, Alan Erera, Alejandro
   Toriello, "On Linear Threshold Policies for Continuous-Time Dynamic Yield Management",
   arXiv:2403.11443, https://arxiv.org/abs/2403.11443. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2403_11443.SamplePath
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Poisson.Tail

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.PointProcess.Poisson.Count

/-!
# Compiled-Source Discrepancies and Sharp Repairs for `arXiv:2403.11443v1`

This module formalizes counterexamples on genuine carriers (satisfying all standing assumptions of
Banerjee, Erera, and Toriello, `arXiv:2403.11443v1`) and sharp repaired statements for the five
discrepancies in the compiled text of `_main.tex`:

1. **Line 272 (Omitted `(0, 1)` transition in `q_{i, j}`)**: The case split for the DTMC
   one-step transition probabilities `q_{i, j}` covers `i ≥ 1, 1 ≤ j ≤ i + 1`, `i ≤ -1, j ≤ i + 1`,
   and `i ≥ 0, j ≤ 0`, setting all other entries to `0` and thereby omitting `(i, j) = (0, 1)`
   (zero arrivals during `(0, 1]`, probability `exp(-(λ₁ + λ₂))`). We formalize
   `printedMCTransProb`, `repairedMCTransProb`, `erratum_line272_counterexample`, and
   `erratum_line272_repaired`.
2. **Line 299 (Lower summation index `j = 0` instead of `j = 1` in `q^+_{i, 0}`)**: The identity
   `q^+_{i, 0} = f^+(λ_{1,2}, i + 1) = 1 - ∑_{j = 0}^∞ q_{i, j}` includes `j = 0` (`q_{i, 0} > 0`)
   in the subtracted sum. We formalize `erratum_line299_counterexample`, `erratum_line299_witness`,
   and `erratum_line299_repaired`.
3. **Line 309 (Sign error `j` vs `-j` in `q^-_{0, j}`)**: For `j ≤ 0`, the formula
   `q^-_{0, j} = ∫_0^1 g(u) f(u λ₁, j) du` evaluates the Poisson PMF at the non-positive integer
   `j` instead of `-j`. We formalize `printedQMinusZero`, `repairedQMinusZero`,
   `erratum_line309_counterexample`, and `erratum_line309_repaired`.
4. **Line 471 (Off-by-one threshold index `β_K` instead of `β_{K - 1}` in Section 3)**: For
   `K > 2` classes, the threshold vector `β = (β₁, ..., β_{K - 1})` has `K - 1` entries (line 451),
   so the upper regime is `α > β_{K - 1}` (not `α > β_K`) and the regret bound ranges over `K - 1`
   pairs `(ζ_j^-, ζ_j^+)`. We formalize `IsValidMultiClassThresholds`,
   `erratum_line471_counterexample`, and `erratum_line471_repaired`.
5. **Line 845 (Non-equivalence of continuous crossing and integer-grid check in Appendix A.5)**:
   For `α = 1`, `n = T ∈ ℕ`, and `λ_{1, 2} < 1`, the continuous crossing event
   `{∃ t ∈ [0, n], n - N(t) < λ_{1, 2} t}` strictly contains the integer-grid event
   `{∃ k ∈ {0, ..., n - 1}, n - N(k) ≤ λ_{1, 2} k}` on a positive-probability event, and is
   instead bounded by `{∃ k ∈ {0, ..., n - 1}, n - N(k) < λ_{1, 2} (k + 1)}`. We formalize
   `erratum_line845_path_counterexample`, `erratum_line845_prob_strict_lt`, and
   `erratum_line845_repaired`.

## Main declarations

- `Papers.«arxiv-2403.11443».printedMCTransProb`,
  `Papers.«arxiv-2403.11443».repairedMCTransProb`,
  `Papers.«arxiv-2403.11443».finalExtInv_one_of_arrivalCount_zero`,
  `Papers.«arxiv-2403.11443».erratum_line272_counterexample`,
  `Papers.«arxiv-2403.11443».erratum_line272_repaired`.
- `Papers.«arxiv-2403.11443».erratum_line299_counterexample`,
  `Papers.«arxiv-2403.11443».erratum_line299_witness`,
  `Papers.«arxiv-2403.11443».erratum_line299_repaired`.
- `Papers.«arxiv-2403.11443».printedQMinusZero`,
  `Papers.«arxiv-2403.11443».repairedQMinusZero`,
  `Papers.«arxiv-2403.11443».erratum_line309_counterexample`,
  `Papers.«arxiv-2403.11443».erratum_line309_repaired`.
- `Papers.«arxiv-2403.11443».erratum_line471_counterexample`,
  `Papers.«arxiv-2403.11443».erratum_line471_repaired`.
- `Papers.«arxiv-2403.11443».erratum_line845_path_counterexample`,
  `Papers.«arxiv-2403.11443».erratum_line845_prob_strict_lt`,
  `Papers.«arxiv-2403.11443».erratum_line845_repaired`.

## Source correspondence

- `_main.tex` (`arXiv:2403.11443v1`):
  - Line 272 & `\eqref{qij_above_to_below}`: `printedMCTransProb`, `repairedMCTransProb`,
    `erratum_line272_counterexample`, `erratum_line272_repaired`.
  - Line 299: `erratum_line299_counterexample`, `erratum_line299_witness`,
    `erratum_line299_repaired`.
  - Line 309: `printedQMinusZero`, `repairedQMinusZero`, `erratum_line309_counterexample`,
    `erratum_line309_repaired`.
  - Line 471 (and line 451): `IsValidMultiClassThresholds`, `erratum_line471_counterexample`,
    `erratum_line471_repaired`.
  - Line 845 (Appendix `\ref{proof:high_alpha_corollary}`): `erratum_line845_path_counterexample`,
    `erratum_line845_prob_strict_lt`, `erratum_line845_repaired`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2403_11443

/-! ### Shared Analytic and Point-Process Helpers -/

private lemma hasSum_poissonMeasure_real_singleton (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ (poissonMeasure r).real {k}) 1 := by
  have h1 : HasSum (fun k : ℕ ↦ (r : ℝ) ^ k / (k ! : ℝ)) (Real.exp (r : ℝ)) := by
    simpa [Real.exp_eq_exp_ℝ, div_eq_mul_inv, mul_comm] using
      (NormedSpace.expSeries_div_hasSum_exp (r : ℝ))
  have h2 := h1.mul_left (Real.exp (-(r : ℝ)))
  have h3 : Real.exp (-(r : ℝ)) * Real.exp (r : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h3] at h2
  refine h2.congr_fun fun k ↦ ?_
  rw [poissonMeasure_real_singleton]
  ring

private lemma hasSum_integral_mul_poisson_singleton {w : ℝ → ℝ} {rate : ℝ → ℝ≥0}
    (hw_int : IntegrableOn w (Set.Ioc 0 1)) (hw_nonneg : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ w u)
    (hrate : Measurable rate) :
    HasSum (fun k : ℕ ↦ ∫ u in (0 : ℝ)..1, w u * (poissonMeasure (rate u)).real {k})
      (∫ u in (0 : ℝ)..1, w u) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℕ → ℝ → ℝ := fun k u ↦ w u * (poissonMeasure (rate u)).real {k}
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) μ := by
    have hpois : Measurable (fun u : ℝ ↦ (poissonMeasure (rate u)).real {k}) := by
      simp_rw [poissonMeasure_real_singleton]
      exact ((NNReal.continuous_coe.measurable.comp hrate).neg.exp.mul
        ((NNReal.continuous_coe.measurable.comp hrate).pow_const k)).div_const _
    exact hw_int.1.mul hpois.aestronglyMeasurable
  have hae_mem : ∀ᵐ u ∂μ, u ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hF_nonneg (k : ℕ) : ∀ᵐ u ∂μ, 0 ≤ F k u := by
    filter_upwards [hae_mem] with u hu
    exact mul_nonneg (hw_nonneg u hu) measureReal_nonneg
  have h_bound (k : ℕ) : ∀ᵐ u ∂μ, ‖F k u‖ ≤ F k u := by
    filter_upwards [hF_nonneg k] with u hu
    rw [Real.norm_of_nonneg hu]
  have h_lim : ∀ᵐ u ∂μ, HasSum (fun k ↦ F k u) (w u) := by
    filter_upwards [hae_mem] with u _
    simpa [F, mul_one] using (hasSum_poissonMeasure_real_singleton (rate u)).mul_left (w u)
  have bound_summable : ∀ᵐ u ∂μ, Summable (fun k ↦ F k u) := by
    filter_upwards [h_lim] with u hu
    exact hu.summable
  have bound_integrable : Integrable (fun u ↦ ∑' k, F k u) μ := by
    refine hw_int.congr ?_
    filter_upwards [h_lim] with u hu
    exact hu.tsum_eq.symm
  have hsum := hasSum_integral_of_dominated_convergence F hF_meas h_bound bound_summable
    bound_integrable h_lim
  simpa only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hsum

private lemma measurable_arrivalCount (u : ℝ≥0) :
    Measurable (fun μ : Measure ℝ≥0 ↦ arrivalCount μ u) := by
  simp_rw [arrivalCount_def]
  exact ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal).nat_floor

private lemma integral_gammaPDFReal_one (r : ℝ≥0) :
    ∫ u in (0 : ℝ)..1, gammaPDFReal ((1 : ℕ) : ℝ) (r : ℝ) u = 1 - Real.exp (-(r : ℝ)) := by
  have hcongr : Set.EqOn
      (fun u : ℝ ↦ gammaPDFReal ((1 : ℕ) : ℝ) (r : ℝ) u)
      (fun u : ℝ ↦ (r : ℝ) * Real.exp (-((r : ℝ) * u)))
      (Set.uIcc (0 : ℝ) 1) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    dsimp only
    rw [gammaPDFReal_nat_eq le_rfl hu.1]
    simp
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) * Real.exp (-(r : ℝ) * x))
        ((r : ℝ) * Real.exp (-((r : ℝ) * u))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(r : ℝ) * x) (-(r : ℝ)) u := by
      simpa using (hasDerivAt_id u).const_mul (-(r : ℝ))
    convert h1.exp.const_mul (-1 : ℝ) using 1
    rw [neg_mul]
    ring_nf
  have hint : IntervalIntegrable (fun u : ℝ ↦ (r : ℝ) * Real.exp (-((r : ℝ) * u))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_zero, Real.exp_zero]
  ring

/-! ### 1. Erratum 1 (`_main.tex` line 272 — Omitted `(0, 1)` Transition in `q_{i, j}`) -/

/-- One-step transition probability `q_{i, j}` of the DTMC `(X^T_t)` as printed in
`_main.tex` line 272 (covering `i ≥ 1, 1 ≤ j ≤ i + 1`, `i ≤ -1, j ≤ i + 1`, and
`i ≥ 0, j ≤ 0`, setting all other entries—including `(i, j) = (0, 1)`—to `0`). -/
noncomputable def printedMCTransProb (lam₁ lam₂ : ℝ≥0) (i j : ℤ) : ℝ :=
  if 1 ≤ i ∧ 1 ≤ j ∧ j ≤ i + 1 then
    (poissonMeasure (lam₁ + lam₂)).real {(i - j + 1).natAbs}
  else if i ≤ -1 ∧ j ≤ i + 1 then
    (poissonMeasure lam₁).real {(i - j + 1).natAbs}
  else if 0 ≤ i ∧ j ≤ 0 then
    ∫ u in (0 : ℝ)..1,
      gammaPDFReal ((i.natAbs + 1 : ℕ) : ℝ) ((lam₁ + lam₂ : ℝ≥0) : ℝ) u *
        (poissonMeasure ((1 - u).toNNReal * lam₁)).real {j.natAbs}
  else 0

/-- Definitional unfolding of `printedMCTransProb`. -/
theorem printedMCTransProb_def (lam₁ lam₂ : ℝ≥0) (i j : ℤ) :
    printedMCTransProb lam₁ lam₂ i j =
      if 1 ≤ i ∧ 1 ≤ j ∧ j ≤ i + 1 then
        (poissonMeasure (lam₁ + lam₂)).real {(i - j + 1).natAbs}
      else if i ≤ -1 ∧ j ≤ i + 1 then
        (poissonMeasure lam₁).real {(i - j + 1).natAbs}
      else if 0 ≤ i ∧ j ≤ 0 then
        ∫ u in (0 : ℝ)..1,
          gammaPDFReal ((i.natAbs + 1 : ℕ) : ℝ) ((lam₁ + lam₂ : ℝ≥0) : ℝ) u *
            (poissonMeasure ((1 - u).toNNReal * lam₁)).real {j.natAbs}
      else 0 :=
  rfl

/-- Repaired one-step transition probability `q_{i, j}` of the DTMC `(X^T_t)` including
the zero-arrival transition `(i, j) = (0, 1)` (`0 ≤ i ∧ 1 ≤ j ∧ j ≤ i + 1`). -/
noncomputable def repairedMCTransProb (lam₁ lam₂ : ℝ≥0) (i j : ℤ) : ℝ :=
  if 0 ≤ i ∧ 1 ≤ j ∧ j ≤ i + 1 then
    (poissonMeasure (lam₁ + lam₂)).real {(i - j + 1).natAbs}
  else if i ≤ -1 ∧ j ≤ i + 1 then
    (poissonMeasure lam₁).real {(i - j + 1).natAbs}
  else if 0 ≤ i ∧ j ≤ 0 then
    ∫ u in (0 : ℝ)..1,
      gammaPDFReal ((i.natAbs + 1 : ℕ) : ℝ) ((lam₁ + lam₂ : ℝ≥0) : ℝ) u *
        (poissonMeasure ((1 - u).toNNReal * lam₁)).real {j.natAbs}
  else 0

/-- Definitional unfolding of `repairedMCTransProb`. -/
theorem repairedMCTransProb_def (lam₁ lam₂ : ℝ≥0) (i j : ℤ) :
    repairedMCTransProb lam₁ lam₂ i j =
      if 0 ≤ i ∧ 1 ≤ j ∧ j ≤ i + 1 then
        (poissonMeasure (lam₁ + lam₂)).real {(i - j + 1).natAbs}
      else if i ≤ -1 ∧ j ≤ i + 1 then
        (poissonMeasure lam₁).real {(i - j + 1).natAbs}
      else if 0 ≤ i ∧ j ≤ 0 then
        ∫ u in (0 : ℝ)..1,
          gammaPDFReal ((i.natAbs + 1 : ℕ) : ℝ) ((lam₁ + lam₂ : ℝ≥0) : ℝ) u *
            (poissonMeasure ((1 - u).toNNReal * lam₁)).real {j.natAbs}
      else 0 :=
  rfl

/-- Starting on the `1`-line at `(n, T) = (1, 1)` (state `X^1_1 = 0`), any sample path with
zero arrivals during `(0, 1]` ends at `finalExtInv 1 μ₁ μ₂ 1 1 = 1` (state `X^1_0 = 1`). -/
theorem finalExtInv_one_of_arrivalCount_zero {μ₁ μ₂ : Measure ℝ≥0}
    (h1 : arrivalCount μ₁ 1 = 0) (h2 : arrivalCount μ₂ 1 = 0) :
    finalExtInv 1 μ₁ μ₂ 1 1 = 1 := by
  rw [finalExtInv_def, arrivalEvents_def, offlineEvents_def, onlineEvents_def, h1, h2]
  simp [ltEvalList_def]

private lemma hasSum_mcTransProb_zero_neg (lam₁ lam₂ : ℝ≥0) :
    HasSum (fun k : ℕ ↦
      ∫ u in (0 : ℝ)..1,
        gammaPDFReal ((1 : ℕ) : ℝ) ((lam₁ + lam₂ : ℝ≥0) : ℝ) u *
          (poissonMeasure ((1 - u).toNNReal * lam₁)).real {k})
      (1 - Real.exp (-((lam₁ : ℝ) + lam₂))) := by
  let w : ℝ → ℝ := fun u ↦ gammaPDFReal ((1 : ℕ) : ℝ) ((lam₁ + lam₂ : ℝ≥0) : ℝ) u
  let rate : ℝ → ℝ≥0 := fun u ↦ (1 - u).toNNReal * lam₁
  have hw_cont : ContinuousOn w (Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.congr (f := fun u : ℝ ↦
        ((lam₁ + lam₂ : ℝ≥0) : ℝ) * Real.exp (-(((lam₁ + lam₂ : ℝ≥0) : ℝ) * u)))
      (by fun_prop) fun u hu ↦ ?_
    dsimp only [w]
    rw [gammaPDFReal_nat_eq le_rfl hu.1]
    simp
  have hw_int : IntegrableOn w (Set.Ioc 0 1) :=
    (hw_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hw_nonneg : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ w u := fun u hu ↦ by
    dsimp only [w]
    rw [gammaPDFReal_nat_eq le_rfl hu.1.le]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, pow_one, mul_one]
    positivity
  have hrate : Measurable rate :=
    (measurable_const.sub measurable_id).real_toNNReal.mul measurable_const
  have hsum := hasSum_integral_mul_poisson_singleton hw_int hw_nonneg hrate
  rw [integral_gammaPDFReal_one (lam₁ + lam₂)] at hsum
  simpa only [w, rate, NNReal.coe_add] using hsum

/-- Counterexample for `_main.tex` line 272: for any `0 < lam₁` and `0 < lam₂`, the
zero-arrival transition from state `0` to state `1` over `(0, 1]` has strictly positive
probability `Real.exp (-(lam₁ + lam₂))` under `canonicalTwoClassMeasure lam₁ lam₂`, whereas
the printed transition formula sets `q_{0, 1} = 0` and has row sum
`1 - Real.exp (-(lam₁ + lam₂)) < 1` at `i = 0`. -/
theorem erratum_line272_counterexample {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    (canonicalTwoClassMeasure lam₁ lam₂).real
        {ω | arrivalCount ω.1 1 = 0 ∧ arrivalCount ω.2 1 = 0} =
      (poissonMeasure (lam₁ + lam₂)).real {0} ∧
    (poissonMeasure (lam₁ + lam₂)).real {0} = Real.exp (-((lam₁ : ℝ) + lam₂)) ∧
    0 < (canonicalTwoClassMeasure lam₁ lam₂).real
        {ω | arrivalCount ω.1 1 = 0 ∧ arrivalCount ω.2 1 = 0} ∧
    printedMCTransProb lam₁ lam₂ 0 1 = 0 ∧
    ∑' k : ℕ, printedMCTransProb lam₁ lam₂ 0 (-(k : ℤ)) =
      1 - Real.exp (-((lam₁ : ℝ) + lam₂)) ∧
    0 < ∑' j : ℤ, printedMCTransProb lam₁ lam₂ 0 j ∧
    ∑' j : ℤ, printedMCTransProb lam₁ lam₂ 0 j < 1 := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  let X₁ : Measure ℝ≥0 × Measure ℝ≥0 → ℕ := fun ω ↦ arrivalCount ω.1 1
  let X₂ : Measure ℝ≥0 × Measure ℝ≥0 → ℕ := fun ω ↦ arrivalCount ω.2 1
  have hX₁ : HasLaw X₁ (poissonMeasure lam₁) P := by
    simpa only [X₁, mul_one] using
      hasLaw_arrivalCount (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂) 1
  have hX₂ : HasLaw X₂ (poissonMeasure lam₂) P := by
    simpa only [X₂, mul_one] using
      hasLaw_arrivalCount (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂) 1
  have hind : IndepFun X₁ X₂ P :=
    (indepFun_canonicalTwoClass lam₁ lam₂).comp
      (measurable_arrivalCount 1) (measurable_arrivalCount 1)
  have hinter : P (X₁ ⁻¹' {0} ∩ X₂ ⁻¹' {0}) = P (X₁ ⁻¹' {0}) * P (X₂ ⁻¹' {0}) :=
    indepFun_iff_measure_inter_preimage_eq_mul.mp hind {0} {0}
      (measurableSet_singleton 0) (measurableSet_singleton 0)
  have hset : {ω : Measure ℝ≥0 × Measure ℝ≥0 | arrivalCount ω.1 1 = 0 ∧ arrivalCount ω.2 1 = 0} =
      X₁ ⁻¹' {0} ∩ X₂ ⁻¹' {0} := by
    ext ω
    simp [X₁, X₂]
  have hprob_eq : P.real {ω | arrivalCount ω.1 1 = 0 ∧ arrivalCount ω.2 1 = 0} =
      Real.exp (-((lam₁ : ℝ) + lam₂)) := by
    rw [hset, measureReal_def, hinter, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      show X₁ ⁻¹' {0} = {ω | X₁ ω = 0} from rfl, hX₁.measureReal_eq (measurableSet_singleton 0),
      show X₂ ⁻¹' {0} = {ω | X₂ ω = 0} from rfl, hX₂.measureReal_eq (measurableSet_singleton 0)]
    simp only [Set.ofPred_eq_eq_singleton, poissonMeasure_real_singleton_zero, ← Real.exp_add]
    ring_nf
  have hpois0 : (poissonMeasure (lam₁ + lam₂)).real {0} = Real.exp (-((lam₁ : ℝ) + lam₂)) := by
    rw [poissonMeasure_real_singleton_zero, NNReal.coe_add]
  have hpos : 0 < Real.exp (-((lam₁ : ℝ) + lam₂)) := Real.exp_pos _
  have hprint01 : printedMCTransProb lam₁ lam₂ 0 1 = 0 := by
    rw [printedMCTransProb_def]
    simp
  have hneg_eq : (fun k : ℕ ↦ printedMCTransProb lam₁ lam₂ 0 (-(k : ℤ))) =
      fun k : ℕ ↦ ∫ u in (0 : ℝ)..1,
        gammaPDFReal ((1 : ℕ) : ℝ) ((lam₁ + lam₂ : ℝ≥0) : ℝ) u *
          (poissonMeasure ((1 - u).toNNReal * lam₁)).real {k} := by
    ext k
    have hk_le : (-(k : ℤ)) ≤ 0 := by omega
    rw [printedMCTransProb_def]
    simp [hk_le]
  have hsum_neg := hasSum_mcTransProb_zero_neg lam₁ lam₂
  have htsum_neg : ∑' k : ℕ, printedMCTransProb lam₁ lam₂ 0 (-(k : ℤ)) =
      1 - Real.exp (-((lam₁ : ℝ) + lam₂)) := by
    rw [hneg_eq]
    exact hsum_neg.tsum_eq
  have hsumm_neg : Summable (fun k : ℕ ↦ printedMCTransProb lam₁ lam₂ 0 (-(k : ℤ))) := by
    rw [hneg_eq]
    exact hsum_neg.summable
  have hpos_zero : (fun n : ℕ ↦ printedMCTransProb lam₁ lam₂ 0 (n : ℤ)) =
      fun n : ℕ ↦ if n = 0 then printedMCTransProb lam₁ lam₂ 0 0 else 0 := by
    ext n
    rcases n with _ | n
    · simp
    · rw [printedMCTransProb_def]
      simp
  have hsumm_pos : Summable (fun n : ℕ ↦ printedMCTransProb lam₁ lam₂ 0 (n : ℤ)) := by
    rw [hpos_zero]
    exact summable_of_ne_finset_zero (s := {0}) fun b hb ↦ by
      simp only [Finset.mem_singleton] at hb
      simp [hb]
  have htsum_pos : ∑' n : ℕ, printedMCTransProb lam₁ lam₂ 0 (n : ℤ) =
      printedMCTransProb lam₁ lam₂ 0 0 := by
    rw [hpos_zero, tsum_ite_eq]
  have htsum_int : ∑' j : ℤ, printedMCTransProb lam₁ lam₂ 0 j =
      1 - Real.exp (-((lam₁ : ℝ) + lam₂)) := by
    rw [hsumm_pos.tsum_of_nat_of_neg hsumm_neg, htsum_pos, add_sub_cancel_left, htsum_neg]
  have hgt0 : 0 < ∑' j : ℤ, printedMCTransProb lam₁ lam₂ 0 j := by
    rw [htsum_int]
    have hsum_pos : 0 < (lam₁ : ℝ) + lam₂ :=
      add_pos (NNReal.coe_pos.mpr hlam₁) (NNReal.coe_pos.mpr hlam₂)
    have hexp_lt : Real.exp (-((lam₁ : ℝ) + lam₂)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hsum_pos)
    linarith
  have hlt1 : ∑' j : ℤ, printedMCTransProb lam₁ lam₂ 0 j < 1 := by
    rw [htsum_int]
    linarith
  exact ⟨hprob_eq.trans hpois0.symm, hpois0, hprob_eq ▸ hpos, hprint01, htsum_neg, hgt0, hlt1⟩

/-- Sharp repair for `_main.tex` line 272: restoring
`q_{0, 1} = (poissonMeasure (lam₁ + lam₂)).real {0} = Real.exp (-(lam₁ + lam₂))` yields a valid
stochastic row `q_{0, 1} + ∑' k : ℕ, q_{0, -k} = 1` (and `∑' j : ℤ, q_{0, j} = 1`). -/
theorem erratum_line272_repaired (lam₁ lam₂ : ℝ≥0) :
    repairedMCTransProb lam₁ lam₂ 0 1 = (poissonMeasure (lam₁ + lam₂)).real {0} ∧
    repairedMCTransProb lam₁ lam₂ 0 1 = Real.exp (-((lam₁ : ℝ) + lam₂)) ∧
    repairedMCTransProb lam₁ lam₂ 0 1 +
      ∑' k : ℕ, repairedMCTransProb lam₁ lam₂ 0 (-(k : ℤ)) = 1 ∧
    ∑' j : ℤ, repairedMCTransProb lam₁ lam₂ 0 j = 1 := by
  have h01 : repairedMCTransProb lam₁ lam₂ 0 1 = (poissonMeasure (lam₁ + lam₂)).real {0} := by
    rw [repairedMCTransProb_def]
    simp
  have h01_exp : repairedMCTransProb lam₁ lam₂ 0 1 = Real.exp (-((lam₁ : ℝ) + lam₂)) := by
    rw [h01, poissonMeasure_real_singleton_zero, NNReal.coe_add]
  have hneg_eq : (fun k : ℕ ↦ repairedMCTransProb lam₁ lam₂ 0 (-(k : ℤ))) =
      fun k : ℕ ↦ ∫ u in (0 : ℝ)..1,
        gammaPDFReal ((1 : ℕ) : ℝ) ((lam₁ + lam₂ : ℝ≥0) : ℝ) u *
          (poissonMeasure ((1 - u).toNNReal * lam₁)).real {k} := by
    ext k
    have hk_le : (-(k : ℤ)) ≤ 0 := by omega
    have hk_not1 : ¬ ((1 : ℤ) ≤ -(k : ℤ)) := by omega
    rw [repairedMCTransProb_def]
    simp [hk_le, hk_not1]
  have hsum_neg := hasSum_mcTransProb_zero_neg lam₁ lam₂
  have htsum_neg : ∑' k : ℕ, repairedMCTransProb lam₁ lam₂ 0 (-(k : ℤ)) =
      1 - Real.exp (-((lam₁ : ℝ) + lam₂)) := by
    rw [hneg_eq]
    exact hsum_neg.tsum_eq
  have hrow : repairedMCTransProb lam₁ lam₂ 0 1 +
      ∑' k : ℕ, repairedMCTransProb lam₁ lam₂ 0 (-(k : ℤ)) = 1 := by
    rw [h01_exp, htsum_neg]
    ring
  have hsumm_neg : Summable (fun k : ℕ ↦ repairedMCTransProb lam₁ lam₂ 0 (-(k : ℤ))) := by
    rw [hneg_eq]
    exact hsum_neg.summable
  have hpos_zero : (fun n : ℕ ↦ repairedMCTransProb lam₁ lam₂ 0 (n : ℤ)) =
      fun n : ℕ ↦ if n ∈ ({0, 1} : Finset ℕ) then
        repairedMCTransProb lam₁ lam₂ 0 (n : ℤ) else 0 := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [repairedMCTransProb_def]
      split_ifs <;> first | omega | rfl
  have hsumm_pos : Summable (fun n : ℕ ↦ repairedMCTransProb lam₁ lam₂ 0 (n : ℤ)) := by
    rw [hpos_zero]
    exact summable_of_ne_finset_zero (s := {0, 1}) fun b hb ↦ by simp [hb]
  have htsum_pos : ∑' n : ℕ, repairedMCTransProb lam₁ lam₂ 0 (n : ℤ) =
      repairedMCTransProb lam₁ lam₂ 0 0 + repairedMCTransProb lam₁ lam₂ 0 1 := by
    rw [hpos_zero, tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun b hb ↦ by simp [hb]),
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simp
  have htsum_int : ∑' j : ℤ, repairedMCTransProb lam₁ lam₂ 0 j = 1 := by
    rw [hsumm_pos.tsum_of_nat_of_neg hsumm_neg, htsum_pos]
    linarith
  exact ⟨h01, h01_exp, hrow, htsum_int⟩

/-! ### 2. Erratum 2 (`_main.tex` line 299 — Lower Summation Index `j = 0` in `q^+_{i, 0}`) -/

private lemma pos_repairedMCTransProb_zero (i : ℕ) {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    0 < repairedMCTransProb lam₁ lam₂ i 0 := by
  rw [repairedMCTransProb_def]
  have hi0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
  have hnot1 : ¬ ((1 : ℤ) ≤ 0) := by omega
  have hnotneg : ¬ ((i : ℤ) ≤ -1) := by omega
  simp only [hi0, hnot1, hnotneg, false_and, and_false, ↓reduceIte, Int.natAbs_zero,
    true_and, le_refl]
  let r : ℝ := (lam₁ : ℝ) + lam₂
  have hr : 0 < r := add_pos (NNReal.coe_pos.mpr hlam₁) (NNReal.coe_pos.mpr hlam₂)
  let ψ : ℝ → ℝ := fun u ↦
    (r ^ (i + 1) / ((i ! : ℕ) : ℝ) * u ^ i * Real.exp (-(r * u))) *
      Real.exp (-((1 - u) * (lam₁ : ℝ)))
  have hcongr : Set.EqOn
      (fun u : ℝ ↦ gammaPDFReal (((i : ℤ).natAbs + 1 : ℕ) : ℝ) ((lam₁ + lam₂ : ℝ≥0) : ℝ) u *
        (poissonMeasure ((1 - u).toNNReal * lam₁)).real {0})
      ψ (Set.Icc (0 : ℝ) 1) := by
    intro u hu
    dsimp only
    simp only [Int.natAbs_natCast]
    rw [gammaPDFReal_nat_eq (by omega : 1 ≤ i + 1) hu.1,
      poissonMeasure_real_singleton_zero, NNReal.coe_mul,
      Real.coe_toNNReal (1 - u) (sub_nonneg.mpr hu.2)]
    simp [ψ, r, NNReal.coe_add]
  rw [intervalIntegral.integral_congr (by rwa [Set.uIcc_of_le zero_le_one])]
  have hfac : (0 : ℝ) < ((i ! : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
  have hlam1_pos : (0 : ℝ) < lam₁ := NNReal.coe_pos.mpr hlam₁
  refine intervalIntegral.integral_pos (f := ψ) zero_lt_one (by fun_prop)
    (fun u hu ↦ by have hu0 : 0 ≤ u := hu.1.le; dsimp [ψ]; positivity)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  dsimp [ψ]
  positivity

/-- Counterexample for `_main.tex` line 299: for every `i : ℕ` and `0 < lam₁`, `0 < lam₂`,
`q_{i, 0}` is strictly positive, so subtracting `q_{i, 0} + ∑_{l=0}^i f(λ_{1,2}, l)` from `1`
gives a value strictly smaller than `f^+(λ_{1,2}, i + 1) = 1 - ∑_{l=0}^i f(λ_{1,2}, l)`. -/
theorem erratum_line299_counterexample (i : ℕ) {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    0 < repairedMCTransProb lam₁ lam₂ i 0 ∧
    1 - (repairedMCTransProb lam₁ lam₂ i 0 +
      ∑ l ∈ Finset.range (i + 1), (poissonMeasure (lam₁ + lam₂)).real {l}) <
    1 - ∑ l ∈ Finset.range (i + 1), (poissonMeasure (lam₁ + lam₂)).real {l} := by
  have hpos := pos_repairedMCTransProb_zero i hlam₁ hlam₂
  exact ⟨hpos, by linarith⟩

/-- Explicit numerical witness for `_main.tex` line 299 at `i = 0`, `lam₁ = 1 / 2`,
`lam₂ = 1`. -/
theorem erratum_line299_witness :
    0 < repairedMCTransProb (1 / 2) 1 0 0 ∧
    1 - (repairedMCTransProb (1 / 2) 1 0 0 +
      ∑ l ∈ Finset.range 1, (poissonMeasure ((1 / 2 : ℝ≥0) + 1)).real {l}) <
    1 - ∑ l ∈ Finset.range 1, (poissonMeasure ((1 / 2 : ℝ≥0) + 1)).real {l} :=
  erratum_line299_counterexample 0 (by norm_num) (by norm_num)

/-- Sharp repair for `_main.tex` line 299: summing `q_{i, j}` over `j ≥ 1` (`l = i + 1 - j` in
`Finset.range (i + 1)`) gives `1 - ∑ l ∈ Finset.range (i + 1), f(λ_{1,2}, l) = f^+(λ_{1,2}, i + 1)`.
-/
theorem erratum_line299_repaired (i : ℕ) (lam₁ lam₂ : ℝ≥0) :
    1 - ∑ l ∈ Finset.range (i + 1), (poissonMeasure (lam₁ + lam₂)).real {l} =
      (poissonMeasure (lam₁ + lam₂)).real {l | i < l} ∧
    1 - ∑ j ∈ Finset.Icc (1 : ℤ) ((i : ℤ) + 1), repairedMCTransProb lam₁ lam₂ i j =
      (poissonMeasure (lam₁ + lam₂)).real {l | i < l} := by
  have htail : 1 - ∑ l ∈ Finset.range (i + 1), (poissonMeasure (lam₁ + lam₂)).real {l} =
      (poissonMeasure (lam₁ + lam₂)).real {l | i < l} := by
    rw [sum_range_poissonMeasure_real_singleton, poissonMeasure_tail_eq_regularizedGamma]
    ring
  have hsum_eq : ∑ j ∈ Finset.Icc (1 : ℤ) ((i : ℤ) + 1), repairedMCTransProb lam₁ lam₂ i j =
      ∑ l ∈ Finset.range (i + 1), (poissonMeasure (lam₁ + lam₂)).real {l} := by
    refine Finset.sum_bij (fun j _ ↦ ((i : ℤ) - j + 1).natAbs) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro l hl
      rw [Finset.mem_range] at hl
      refine ⟨(i : ℤ) + 1 - (l : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [repairedMCTransProb_def]
      have hi0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
      simp [hi0, hj.1, hj.2]
  exact ⟨htail, hsum_eq ▸ htail⟩

/-! ### 3. Erratum 3 (`_main.tex` line 309 — Sign Error `j` vs `-j` in `q^-_{0, j}`) -/

/-- Transition probability `q^-_{0, j}` for `j ≤ 0` as printed in `_main.tex` line 309,
evaluating the Poisson mass on `ℕ` (pushed forward to `ℤ`) at `j` rather than `-j`. -/
noncomputable def printedQMinusZero (g : ℝ → ℝ) (lam₁ : ℝ≥0) (j : ℤ) : ℝ :=
  ∫ u in (0 : ℝ)..1,
    g u * ((poissonMeasure (u.toNNReal * lam₁)).map (Nat.cast : ℕ → ℤ)).real {j}

/-- Definitional unfolding of `printedQMinusZero`. -/
theorem printedQMinusZero_def (g : ℝ → ℝ) (lam₁ : ℝ≥0) (j : ℤ) :
    printedQMinusZero g lam₁ j =
      ∫ u in (0 : ℝ)..1,
        g u * ((poissonMeasure (u.toNNReal * lam₁)).map (Nat.cast : ℕ → ℤ)).real {j} :=
  rfl

/-- Repaired transition probability `q^-_{0, j}` for `j ≤ 0`, evaluating the Poisson mass at
`-j` (`j.natAbs`). -/
noncomputable def repairedQMinusZero (g : ℝ → ℝ) (lam₁ : ℝ≥0) (j : ℤ) : ℝ :=
  ∫ u in (0 : ℝ)..1, g u * (poissonMeasure (u.toNNReal * lam₁)).real {j.natAbs}

/-- Definitional unfolding of `repairedQMinusZero`. -/
theorem repairedQMinusZero_def (g : ℝ → ℝ) (lam₁ : ℝ≥0) (j : ℤ) :
    repairedQMinusZero g lam₁ j =
      ∫ u in (0 : ℝ)..1, g u * (poissonMeasure (u.toNNReal * lam₁)).real {j.natAbs} :=
  rfl

/-- Counterexample for `_main.tex` line 309: for `j = -1 < 0`, the printed Poisson PMF on `ℕ`
pushed forward to `ℤ` vanishes identically at `-1`, whereas for `lam₁ = 1 / 2` and uniform
density `g ≡ 1` on `[0, 1]`, the true transition integral equals
`2 * (1 - (3 / 2) * Real.exp (-(1 / 2))) > 0`. -/
theorem erratum_line309_counterexample :
    printedQMinusZero (fun _ ↦ 1) (1 / 2) (-1) = 0 ∧
    repairedQMinusZero (fun _ ↦ 1) (1 / 2) (-1) =
      ∫ u in (0 : ℝ)..1, (poissonMeasure (u.toNNReal * (1 / 2 : ℝ≥0))).real {1} ∧
    ∫ u in (0 : ℝ)..1, (poissonMeasure (u.toNNReal * (1 / 2 : ℝ≥0))).real {1} =
      2 * (1 - (3 / 2) * Real.exp (-(1 / 2))) ∧
    0 < ∫ u in (0 : ℝ)..1, (poissonMeasure (u.toNNReal * (1 / 2 : ℝ≥0))).real {1} ∧
    printedQMinusZero (fun _ ↦ 1) (1 / 2) (-1) ≠
      repairedQMinusZero (fun _ ↦ 1) (1 / 2) (-1) := by
  have hprint : printedQMinusZero (fun _ ↦ 1) (1 / 2) (-1) = 0 := by
    rw [printedQMinusZero_def]
    have hpre : (Nat.cast : ℕ → ℤ) ⁻¹' {(-1 : ℤ)} = ∅ := by
      ext k
      simp
    have hzero : ∀ u : ℝ,
        ((poissonMeasure (u.toNNReal * (2⁻¹ : ℝ≥0))).map
          (Nat.cast : ℕ → ℤ)).real {(-1 : ℤ)} = 0 := by
      intro u
      rw [measureReal_def, Measure.map_apply measurable_from_top (measurableSet_singleton (-1)),
        hpre, measure_empty, ENNReal.toReal_zero]
    simp_rw [one_div, hzero, mul_zero, intervalIntegral.integral_zero]
  have hrep_eq : repairedQMinusZero (fun _ ↦ 1) (1 / 2) (-1) =
      ∫ u in (0 : ℝ)..1, (poissonMeasure (u.toNNReal * (1 / 2 : ℝ≥0))).real {1} := by
    rw [repairedQMinusZero_def]
    simp
  have hint_val :
      ∫ u in (0 : ℝ)..1, (poissonMeasure (u.toNNReal * (1 / 2 : ℝ≥0))).real {1} =
        2 * (1 - (3 / 2) * Real.exp (-(1 / 2))) := by
    have hcongr : Set.EqOn
        (fun u : ℝ ↦ (poissonMeasure (u.toNNReal * (1 / 2 : ℝ≥0))).real {1})
        (fun u : ℝ ↦ (u / 2) * Real.exp (-(u / 2)))
        (Set.uIcc (0 : ℝ) 1) := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      dsimp only
      rw [poissonMeasure_real_singleton]
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, NNReal.coe_mul,
        NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.coe_toNNReal u hu.1]
      ring_nf
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ ((-1 : ℝ) * x + (-2 : ℝ)) * Real.exp ((-1 / 2 : ℝ) * x))
          ((u / 2) * Real.exp (-(u / 2))) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) * x + (-2 : ℝ)) (-1) u := by
        simpa using ((hasDerivAt_id u).const_mul (-1 : ℝ)).add_const (-2 : ℝ)
      have hlin : HasDerivAt (fun x : ℝ ↦ (-1 / 2 : ℝ) * x) (-1 / 2) u := by
        simpa using (hasDerivAt_id u).const_mul (-1 / 2 : ℝ)
      convert h1.mul hlin.exp using 1
      ring_nf
    have hint : IntervalIntegrable (fun u : ℝ ↦ (u / 2) * Real.exp (-(u / 2))) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
    ring
  have hpos : 0 < ∫ u in (0 : ℝ)..1, (poissonMeasure (u.toNNReal * (1 / 2 : ℝ≥0))).real {1} := by
    rw [hint_val]
    have hexp : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
      have h := Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)
      linarith
    have hexp_inv : Real.exp (-(1 / 2)) < 2 / 3 := by
      rw [Real.exp_neg]
      have h1 : (Real.exp (1 / 2))⁻¹ < (3 / 2 : ℝ)⁻¹ :=
        inv_strictAnti₀ (by norm_num) hexp
      linarith
    linarith
  have hne : printedQMinusZero (fun _ ↦ 1) (1 / 2) (-1) ≠
      repairedQMinusZero (fun _ ↦ 1) (1 / 2) (-1) := by
    rw [hprint, hrep_eq]
    exact hpos.ne
  exact ⟨hprint, hrep_eq, hint_val, hpos, hne⟩

/-- Sharp repair for `_main.tex` line 309: using `-j` (`j.natAbs` for `j ≤ 0`) makes
`q^-_{0, j} = ∫ u in (0 : ℝ)..1, g u * (poissonMeasure (u.toNNReal * lam₁)).real {j.natAbs}`
non-negative for every `j ≤ 0` and gives total row probability `∑' k : ℕ, q^-_{0, -k} = 1`
whenever `g` is a probability density on `[0, 1]`. -/
theorem erratum_line309_repaired {g : ℝ → ℝ} (hg_int : IntegrableOn g (Set.Icc 0 1))
    (hg_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g u)
    (hg_one : ∫ u in (0 : ℝ)..1, g u = 1) (lam₁ : ℝ≥0) :
    (∀ j : ℤ, j ≤ 0 →
      repairedQMinusZero g lam₁ j =
        ∫ u in (0 : ℝ)..1, g u * (poissonMeasure (u.toNNReal * lam₁)).real {j.natAbs} ∧
      0 ≤ repairedQMinusZero g lam₁ j) ∧
    ∑' k : ℕ, repairedQMinusZero g lam₁ (-(k : ℤ)) = 1 := by
  have hnonneg : ∀ j : ℤ, j ≤ 0 →
      repairedQMinusZero g lam₁ j =
        ∫ u in (0 : ℝ)..1, g u * (poissonMeasure (u.toNNReal * lam₁)).real {j.natAbs} ∧
      0 ≤ repairedQMinusZero g lam₁ j := by
    intro j _
    refine ⟨repairedQMinusZero_def g lam₁ j, ?_⟩
    rw [repairedQMinusZero_def]
    refine intervalIntegral.integral_nonneg zero_le_one fun u hu ↦ ?_
    exact mul_nonneg (hg_nonneg u hu) measureReal_nonneg
  have hrow : ∑' k : ℕ, repairedQMinusZero g lam₁ (-(k : ℤ)) = 1 := by
    have heq : (fun k : ℕ ↦ repairedQMinusZero g lam₁ (-(k : ℤ))) =
        fun k : ℕ ↦ ∫ u in (0 : ℝ)..1, g u * (poissonMeasure (u.toNNReal * lam₁)).real {k} := by
      ext k
      rw [repairedQMinusZero_def, Int.natAbs_neg, Int.natAbs_natCast]
    rw [heq]
    have hsum := hasSum_integral_mul_poisson_singleton
      (rate := fun u : ℝ ↦ u.toNNReal * lam₁)
      (hg_int.mono_set Set.Ioc_subset_Icc_self)
      (fun u hu ↦ hg_nonneg u (Set.Ioc_subset_Icc_self hu))
      (measurable_id.real_toNNReal.mul measurable_const)
    rw [hg_one] at hsum
    exact hsum.tsum_eq
  exact ⟨hnonneg, hrow⟩

/-! ### 4. Erratum 4 (`_main.tex` line 471 — Off-by-One Threshold Index `β_K` in Section 3) -/

/-- Counterexample for `_main.tex` line 471: for `K = 3`, `lam = ![1, 1, 1]`, and valid
thresholds `β = ![3 / 2, 5 / 2]` of length `K - 1 = 2`, the initial ratio `α = 11 / 4` satisfies
`α > β_{K - 1}` (`5 / 2 < 11 / 4`) and lies outside `{α < β_1}` and `[β_1, β_2]`, while
`α < ∑_{i=1}^3 λ_i = 3` (so any hypothetical 3rd threshold `β_3 > 3` would fail `α > β_3`). -/
theorem erratum_line471_counterexample :
    let lam : Fin 3 → ℝ := ![1, 1, 1]
    let β : Fin (3 - 1) → ℝ := ![3 / 2, 5 / 2]
    let α : ℝ := 11 / 4
    (∀ i : Fin 3, 0 < lam i) ∧
    IsValidMultiClassThresholds 3 lam β ∧
    α ∈ Set.Ioi (0 : ℝ) ∧
    ¬ (α < β ⟨0, by decide⟩) ∧
    ¬ (∃ k : Fin (3 - 2),
      α ∈ Set.Icc (β ⟨k.1, by omega⟩) (β ⟨k.1 + 1, by omega⟩)) ∧
    β ⟨3 - 2, by decide⟩ < α ∧
    ∀ β₃ : ℝ, (∑ i : Fin 3, lam i) < β₃ → ¬ (β₃ < α) := by
  intro lam β α
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [lam], fun j ↦ ?_, by norm_num [α],
    by norm_num [α, β], ?_, by norm_num [α, β], fun β₃ hβ₃ ↦ ?_⟩
  · fin_cases j
    · simp only [Fin.isValue, Fin.zero_eta, zero_add]
      norm_num [Fin.sum_univ_three, lam, β]
    · simp only [Fin.isValue, Fin.mk_one]
      norm_num [Fin.sum_univ_three, lam, β]
  · rintro ⟨k, hk⟩
    fin_cases k
    simp only [Fin.isValue, Fin.zero_eta, zero_add, Set.mem_Icc] at hk
    norm_num [α, β] at hk
  · have hsum : (∑ i : Fin 3, lam i) = 3 := by
      norm_num [Fin.sum_univ_three, lam]
    dsimp only [α] at *
    linarith

private lemma strictMono_validThresholds {K : ℕ} {lam : Fin K → ℝ}
    {β : Fin (K - 1) → ℝ} (hβ : IsValidMultiClassThresholds K lam β) :
    StrictMono β := by
  have hsucc : ∀ k : ℕ, (hk : k + 1 < K - 1) → β ⟨k, by omega⟩ < β ⟨k + 1, hk⟩ := fun k hk ↦
    (hβ ⟨k, by omega⟩).2.trans (hβ ⟨k + 1, hk⟩).1
  intro a b hab
  have hgen : ∀ d : ℕ, ∀ (x : Fin (K - 1)) (hx : x.1 + d < K - 1),
      β x ≤ β ⟨x.1 + d, hx⟩ := by
    intro d
    induction d with
    | zero => intro x hx; simp
    | succ d ih =>
      intro x hx
      exact (ih x (by omega)).trans (hsucc (x.1 + d) hx).le
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
  have ha' : a.1 + (d + 1) < K - 1 := by omega
  have hb_eq : b = ⟨a.1 + (d + 1), ha'⟩ := Fin.ext (by omega)
  rw [hb_eq]
  exact (hgen d a (by omega)).trans_lt (hsucc (a.1 + d) ha')

/-- Sharp repair for `_main.tex` line 471: for any `K > 2`, positive arrival rates `lam`, and
valid thresholds `β : Fin (K - 1) → ℝ`, the three regimes `{0 < α < β_1}`,
`{∃ k, α ∈ [β_k, β_{k+1}]}`, and `{β_{K - 1} < α}` form a pairwise disjoint partition of
`Set.Ioi (0 : ℝ)`, and any regime-wise bound over the `2 * (K - 1)` constants `ζL, ζR`
is bounded by `Finset.univ.sup' _ (fun j ↦ p₁ * max (ζL j) (ζR j))`. -/
theorem erratum_line471_repaired {K : ℕ} (hK : 2 < K) {lam : Fin K → ℝ}
    (hlam : ∀ i : Fin K, 0 < lam i) {β : Fin (K - 1) → ℝ}
    (hβ : IsValidMultiClassThresholds K lam β) :
    let lowRegime : Set ℝ := {α | 0 < α ∧ α < β ⟨0, by omega⟩}
    let midRegime : Set ℝ :=
      {α | ∃ k : Fin (K - 2), α ∈ Set.Icc (β ⟨k.1, by omega⟩) (β ⟨k.1 + 1, by omega⟩)}
    let highRegime : Set ℝ := {α | β ⟨K - 2, by omega⟩ < α}
    lowRegime ∪ midRegime ∪ highRegime = Set.Ioi (0 : ℝ) ∧
    Disjoint lowRegime midRegime ∧
    Disjoint lowRegime highRegime ∧
    Disjoint midRegime highRegime ∧
    (∀ α ∈ Set.Ioi (0 : ℝ),
      α < β ⟨0, by omega⟩ ∨
      (∃ k : Fin (K - 2), α ∈ Set.Icc (β ⟨k.1, by omega⟩) (β ⟨k.1 + 1, by omega⟩)) ∨
      β ⟨K - 2, by omega⟩ < α) ∧
    (∀ (p₁ : ℝ) (ζL ζR : Fin (K - 1) → ℝ), 0 ≤ p₁ →
      let M := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j ↦ p₁ * max (ζL j) (ζR j))
      p₁ * ζL ⟨0, by omega⟩ ≤ M ∧
      (∀ k : Fin (K - 2),
        p₁ * ζR ⟨k.1, by omega⟩ ≤ M ∧ p₁ * ζL ⟨k.1 + 1, by omega⟩ ≤ M) ∧
      p₁ * ζR ⟨K - 2, by omega⟩ ≤ M) := by
  intro lowRegime midRegime highRegime
  have hmono : StrictMono β := strictMono_validThresholds hβ
  have hβ0_pos : 0 < β ⟨0, by omega⟩ := by
    have h0 := (hβ ⟨0, by omega⟩).1
    have hsum_pos : 0 < ∑ i : Fin K, if (i : ℕ) ≤ 0 then lam i else 0 := by
      have h0_le : lam ⟨0, by omega⟩ ≤ ∑ i : Fin K, if (i : ℕ) ≤ 0 then lam i else 0 := by
        have hmem : (⟨0, by omega⟩ : Fin K) ∈ Finset.univ := Finset.mem_univ _
        have hsingle := Finset.single_le_sum
          (f := fun i : Fin K ↦ if (i : ℕ) ≤ 0 then lam i else 0)
          (fun i _ ↦ by split_ifs <;> linarith [hlam i]) hmem
        simpa using hsingle
      exact (hlam ⟨0, by omega⟩).trans_le h0_le
    exact hsum_pos.trans h0
  have htrich : ∀ α ∈ Set.Ioi (0 : ℝ),
      α < β ⟨0, by omega⟩ ∨
      (∃ k : Fin (K - 2), α ∈ Set.Icc (β ⟨k.1, by omega⟩) (β ⟨k.1 + 1, by omega⟩)) ∨
      β ⟨K - 2, by omega⟩ < α := by
    intro α _
    by_cases hlow : α < β ⟨0, by omega⟩
    · exact Or.inl hlow
    · by_cases hhigh : β ⟨K - 2, by omega⟩ < α
      · exact Or.inr (Or.inr hhigh)
      · refine Or.inr (Or.inl ?_)
        push Not at hlow hhigh
        have hex : ∃ m : ℕ, ∃ hm : m < K - 1, α ≤ β ⟨m, hm⟩ := ⟨K - 2, by omega, hhigh⟩
        let m : ℕ := Nat.find hex
        have hm_spec : ∃ hm : m < K - 1, α ≤ β ⟨m, hm⟩ := Nat.find_spec hex
        rcases hm_spec with ⟨hm_lt, hm_le⟩
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · have hle0 : α ≤ β ⟨0, by omega⟩ := by
            convert hm_le using 2
            exact Fin.ext hm0.symm
          have hle1 : β ⟨0, by omega⟩ ≤ β ⟨1, by omega⟩ :=
            (hmono (Fin.mk_lt_mk.mpr (by omega))).le
          exact ⟨⟨0, by omega⟩, hlow, hle0.trans hle1⟩
        · refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
          · have hnot : ¬ ∃ hn : m - 1 < K - 1, α ≤ β ⟨m - 1, hn⟩ :=
              Nat.find_min hex (by omega : m - 1 < m)
            push Not at hnot
            exact (hnot (by omega)).le
          · have hm_eq :
                (⟨(⟨m - 1, by omega⟩ : Fin (K - 2)).1 + 1, by omega⟩ : Fin (K - 1)) =
                  ⟨m, hm_lt⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hm_eq]
            exact hm_le
  have hunion : lowRegime ∪ midRegime ∪ highRegime = Set.Ioi (0 : ℝ) := by
    ext α
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ioi, lowRegime, midRegime, highRegime]
    constructor
    · rintro ((⟨h0, _⟩ | ⟨k, hk1, _⟩) | hk)
      · exact h0
      · exact (hβ0_pos.trans_le (hmono.monotone (by simp : (⟨0, by omega⟩ : Fin (K - 1)) ≤
          ⟨k.1, by omega⟩))).trans_le hk1
      · exact (hβ0_pos.trans_le (hmono.monotone (by simp : (⟨0, by omega⟩ : Fin (K - 1)) ≤
          ⟨K - 2, by omega⟩))).trans hk
    · intro hα
      rcases htrich α hα with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨hα, h1⟩)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
  have hdisj12 : Disjoint lowRegime midRegime := by
    rw [Set.disjoint_left]
    rintro α ⟨_, h1⟩ ⟨k, h2, _⟩
    have hle : β ⟨0, by omega⟩ ≤ β ⟨k.1, by omega⟩ :=
      hmono.monotone (by simp)
    exact absurd (h1.trans_le (hle.trans h2)) (lt_irrefl α)
  have hdisj13 : Disjoint lowRegime highRegime := by
    rw [Set.disjoint_left]
    rintro α ⟨_, h1⟩ h2
    change β ⟨K - 2, by omega⟩ < α at h2
    have hle : β ⟨0, by omega⟩ ≤ β ⟨K - 2, by omega⟩ :=
      hmono.monotone (by simp)
    exact absurd (h1.trans (hle.trans_lt h2)) (lt_irrefl α)
  have hdisj23 : Disjoint midRegime highRegime := by
    rw [Set.disjoint_left]
    rintro α ⟨k, _, h1⟩ h2
    change β ⟨K - 2, by omega⟩ < α at h2
    have hle : β ⟨k.1 + 1, by omega⟩ ≤ β ⟨K - 2, by omega⟩ :=
      hmono.monotone (Fin.mk_le_mk.mpr (by omega))
    exact absurd (lt_of_le_of_lt h1 (hle.trans_lt h2)) (lt_irrefl α)
  refine ⟨hunion, hdisj12, hdisj13, hdisj23, htrich, fun p₁ ζL ζR hp₁ ↦ ?_⟩
  dsimp only
  set M := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun j ↦ p₁ * max (ζL j) (ζR j))
  have hle_left (j : Fin (K - 1)) : p₁ * ζL j ≤ M :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hp₁).trans
      (Finset.le_sup' (fun x : Fin (K - 1) ↦ p₁ * max (ζL x) (ζR x)) (Finset.mem_univ j))
  have hle_right (j : Fin (K - 1)) : p₁ * ζR j ≤ M :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hp₁).trans
      (Finset.le_sup' (fun x : Fin (K - 1) ↦ p₁ * max (ζL x) (ζR x)) (Finset.mem_univ j))
  exact ⟨hle_left ⟨0, by omega⟩,
    fun k ↦ ⟨hle_right ⟨k.1, by omega⟩, hle_left ⟨k.1 + 1, by omega⟩⟩,
    hle_right ⟨K - 2, by omega⟩⟩

/-! ### 5. Erratum 5 (`_main.tex` line 845 — Continuous Crossing vs Integer-Grid Check) -/

/-- Pathwise counterexample for `_main.tex` line 845: for `μ₁ = Measure.dirac (2 / 5 : ℝ≥0)`,
`μ₂ = 0`, `n = 2`, and `λ_{1, 2} = 1 / 2 + 1 / 4 = 3 / 4 < 1`, `IsSimpleDisjointConfig μ₁ μ₂`
holds and the continuous crossing condition holds at `t = 3 / 2 ∈ [0, 2]`, while the integer-grid
condition fails at every `k ∈ Finset.range 2`. -/
theorem erratum_line845_path_counterexample :
    let μ₁ : Measure ℝ≥0 := Measure.dirac (2 / 5 : ℝ≥0)
    let μ₂ : Measure ℝ≥0 := 0
    IsSimpleDisjointConfig μ₁ μ₂ ∧
    (∃ t ∈ Set.Icc (0 : ℝ) (2 : ℕ),
      (2 : ℝ) - ((arrivalCount μ₁ (2 - t.toNNReal) : ℝ) +
        (arrivalCount μ₂ (2 - t.toNNReal) : ℝ)) < (3 / 4 : ℝ) * t) ∧
    (∀ k ∈ Finset.range 2,
      (3 / 4 : ℝ) * (k : ℝ) < (2 : ℝ) - ((arrivalCount μ₁ (2 - k) : ℝ) +
        (arrivalCount μ₂ (2 - k) : ℝ))) ∧
    ¬ (∃ k ∈ Finset.range 2,
      (2 : ℝ) - ((arrivalCount μ₁ (2 - k) : ℝ) +
        (arrivalCount μ₂ (2 - k) : ℝ)) ≤ (3 / 4 : ℝ) * (k : ℝ)) := by
  intro μ₁ μ₂
  have hint₁ : μ₁.IsIntegerValued := by
    rw [Measure.isIntegerValued_def]
    intro A _ _
    by_cases hmem : (2 / 5 : ℝ≥0) ∈ A
    · exact ⟨1, by simp [μ₁, hmem]⟩
    · exact ⟨0, by simp [μ₁, hmem]⟩
  have hint₂ : μ₂.IsIntegerValued := by
    rw [Measure.isIntegerValued_def]
    intro A _ _
    exact ⟨0, by simp [μ₂]⟩
  have hcfg : IsSimpleDisjointConfig μ₁ μ₂ := by
    rw [isSimpleDisjointConfig_iff]
    refine ⟨inferInstance, inferInstance, hint₁, hint₂, ?_, by simp [μ₂],
      fun x ↦ ?_, by simp [μ₂], fun x ↦ Or.inr (by simp [μ₂])⟩
    · simp [μ₁]
    · by_cases hx : x = 2 / 5
      · subst hx; simp [μ₁]
      · simp [μ₁, hx]
  have hcnt_dirac (u : ℝ≥0) (hu : (2 / 5 : ℝ≥0) ≤ u) : arrivalCount μ₁ u = 1 := by
    rw [arrivalCount_def]
    have hmem : (2 / 5 : ℝ≥0) ∈ Set.Ioc 0 u := ⟨by norm_num, hu⟩
    simp [μ₁, hmem]
  have hcnt_zero (u : ℝ≥0) : arrivalCount μ₂ u = 0 := by
    rw [arrivalCount_def]
    simp [μ₂]
  have hcont : ∃ t ∈ Set.Icc (0 : ℝ) (2 : ℕ),
      (2 : ℝ) - ((arrivalCount μ₁ (2 - t.toNNReal) : ℝ) +
        (arrivalCount μ₂ (2 - t.toNNReal) : ℝ)) < (3 / 4 : ℝ) * t := by
    refine ⟨3 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hsub : (2 : ℝ≥0) - (3 / 2 : ℝ).toNNReal = 1 / 2 := by
      apply NNReal.coe_injective
      norm_num
    rw [hsub, hcnt_dirac (1 / 2) (by rw [← NNReal.coe_le_coe]; norm_num), hcnt_zero]
    norm_num
  have hgrid : ∀ k ∈ Finset.range 2,
      (3 / 4 : ℝ) * (k : ℝ) < (2 : ℝ) - ((arrivalCount μ₁ (2 - k) : ℝ) +
        (arrivalCount μ₂ (2 - k) : ℝ)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    interval_cases k
    · have hsub : (2 : ℝ≥0) - ((0 : ℕ) : ℝ≥0) = 2 := by simp
      rw [hsub, hcnt_dirac 2 (by rw [← NNReal.coe_le_coe]; norm_num), hcnt_zero]
      norm_num
    · have hsub : (2 : ℝ≥0) - ((1 : ℕ) : ℝ≥0) = 1 := by
        apply NNReal.coe_injective
        norm_num
      rw [hsub, hcnt_dirac 1 (by rw [← NNReal.coe_le_coe]; norm_num), hcnt_zero]
      norm_num
  have hnot_grid : ¬ (∃ k ∈ Finset.range 2,
      (2 : ℝ) - ((arrivalCount μ₁ (2 - k) : ℝ) +
        (arrivalCount μ₂ (2 - k) : ℝ)) ≤ (3 / 4 : ℝ) * (k : ℝ)) := by
    rintro ⟨k, hk, hle⟩
    exact (hgrid k hk).not_ge hle
  exact ⟨hcfg, hcont, hgrid, hnot_grid⟩

private lemma ae_exists_Ioc_two_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} {r : ℝ≥0}
    (hM : IsPoissonRandomMeasure P M ((r : ℝ≥0∞) • nnvolume)) :
    ∀ᵐ ω ∂P, ∃ m : ℕ, M ω (Set.Ioc (2 - 1 / ((m : ℝ≥0) + 1)) 2) = 0 := by
  let : IsLocallyFiniteMeasure ((r : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have h2_zero : ∀ᵐ ω ∂P, M ω {2} = 0 := by
    have hlaw := hM.hasLaw (measurableSet_singleton (2 : ℝ≥0)) (by simp)
    have hz : (((r : ℝ≥0∞) • nnvolume) {2}).toNNReal = 0 := by simp
    rw [hz, poissonMeasure_zero, Measure.map_dirac] at hlaw
    simp only [Nat.cast_zero] at hlaw
    exact HasLaw.ae_eq_of_dirac hlaw
  filter_upwards [hM.ae_isLocallyFiniteMeasure, hM.ae_isIntegerValued, h2_zero] with
    ω hlf hint h2
  change IsLocallyFiniteMeasure (M ω) at hlf
  let : IsLocallyFiniteMeasure (M ω) := hlf
  let S : ℕ → Set ℝ≥0 := fun m ↦ Set.Ioc (2 - 1 / ((m : ℝ≥0) + 1)) 2
  have hS_meas (m : ℕ) : MeasurableSet (S m) := measurableSet_Ioc
  have hS_anti : Antitone S := by
    intro a b hab
    refine Set.Ioc_subset_Ioc_left ?_
    exact tsub_le_tsub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) 2
  have hS_fin : M ω (S 0) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top).ne
  have hS_inter : (⋂ m : ℕ, S m) = {2} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_singleton_iff, S]
    constructor
    · intro hx
      refine le_antisymm (hx 0).2 ?_
      by_contra! hx2
      have hpos : (0 : ℝ) < 2 - (x : ℝ) := sub_pos.mpr hx2
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      have hxm := (hx m).1
      rw [← NNReal.coe_lt_coe] at hxm
      have hle1 : (1 : ℝ≥0) / ((m : ℝ≥0) + 1) ≤ 2 := by
        rw [← NNReal.coe_le_coe]
        push_cast
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        rw [div_le_iff₀ (by positivity)]
        linarith
      rw [NNReal.coe_sub hle1] at hxm
      push_cast at hxm
      linarith
    · rintro rfl m
      have hle1 : (1 : ℝ≥0) / ((m : ℝ≥0) + 1) ≤ 2 := by
        rw [← NNReal.coe_le_coe]
        push_cast
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hsub_lt : (2 : ℝ≥0) - 1 / ((m : ℝ≥0) + 1) < 2 := by
        rw [← NNReal.coe_lt_coe, NNReal.coe_sub hle1]
        push_cast
        exact sub_lt_self 2 (by positivity)
      exact ⟨hsub_lt, le_rfl⟩
  have htend : Tendsto (fun m : ℕ ↦ M ω (S m)) atTop (𝓝 (M ω {2})) := by
    rw [← hS_inter]
    exact tendsto_measure_iInter_atTop (fun m ↦ (hS_meas m).nullMeasurableSet) hS_anti ⟨0, hS_fin⟩
  rw [h2] at htend
  obtain ⟨m, hm⟩ := (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))).exists
  have hfin_m : M ω (S m) < ∞ :=
    lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top
  obtain ⟨c, hc⟩ := hint.exists_eq_natCast (hS_meas m) hfin_m
  rw [hc] at hm
  have hc0 : c = 0 := by
    have : c < 1 := by exact_mod_cast hm
    omega
  refine ⟨m, ?_⟩
  simpa [S, hc0] using hc

private lemma gridEvent_imp_contEvent_of_good {μ₁ μ₂ : Measure ℝ≥0}
    (hm₁ : ∃ m : ℕ, μ₁ (Set.Ioc (2 - 1 / ((m : ℝ≥0) + 1)) 2) = 0)
    (hm₂ : ∃ m : ℕ, μ₂ (Set.Ioc (2 - 1 / ((m : ℝ≥0) + 1)) 2) = 0) :
    (∃ k ∈ Finset.range 2,
      (2 : ℝ) - ((arrivalCount μ₁ (2 - k) : ℝ) +
        (arrivalCount μ₂ (2 - k) : ℝ)) ≤ (3 / 4 : ℝ) * (k : ℝ)) →
    ∃ t ∈ Set.Icc (0 : ℝ) (2 : ℕ),
      (2 : ℝ) - ((arrivalCount μ₁ (2 - t.toNNReal) : ℝ) +
        (arrivalCount μ₂ (2 - t.toNNReal) : ℝ)) < (3 / 4 : ℝ) * t := by
  rintro ⟨k, hk, hle⟩
  rw [Finset.mem_range] at hk
  interval_cases k
  · have hsub0 : (2 : ℝ≥0) - ((0 : ℕ) : ℝ≥0) = 2 := by simp
    rw [hsub0, Nat.cast_zero, mul_zero] at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
      simpa [hsub0] using hlt
    · rcases hm₁ with ⟨m₁, hm₁⟩
      rcases hm₂ with ⟨m₂, hm₂⟩
      let m := max m₁ m₂
      have hsub_le1 : (1 : ℝ≥0) / ((m : ℝ≥0) + 1) ≤ 1 / ((m₁ : ℝ≥0) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_left m₁ m₂)
      have hsub_le2 : (1 : ℝ≥0) / ((m : ℝ≥0) + 1) ≤ 1 / ((m₂ : ℝ≥0) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_right m₁ m₂)
      have hm1' : μ₁ (Set.Ioc (2 - 1 / ((m : ℝ≥0) + 1)) 2) = 0 :=
        measure_mono_null (Set.Ioc_subset_Ioc_left (tsub_le_tsub_left hsub_le1 2)) hm₁
      have hm2' : μ₂ (Set.Ioc (2 - 1 / ((m : ℝ≥0) + 1)) 2) = 0 :=
        measure_mono_null (Set.Ioc_subset_Ioc_left (tsub_le_tsub_left hsub_le2 2)) hm₂
      let t : ℝ := 1 / ((m : ℝ) + 1)
      have ht_pos : 0 < t := by positivity
      have ht_le1 : t ≤ 1 := div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
        (by positivity)
      have ht_nn : t.toNNReal = 1 / ((m : ℝ≥0) + 1) := by
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal t ht_pos.le]
        push_cast
        rfl
      have h2_le : (2 : ℝ≥0) - 1 / ((m : ℝ≥0) + 1) ≤ 2 := tsub_le_self
      have hunion_eq (μ : Measure ℝ≥0)
          (hm0 : μ (Set.Ioc (2 - 1 / ((m : ℝ≥0) + 1)) 2) = 0) :
          arrivalCount μ (2 - t.toNNReal) = arrivalCount μ 2 := by
        rw [arrivalCount_def, arrivalCount_def, ht_nn]
        have hsplit : Set.Ioc (0 : ℝ≥0) 2 =
            Set.Ioc 0 (2 - 1 / ((m : ℝ≥0) + 1)) ∪ Set.Ioc (2 - 1 / ((m : ℝ≥0) + 1)) 2 := by
          refine (Set.Ioc_union_Ioc_eq_Ioc bot_le h2_le).symm
        rw [hsplit, measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
          hm0, add_zero]
      refine ⟨t, ⟨ht_pos.le, ht_le1.trans (by norm_num)⟩, ?_⟩
      rw [hunion_eq μ₁ hm1', hunion_eq μ₂ hm2', heq]
      positivity
  · have hsub1 : (2 : ℝ≥0) - ((1 : ℕ) : ℝ≥0) = 1 := by
      apply NNReal.coe_injective
      norm_num
    rw [hsub1, Nat.cast_one, mul_one] at hle
    have hnat_ge : 2 ≤ arrivalCount μ₁ 1 + arrivalCount μ₂ 1 := by
      by_contra! hlt
      have hle1 : (arrivalCount μ₁ 1 : ℝ) + (arrivalCount μ₂ 1 : ℝ) ≤ 1 := by
        exact_mod_cast (by omega : arrivalCount μ₁ 1 + arrivalCount μ₂ 1 ≤ 1)
      linarith
    have hle0 : (2 : ℝ) - ((arrivalCount μ₁ 1 : ℝ) + (arrivalCount μ₂ 1 : ℝ)) ≤ 0 := by
      have : (2 : ℝ) ≤ (arrivalCount μ₁ 1 : ℝ) + (arrivalCount μ₂ 1 : ℝ) := by
        exact_mod_cast hnat_ge
      linarith
    refine ⟨1, ⟨zero_le_one, by norm_num⟩, ?_⟩
    have h1_nn : (2 : ℝ≥0) - (1 : ℝ).toNNReal = 1 := by
      apply NNReal.coe_injective
      norm_num
    rw [h1_nn]
    linarith

private lemma probReal_witnessEvent_line845 :
    (canonicalTwoClassMeasure (1 / 2 : ℝ≥0) (1 / 4 : ℝ≥0)).real
      {ω | arrivalCount ω.1 (1 / 2) = 1 ∧ arrivalCount ω.1 2 = 1 ∧ arrivalCount ω.2 2 = 0} =
      (1 / 4 : ℝ) * Real.exp (-(3 / 2)) := by
  let P := canonicalTwoClassMeasure (1 / 2 : ℝ≥0) (1 / 4 : ℝ≥0)
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass (1 / 2 : ℝ≥0) (1 / 4 : ℝ≥0)
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass (1 / 2 : ℝ≥0) (1 / 4 : ℝ≥0)
  have hind := indepFun_canonicalTwoClass (1 / 2 : ℝ≥0) (1 / 4 : ℝ≥0)
  let : IsLocallyFiniteMeasure (((1 / 2 : ℝ≥0) : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  let Y₁ : Measure ℝ≥0 × Measure ℝ≥0 → ℕ := fun ω ↦ ⌊(ω.1 (Set.Ioc 0 (1 / 2))).toNNReal⌋₊
  let Y₂ : Measure ℝ≥0 × Measure ℝ≥0 → ℕ := fun ω ↦ ⌊(ω.1 (Set.Ioc (1 / 2) 2)).toNNReal⌋₊
  let Y₃ : Measure ℝ≥0 × Measure ℝ≥0 → ℕ := fun ω ↦ arrivalCount ω.2 2
  have hae_ev :
      {ω : Measure ℝ≥0 × Measure ℝ≥0 |
        arrivalCount ω.1 (1 / 2) = 1 ∧ arrivalCount ω.1 2 = 1 ∧ arrivalCount ω.2 2 = 0} =ᵐ[P]
      {ω : Measure ℝ≥0 × Measure ℝ≥0 | Y₁ ω = 1 ∧ Y₂ ω = 0 ∧ Y₃ ω = 0} := by
    filter_upwards [hM₁.ae_isLocallyFiniteMeasure, hM₁.ae_isIntegerValued] with ω hlf hint
    change IsLocallyFiniteMeasure ω.1 at hlf
    let : IsLocallyFiniteMeasure ω.1 := hlf
    have hsplit : Set.Ioc (0 : ℝ≥0) 2 = Set.Ioc 0 (1 / 2) ∪ Set.Ioc (1 / 2) 2 :=
      (Set.Ioc_union_Ioc_eq_Ioc bot_le (by rw [← NNReal.coe_le_coe]; norm_num)).symm
    have hfin1 : ω.1 (Set.Ioc (0 : ℝ≥0) (1 / 2)) < ∞ :=
      lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top
    have hfin2 : ω.1 (Set.Ioc (1 / 2 : ℝ≥0) 2) < ∞ :=
      lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top
    obtain ⟨c₁, hc₁⟩ := hint.exists_eq_natCast measurableSet_Ioc hfin1
    obtain ⟨c₂, hc₂⟩ := hint.exists_eq_natCast measurableSet_Ioc hfin2
    change ω.1 (Set.Ioc (0 : ℝ≥0) (1 / 2)) = (c₁ : ℝ≥0∞) at hc₁
    change ω.1 (Set.Ioc (1 / 2 : ℝ≥0) 2) = (c₂ : ℝ≥0∞) at hc₂
    have hsum : ω.1 (Set.Ioc (0 : ℝ≥0) 2) = ((c₁ + c₂ : ℕ) : ℝ≥0∞) := by
      rw [hsplit, measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        hc₁, hc₂, Nat.cast_add]
    have h1 : arrivalCount ω.1 (1 / 2) = c₁ := by
      rw [arrivalCount_def, hc₁]
      simp only [ENNReal.toNNReal_natCast, Nat.floor_natCast]
    have h2 : arrivalCount ω.1 2 = c₁ + c₂ := by
      rw [arrivalCount_def, hsum]
      simp only [ENNReal.toNNReal_natCast, Nat.floor_natCast]
    have h3 : Y₁ ω = c₁ := by
      change ⌊(ω.1 (Set.Ioc 0 (1 / 2))).toNNReal⌋₊ = c₁
      rw [hc₁]
      simp only [ENNReal.toNNReal_natCast, Nat.floor_natCast]
    have h4 : Y₂ ω = c₂ := by
      change ⌊(ω.1 (Set.Ioc (1 / 2) 2)).toNNReal⌋₊ = c₂
      rw [hc₂]
      simp only [ENNReal.toNNReal_natCast, Nat.floor_natCast]
    have h5 : Y₃ ω = arrivalCount ω.2 2 := rfl
    rw [h1, h2, h3, h4, h5]
    omega
  have hf1 : Measurable (fun ν : Measure ℝ≥0 ↦ ⌊(ν (Set.Ioc 0 (1 / 2))).toNNReal⌋₊) :=
    ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal).nat_floor
  have hf2 : Measurable (fun ν : Measure ℝ≥0 ↦ ⌊(ν (Set.Ioc (1 / 2) 2)).toNNReal⌋₊) :=
    ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal).nat_floor
  have hind12 : IndepFun Y₁ Y₂ P := by
    have hres := hM₁.indepFun_restrict (s := Set.Ioc (0 : ℝ≥0) (1 / 2))
      (t := Set.Ioc (1 / 2 : ℝ≥0) 2) measurableSet_Ioc measurableSet_Ioc
      (Set.Ioc_disjoint_Ioc_of_le le_rfl)
    exact (hres.comp hf1 hf2).congr
      (Eventually.of_forall fun ω ↦ by simp [Y₁, Measure.restrict_apply measurableSet_Ioc])
      (Eventually.of_forall fun ω ↦ by simp [Y₂, Measure.restrict_apply measurableSet_Ioc])
  have hind12_3 : IndepFun (fun ω ↦ (Y₁ ω, Y₂ ω)) Y₃ P := by
    have hfst : Measurable (fun μ₁ : Measure ℝ≥0 ↦
        (⌊(μ₁ (Set.Ioc 0 (1 / 2))).toNNReal⌋₊, ⌊(μ₁ (Set.Ioc (1 / 2) 2)).toNNReal⌋₊)) :=
      hf1.prodMk hf2
    exact hind.comp hfst (measurable_arrivalCount 2)
  have hlawY₁ : HasLaw Y₁ (poissonMeasure (1 / 4 : ℝ≥0)) P := by
    have h := hM₁.hasLaw_nat_count_Ioc_smul_nnvolume 0 (1 / 2)
    have hr : (1 / 2 : ℝ≥0) * ((1 / 2 : ℝ≥0) - 0) = 1 / 4 := by
      apply NNReal.coe_injective
      norm_num
    rwa [hr] at h
  have hlawY₂ : HasLaw Y₂ (poissonMeasure (3 / 4 : ℝ≥0)) P := by
    have h := hM₁.hasLaw_nat_count_Ioc_smul_nnvolume (1 / 2) 2
    have hr : (1 / 2 : ℝ≥0) * ((2 : ℝ≥0) - 1 / 2) = 3 / 4 := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
      norm_num
    rwa [hr] at h
  have hlawY₃ : HasLaw Y₃ (poissonMeasure (1 / 2 : ℝ≥0)) P := by
    have h := hasLaw_arrivalCount hM₂ 2
    have hr : (1 / 4 : ℝ≥0) * (2 : ℝ≥0) = 1 / 2 := by
      apply NNReal.coe_injective
      norm_num
    rwa [hr] at h
  rw [measureReal_congr hae_ev]
  have hinter123 : {ω : Measure ℝ≥0 × Measure ℝ≥0 | Y₁ ω = 1 ∧ Y₂ ω = 0 ∧ Y₃ ω = 0} =
      (fun ω ↦ (Y₁ ω, Y₂ ω)) ⁻¹' ({1} ×ˢ {0}) ∩ Y₃ ⁻¹' {0} := by
    ext ω
    simp [and_assoc]
  have hinter12 : (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ (Y₁ ω, Y₂ ω)) ⁻¹' ({1} ×ˢ {0}) =
      Y₁ ⁻¹' {1} ∩ Y₂ ⁻¹' {0} := by
    ext ω
    simp
  have hmul123 := indepFun_iff_measure_inter_preimage_eq_mul.mp hind12_3 ({1} ×ˢ {0}) {0}
    ((measurableSet_singleton 1).prod (measurableSet_singleton 0)) (measurableSet_singleton 0)
  have hmul12 := indepFun_iff_measure_inter_preimage_eq_mul.mp hind12 {1} {0}
    (measurableSet_singleton 1) (measurableSet_singleton 0)
  rw [hinter123, measureReal_def, hmul123, hinter12, hmul12, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
    show Y₁ ⁻¹' {1} = {ω | Y₁ ω = 1} from rfl, hlawY₁.measureReal_eq (measurableSet_singleton 1),
    show Y₂ ⁻¹' {0} = {ω | Y₂ ω = 0} from rfl, hlawY₂.measureReal_eq (measurableSet_singleton 0),
    show Y₃ ⁻¹' {0} = {ω | Y₃ ω = 0} from rfl, hlawY₃.measureReal_eq (measurableSet_singleton 0)]
  simp only [Set.ofPred_eq_eq_singleton, poissonMeasure_real_singleton,
    pow_one, pow_zero, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  push_cast
  calc
    Real.exp (-(1 / 4)) * (1 / 4) * Real.exp (-(3 / 4)) * Real.exp (-(1 / 2))
      = (1 / 4 : ℝ) * (Real.exp (-(1 / 4)) * Real.exp (-(3 / 4)) * Real.exp (-(1 / 2))) := by
          ring
    _ = (1 / 4 : ℝ) * Real.exp (-(3 / 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf

/-- Measure-theoretic counterexample for `_main.tex` line 845: under
`canonicalTwoClassMeasure (1 / 2) (1 / 4)` (`n = 2`, `λ_{1, 2} = 3 / 4 < 1`), the integer-grid
event is almost surely a subset of the continuous crossing event whose probability is strictly
smaller, separated by the positive-probability event
`{ω | arrivalCount ω.1 (1 / 2) = 1 ∧ arrivalCount ω.1 2 = 1 ∧ arrivalCount ω.2 2 = 0}`. -/
theorem erratum_line845_prob_strict_lt :
    let P := canonicalTwoClassMeasure (1 / 2 : ℝ≥0) (1 / 4 : ℝ≥0)
    let contEvent : Set (Measure ℝ≥0 × Measure ℝ≥0) :=
      {ω | ∃ t ∈ Set.Icc (0 : ℝ) (2 : ℕ),
        (2 : ℝ) - ((arrivalCount ω.1 (2 - t.toNNReal) : ℝ) +
          (arrivalCount ω.2 (2 - t.toNNReal) : ℝ)) < (3 / 4 : ℝ) * t}
    let gridEvent : Set (Measure ℝ≥0 × Measure ℝ≥0) :=
      {ω | ∃ k ∈ Finset.range 2,
        (2 : ℝ) - ((arrivalCount ω.1 (2 - k) : ℝ) +
          (arrivalCount ω.2 (2 - k) : ℝ)) ≤ (3 / 4 : ℝ) * (k : ℝ)}
    let witnessEvent : Set (Measure ℝ≥0 × Measure ℝ≥0) :=
      {ω | arrivalCount ω.1 (1 / 2) = 1 ∧ arrivalCount ω.1 2 = 1 ∧ arrivalCount ω.2 2 = 0}
    (∀ᵐ ω ∂P, ω ∈ gridEvent → ω ∈ contEvent) ∧
    (∀ᵐ ω ∂P, ω ∈ witnessEvent → ω ∈ contEvent \ gridEvent) ∧
    P.real witnessEvent = (1 / 4 : ℝ) * Real.exp (-(3 / 2)) ∧
    0 < P.real witnessEvent ∧
    P.real gridEvent < P.real contEvent ∧
    P gridEvent < P contEvent := by
  intro P contEvent gridEvent witnessEvent
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass (1 / 2 : ℝ≥0) (1 / 4 : ℝ≥0)
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass (1 / 2 : ℝ≥0) (1 / 4 : ℝ≥0)
  have hind := indepFun_canonicalTwoClass (1 / 2 : ℝ≥0) (1 / 4 : ℝ≥0)
  let L₁ : Set (Measure ℝ≥0) :=
    (⋂ N : ℕ, {μ | μ (Set.Iic (N : ℝ≥0)) < ∞}) ∩
      (⋃ m : ℕ, {μ | μ (Set.Ioc (2 - 1 / ((m : ℝ≥0) + 1)) 2) = 0})
  let L : Set (Measure ℝ≥0 × Measure ℝ≥0) := L₁ ×ˢ L₁
  have hL₁_meas : MeasurableSet L₁ := by
    refine MeasurableSet.inter ?_ ?_
    · exact MeasurableSet.iInter fun N ↦
        measurableSet_lt (Measure.measurable_coe measurableSet_Iic) measurable_const
    · exact MeasurableSet.iUnion fun m ↦
        measurableSet_eq.preimage (Measure.measurable_coe measurableSet_Ioc)
  have hL_meas : MeasurableSet L := hL₁_meas.prod hL₁_meas
  have hL₁_loc {μ : Measure ℝ≥0} (hμ : μ ∈ L₁) : IsLocallyFiniteMeasure μ := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt x
    refine ⟨Set.Iic (N : ℝ≥0), Iic_mem_nhds hN, ?_⟩
    exact (Set.mem_iInter.mp hμ.1) N
  have hL_ae : ∀ᵐ ω ∂P, ω ∈ L := by
    filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ hind,
      ae_exists_Ioc_two_eq_zero hM₁, ae_exists_Ioc_two_eq_zero hM₂] with ω hcfg hm1 hm2
    rcases hcfg with ⟨hlf₁, hlf₂, _⟩
    exact ⟨⟨Set.mem_iInter.mpr fun _ ↦ measure_Iic_lt_top, Set.mem_iUnion.mpr hm1⟩,
      ⟨Set.mem_iInter.mpr fun _ ↦ measure_Iic_lt_top, Set.mem_iUnion.mpr hm2⟩⟩
  have hgrid_sub_cont_on_L : ∀ ω ∈ L, ω ∈ gridEvent → ω ∈ contEvent := by
    rintro ⟨μ₁, μ₂⟩ ⟨h1, h2⟩ hgrid
    let : IsLocallyFiniteMeasure μ₁ := hL₁_loc h1
    let : IsLocallyFiniteMeasure μ₂ := hL₁_loc h2
    exact gridEvent_imp_contEvent_of_good (Set.mem_iUnion.mp h1.2) (Set.mem_iUnion.mp h2.2) hgrid
  have hwit_sub_diff_on_L : ∀ ω ∈ L, ω ∈ witnessEvent → ω ∈ contEvent \ gridEvent := by
    rintro ⟨μ₁, μ₂⟩ ⟨h1, h2⟩ ⟨hw1, hw2, hw3⟩
    change μ₁ ∈ L₁ at h1
    change μ₂ ∈ L₁ at h2
    change arrivalCount μ₁ (1 / 2) = 1 at hw1
    change arrivalCount μ₁ 2 = 1 at hw2
    change arrivalCount μ₂ 2 = 0 at hw3
    let : IsLocallyFiniteMeasure μ₁ := hL₁_loc h1
    let : IsLocallyFiniteMeasure μ₂ := hL₁_loc h2
    refine ⟨?_, ?_⟩
    · refine ⟨3 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hsub : (2 : ℝ≥0) - (3 / 2 : ℝ).toNNReal = 1 / 2 := by
        apply NNReal.coe_injective
        norm_num
      have hle2 : arrivalCount μ₂ (1 / 2) ≤ arrivalCount μ₂ 2 :=
        arrivalCount_mono (by rw [← NNReal.coe_le_coe]; norm_num)
      have h2_0 : arrivalCount μ₂ (1 / 2) = 0 := by omega
      rw [hsub, hw1, h2_0]
      norm_num
    · rintro ⟨k, hk, hle⟩
      rw [Finset.mem_range] at hk
      interval_cases k
      · have hsub0 : (2 : ℝ≥0) - ((0 : ℕ) : ℝ≥0) = 2 := by simp
        rw [hsub0, hw2, hw3] at hle
        norm_num at hle
      · have hsub1 : (2 : ℝ≥0) - ((1 : ℕ) : ℝ≥0) = 1 := by
          apply NNReal.coe_injective
          norm_num
        have h1_ge : arrivalCount μ₁ (1 / 2) ≤ arrivalCount μ₁ 1 :=
          arrivalCount_mono (by rw [← NNReal.coe_le_coe]; norm_num)
        have h1_le : arrivalCount μ₁ 1 ≤ arrivalCount μ₁ 2 :=
          arrivalCount_mono (by rw [← NNReal.coe_le_coe]; norm_num)
        have h2_le : arrivalCount μ₂ 1 ≤ arrivalCount μ₂ 2 :=
          arrivalCount_mono (by rw [← NNReal.coe_le_coe]; norm_num)
        have h1_eq : arrivalCount μ₁ 1 = 1 := by omega
        have h2_eq : arrivalCount μ₂ 1 = 0 := by omega
        rw [hsub1, h1_eq, h2_eq] at hle
        norm_num at hle
  have hae_sub : ∀ᵐ ω ∂P, ω ∈ gridEvent → ω ∈ contEvent := by
    filter_upwards [hL_ae] with ω hω
    exact hgrid_sub_cont_on_L ω hω
  have hae_wit : ∀ᵐ ω ∂P, ω ∈ witnessEvent → ω ∈ contEvent \ gridEvent := by
    filter_upwards [hL_ae] with ω hω
    exact hwit_sub_diff_on_L ω hω
  have hwit_val : P.real witnessEvent = (1 / 4 : ℝ) * Real.exp (-(3 / 2)) :=
    probReal_witnessEvent_line845
  have hwit_pos : 0 < P.real witnessEvent := by
    rw [hwit_val]
    positivity
  have hgrid_meas : MeasurableSet gridEvent := by
    have hset : gridEvent = ⋃ k ∈ Finset.range 2,
        {ω : Measure ℝ≥0 × Measure ℝ≥0 |
          (2 : ℝ) - ((arrivalCount ω.1 (2 - k) : ℝ) +
            (arrivalCount ω.2 (2 - k) : ℝ)) ≤ (3 / 4 : ℝ) * (k : ℝ)} := by
      ext ω
      simp [gridEvent]
    rw [hset]
    refine Finset.measurableSet_biUnion (Finset.range 2) fun k _ ↦ ?_
    have hf : Measurable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
        (2 : ℝ) - ((arrivalCount ω.1 (2 - k) : ℝ) +
          (arrivalCount ω.2 (2 - k) : ℝ))) :=
      measurable_const.sub
        ((measurable_from_top.comp ((measurable_arrivalCount (2 - k)).comp measurable_fst)).add
        (measurable_from_top.comp ((measurable_arrivalCount (2 - k)).comp measurable_snd)))
    exact measurableSet_le hf measurable_const
  have hwit_meas : MeasurableSet witnessEvent := by
    have hset : witnessEvent =
        ((fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ arrivalCount ω.1 (1 / 2)) ⁻¹' {1}) ∩
        ((fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ arrivalCount ω.1 2) ⁻¹' {1}) ∩
        ((fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ arrivalCount ω.2 2) ⁻¹' {0}) := by
      ext ω
      simp [witnessEvent, and_assoc]
    rw [hset]
    exact (((measurableSet_singleton 1).preimage
        ((measurable_arrivalCount (1 / 2)).comp measurable_fst)).inter
      ((measurableSet_singleton 1).preimage
        ((measurable_arrivalCount 2).comp measurable_fst))).inter
      ((measurableSet_singleton 0).preimage
        ((measurable_arrivalCount 2).comp measurable_snd))
  have hgrid_eq_L : P.real (gridEvent ∩ L) = P.real gridEvent := by
    refine measureReal_congr ?_
    filter_upwards [hL_ae] with ω hω
    simp [hω]
  have hwit_eq_L : P.real (witnessEvent ∩ L) = P.real witnessEvent := by
    refine measureReal_congr ?_
    filter_upwards [hL_ae] with ω hω
    simp [hω]
  have hdisj_GW : Disjoint (gridEvent ∩ L) (witnessEvent ∩ L) := by
    rw [Set.disjoint_left]
    rintro ω ⟨hG, hωL⟩ ⟨hW, _⟩
    exact (hwit_sub_diff_on_L ω hωL hW).2 hG
  have hunion_sub : (gridEvent ∩ L) ∪ (witnessEvent ∩ L) ⊆ contEvent := by
    rintro ω (⟨hG, hωL⟩ | ⟨hW, hωL⟩)
    · exact hgrid_sub_cont_on_L ω hωL hG
    · exact (hwit_sub_diff_on_L ω hωL hW).1
  have hreal_lt : P.real gridEvent < P.real contEvent := by
    calc
      P.real gridEvent
        < P.real gridEvent + P.real witnessEvent := lt_add_of_pos_right _ hwit_pos
      _ = P.real (gridEvent ∩ L) + P.real (witnessEvent ∩ L) := by rw [hgrid_eq_L, hwit_eq_L]
      _ = P.real ((gridEvent ∩ L) ∪ (witnessEvent ∩ L)) :=
            (measureReal_union hdisj_GW (hwit_meas.inter hL_meas)).symm
      _ ≤ P.real contEvent := measureReal_mono hunion_sub (measure_ne_top P _)
  have henn_lt : P gridEvent < P contEvent := by
    by_contra! hle
    exact hreal_lt.not_ge (ENNReal.toReal_mono (measure_ne_top P _) hle)
  exact ⟨hae_sub, hae_wit, hwit_val, hwit_pos, hreal_lt, henn_lt⟩

/-- Sharp repair for `_main.tex` line 845: for any locally finite counting measures `μ₁, μ₂`,
horizon `n : ℕ`, and rate `r : ℝ≥0`, a continuous crossing `n - N(t) < r * t` at some
`t ∈ [0, n]` implies the shifted integer-grid inequality `n - N(k) < r * (k + 1)` at
`k = min ⌊t⌋₊ (n - 1) ∈ Finset.range n`. -/
theorem erratum_line845_repaired {μ₁ μ₂ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure μ₁] [IsLocallyFiniteMeasure μ₂]
    (n : ℕ) (r : ℝ≥0) :
    (∃ t ∈ Set.Icc (0 : ℝ) (n : ℝ),
      (n : ℝ) - ((arrivalCount μ₁ (n - t.toNNReal) : ℝ) +
        (arrivalCount μ₂ (n - t.toNNReal) : ℝ)) < (r : ℝ) * t) →
    ∃ k ∈ Finset.range n,
      (n : ℝ) - ((arrivalCount μ₁ (n - k) : ℝ) +
        (arrivalCount μ₂ (n - k) : ℝ)) < (r : ℝ) * ((k : ℝ) + 1) := by
  rintro ⟨t, ⟨ht0, htn⟩, hlt⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have ht_eq0 : t = 0 := le_antisymm (by simpa using htn) ht0
    subst ht_eq0
    simp at hlt
  · let k : ℕ := min ⌊t⌋₊ (n - 1)
    have hk_range : k ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hk_le_tR : (k : ℝ) ≤ t :=
      (Nat.cast_le.mpr (min_le_left ⌊t⌋₊ (n - 1))).trans (Nat.floor_le ht0)
    have hk_le_tNN : (k : ℝ≥0) ≤ t.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht0]
      exact hk_le_tR
    have hsub_le : (n : ℝ≥0) - t.toNNReal ≤ (n : ℝ≥0) - (k : ℝ≥0) :=
      tsub_le_tsub_left hk_le_tNN (n : ℝ≥0)
    have hcnt1 : arrivalCount μ₁ (n - t.toNNReal) ≤ arrivalCount μ₁ (n - k) :=
      arrivalCount_mono hsub_le
    have hcnt2 : arrivalCount μ₂ (n - t.toNNReal) ≤ arrivalCount μ₂ (n - k) :=
      arrivalCount_mono hsub_le
    have ht_le_k1 : t ≤ (k : ℝ) + 1 := by
      rcases le_or_gt ⌊t⌋₊ (n - 1) with hfl | hfl
      · have hk_eq : k = ⌊t⌋₊ := min_eq_left hfl
        rw [hk_eq]
        exact (Nat.lt_floor_add_one t).le
      · have hk_eq : k = n - 1 := min_eq_right hfl.le
        have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          exact_mod_cast (Nat.sub_add_cancel hn)
        rw [hk_eq, hn1]
        exact htn
    have hr_le : (r : ℝ) * t ≤ (r : ℝ) * ((k : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left ht_le_k1 r.coe_nonneg
    have hcnt1R : (arrivalCount μ₁ (n - t.toNNReal) : ℝ) ≤ (arrivalCount μ₁ (n - k) : ℝ) :=
      Nat.cast_le.mpr hcnt1
    have hcnt2R : (arrivalCount μ₂ (n - t.toNNReal) : ℝ) ≤ (arrivalCount μ₂ (n - k) : ℝ) :=
      Nat.cast_le.mpr hcnt2
    exact ⟨k, hk_range, by linarith⟩

end Papers.arxiv_2403_11443
