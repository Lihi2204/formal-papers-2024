module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djemel Ziou, Issam Fakir, "Deriving Lehmer
   and H\"older means as maximum weighted likelihood estimates for the multivariate exponential
   family", arXiv:2405.00964, https://arxiv.org/abs/2405.00964. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.ExponentialFamily.Weibull
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2405_00964.CentralTendencies
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases

/-!
# Compiled-Source Discrepancies and Formal Counterexamples

Formal disproofs of mathematical discrepancies in the compiled source text of Djemel Ziou and
Issam Fakir, *"Deriving Lehmer and Hölder means as maximum weighted likelihood estimates for the
multivariate exponential family"* (`arXiv:2405.00964`), on canonical shared carriers satisfying
all standing domain assumptions (positive observations, positive weights, positive shapes and
scales).

## Main declarations

1. **Slope comparison on `(0, ∞)`** (`lehmer_deriv_lt_holder_deriv_witness`): on `x = ![1, 2]`
   with equal unit weights `w = ![1, 1]` at `α = 6`, the exact derivative of `holderCentrality`
   strictly exceeds that of `lehmerCentrality`.
2. **Benchmark `v`-weight exponent typos** (`vWeight_benchmark_formula_erratum`): at `α = 1` on
   `x = ![6 / 10, 2]` with unit weights, the formulas with exponent `α` instead of `α - 1` fail.
3. **Multinomial log-partition and critical points** (`multinomial_normalizer_and_grad_ne_zero`):
   for `Multi(2, 1, p)` on canonical count vectors summing to `1`, `logPartition` does not vanish
   identically on `ℝ^2` (`H(0) = log 2 ≠ 0`), its gradient is nonzero even at the uniform simplex
   parameter `η = ![log (1 / 2), log (1 / 2)]` (`∑ j, ∂H/∂η_j = 1 ≠ 0`), and `![0, 0]` is not a
   critical point of `weightedExpFamilyLogLik` for observation `![1, 0]`.
4. **Unnormalized Weibull density formula** (`printedWeibullDensityL220`,
   `printedWeibullDensityL220_integral_ne_one`): omitting the shape exponent `k_j` inside
   `exp(-(x_j / λ_j))` gives integral `8 ≠ 1` at `k = ![2, 2, 2]`, `lam = ![1, 1, 1]`.
5. **Weibull exponential-family parameters** (`printedWeibullExpH_ne_partitionFn`,
   `printedWeibullNaturalParamPos_not_integrable`): the inverted factor `(∏ k_j) / (∏ λ_j^{k_j})`
   at `k = ![1, 2, 3]`, `lam = ![2, 3, 5]` evaluates to `1 / 375 ≠ 375 = partitionFn`, and the
   positive natural parameter `η_j = +λ_j^{-k_j}` at `k = ![1, 1, 1]`, `lam = ![1, 1, 1]` fails
   integrability.
6. **Hölder mean at `k_i = 0` and `k_i → 0⁺`** (`holderMean_zero_ne_harmonicMean`): on
   `x = ![1, 4]` with unit weights, `holderCentrality` at `0` and its `0⁺` limit equal the
   geometric mean `2`, not the harmonic mean `8 / 5`.

## Source correspondence

All references are to `MLE_HL_nd.tex` (`\end{document}` at line
618):
* Lines 116 and 341 (slope comparison): `lehmer_deriv_lt_holder_deriv_witness`.
* Line 124 (benchmark `v`-weight formulas): `vWeight_benchmark_formula_erratum`.
* Line 211 (multinomial `H(θ) = 0`, `∇H(η) = 0`, and `ℝ^k` critical points):
  `multinomial_normalizer_and_grad_ne_zero`.
* Eq. `(12)` at line 220 (missing shape exponent in Weibull exponential):
  `printedWeibullDensityL220`, `printedWeibullDensityL220_integral_ne_one`.
* Eq. `(13)` at lines 226 and 233 (inverted `exp(H(λ))` and positive `η(λ)`):
  `printedWeibullExpH_ne_partitionFn`, `printedWeibullNaturalParamPos_not_integrable`.
* Lines 338 and 341 (Hölder limit as `k_i → 0⁺` / value at `k_i = 0`):
  `holderMean_zero_ne_harmonicMean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2405_00964

/-! ### 1. Slope Comparison Between Lehmer and Hölder Centralities -/

section SlopeCounterexample

private lemma hasDerivAt_lehmerCentrality_witness :
    let w : Fin 2 → ℝ := ![1, 1]
    let x : Fin 2 → ℝ := ![1, 2]
    let dL : ℝ := (32 / 1089 : ℝ) * Real.log 2
    HasDerivAt (lehmerCentrality 2 w x) dL 6 := by
  dsimp only
  have hfun : lehmerCentrality 2 (![1, 1] : Fin 2 → ℝ) ![1, 2] =
      fun α : ℝ ↦ (1 + (2 : ℝ) ^ α) / (1 + (2 : ℝ) ^ (α - 1)) := by
    ext α
    rw [lehmerCentrality_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.one_rpow]
  rw [hfun]
  have h2_pow : HasDerivAt (fun α : ℝ ↦ (2 : ℝ) ^ α) (64 * Real.log 2) 6 := by
    have h0 := HasDerivAt.const_rpow (by norm_num : (0 : ℝ) < 2) (hasDerivAt_id 6)
    refine h0.congr_deriv ?_
    norm_num
    ring
  have hnum : HasDerivAt (fun α : ℝ ↦ 1 + (2 : ℝ) ^ α) (64 * Real.log 2) 6 :=
    h2_pow.const_add 1
  have h2_sub : HasDerivAt (fun α : ℝ ↦ (2 : ℝ) ^ (α - 1)) (32 * Real.log 2) 6 := by
    have h0 := HasDerivAt.const_rpow (by norm_num : (0 : ℝ) < 2) ((hasDerivAt_id 6).sub_const 1)
    refine h0.congr_deriv ?_
    norm_num
    ring
  have hden : HasDerivAt (fun α : ℝ ↦ 1 + (2 : ℝ) ^ (α - 1)) (32 * Real.log 2) 6 :=
    h2_sub.const_add 1
  have hdiv := hnum.div hden (by norm_num : 1 + (2 : ℝ) ^ ((6 : ℝ) - 1) ≠ 0)
  refine hdiv.congr_deriv ?_
  have hp6 : (2 : ℝ) ^ (6 : ℝ) = 64 := by norm_num
  have hp5 : (2 : ℝ) ^ ((6 : ℝ) - 1) = 32 := by norm_num
  rw [hp6, hp5]
  ring

private lemma hasDerivAt_holderCentrality_witness :
    let w : Fin 2 → ℝ := ![1, 1]
    let x : Fin 2 → ℝ := ![1, 2]
    let dH : ℝ := (65 / 2 : ℝ) ^ (1 / 6 : ℝ) *
      ((32 / 195 : ℝ) * Real.log 2 - (1 / 36 : ℝ) * Real.log (65 / 2))
    HasDerivAt (holderCentrality 2 w x) dH 6 := by
  dsimp only
  have hev : holderCentrality 2 (![1, 1] : Fin 2 → ℝ) ![1, 2] =ᶠ[𝓝 (6 : ℝ)]
      fun α : ℝ ↦ ((1 + (2 : ℝ) ^ α) / 2) ^ (1 / α) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 6)] with α hα
    rw [holderCentrality_apply_of_ne_zero _ _ _ hα.ne', Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.one_rpow]
    norm_num
  have h2_pow : HasDerivAt (fun α : ℝ ↦ (2 : ℝ) ^ α) (64 * Real.log 2) 6 := by
    have h0 := HasDerivAt.const_rpow (by norm_num : (0 : ℝ) < 2) (hasDerivAt_id 6)
    refine h0.congr_deriv ?_
    norm_num
    ring
  have hF : HasDerivAt (fun α : ℝ ↦ (1 + (2 : ℝ) ^ α) / 2) (32 * Real.log 2) 6 := by
    have h1 : HasDerivAt (fun α : ℝ ↦ 1 + (2 : ℝ) ^ α) (64 * Real.log 2) 6 :=
      h2_pow.const_add 1
    refine (h1.div_const 2).congr_deriv ?_
    ring
  have hg : HasDerivAt (fun α : ℝ ↦ 1 / α) (-(1 / 36 : ℝ)) 6 := by
    have h0 : HasDerivAt (fun α : ℝ ↦ α⁻¹) (-(6 ^ 2 : ℝ)⁻¹) 6 :=
      hasDerivAt_inv (by norm_num : (6 : ℝ) ≠ 0)
    simp_rw [← one_div] at h0
    refine h0.congr_deriv ?_
    norm_num
  have hpow := hF.rpow hg (by norm_num : 0 < (1 + (2 : ℝ) ^ (6 : ℝ)) / 2)
  refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
  have hbase : (1 + (2 : ℝ) ^ (6 : ℝ)) / 2 = 65 / 2 := by norm_num
  have hsub : (65 / 2 : ℝ) ^ (1 / 6 - 1 : ℝ) = (65 / 2 : ℝ) ^ (1 / 6 : ℝ) / (65 / 2 : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 65 / 2), Real.rpow_one]
  rw [hbase, hsub]
  ring

/-- Counterexample to the claim that the slope of the Lehmer mean exceeds that of the Hölder
mean on all of `(0, ∞)`: on the positive sample `x = ![1, 2]` with equal unit weights
`w = ![1, 1]`, both slopes are positive at `α = 6` and the exact derivative of
`lehmerCentrality` is strictly smaller than that of `holderCentrality`. -/
theorem lehmer_deriv_lt_holder_deriv_witness :
    let w : Fin 2 → ℝ := ![1, 1]
    let x : Fin 2 → ℝ := ![1, 2]
    let dL : ℝ := (32 / 1089 : ℝ) * Real.log 2
    let dH : ℝ := (65 / 2 : ℝ) ^ (1 / 6 : ℝ) *
      ((32 / 195 : ℝ) * Real.log 2 - (1 / 36 : ℝ) * Real.log (65 / 2))
    (∀ i, 0 < w i) ∧ (∀ i, 0 < x i) ∧
    HasDerivAt (lehmerCentrality 2 w x) dL 6 ∧
    HasDerivAt (holderCentrality 2 w x) dH 6 ∧
    dL < dH ∧
    deriv (lehmerCentrality 2 w x) 6 < deriv (holderCentrality 2 w x) 6 := by
  have hw : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hx : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hL := hasDerivAt_lehmerCentrality_witness
  have hH := hasDerivAt_holderCentrality_witness
  have hlog2_lb : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_ub : Real.log 2 < 0.70 := by linarith [Real.log_two_lt_d9]
  have hlog65_ub : Real.log (65 / 2) ≤ 5 * Real.log 2 + 1 / 64 := by
    have hsplit : (65 / 2 : ℝ) = (2 : ℝ) ^ (5 : ℕ) * (65 / 64) := by norm_num
    have hlog_mul : Real.log (65 / 2) = 5 * Real.log 2 + Real.log (65 / 64) := by
      rw [hsplit, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    have h64 : Real.log (65 / 64) ≤ 1 / 64 := by
      have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 65 / 64)
      linarith
    linarith
  have hbracket : (0.0169 : ℝ) <
      (32 / 195 : ℝ) * Real.log 2 - (1 / 36 : ℝ) * Real.log (65 / 2) := by
    linarith
  have hrpow_lb : (3 / 2 : ℝ) < (65 / 2 : ℝ) ^ (1 / 6 : ℝ) := by
    have h32 : (3 / 2 : ℝ) = ((3 / 2 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h32]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
  have hd_lt : (32 / 1089 : ℝ) * Real.log 2 <
      (65 / 2 : ℝ) ^ (1 / 6 : ℝ) *
        ((32 / 195 : ℝ) * Real.log 2 - (1 / 36 : ℝ) * Real.log (65 / 2)) := by
    have h1 : (32 / 1089 : ℝ) * Real.log 2 < (0.021 : ℝ) := by linarith
    have h2 : (0.025 : ℝ) < (65 / 2 : ℝ) ^ (1 / 6 : ℝ) *
        ((32 / 195 : ℝ) * Real.log 2 - (1 / 36 : ℝ) * Real.log (65 / 2)) := by
      nlinarith
    linarith
  refine ⟨hw, hx, hL, hH, hd_lt, ?_⟩
  rw [hL.deriv, hH.deriv]
  exact hd_lt

end SlopeCounterexample

/-! ### 2. Benchmark `v`-Weight Exponent Typo -/

section BenchmarkVWeightErratum

/-- Disproof of the benchmark formulas `v_h(x) = x^α / 2` and `v_l(x) = x^α / (0.6^α + 2^α)` on
`x = ![6 / 10, 2]` with equal unit weights: at `α = 1`, the exponent must be `α - 1 = 0`, not
`α = 1`. -/
theorem vWeight_benchmark_formula_erratum :
    holderVWeight 2 ![1, 1] ![6 / 10, 2] 1 0 ≠ (6 / 10 : ℝ) ^ (1 : ℝ) / 2 ∧
    holderVWeight 2 ![1, 1] ![6 / 10, 2] 1 1 ≠ (2 : ℝ) ^ (1 : ℝ) / 2 ∧
    lehmerVWeight 2 ![1, 1] ![6 / 10, 2] 1 0 ≠
      (6 / 10 : ℝ) ^ (1 : ℝ) / ((6 / 10 : ℝ) ^ (1 : ℝ) + (2 : ℝ) ^ (1 : ℝ)) ∧
    lehmerVWeight 2 ![1, 1] ![6 / 10, 2] 1 1 ≠
      (2 : ℝ) ^ (1 : ℝ) / ((6 / 10 : ℝ) ^ (1 : ℝ) + (2 : ℝ) ^ (1 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [holderVWeight_benchmark_small]
    norm_num
  · rw [holderVWeight_benchmark_large]
    norm_num
  · rw [lehmerVWeight_benchmark_small]
    norm_num
  · rw [lehmerVWeight_benchmark_large]
    norm_num

end BenchmarkVWeightErratum

/-! ### 3. Multinomial Normalizer, Gradient, and Critical-Point Erratum -/

section MultinomialErratum

private lemma multinomial_simplex_support_eq :
    ({x : Fin 2 → ℕ | ∑ j : Fin 2, x j = 1} : Set (Fin 2 → ℕ)) =
      (({![1, 0], ![0, 1]} : Finset (Fin 2 → ℕ)) : Set (Fin 2 → ℕ)) := by
  ext x
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro h
    have hx : (x 0 = 1 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 = 1) := by omega
    rcases hx with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left
      ext i
      fin_cases i <;> simp [h0, h1]
    · right
      ext i
      fin_cases i <;> simp [h0, h1]
  · rintro (rfl | rfl) <;> norm_num

private lemma integrable_multinomialCount (f : (Fin 2 → ℕ) → ℝ) :
    Integrable f (Measure.count.restrict {x : Fin 2 → ℕ | ∑ j : Fin 2, x j = 1}) := by
  change IntegrableOn f {x : Fin 2 → ℕ | ∑ j : Fin 2, x j = 1} Measure.count
  rw [multinomial_simplex_support_eq, Finset.coe_insert, Finset.coe_singleton, Set.insert_eq]
  exact (integrableOn_singleton (f := f) (x := ![1, 0]) (μ := Measure.count)
      (hx := by rw [Measure.count_singleton]; exact ENNReal.one_lt_top)).union
    (integrableOn_singleton (f := f) (x := ![0, 1]) (μ := Measure.count)
      (hx := by rw [Measure.count_singleton]; exact ENNReal.one_lt_top))

private lemma integral_multinomialCount (f : (Fin 2 → ℕ) → ℝ) :
    ∫ x, f x ∂(Measure.count.restrict {x : Fin 2 → ℕ | ∑ j : Fin 2, x j = 1}) =
      f ![1, 0] + f ![0, 1] := by
  have hfin : IntegrableOn f (({![1, 0], ![0, 1]} : Finset (Fin 2 → ℕ)) : Set (Fin 2 → ℕ))
      Measure.count := by
    rw [← multinomial_simplex_support_eq]
    exact integrable_multinomialCount f
  have hne : (![1, 0] : Fin 2 → ℕ) ≠ ![0, 1] := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  rw [multinomial_simplex_support_eq, setIntegral_finset _ hfin, Finset.sum_pair hne]
  simp

private lemma multinomial_baseA_one_zero :
    (Nat.multinomial Finset.univ (![1, 0] : Fin 2 → ℕ) : ℝ) = 1 := by
  rw [Nat.multinomial_univ_two]
  norm_num

private lemma multinomial_baseA_zero_one :
    (Nat.multinomial Finset.univ (![0, 1] : Fin 2 → ℕ) : ℝ) = 1 := by
  rw [Nat.multinomial_univ_two]
  norm_num

/-- Counterexample to the claim that the overparameterized multinomial exponential family has
vanishing log-partition `H(η) = 0`, vanishing gradient `∇H(η) = 0`, and every `η ∈ ℝ^k` as a
critical point of `l_n(η)`: for `Multi(2, 1, p)` on `{x : Fin 2 → ℕ | ∑ j, x j = 1}`,
`expFamilyMeasure` at `η_unif = ![log (1 / 2), log (1 / 2)]` equals `multinomialMeasure 1 p_unif`,
yet `logPartition` at `![0, 0]` is `Real.log 2 ≠ 0`, `∑ j, expFamilyMeanParam ... η j = 1` for
all `η`, `fderiv ℝ (logPartition ...) η_unif ≠ 0`, and `![0, 0]` is not a critical point of the
log-likelihood for observation `![1, 0]`. -/
theorem multinomial_normalizer_and_grad_ne_zero :
    let μ : Measure (Fin 2 → ℕ) :=
      Measure.count.restrict {x : Fin 2 → ℕ | ∑ j : Fin 2, x j = 1}
    let a : (Fin 2 → ℕ) → ℝ := fun x ↦ (Nat.multinomial Finset.univ x : ℝ)
    let T : (Fin 2 → ℕ) → Fin 2 → ℝ := fun x j ↦ (x j : ℝ)
    let p_unif : Convexity.StdSimplex NNReal (Fin 2) :=
      Convexity.StdSimplex.duple (0 : Fin 2) 1 (s := (1 / 2 : NNReal)) (t := (1 / 2 : NNReal))
        (by positivity) (by positivity) (by norm_num)
    let η_unif : Fin 2 → ℝ := ![Real.log (1 / 2), Real.log (1 / 2)]
    expFamilyMeasure μ a T η_unif = TauCeti.Probability.multinomialMeasure 1 p_unif ∧
    logPartition μ a T η_unif = 0 ∧
    logPartition μ a T ![0, 0] = Real.log 2 ∧
    logPartition μ a T ![0, 0] ≠ 0 ∧
    expFamilyMeanParam μ a T η_unif 0 = 1 / 2 ∧
    fderiv ℝ (logPartition μ a T) η_unif ≠ 0 ∧
    (∀ η : Fin 2 → ℝ, ∑ j : Fin 2, expFamilyMeanParam μ a T η j = 1) ∧
    fderiv ℝ (weightedExpFamilyLogLik μ a T ![1] ![ ![1, 0] ] Finset.univ) ![0, 0] ≠ 0 := by
  let S : Set (Fin 2 → ℕ) := {x : Fin 2 → ℕ | ∑ j : Fin 2, x j = 1}
  let μ : Measure (Fin 2 → ℕ) := Measure.count.restrict S
  let a : (Fin 2 → ℕ) → ℝ := fun x ↦ (Nat.multinomial Finset.univ x : ℝ)
  let T : (Fin 2 → ℕ) → Fin 2 → ℝ := fun x j ↦ (x j : ℝ)
  let p_unif : Convexity.StdSimplex NNReal (Fin 2) :=
    Convexity.StdSimplex.duple (0 : Fin 2) 1 (s := (1 / 2 : NNReal)) (t := (1 / 2 : NNReal))
      (by positivity) (by positivity) (by norm_num)
  let η_unif : Fin 2 → ℝ := ![Real.log (1 / 2), Real.log (1 / 2)]
  have ha_meas : Measurable a := measurable_of_countable a
  have ha_nn : ∀ x, 0 ≤ a x := fun x ↦ Nat.cast_nonneg _
  have hT_meas : Measurable T := measurable_of_countable T
  have hpart : ∀ η : Fin 2 → ℝ, partitionFn μ a T η = Real.exp (η 0) + Real.exp (η 1) := by
    intro η
    rw [partitionFn_apply, integral_multinomialCount]
    simp only [expFamilyIntegrand_apply, a, T, Fin.sum_univ_two, multinomial_baseA_one_zero,
      multinomial_baseA_zero_one]
    simp
  have hdom : naturalParamDomain μ a T = Set.univ := by
    ext η
    simp only [mem_naturalParamDomain_iff, Set.mem_univ, iff_true]
    refine ⟨integrable_multinomialCount _, ?_⟩
    rw [hpart η]
    exact add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hlog : ∀ η : Fin 2 → ℝ,
      logPartition μ a T η = Real.log (Real.exp (η 0) + Real.exp (η 1)) := by
    intro η
    rw [logPartition_apply, hpart η]
  have hmean : ∀ η : Fin 2 → ℝ,
      expFamilyMeanParam μ a T η 0 = Real.exp (η 0) / (Real.exp (η 0) + Real.exp (η 1)) ∧
      expFamilyMeanParam μ a T η 1 = Real.exp (η 1) / (Real.exp (η 0) + Real.exp (η 1)) := by
    intro η
    have hη : η ∈ naturalParamDomain μ a T := hdom ▸ Set.mem_univ η
    constructor
    · rw [expFamilyMeanParam_eq_div ha_meas ha_nn hT_meas hη 0, hpart η, integral_multinomialCount]
      simp only [expFamilyIntegrand_apply, a, T, Fin.sum_univ_two, multinomial_baseA_one_zero,
        multinomial_baseA_zero_one]
      simp [div_eq_inv_mul]
    · rw [expFamilyMeanParam_eq_div ha_meas ha_nn hT_meas hη 1, hpart η, integral_multinomialCount]
      simp only [expFamilyIntegrand_apply, a, T, Fin.sum_univ_two, multinomial_baseA_one_zero,
        multinomial_baseA_zero_one]
      simp [div_eq_inv_mul]
  have hlog_unif : logPartition μ a T η_unif = 0 := by
    rw [hlog]
    simp only [η_unif, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have hmeas_eq :
      expFamilyMeasure μ a T η_unif = TauCeti.Probability.multinomialMeasure 1 p_unif := by
    refine Measure.ext_of_singleton fun x ↦ ?_
    have hpdf_eq : ∀ y : Fin 2 → ℕ, expFamilyPDFReal μ a T η_unif y =
        a y * Real.exp (∑ j : Fin 2, η_unif j * T y j) := by
      intro y
      rw [expFamilyPDFReal_apply, hlog_unif, sub_zero]
    rw [expFamilyMeasure_def, withDensity_apply _ (measurableSet_singleton x),
      Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac]
    by_cases hx : x ∈ S
    · have hx' : x = ![1, 0] ∨ x = ![0, 1] := by
        have hx'' : x ∈ ({![1, 0], ![0, 1]} : Finset (Fin 2 → ℕ)) := by
          simpa only [← Finset.mem_coe, ← multinomial_simplex_support_eq] using hx
        simpa using hx''
      have hμx : μ {x} = 1 := by
        simp only [μ, Measure.restrict_apply (measurableSet_singleton x),
          Set.singleton_inter_of_mem hx, Measure.count_singleton]
      have hmulti : TauCeti.Probability.multinomialMeasure 1 p_unif {x} = 1 / 2 := by
        have hp0 : (p_unif.weights 0 : ℝ≥0∞) = 1 / 2 := by
          simp [p_unif, Convexity.StdSimplex.duple, ENNReal.coe_inv]
        have hp1 : (p_unif.weights 1 : ℝ≥0∞) = 1 / 2 := by
          simp [p_unif, Convexity.StdSimplex.duple, ENNReal.coe_inv]
        rcases hx' with rfl | rfl
        · rw [TauCeti.Probability.multinomialMeasure_singleton]
          simp [Fin.sum_univ_two, TauCeti.Probability.multinomialWeight_def,
            Nat.multinomial_univ_two, hp0]
        · rw [TauCeti.Probability.multinomialMeasure_singleton]
          simp [Fin.sum_univ_two, TauCeti.Probability.multinomialWeight_def,
            Nat.multinomial_univ_two, hp1]
      have hexp_half : ENNReal.ofReal (expFamilyPDFReal μ a T η_unif x) = 1 / 2 := by
        have hpdf_val : expFamilyPDFReal μ a T η_unif x = (2 : ℝ)⁻¹ := by
          rcases hx' with rfl | rfl
          · rw [hpdf_eq]
            simp only [a, T, η_unif, Fin.sum_univ_two, multinomial_baseA_one_zero,
              Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.cast_zero, mul_one,
              mul_zero, add_zero, one_mul, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
            norm_num
          · rw [hpdf_eq]
            simp only [a, T, η_unif, Fin.sum_univ_two, multinomial_baseA_zero_one,
              Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one, mul_zero,
              mul_one, zero_add, one_mul, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
            norm_num
        rw [hpdf_val, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
      rw [hμx, hexp_half, one_smul, hmulti]
    · have hμx : μ {x} = 0 := by
        simp only [μ, Measure.restrict_apply (measurableSet_singleton x),
          Set.singleton_inter_of_notMem hx, measure_empty]
      have hsum_ne : ∑ i : Fin 2, x i ≠ 1 := hx
      rw [hμx, zero_smul, TauCeti.Probability.multinomialMeasure_singleton,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hsum_ne)]
  have hlog0 : logPartition μ a T ![0, 0] = Real.log 2 := by
    rw [hlog]
    norm_num
  have hlog0_ne : logPartition μ a T ![0, 0] ≠ 0 := by
    rw [hlog0]
    exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hmean_unif0 : expFamilyMeanParam μ a T η_unif 0 = 1 / 2 := by
    rw [(hmean η_unif).1]
    simp only [η_unif, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have hfderiv_log : fderiv ℝ (logPartition μ a T) η_unif ≠ 0 := by
    have hf := hasFDerivAt_logPartition ha_meas ha_nn hT_meas isOpen_univ
      (by rw [hdom]) (Set.mem_univ η_unif)
    rw [hf.fderiv]
    intro h0
    have hval : expFamilyMeanParam μ a T η_unif 0 = 0 := by
      simpa [-expFamilyMeanParam_apply] using DFunLike.congr_fun h0 (Pi.single 0 1)
    rw [hmean_unif0] at hval
    norm_num at hval
  have hsum_mean : ∀ η : Fin 2 → ℝ, ∑ j : Fin 2, expFamilyMeanParam μ a T η j = 1 := by
    intro η
    rw [Fin.sum_univ_two, (hmean η).1, (hmean η).2, ← add_div, div_self]
    exact (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have hfderiv_ll :
      fderiv ℝ (weightedExpFamilyLogLik μ a T ![1] ![ ![1, 0] ] Finset.univ) ![0, 0] ≠ 0 := by
    have hfun : weightedExpFamilyLogLik μ a T ![1] ![ ![1, 0] ] Finset.univ =
        expFamilyLogLik μ a T ![1, 0] := by
      ext η
      rw [weightedExpFamilyLogLik_apply, expFamilyLogLik_apply, Fin.sum_univ_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, a, T,
        multinomial_baseA_one_zero, Real.log_one, zero_add, Fin.sum_univ_two, Nat.cast_one,
        Nat.cast_zero]
    rw [hfun]
    have hf := hasFDerivAt_expFamilyLogLik ha_meas ha_nn hT_meas isOpen_univ
      (by rw [hdom]) ![1, 0] (Set.mem_univ (![0, 0] : Fin 2 → ℝ))
    rw [hf.fderiv]
    intro h0
    have hval : 1 - expFamilyMeanParam μ a T ![0, 0] 0 = 0 := by
      simpa [-expFamilyMeanParam_apply] using DFunLike.congr_fun h0 (Pi.single 0 1)
    rw [(hmean ![0, 0]).1] at hval
    norm_num at hval
  exact ⟨hmeas_eq, hlog_unif, hlog0, hlog0_ne, hmean_unif0, hfderiv_log, hsum_mean, hfderiv_ll⟩

end MultinomialErratum

/-! ### 4. Unnormalized Weibull Density Erratum -/

section WeibullDensityL220Erratum

/-- Printed 3D Weibull density formula omitting the shape exponent `k j` inside `exp(-(x j /
lam j))`. -/
@[expose] noncomputable def printedWeibullDensityL220 (k lam x : Fin 3 → ℝ) : ℝ :=
  ∏ j : Fin 3, (k j / lam j) * (x j / lam j) ^ (k j - 1) * Real.exp (-(x j / lam j))

/-- Definitional unfolding of `printedWeibullDensityL220`. -/
theorem printedWeibullDensityL220_def (k lam : Fin 3 → ℝ) :
    printedWeibullDensityL220 k lam =
      fun x ↦ ∏ j : Fin 3,
        (k j / lam j) * (x j / lam j) ^ (k j - 1) * Real.exp (-(x j / lam j)) := rfl

/-- Pointwise evaluation formula for `printedWeibullDensityL220`. -/
@[simp, grind =]
theorem printedWeibullDensityL220_apply (k lam x : Fin 3 → ℝ) :
    printedWeibullDensityL220 k lam x =
      ∏ j : Fin 3, (k j / lam j) * (x j / lam j) ^ (k j - 1) * Real.exp (-(x j / lam j)) := rfl

/-- Disproof of normalization for `printedWeibullDensityL220`: for positive shapes `k = ![2, 2, 2]`
and positive scales `lam = ![1, 1, 1]`, the integral over `(0, ∞)^3` equals `8 ≠ 1`. -/
theorem printedWeibullDensityL220_integral_ne_one :
    let k : Fin 3 → ℝ := ![2, 2, 2]
    let lam : Fin 3 → ℝ := ![1, 1, 1]
    (∀ j, 0 < k j) ∧ (∀ j, 0 < lam j) ∧
    (∫ x : Fin 3 → ℝ,
      (if ∀ j, 0 < x j then printedWeibullDensityL220 k lam x else 0) = 8) ∧
    (∫ x : Fin 3 → ℝ,
      (if ∀ j, 0 < x j then printedWeibullDensityL220 k lam x else 0) ≠ 1) := by
  have hk : ∀ j : Fin 3, 0 < (![2, 2, 2] : Fin 3 → ℝ) j := fun j ↦ by fin_cases j <;> norm_num
  have hlam : ∀ j : Fin 3, 0 < (![1, 1, 1] : Fin 3 → ℝ) j := fun j ↦ by fin_cases j <;> norm_num
  let g : ℝ → ℝ := fun t ↦ if 0 < t then 2 * t * Real.exp (-t) else 0
  have hprod_eq :
      (fun x : Fin 3 → ℝ ↦
        if ∀ j, 0 < x j then printedWeibullDensityL220 ![2, 2, 2] ![1, 1, 1] x else 0) =
      fun x : Fin 3 → ℝ ↦ ∏ j : Fin 3, g (x j) := by
    ext x
    by_cases hx : ∀ j : Fin 3, 0 < x j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, printedWeibullDensityL220_apply]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hkj : (![2, 2, 2] : Fin 3 → ℝ) j = 2 := by fin_cases j <;> norm_num
      have hlj : (![1, 1, 1] : Fin 3 → ℝ) j = 1 := by fin_cases j <;> norm_num
      simp only [g, hx j, ↓reduceIte, hkj, hlj, div_one]
      norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
      obtain ⟨j₀, hj₀⟩ := not_forall.mp hx
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [g, hj₀])).symm
  have h1d_eq : g = fun t ↦ 2 * (TauCeti.Probability.weibullPDFReal 1 1 t * t) := by
    ext t
    by_cases ht : 0 < t
    · simp only [g, ht, ↓reduceIte,
        TauCeti.Probability.weibullPDFReal_of_pos zero_lt_one zero_lt_one ht]
      norm_num
      ring
    · simp only [g, ht, ↓reduceIte,
        TauCeti.Probability.weibullPDFReal_of_nonpos (not_lt.mp ht) 1 1, zero_mul, mul_zero]
  have h1d_int : ∫ t : ℝ, g t = 2 := by
    rw [h1d_eq, integral_const_mul]
    have hm : ∫ t : ℝ, TauCeti.Probability.weibullPDFReal 1 1 t * t =
        ∫ t : ℝ, t ∂TauCeti.Probability.weibullMeasure 1 1 := by
      simpa only [smul_eq_mul] using
        (TauCeti.Probability.integral_weibullMeasure_eq 1 1 (fun t : ℝ ↦ t)).symm
    rw [hm, TauCeti.Probability.integral_id_weibullMeasure zero_lt_one zero_lt_one]
    norm_num
  have hint : ∫ x : Fin 3 → ℝ,
      (if ∀ j, 0 < x j then printedWeibullDensityL220 ![2, 2, 2] ![1, 1, 1] x else 0) = 8 := by
    rw [hprod_eq, integral_fin_nat_prod_volume_eq_prod]
    simp only [h1d_int, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  refine ⟨hk, hlam, hint, ?_⟩
  rw [hint]
  norm_num

end WeibullDensityL220Erratum

/-! ### 5. Weibull Exponential-Family Parameter Errata -/

section WeibullExpParamErrata

/-- Disproof of the inverted partition factor `exp(H(λ)) = (∏ k_j) / (∏ λ_j^{k_j})`: for
positive shapes `k = ![1, 2, 3]` and positive scales `lam = ![2, 3, 5]`, the printed expression
equals `1 / 375`, whereas the true `partitionFn` equals `375`. -/
theorem printedWeibullExpH_ne_partitionFn :
    let k : Fin 3 → ℝ := ![1, 2, 3]
    let lam : Fin 3 → ℝ := ![2, 3, 5]
    (∀ j, 0 < k j) ∧ (∀ j, 0 < lam j) ∧
    (∏ j : Fin 3, k j) / (∏ j : Fin 3, lam j ^ k j) = (1 / 375 : ℝ) ∧
    partitionFn volume (weibullBaseA k) (weibullSuffStat k) (weibullNaturalParam k lam) = 375 ∧
    (∏ j : Fin 3, k j) / (∏ j : Fin 3, lam j ^ k j) ≠
      partitionFn volume (weibullBaseA k) (weibullSuffStat k) (weibullNaturalParam k lam) := by
  have hk : ∀ j : Fin 3, 0 < (![1, 2, 3] : Fin 3 → ℝ) j := fun j ↦ by fin_cases j <;> norm_num
  have hlam : ∀ j : Fin 3, 0 < (![2, 3, 5] : Fin 3 → ℝ) j := fun j ↦ by fin_cases j <;> norm_num
  have hprinted : (∏ j : Fin 3, (![1, 2, 3] : Fin 3 → ℝ) j) /
      (∏ j : Fin 3, (![2, 3, 5] : Fin 3 → ℝ) j ^ (![1, 2, 3] : Fin 3 → ℝ) j) = (1 / 375 : ℝ) := by
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    norm_num
  have htrue : partitionFn volume (weibullBaseA ![1, 2, 3]) (weibullSuffStat ![1, 2, 3])
      (weibullNaturalParam ![1, 2, 3] ![2, 3, 5]) = 375 := by
    rw [partitionFn_weibull_eq hk (weibullNaturalParam_mem_weibullNegOrthant _ hlam),
      weibullLogPartition_apply]
    simp only [weibullNaturalParam_apply, neg_neg]
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow (by norm_num : (0 : ℝ) < 3),
      Real.log_rpow (by norm_num : (0 : ℝ) < 5)]
    have hexp_eq :
        (-Real.log 1 - -1 * Real.log 2) + (-Real.log 2 - -2 * Real.log 3) +
          (-Real.log 3 - -3 * Real.log 5) =
          Real.log 375 := by
      have h375 : (375 : ℝ) = 2 * 3 ^ 2 * 5 ^ 3 / (1 * 2 * 3) := by norm_num
      rw [h375, Real.log_div (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
      norm_num
      ring
    rw [hexp_eq, Real.exp_log (by norm_num : (0 : ℝ) < 375)]
  refine ⟨hk, hlam, hprinted, htrue, ?_⟩
  rw [hprinted, htrue]
  norm_num

/-- Disproof of the positive-sign natural parameter `η_j = +λ_j^{-k_j}`: for `k = ![1, 1, 1]` and
`lam = ![1, 1, 1]`, `expFamilyIntegrand` is bounded below by `1` on `(1, ∞)^3` and therefore is
not Lebesgue integrable on `Fin 3 → ℝ`. -/
theorem printedWeibullNaturalParamPos_not_integrable :
    let k : Fin 3 → ℝ := ![1, 1, 1]
    let lam : Fin 3 → ℝ := ![1, 1, 1]
    let η : Fin 3 → ℝ := fun j ↦ lam j ^ (-(k j))
    (∀ j, 0 < k j) ∧ (∀ j, 0 < lam j) ∧ (∀ j, 0 < η j) ∧
    ¬ Integrable (expFamilyIntegrand (weibullBaseA k) (weibullSuffStat k) η) volume := by
  have hk : ∀ j : Fin 3, 0 < (![1, 1, 1] : Fin 3 → ℝ) j := fun j ↦ by fin_cases j <;> norm_num
  have hlam : ∀ j : Fin 3, 0 < (![1, 1, 1] : Fin 3 → ℝ) j := fun j ↦ by fin_cases j <;> norm_num
  let η : Fin 3 → ℝ := fun j ↦ (![1, 1, 1] : Fin 3 → ℝ) j ^ (-((![1, 1, 1] : Fin 3 → ℝ) j))
  have hη : ∀ j : Fin 3, 0 < η j := fun j ↦ by
    simp only [η]
    fin_cases j <;> norm_num
  refine ⟨hk, hlam, hη, ?_⟩
  intro hint
  let S : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 ↦ Set.Ioi (1 : ℝ)
  have hS_meas : MeasurableSet S :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  have hS_vol : volume S = ∞ := by
    rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_three]
    simp [Real.volume_Ioi]
  have hbound : ∀ᵐ x ∂volume.restrict S,
      ‖(1 : ℝ)‖ ≤
        ‖expFamilyIntegrand (weibullBaseA ![1, 1, 1]) (weibullSuffStat ![1, 1, 1]) η x‖ := by
    refine ae_restrict_of_forall_mem hS_meas fun x hx ↦ ?_
    have hx1 : ∀ j : Fin 3, 1 < x j := fun j ↦ hx j (Set.mem_univ j)
    have hx0 : ∀ j : Fin 3, 0 < x j := fun j ↦ zero_lt_one.trans (hx1 j)
    have ha1 : weibullBaseA ![1, 1, 1] x = 1 := by
      rw [weibullBaseA_of_pos hx0]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      have hkj : (![1, 1, 1] : Fin 3 → ℝ) j = 1 := by fin_cases j <;> norm_num
      simp [hkj]
    have hsum_pos : 0 ≤ ∑ j : Fin 3, η j * weibullSuffStat ![1, 1, 1] x j := by
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hη j).le ?_
      rw [weibullSuffStat_apply]
      exact Real.rpow_nonneg (hx0 j).le _
    have hval : 1 ≤
        expFamilyIntegrand (weibullBaseA ![1, 1, 1]) (weibullSuffStat ![1, 1, 1]) η x := by
      rw [expFamilyIntegrand_apply, ha1, one_mul]
      exact Real.one_le_exp hsum_pos
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (zero_le_one.trans hval)]
    exact hval
  have hconst_int : IntegrableOn (fun _ : Fin 3 → ℝ ↦ (1 : ℝ)) S volume :=
    Integrable.mono hint.integrableOn aestronglyMeasurable_const hbound
  have hiff := (MeasureTheory.integrableOn_const_iff (C := (1 : ℝ)) (s := S) (μ := volume)).mp
    hconst_int
  rcases hiff with h1 | hlt
  · simp at h1
  · exact hlt.ne hS_vol

end WeibullExpParamErrata

/-! ### 6. Hölder Mean at `k_i = 0` and `k_i → 0⁺` -/

section HolderZeroLimitErratum

/-- Counterexample to the claim that the Hölder mean equals (or tends to) the harmonic mean at
`k_i = 0` / `k_i → 0⁺`: on `x = ![1, 4]` with unit weights `w = ![1, 1]`, `holderCentrality` at `0`
and its `0⁺` right-hand limit both equal the geometric mean `2`, whereas the harmonic mean
`holderCentrality 2 ![1, 1] ![1, 4] (-1)` equals `8 / 5`. -/
theorem holderMean_zero_ne_harmonicMean :
    let w : Fin 2 → ℝ := ![1, 1]
    let x : Fin 2 → ℝ := ![1, 4]
    (∀ i, 0 < w i) ∧ (∀ i, 0 < x i) ∧
    holderCentrality 2 w x 0 = 2 ∧
    holderCentrality 2 w x (-1) = 8 / 5 ∧
    holderCentrality 2 w x 0 ≠ holderCentrality 2 w x (-1) ∧
    Tendsto (holderCentrality 2 w x) (𝓝[>] 0) (𝓝 2) := by
  have hw : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hx : ∀ i : Fin 2, 0 < (![1, 4] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have h0 : holderCentrality 2 (![1, 1] : Fin 2 → ℝ) ![1, 4] 0 = 2 := by
    rw [holderCentrality_zero, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.log_one, mul_zero, zero_add,
      one_mul]
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    have hexp : ((2 : ℕ) : ℝ) * Real.log 2 / (1 + 1) = Real.log 2 := by norm_num
    rw [hexp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hneg1 : holderCentrality 2 (![1, 1] : Fin 2 → ℝ) ![1, 4] (-1) = 8 / 5 := by
    rw [holderCentrality_apply_of_ne_zero _ _ _ (by norm_num), Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Real.one_rpow]
    rw [Real.rpow_neg_one, show (1 : ℝ) / (-1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have hne : holderCentrality 2 (![1, 1] : Fin 2 → ℝ) ![1, 4] 0 ≠
      holderCentrality 2 (![1, 1] : Fin 2 → ℝ) ![1, 4] (-1) := by
    rw [h0, hneg1]
    norm_num
  have hcont : Continuous (holderCentrality 2 (![1, 1] : Fin 2 → ℝ) ![1, 4]) :=
    continuous_holderCentrality hx (fun i ↦ (hw i).le) (by norm_num [Fin.sum_univ_two])
  have htend : Tendsto (holderCentrality 2 (![1, 1] : Fin 2 → ℝ) ![1, 4]) (𝓝[>] 0) (𝓝 2) := by
    simpa only [h0] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact ⟨hw, hx, h0, hneg1, hne, htend⟩

end HolderZeroLimitErratum

end Papers.arxiv_2405_00964
