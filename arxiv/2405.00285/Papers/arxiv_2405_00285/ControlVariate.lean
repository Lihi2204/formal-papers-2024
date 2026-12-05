module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Guo, Zhongqiang Ren, Chen Wang,
   "iMTSP: Solving Min-Max Multiple Traveling Salesman Problem with Imperative Learning",
   arXiv:2405.00285, https://arxiv.org/abs/2405.00285. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Control Variate Variance Reduction Lemma

Formalizes Section 4.3 (`Control Variate`, Equation `\label{eq:control-variate}`, Lemma 1 and its
proof, `main.tex:235-275`, and the strict variance-reduction interval, `main.tex:304`) of Guo,
Ren, and Wang, *iMTSP: Solving Min-Max Multiple Traveling Salesman Problem with Imperative
Learning* (`arXiv:2405.00285`).

## Main definitions

* `Papers.arxiv_2405_00285.controlVariate`: the control-variate estimator
  `h_new(ω) = h(ω) + ζ * (c(ω) - 𝔼[c])` (Equation `\label{eq:control-variate}`, `main.tex:238`).
* `Papers.arxiv_2405_00285.optimalCoeff`: optimal scalar coefficient
  `ζ* = -Cov(h, c) / Var(c)` (`main.tex:272`).
* `Papers.arxiv_2405_00285.correlation`: Pearson correlation coefficient
  `ρ_{h,c} = Cov(h, c) / (√Var(h) * √Var(c))` (`main.tex:274`).

## Main results

* `Papers.arxiv_2405_00285.integral_controlVariate`: unbiasedness `𝔼[h_new] = 𝔼[h]` for all
  `ζ : ℝ`.
* `Papers.arxiv_2405_00285.variance_controlVariate`: quadratic variance expansion
  `Var(h_new) = Var(h) + ζ² Var(c) + 2 ζ Cov(h, c)` (`main.tex:268`).
* `Papers.arxiv_2405_00285.hasDerivAt_variance_controlVariate` and
  `deriv_variance_controlVariate_eq_zero_iff`: first-order stationarity characterizing `ζ*`
  (`main.tex:270-272`).
* `Papers.arxiv_2405_00285.covariance_sq_le_variance_mul_variance` and `abs_correlation_le_one`:
  Cauchy–Schwarz bound `ρ ∈ [-1, 1]` (`main.tex:274`).
* `Papers.arxiv_2405_00285.control_variate_lemma`: Lemma 1 (`main.tex:262-275`), establishing
  unbiasedness, strict variance reduction `Var(h_new(ζ*)) < Var(h)` whenever `Cov(h, c) ≠ 0`,
  the exact minimum variance `(1 - ρ_{h,c}²) Var(h)`, and global optimality over `ζ : ℝ`.
* `Papers.arxiv_2405_00285.variance_controlVariate_lt_iff_of_pos_cov`: exact strict
  variance-reduction interval `ζ ∈ (-2 Cov(h, c) / Var(c), 0)` for positively correlated `(h, c)`
  (`main.tex:304`), plus the empirical choice `ζ = -1`.
* `Papers.arxiv_2405_00285.tendsto_variance_controlVariate_optimal_zero`: limit
  `Var(h_new(ζ*)) → 0` as `|ρ_{h,c}| → 1` (`main.tex:274`).
* `Papers.arxiv_2405_00285.nonvacuity_control_variate`: concrete witness on `Fin 3` with
  uniform probability measure.
-/

public section

namespace Papers.arxiv_2405_00285

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

section General

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The control-variate estimator `h_new(ω) = h(ω) + ζ * (c(ω) - 𝔼[c])`
(Equation `\label{eq:control-variate}`, `main.tex:238`). -/
noncomputable def controlVariate (h c : Ω → ℝ) (μ : Measure Ω) (ζ : ℝ) (ω : Ω) : ℝ :=
  h ω + ζ * (c ω - μ[c])

/-- At `ζ = 0`, the control-variate estimator recovers `h`. -/
@[simp]
theorem controlVariate_zero (h c : Ω → ℝ) (μ : Measure Ω) (ω : Ω) :
    controlVariate h c μ 0 ω = h ω := by
  simp [controlVariate]

/-- At the paper's empirical choice `ζ = -1` (`main.tex:304, 311`),
`h_new(ω) = h(ω) - c(ω) + 𝔼[c]`. -/
theorem controlVariate_neg_one (h c : Ω → ℝ) (μ : Measure Ω) (ω : Ω) :
    controlVariate h c μ (-1) ω = h ω - c ω + μ[c] := by
  simp only [controlVariate]
  ring

/-- Optimal control-variate coefficient `ζ* = -Cov(h, c) / Var(c)` (`main.tex:272`). -/
noncomputable def optimalCoeff (h c : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  -cov[h, c; μ] / Var[c; μ]

/-- Pearson correlation coefficient `ρ_{h,c} = Cov(h, c) / (√Var(h) * √Var(c))`
(`main.tex:274`). -/
noncomputable def correlation (h c : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  cov[h, c; μ] / (Real.sqrt Var[h; μ] * Real.sqrt Var[c; μ])

/-- Square-integrability of `controlVariate h c μ ζ` when `h` and `c` are square-integrable. -/
theorem controlVariate_memLp [IsFiniteMeasure μ] {h c : Ω → ℝ}
    (hh : MemLp h 2 μ) (hc : MemLp c 2 μ) (ζ : ℝ) :
    MemLp (controlVariate h c μ ζ) 2 μ := by
  have hsub : MemLp (fun ω ↦ c ω - μ[c]) 2 μ := hc.sub (memLp_const _)
  have hmul : MemLp (fun ω ↦ ζ * (c ω - μ[c])) 2 μ := hsub.const_mul ζ
  exact hh.add hmul

/-- **Unbiasedness of the control-variate estimator** (`main.tex:240, 263`): for any scalar
`ζ : ℝ`, `𝔼[h + ζ (c - 𝔼[c])] = 𝔼[h]`. -/
theorem integral_controlVariate [IsProbabilityMeasure μ] {h c : Ω → ℝ}
    (hh : Integrable h μ) (hc : Integrable c μ) (ζ : ℝ) :
    μ[controlVariate h c μ ζ] = μ[h] := by
  have hsub : Integrable (fun ω ↦ c ω - μ[c]) μ := hc.sub (integrable_const _)
  calc ∫ ω, (h ω + ζ * (c ω - μ[c])) ∂μ
      = (∫ ω, h ω ∂μ) + ∫ ω, ζ * (c ω - μ[c]) ∂μ := integral_add hh (hsub.const_mul ζ)
    _ = μ[h] + ζ * ∫ ω, (c ω - μ[c]) ∂μ := by rw [integral_const_mul]
    _ = μ[h] + ζ * (μ[c] - ∫ _, μ[c] ∂μ) := by rw [integral_sub hc (integrable_const _)]
    _ = μ[h] := by simp

/-- **Variance expansion of the control-variate estimator** (`main.tex:268`):
`Var(h_new) = Var(h) + ζ² Var(c) + 2 ζ Cov(h, c)`. -/
theorem variance_controlVariate [IsProbabilityMeasure μ] {h c : Ω → ℝ}
    (hh : MemLp h 2 μ) (hc : MemLp c 2 μ) (ζ : ℝ) :
    Var[controlVariate h c μ ζ; μ] =
      Var[h; μ] + ζ ^ 2 * Var[c; μ] + 2 * ζ * cov[h, c; μ] := by
  have hc_int : Integrable c μ := hc.integrable one_le_two
  have hsub : MemLp (fun ω ↦ c ω - μ[c]) 2 μ := hc.sub (memLp_const _)
  have hmul : MemLp (fun ω ↦ ζ * (c ω - μ[c])) 2 μ := hsub.const_mul ζ
  calc Var[controlVariate h c μ ζ; μ]
      = Var[h; μ] + 2 * cov[h, fun ω ↦ ζ * (c ω - μ[c]); μ] +
          Var[fun ω ↦ ζ * (c ω - μ[c]); μ] := variance_fun_add hh hmul
    _ = Var[h; μ] + 2 * (ζ * cov[h, fun ω ↦ c ω - μ[c]; μ]) +
          ζ ^ 2 * Var[fun ω ↦ c ω - μ[c]; μ] := by
        rw [covariance_const_mul_right, variance_const_mul]
    _ = Var[h; μ] + 2 * (ζ * cov[h, c; μ]) + ζ ^ 2 * Var[c; μ] := by
        rw [covariance_sub_const_right hc_int, variance_sub_const hc.aestronglyMeasurable]
    _ = Var[h; μ] + ζ ^ 2 * Var[c; μ] + 2 * ζ * cov[h, c; μ] := by ring

/-- Derivative of `ζ ↦ Var(h_new(ζ))` with respect to `ζ` (`main.tex:270`). -/
theorem hasDerivAt_variance_controlVariate [IsProbabilityMeasure μ] {h c : Ω → ℝ}
    (hh : MemLp h 2 μ) (hc : MemLp c 2 μ) (ζ : ℝ) :
    HasDerivAt (fun t ↦ Var[controlVariate h c μ t; μ])
      (2 * ζ * Var[c; μ] + 2 * cov[h, c; μ]) ζ := by
  have heq : (fun t ↦ Var[controlVariate h c μ t; μ]) =
      fun t ↦ Var[h; μ] + t ^ 2 * Var[c; μ] + 2 * t * cov[h, c; μ] := by
    ext t
    exact variance_controlVariate hh hc t
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * Var[c; μ]) (2 * ζ ^ (2 - 1) * Var[c; μ]) ζ :=
    (hasDerivAt_pow 2 ζ).mul_const Var[c; μ]
  have h2 : HasDerivAt (fun t : ℝ ↦ Var[h; μ] + t ^ 2 * Var[c; μ])
      (2 * ζ * Var[c; μ]) ζ := by
    simpa using h1.const_add Var[h; μ]
  have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t * cov[h, c; μ]) (2 * cov[h, c; μ]) ζ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (2 * cov[h, c; μ]) * t) (2 * cov[h, c; μ]) ζ := by
      simpa using (hasDerivAt_id ζ).const_mul (2 * cov[h, c; μ])
    convert hlin using 1
    ext t
    ring
  exact h2.add h3

/-- First-order optimality condition (`main.tex:270-272`): when `0 < Var(c)`, setting the
derivative of `ζ ↦ Var(h_new(ζ))` to zero uniquely yields `ζ = optimalCoeff h c μ`. -/
theorem deriv_variance_controlVariate_eq_zero_iff [IsProbabilityMeasure μ] {h c : Ω → ℝ}
    (hh : MemLp h 2 μ) (hc : MemLp c 2 μ) (hvc : 0 < Var[c; μ]) (ζ : ℝ) :
    deriv (fun t ↦ Var[controlVariate h c μ t; μ]) ζ = 0 ↔ ζ = optimalCoeff h c μ := by
  rw [(hasDerivAt_variance_controlVariate hh hc ζ).deriv, optimalCoeff]
  have hvc0 : Var[c; μ] ≠ 0 := hvc.ne'
  constructor
  · intro h0
    field_simp [hvc0]
    linarith
  · intro hζ
    rw [hζ]
    field_simp [hvc0]
    ring

/-- Exact variance at the optimal coefficient `ζ* = -Cov(h, c) / Var(c)` when `0 < Var(c)`. -/
theorem variance_controlVariate_optimal_eq_sub [IsProbabilityMeasure μ] {h c : Ω → ℝ}
    (hh : MemLp h 2 μ) (hc : MemLp c 2 μ) (hvc : 0 < Var[c; μ]) :
    Var[controlVariate h c μ (optimalCoeff h c μ); μ] =
      Var[h; μ] - cov[h, c; μ] ^ 2 / Var[c; μ] := by
  rw [variance_controlVariate hh hc, optimalCoeff]
  have hvc0 : Var[c; μ] ≠ 0 := hvc.ne'
  field_simp [hvc0]
  ring

/-- Completing-the-square identity for `Var(h_new(ζ))` around `ζ* = optimalCoeff h c μ`. -/
theorem variance_controlVariate_eq_optimal_add [IsProbabilityMeasure μ] {h c : Ω → ℝ}
    (hh : MemLp h 2 μ) (hc : MemLp c 2 μ) (hvc : 0 < Var[c; μ]) (ζ : ℝ) :
    Var[controlVariate h c μ ζ; μ] =
      Var[controlVariate h c μ (optimalCoeff h c μ); μ] +
        Var[c; μ] * (ζ - optimalCoeff h c μ) ^ 2 := by
  rw [variance_controlVariate hh hc ζ, variance_controlVariate_optimal_eq_sub hh hc hvc,
    optimalCoeff]
  have hvc0 : Var[c; μ] ≠ 0 := hvc.ne'
  field_simp [hvc0]
  ring

/-- Global optimality of `ζ* = optimalCoeff h c μ`: `Var(h_new(ζ*)) ≤ Var(h_new(ζ))` for every
`ζ : ℝ`, with strict inequality whenever `ζ ≠ ζ*` (given `0 < Var(c)`). -/
theorem variance_controlVariate_optimal_le [IsProbabilityMeasure μ] {h c : Ω → ℝ}
    (hh : MemLp h 2 μ) (hc : MemLp c 2 μ) (hvc : 0 < Var[c; μ]) (ζ : ℝ) :
    Var[controlVariate h c μ (optimalCoeff h c μ); μ] ≤ Var[controlVariate h c μ ζ; μ] := by
  rw [variance_controlVariate_eq_optimal_add hh hc hvc ζ]
  have hnn : 0 ≤ Var[c; μ] * (ζ - optimalCoeff h c μ) ^ 2 :=
    mul_nonneg hvc.le (sq_nonneg _)
  linarith

/-- Strict global optimality of `ζ*`: for `ζ ≠ ζ*` and `0 < Var(c)`,
`Var(h_new(ζ*)) < Var(h_new(ζ))`. -/
theorem variance_controlVariate_optimal_lt [IsProbabilityMeasure μ] {h c : Ω → ℝ}
    (hh : MemLp h 2 μ) (hc : MemLp c 2 μ) (hvc : 0 < Var[c; μ]) {ζ : ℝ}
    (hζ : ζ ≠ optimalCoeff h c μ) :
    Var[controlVariate h c μ (optimalCoeff h c μ); μ] < Var[controlVariate h c μ ζ; μ] := by
  rw [variance_controlVariate_eq_optimal_add hh hc hvc ζ]
  have hpos : 0 < Var[c; μ] * (ζ - optimalCoeff h c μ) ^ 2 :=
    mul_pos hvc (sq_pos_of_ne_zero (sub_ne_zero.2 hζ))
  linarith

/-- **Cauchy–Schwarz inequality for covariance**: `Cov(h, c)² ≤ Var(h) * Var(c)`. -/
theorem covariance_sq_le_variance_mul_variance [IsProbabilityMeasure μ] {h c : Ω → ℝ}
    (hh : MemLp h 2 μ) (hc : MemLp c 2 μ) :
    cov[h, c; μ] ^ 2 ≤ Var[h; μ] * Var[c; μ] := by
  by_cases hvc : Var[c; μ] = 0
  · have hae : ∀ᵐ ω ∂μ, c ω = μ[c] := ae_eq_integral_of_variance_eq_zero hc hvc
    have hcov0 : cov[h, c; μ] = 0 := by
      rw [covariance]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with ω hω
      simp [hω]
    rw [hcov0, hvc]
    simp
  · have hvcPos : 0 < Var[c; μ] := lt_of_le_of_ne (variance_nonneg c μ) (Ne.symm hvc)
    have hnn : 0 ≤ Var[controlVariate h c μ (optimalCoeff h c μ); μ] := variance_nonneg _ μ
    rw [variance_controlVariate_optimal_eq_sub hh hc hvcPos] at hnn
    have hdiv : cov[h, c; μ] ^ 2 / Var[c; μ] ≤ Var[h; μ] := sub_nonneg.1 hnn
    exact (div_le_iff₀ hvcPos).1 hdiv

/-- Nonzero covariance implies strictly positive variance for both random variables. -/
theorem variance_pos_of_covariance_ne_zero [IsProbabilityMeasure μ] {h c : Ω → ℝ}
    (hh : MemLp h 2 μ) (hc : MemLp c 2 μ) (hcov : cov[h, c; μ] ≠ 0) :
    0 < Var[h; μ] ∧ 0 < Var[c; μ] := by
  have hcs := covariance_sq_le_variance_mul_variance hh hc
  have hsq : 0 < cov[h, c; μ] ^ 2 := sq_pos_of_ne_zero hcov
  have hprod : 0 < Var[h; μ] * Var[c; μ] := lt_of_lt_of_le hsq hcs
  have hvh : 0 ≤ Var[h; μ] := variance_nonneg h μ
  have hvc : 0 ≤ Var[c; μ] := variance_nonneg c μ
  refine ⟨lt_of_le_of_ne hvh ?_, lt_of_le_of_ne hvc ?_⟩
  · intro h0
    rw [← h0, zero_mul] at hprod
    exact lt_irrefl 0 hprod
  · intro h0
    rw [← h0, mul_zero] at hprod
    exact lt_irrefl 0 hprod

/-- **Correlation coefficient bound** (`main.tex:274`): `|ρ_{h,c}| ≤ 1`, i.e., `ρ_{h,c} ∈ [-1, 1]`
whenever `0 < Var(h)` and `0 < Var(c)`. -/
theorem abs_correlation_le_one [IsProbabilityMeasure μ] {h c : Ω → ℝ}
    (hh : MemLp h 2 μ) (hc : MemLp c 2 μ) (hvh : 0 < Var[h; μ]) (hvc : 0 < Var[c; μ]) :
    |correlation h c μ| ≤ 1 := by
  rw [correlation, abs_div]
  have hdenPos : 0 < Real.sqrt Var[h; μ] * Real.sqrt Var[c; μ] :=
    mul_pos (Real.sqrt_pos.2 hvh) (Real.sqrt_pos.2 hvc)
  rw [abs_of_pos hdenPos, div_le_one hdenPos]
  have hcs := covariance_sq_le_variance_mul_variance hh hc
  have hsq : |cov[h, c; μ]| ^ 2 ≤ (Real.sqrt Var[h; μ] * Real.sqrt Var[c; μ]) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hvh.le, Real.sq_sqrt hvc.le]
    exact hcs
  nlinarith [abs_nonneg cov[h, c; μ], hdenPos]

/-- **Minimum variance formula** (`main.tex:274`): for `0 < Var(h)` and `0 < Var(c)`,
`Var(h_new(ζ*)) = (1 - ρ_{h,c}²) * Var(h)`. -/
theorem variance_controlVariate_optimal_eq [IsProbabilityMeasure μ] {h c : Ω → ℝ}
    (hh : MemLp h 2 μ) (hc : MemLp c 2 μ) (hvh : 0 < Var[h; μ]) (hvc : 0 < Var[c; μ]) :
    Var[controlVariate h c μ (optimalCoeff h c μ); μ] =
      (1 - correlation h c μ ^ 2) * Var[h; μ] := by
  rw [variance_controlVariate_optimal_eq_sub hh hc hvc, correlation, div_pow, mul_pow,
    Real.sq_sqrt hvh.le, Real.sq_sqrt hvc.le]
  have hvh0 : Var[h; μ] ≠ 0 := hvh.ne'
  have hvc0 : Var[c; μ] ≠ 0 := hvc.ne'
  field_simp [hvh0, hvc0]

/-- Non-strict variance bound (`main.tex:274`): `Var(h_new(ζ*)) ≤ Var(h)` whenever `0 < Var(c)`. -/
theorem variance_controlVariate_optimal_le_variance [IsProbabilityMeasure μ] {h c : Ω → ℝ}
    (hh : MemLp h 2 μ) (hc : MemLp c 2 μ) (hvc : 0 < Var[c; μ]) :
    Var[controlVariate h c μ (optimalCoeff h c μ); μ] ≤ Var[h; μ] := by
  rw [variance_controlVariate_optimal_eq_sub hh hc hvc]
  have hnn : 0 ≤ cov[h, c; μ] ^ 2 / Var[c; μ] := div_nonneg (sq_nonneg _) hvc.le
  linarith

/-- **Control Variate Lemma** (Lemma 1, `main.tex:262-275`): if `h` and `c` are square-integrable
random variables that are correlated (`Cov(h, c) ≠ 0`), then for `ζ* = -Cov(h, c) / Var(c)` the
control-variate estimator `h_new = h + ζ*(c - 𝔼[c])` has:
1. the same expected value `𝔼[h_new] = 𝔼[h]`,
2. strictly smaller variance `Var(h_new) < Var(h)`,
3. exact minimum variance `Var(h_new) = (1 - ρ_{h,c}²) Var(h)` with `ρ_{h,c} ∈ [-1, 1]`, and
4. minimal variance among all scalar coefficients `ζ : ℝ`. -/
theorem control_variate_lemma [IsProbabilityMeasure μ] {h c : Ω → ℝ}
    (hh : MemLp h 2 μ) (hc : MemLp c 2 μ) (hcov : cov[h, c; μ] ≠ 0) :
    μ[controlVariate h c μ (optimalCoeff h c μ)] = μ[h] ∧
      Var[controlVariate h c μ (optimalCoeff h c μ); μ] < Var[h; μ] ∧
      Var[controlVariate h c μ (optimalCoeff h c μ); μ] = (1 - correlation h c μ ^ 2) * Var[h; μ] ∧
      correlation h c μ ∈ Set.Icc (-1 : ℝ) 1 ∧
      ∀ ζ : ℝ, Var[controlVariate h c μ (optimalCoeff h c μ); μ] ≤
        Var[controlVariate h c μ ζ; μ] := by
  obtain ⟨hvh, hvc⟩ := variance_pos_of_covariance_ne_zero hh hc hcov
  refine ⟨integral_controlVariate (hh.integrable one_le_two) (hc.integrable one_le_two) _,
    ?_, variance_controlVariate_optimal_eq hh hc hvh hvc,
    abs_le.1 (abs_correlation_le_one hh hc hvh hvc),
    variance_controlVariate_optimal_le hh hc hvc⟩
  rw [variance_controlVariate_optimal_eq_sub hh hc hvc]
  have hpos : 0 < cov[h, c; μ] ^ 2 / Var[c; μ] := div_pos (sq_pos_of_ne_zero hcov) hvc
  linarith

/-- **Strict variance-reduction range for positively correlated control variates**
(`main.tex:304`): when `0 < Cov(h, c)`, `Var(h_new(ζ)) < Var(h)` holds if and only if
`ζ ∈ (-2 Cov(h, c) / Var(c), 0)`. -/
theorem variance_controlVariate_lt_iff_of_pos_cov [IsProbabilityMeasure μ] {h c : Ω → ℝ}
    (hh : MemLp h 2 μ) (hc : MemLp c 2 μ) (hcov : 0 < cov[h, c; μ]) (ζ : ℝ) :
    Var[controlVariate h c μ ζ; μ] < Var[h; μ] ↔
      ζ ∈ Set.Ioo (-2 * cov[h, c; μ] / Var[c; μ]) 0 := by
  have hvc : 0 < Var[c; μ] := (variance_pos_of_covariance_ne_zero hh hc hcov.ne').2
  rw [variance_controlVariate hh hc ζ, Set.mem_Ioo]
  have hquad : Var[h; μ] + ζ ^ 2 * Var[c; μ] + 2 * ζ * cov[h, c; μ] < Var[h; μ] ↔
      ζ * (ζ * Var[c; μ] + 2 * cov[h, c; μ]) < 0 := by
    constructor <;> intro h <;> nlinarith
  rw [hquad]
  constructor
  · intro hmul
    rcases mul_neg_iff.1 hmul with ⟨hζpos, hlin⟩ | ⟨hζneg, hlin⟩
    · nlinarith
    · refine ⟨?_, hζneg⟩
      rw [div_lt_iff₀ hvc]
      linarith
  · rintro ⟨hlo, hhi⟩
    rw [div_lt_iff₀ hvc] at hlo
    exact mul_neg_of_neg_of_pos hhi (by linarith)

/-- Symmetric strict variance-reduction range for negatively correlated control variates:
when `Cov(h, c) < 0`, `Var(h_new(ζ)) < Var(h)` iff `ζ ∈ (0, -2 Cov(h, c) / Var(c))`. -/
theorem variance_controlVariate_lt_iff_of_neg_cov [IsProbabilityMeasure μ] {h c : Ω → ℝ}
    (hh : MemLp h 2 μ) (hc : MemLp c 2 μ) (hcov : cov[h, c; μ] < 0) (ζ : ℝ) :
    Var[controlVariate h c μ ζ; μ] < Var[h; μ] ↔
      ζ ∈ Set.Ioo 0 (-2 * cov[h, c; μ] / Var[c; μ]) := by
  have hvc : 0 < Var[c; μ] := (variance_pos_of_covariance_ne_zero hh hc hcov.ne).2
  rw [variance_controlVariate hh hc ζ, Set.mem_Ioo]
  have hquad : Var[h; μ] + ζ ^ 2 * Var[c; μ] + 2 * ζ * cov[h, c; μ] < Var[h; μ] ↔
      ζ * (ζ * Var[c; μ] + 2 * cov[h, c; μ]) < 0 := by
    constructor <;> intro h <;> nlinarith
  rw [hquad]
  constructor
  · intro hmul
    rcases mul_neg_iff.1 hmul with ⟨hζpos, hlin⟩ | ⟨hζneg, hlin⟩
    · refine ⟨hζpos, ?_⟩
      rw [lt_div_iff₀ hvc]
      linarith
    · nlinarith
  · rintro ⟨hlo, hhi⟩
    rw [lt_div_iff₀ hvc] at hhi
    exact mul_neg_of_pos_of_neg hlo (by linarith)

/-- Exact condition for the paper's empirical choice `ζ = -1` (`main.tex:304, 311`) to strictly
reduce variance: `Var(h_new(-1)) < Var(h) ↔ Var(c) < 2 Cov(h, c)`. -/
theorem variance_controlVariate_neg_one_lt_iff [IsProbabilityMeasure μ] {h c : Ω → ℝ}
    (hh : MemLp h 2 μ) (hc : MemLp c 2 μ) :
    Var[controlVariate h c μ (-1); μ] < Var[h; μ] ↔ Var[c; μ] < 2 * cov[h, c; μ] := by
  rw [variance_controlVariate hh hc (-1)]
  constructor <;> intro h <;> linarith

/-- Exact zero-variance limit when `|ρ_{h,c}| = 1` (`main.tex:274`). -/
theorem variance_controlVariate_optimal_eq_zero_of_abs_correlation_eq_one
    [IsProbabilityMeasure μ] {h c : Ω → ℝ}
    (hh : MemLp h 2 μ) (hc : MemLp c 2 μ) (hvh : 0 < Var[h; μ]) (hvc : 0 < Var[c; μ])
    (hρ : |correlation h c μ| = 1) :
    Var[controlVariate h c μ (optimalCoeff h c μ); μ] = 0 := by
  rw [variance_controlVariate_optimal_eq hh hc hvh hvc]
  have hsq : correlation h c μ ^ 2 = 1 := by
    rw [← sq_abs, hρ, one_pow]
  rw [hsq]
  ring

/-- **Limiting zero variance as `|ρ| → 1`** (`main.tex:274`): for any sequence of square-integrable
control variates `c_n` with `0 < Var(c_n)` whose absolute correlation `|ρ_{h, c_n}|` converges to
`1`, the optimal control-variate variance `Var(h_new(ζ*_n))` converges to `0`. -/
theorem tendsto_variance_controlVariate_optimal_zero [IsProbabilityMeasure μ] {h : Ω → ℝ}
    (hh : MemLp h 2 μ) (hvh : 0 < Var[h; μ]) {c : ℕ → Ω → ℝ}
    (hc : ∀ n, MemLp (c n) 2 μ) (hvc : ∀ n, 0 < Var[c n; μ])
    (hρ : Tendsto (fun n ↦ |correlation h (c n) μ|) atTop (𝓝 1)) :
    Tendsto (fun n ↦ Var[controlVariate h (c n) μ (optimalCoeff h (c n) μ); μ])
      atTop (𝓝 0) := by
  have heq : (fun n ↦ Var[controlVariate h (c n) μ (optimalCoeff h (c n) μ); μ]) =
      fun n ↦ (1 - |correlation h (c n) μ| ^ 2) * Var[h; μ] := by
    ext n
    rw [sq_abs, variance_controlVariate_optimal_eq hh (hc n) hvh (hvc n)]
  rw [heq]
  have hlim : Tendsto (fun n ↦ (1 - |correlation h (c n) μ| ^ 2) * Var[h; μ]) atTop
      (𝓝 ((1 - (1 : ℝ) ^ 2) * Var[h; μ])) :=
    ((tendsto_const_nhds.sub (hρ.pow 2)).mul tendsto_const_nhds)
  simpa using hlim

end General

/-- Non-vacuity witness for `control_variate_lemma` and `variance_controlVariate_lt_iff_of_pos_cov`
on a concrete 3-outcome uniform probability space `Fin 3` with non-proportional correlated random
variables `h = ![0, 1, 3]` and `c = ![0, 1, 2]` (exhibiting `0 < Cov(h, c)`, `|ρ| < 1`, strict
variance reduction at `ζ*`, and strict variance reduction at `ζ = -1`). -/
theorem nonvacuity_control_variate :
    ∃ (μ : Measure (Fin 3)) (_ : IsProbabilityMeasure μ) (h c : Fin 3 → ℝ),
      MemLp h 2 μ ∧ MemLp c 2 μ ∧
      0 < cov[h, c; μ] ∧
      |correlation h c μ| < 1 ∧
      μ[controlVariate h c μ (optimalCoeff h c μ)] = μ[h] ∧
      Var[controlVariate h c μ (optimalCoeff h c μ); μ] < Var[h; μ] ∧
      Var[controlVariate h c μ (-1); μ] < Var[h; μ] := by
  let μ : Measure (Fin 3) := ((1 : ℝ≥0∞) / 3) • Measure.count
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
    change (1 / 3 : ℝ≥0∞) * (3 : ℝ≥0∞) = 1
    rw [one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hint_eq : ∀ f : Fin 3 → ℝ, ∫ ω, f ω ∂μ = (1 / 3 : ℝ) * (f 0 + f 1 + f 2) := by
    intro f
    rw [integral_smul_measure]
    have hc_int : ∫ ω, f ω ∂Measure.count = f 0 + f 1 + f 2 := by
      rw [integral_count, Fin.sum_univ_three]
    rw [hc_int]
    simp [smul_eq_mul]
  have hmemLp : ∀ f : Fin 3 → ℝ, MemLp f 2 μ := fun f ↦ by
    have hbd : ∃ C : ℝ, ∀ ω : Fin 3, ‖f ω‖ ≤ C :=
      ⟨max (‖f 0‖) (max (‖f 1‖) (‖f 2‖)), fun ω ↦ by
        fin_cases ω <;> simp [le_max_iff]⟩
    obtain ⟨C, hC⟩ := hbd
    exact (memLp_top_of_bound (Measurable.aestronglyMeasurable (measurable_of_finite f)) C
      (Eventually.of_forall hC)).mono_exponent le_top
  let h : Fin 3 → ℝ := ![0, 1, 3]
  let c : Fin 3 → ℝ := ![0, 1, 2]
  have hh : MemLp h 2 μ := hmemLp h
  have hc : MemLp c 2 μ := hmemLp c
  have hEh : μ[h] = 4 / 3 := by
    rw [hint_eq]
    simp [h]
    norm_num
  have hEc : μ[c] = 1 := by
    rw [hint_eq]
    simp [c]
    norm_num
  have hVh : Var[h; μ] = 14 / 9 := by
    rw [variance_eq_integral hh.aemeasurable, hint_eq, hEh]
    simp [h]
    norm_num
  have hVc : Var[c; μ] = 2 / 3 := by
    rw [variance_eq_integral hc.aemeasurable, hint_eq, hEc]
    simp [c]
    norm_num
  have hCov : cov[h, c; μ] = 1 := by
    rw [covariance, hint_eq, hEh, hEc]
    simp [h, c]
    norm_num
  have hlem := control_variate_lemma hh hc (by rw [hCov]; norm_num)
  refine ⟨μ, hprob, h, c, hh, hc, by rw [hCov]; norm_num, ?_, hlem.1, hlem.2.1, ?_⟩
  · rw [correlation, hCov, hVh, hVc, abs_div, abs_one]
    have hdenPos : 0 < Real.sqrt (14 / 9) * Real.sqrt (2 / 3) :=
      mul_pos (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_pos.2 (by norm_num))
    rw [abs_of_pos hdenPos, div_lt_one hdenPos]
    have hsq : (1 : ℝ) ^ 2 < (Real.sqrt (14 / 9) * Real.sqrt (2 / 3)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [hdenPos]
  · rw [variance_controlVariate_neg_one_lt_iff hh hc, hVc, hCov]
    norm_num

end Papers.arxiv_2405_00285
