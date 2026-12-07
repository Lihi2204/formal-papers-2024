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

public import Papers.arxiv_2403_11443.QueueStationary

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Counterexample and Sharp Repair for Stationary Departure-Time Queue Comparison

In Section 2.2.2 (`_main.tex` line 312, `arXiv:2403.11443v2`),
Banerjee, Erera, and Toriello compare the departure-time discrete-time Markov chain of the
standard `M/D/1` queue `𝒬` (`md1DepartureKernel lam₁`, stationary distribution
`\bm{\psi} = md1StationaryDist lam₁`) against the modified partial-initial-job `M/D/1` queue `𝒬'`
(`partialMD1DepartureKernel lam₁ g`, stationary distribution
`\bm{\omega} = partialMD1StationaryDist lam₁ g`) with excursion overshoot density
`g = excursionOvershootDensity lam₁ lam₂`.

Line 312 argues that pathwise domination of queue lengths upon departures implies the pointwise
stationary inequality `\omega_i \le \psi_i` for all `i \ge 1`, and hence
`\sum_{i=1}^\infty i \omega_i \le \sum_{i=1}^\infty i \psi_i`. Because `𝒬'` shifts stationary
mass downward toward low states (`0` and `1`), stochastic tail domination
`\omega([k, \infty)) \le \psi([k, \infty))` holds for every `k : ℕ`, preserving the first-moment
inequality, whereas the pointwise inequality `\omega_i \le \psi_i` is false at `i = 1` under all
standing assumptions of the paper (`\beta = 1`, `0 < \lambda_1 < 1`, `0 < \lambda_2`,
`1 < \lambda_1 + \lambda_2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.11443».integral_excursionOvershootDensity_mul_exp_neg`,
  `Papers.«arxiv-2403.11443».partialMD1ZeroMeasure_excursionOvershootDensity_zero`:
  exact closed-form idle-exit zero-arrival probability of `𝒬'` under `excursionOvershootDensity`.
- `Papers.«arxiv-2403.11443».partialMD1StationaryDist_excursionOvershootDensity_zero`,
  `Papers.«arxiv-2403.11443».partialMD1StationaryDist_excursionOvershootDensity_one_of_ne`:
  closed-form low-state stationary probabilities `\omega_0` and `\omega_1` under
  `excursionOvershootDensity`.
- `Papers.«arxiv-2403.11443».erratum_line312_counterexample`:
  concrete counterexample (`\lambda_1 = 9 / 10`, `\lambda_2 = 1 / 5`, `\beta = 1`) satisfying all
  standing assumptions where `\psi_1 < \omega_1`, refuting `\forall i \ge 1, \omega_i \le \psi_i`.
- `Papers.«arxiv-2403.11443».erratum_line312_repaired`:
  sharp repaired stationary tail stochastic domination and first-moment domination for `𝒬'` vs `𝒬`
  under `excursionOvershootDensity`.

## Source correspondence

- `_main.tex` (`arXiv:2403.11443v2`):
  - Section 2.2.2 (`_main.tex` line 312) and Appendix `\ref{queue_appendix}` (`_main.tex`
    lines 683–725).

## Formalization notes

Formalizes the genuine excursion-overshoot counterexample (`\psi_1 < \omega_1` at
`\lambda_1 = 9 / 10`, `\lambda_2 = 1 / 5`) and sharp stochastic-tail / first-moment repair for
the pointwise stationary probability claim `\omega_i \le \psi_i` at `_main.tex` line 312.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2403_11443

/-! ### 1. Closed-Form Low-State Formulas Under the Excursion Overshoot Density -/

private theorem strictMonoOn_mul_exp_neg :
    StrictMonoOn (fun t : ℝ ↦ t * Real.exp (-t)) (Set.Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
    (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_neg x).exp
  have hd : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t)) ((1 - x) * Real.exp (-x)) x := by
    convert h1.mul h2 using 1
    ring
  rw [hd.deriv]
  exact mul_pos (sub_pos.mpr hx.2) (Real.exp_pos _)

/-- Closed-form Laplace integral `∫ u in 0..1, g(u) * exp(-u * lam₁)` for the excursion overshoot
density `g = excursionOvershootDensity lam₁ lam₂` whenever `1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)`. -/
theorem integral_excursionOvershootDensity_mul_exp_neg {lam₁ lam₂ : ℝ≥0}
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∫ u in (0 : ℝ)..1, excursionOvershootDensity lam₁ lam₂ u * Real.exp (-u * (lam₁ : ℝ)) =
      if excursionRate 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1 = (lam₁ : ℝ) then
        excursionRoot 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1
      else
        (((lam₁ + lam₂ : ℝ≥0) : ℝ) * Real.exp (-(lam₁ : ℝ)) -
            excursionRoot 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1) /
          (excursionRate 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1 - (lam₁ : ℝ)) := by
  set r : ℝ := ((lam₁ + lam₂ : ℝ≥0) : ℝ)
  set ν : ℝ := excursionRoot 0 r 1
  set κ : ℝ := excursionRate 0 r 1
  have hr_pos : 0 < r := zero_lt_one.trans hgt
  have hint_eq :
      (fun u : ℝ ↦ excursionOvershootDensity lam₁ lam₂ u * Real.exp (-u * (lam₁ : ℝ))) =
        fun u : ℝ ↦ r * Real.exp (-κ) * Real.exp ((κ - (lam₁ : ℝ)) * u) := by
    ext u
    rw [excursionOvershootDensity_def]
    change r * Real.exp (-κ * (1 - u)) * Real.exp (-u * (lam₁ : ℝ)) =
      r * Real.exp (-κ) * Real.exp ((κ - (lam₁ : ℝ)) * u)
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hint_eq]
  split_ifs with hκ
  · simp only [hκ, sub_self, zero_mul, Real.exp_zero, mul_one, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, one_mul]
    rw [← hκ, exp_neg_excursionRate_unit hgt]
    change r * (ν / r) = ν
    field_simp [hr_pos.ne']
  · set δ : ℝ := κ - (lam₁ : ℝ)
    have hδ : δ ≠ 0 := sub_ne_zero.mpr hκ
    let F : ℝ → ℝ := fun u ↦ (r * Real.exp (-κ) / δ) * Real.exp (δ * u)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (r * Real.exp (-κ) * Real.exp (δ * u)) u := fun u _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ δ * t) δ u := by
        simpa using (hasDerivAt_id u).const_mul δ
      refine (hlin.exp.const_mul (r * Real.exp (-κ) / δ)).congr_deriv ?_
      field_simp [hδ]
    have hcont : Continuous (fun u : ℝ ↦ r * Real.exp (-κ) * Real.exp (δ * u)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    dsimp [F]
    rw [mul_one, mul_zero, Real.exp_zero, mul_one]
    have hexp_sum : Real.exp (-κ) * Real.exp δ = Real.exp (-(lam₁ : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [δ]
      ring
    have hr_exp : r * Real.exp (-κ) = ν := by
      rw [exp_neg_excursionRate_unit hgt]
      change r * (ν / r) = ν
      field_simp [hr_pos.ne']
    calc
      r * Real.exp (-κ) / δ * Real.exp δ - r * Real.exp (-κ) / δ
        = (r * (Real.exp (-κ) * Real.exp δ) - r * Real.exp (-κ)) / δ := by ring
      _ = (r * Real.exp (-(lam₁ : ℝ)) - ν) / δ := by rw [hexp_sum, hr_exp]

/-- Exact idle-exit zero-arrival probability `(partialMD1ZeroMeasure lam₁ g).real {0}` for the
excursion overshoot density `g = excursionOvershootDensity lam₁ lam₂` when `1 < lam₁ + lam₂`. -/
theorem partialMD1ZeroMeasure_excursionOvershootDensity_zero {lam₁ lam₂ : ℝ≥0}
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    (partialMD1ZeroMeasure lam₁ (excursionOvershootDensity lam₁ lam₂)).real {0} =
      if excursionRate 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1 = (lam₁ : ℝ) then
        excursionRoot 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1
      else
        (((lam₁ + lam₂ : ℝ≥0) : ℝ) * Real.exp (-(lam₁ : ℝ)) -
            excursionRoot 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1) /
          (excursionRate 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1 - (lam₁ : ℝ)) := by
  rw [partialMD1ZeroMeasure_real_singleton lam₁
    (fun u _ ↦ excursionOvershootDensity_nonneg lam₁ lam₂ u)
    (integrableOn_excursionOvershootDensity lam₁ lam₂)
    (integral_excursionOvershootDensity_eq_one hgt) 0]
  have hcongr : Set.EqOn
      (fun u : ℝ ↦ excursionOvershootDensity lam₁ lam₂ u *
        (poissonMeasure (u.toNNReal * lam₁)).real {0})
      (fun u : ℝ ↦ excursionOvershootDensity lam₁ lam₂ u * Real.exp (-u * (lam₁ : ℝ)))
      (Set.uIcc (0 : ℝ) 1) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    dsimp only
    rw [poissonMeasure_real_singleton, NNReal.coe_mul, Real.coe_toNNReal u hu.1]
    simp [neg_mul]
  rw [intervalIntegral.integral_congr hcongr]
  exact integral_excursionOvershootDensity_mul_exp_neg hgt

/-- Closed-form idle-state stationary probability `\omega_0` of the partial-initial-job `M/D/1`
chain under `excursionOvershootDensity lam₁ lam₂`. -/
theorem partialMD1StationaryDist_excursionOvershootDensity_zero {lam₁ lam₂ : ℝ≥0}
    (hpos : 0 < lam₁) (hlt : (lam₁ : ℝ) < 1) (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    (partialMD1StationaryDist lam₁ (excursionOvershootDensity lam₁ lam₂)).real {0} =
      (1 - (lam₁ : ℝ)) /
        (1 - (lam₁ : ℝ) +
          (lam₁ : ℝ) *
            ((((lam₁ + lam₂ : ℝ≥0) : ℝ) - 1) /
              excursionRate 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1)) := by
  rw [partialMD1StationaryDist_zero hpos hlt
    (fun u _ ↦ excursionOvershootDensity_nonneg lam₁ lam₂ u)
    (integrableOn_excursionOvershootDensity lam₁ lam₂)
    (integral_excursionOvershootDensity_eq_one hgt),
    integral_mul_excursionOvershootDensity_eq hgt]

/-- Closed-form state-`1` stationary probability `\omega_1` of the partial-initial-job `M/D/1`
chain under `excursionOvershootDensity lam₁ lam₂` whenever `excursionRoot 0 (lam₁ + lam₂) 1`
differs from `lam₂`. -/
theorem partialMD1StationaryDist_excursionOvershootDensity_one_of_ne {lam₁ lam₂ : ℝ≥0}
    (hpos : 0 < lam₁) (hlt : (lam₁ : ℝ) < 1) (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ))
    (hne : excursionRoot 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1 ≠ (lam₂ : ℝ)) :
    (partialMD1StationaryDist lam₁ (excursionOvershootDensity lam₁ lam₂)).real {1} =
      (partialMD1StationaryDist lam₁ (excursionOvershootDensity lam₁ lam₂)).real {0} *
        (((lam₂ : ℝ) * Real.exp (lam₁ : ℝ) - ((lam₁ + lam₂ : ℝ≥0) : ℝ)) /
          ((lam₂ : ℝ) - excursionRoot 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1)) := by
  set r : ℝ := ((lam₁ + lam₂ : ℝ≥0) : ℝ)
  set ν : ℝ := excursionRoot 0 r 1
  set κ : ℝ := excursionRate 0 r 1
  have hκ_sub : κ - (lam₁ : ℝ) = (lam₂ : ℝ) - ν := by
    dsimp [κ, ν, r]
    rw [excursionRate_def]
    ring
  have hκ_ne : κ ≠ (lam₁ : ℝ) := by
    intro heq
    apply hne
    linarith [hκ_sub]
  have hsub_ne : (lam₂ : ℝ) - ν ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [partialMD1StationaryDist_one hpos hlt
    (fun u _ ↦ excursionOvershootDensity_nonneg lam₁ lam₂ u)
    (integrableOn_excursionOvershootDensity lam₁ lam₂)
    (integral_excursionOvershootDensity_eq_one hgt),
    partialMD1ZeroMeasure_excursionOvershootDensity_zero hgt,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hκ_ne)]
  change (partialMD1StationaryDist lam₁ (excursionOvershootDensity lam₁ lam₂)).real {0} *
      (1 - (r * Real.exp (-(lam₁ : ℝ)) - ν) / (κ - (lam₁ : ℝ))) * Real.exp (lam₁ : ℝ) =
    (partialMD1StationaryDist lam₁ (excursionOvershootDensity lam₁ lam₂)).real {0} *
      (((lam₂ : ℝ) * Real.exp (lam₁ : ℝ) - r) / ((lam₂ : ℝ) - ν))
  rw [hκ_sub, mul_assoc]
  congr 1
  have hexp_mul : Real.exp (-(lam₁ : ℝ)) * Real.exp (lam₁ : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  field_simp [hsub_ne]
  calc
    ((lam₂ : ℝ) - ν - (r * Real.exp (-(lam₁ : ℝ)) - ν)) * Real.exp (lam₁ : ℝ)
      = (lam₂ : ℝ) * Real.exp (lam₁ : ℝ) -
          r * (Real.exp (-(lam₁ : ℝ)) * Real.exp (lam₁ : ℝ)) := by ring
    _ = (lam₂ : ℝ) * Real.exp (lam₁ : ℝ) - r := by rw [hexp_mul, mul_one]

/-! ### 2. Counterexample to Pointwise Stationary Domination at State `1` -/

private theorem exp_nine_tenths_le : Real.exp (9 / 10 : ℝ) ≤ 2467 / 1000 := by
  have hb := Real.exp_bound' (x := (9 / 10 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by decide)
  norm_num [Finset.sum_range_succ] at hb
  exact hb

private theorem excursionRoot_eleven_tenths_bounds :
    1 / 5 < excursionRoot 0 (11 / 10 : ℝ) 1 ∧ excursionRoot 0 (11 / 10 : ℝ) 1 < 91 / 100 := by
  set ν : ℝ := excursionRoot 0 (11 / 10 : ℝ) 1
  have hν_mem : ν ∈ Set.Ioo (0 : ℝ) 1 :=
    excursionRoot_mem_Ioo le_rfl zero_lt_one (by norm_num)
  have hν_spec : ν * Real.exp (-ν) = (11 / 10 : ℝ) * Real.exp (-(11 / 10 : ℝ)) := by
    have hs := excursionRoot_spec (lam₁ := 0) (lam₂ := (11 / 10 : ℝ)) (β := 1)
      le_rfl zero_lt_one (by norm_num)
    simpa only [zero_add, div_one] using hs
  constructor
  · by_contra! hle
    have hmono := strictMonoOn_mul_exp_neg.monotoneOn
      (Set.Ioo_subset_Icc_self hν_mem) ⟨by norm_num, by norm_num⟩ hle
    rw [hν_spec] at hmono
    have hmul := mul_le_mul_of_nonneg_right hmono (Real.exp_pos (11 / 10 : ℝ)).le
    have hlhs :
        (11 / 10 : ℝ) * Real.exp (-(11 / 10 : ℝ)) * Real.exp (11 / 10 : ℝ) = 11 / 10 := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hrhs : (1 / 5 : ℝ) * Real.exp (-(1 / 5 : ℝ)) * Real.exp (11 / 10 : ℝ) =
        (1 / 5 : ℝ) * Real.exp (9 / 10 : ℝ) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      norm_num
    rw [hlhs, hrhs] at hmul
    linarith [exp_nine_tenths_le]
  · by_contra! hge
    have hexp19 : (110 / 91 : ℝ) < Real.exp (19 / 100 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (19 / 100 : ℝ)) (by norm_num) 4
      norm_num [Finset.sum_range_succ] at hsum
      linarith
    have hmono := strictMonoOn_mul_exp_neg.monotoneOn
      ⟨by norm_num, by norm_num⟩ (Set.Ioo_subset_Icc_self hν_mem) hge
    rw [hν_spec] at hmono
    have hmul := mul_le_mul_of_nonneg_right hmono (Real.exp_pos (11 / 10 : ℝ)).le
    have hlhs : (91 / 100 : ℝ) * Real.exp (-(91 / 100 : ℝ)) * Real.exp (11 / 10 : ℝ) =
        (91 / 100 : ℝ) * Real.exp (19 / 100 : ℝ) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      norm_num
    have hrhs :
        (11 / 10 : ℝ) * Real.exp (-(11 / 10 : ℝ)) * Real.exp (11 / 10 : ℝ) = 11 / 10 := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hlhs, hrhs] at hmul
    linarith

/-- Concrete excursion-overshoot counterexample (`lam₁ = 9 / 10`, `lam₂ = 1 / 5`, rescaled
service rate `β = 1`) satisfying all standing stability and excursion assumptions while violating
the pointwise stationary probability bound at `i = 1`: `(md1StationaryDist lam₁).real {1}` is
strictly smaller than `(partialMD1StationaryDist lam₁ g).real {1}`. -/
theorem erratum_line312_counterexample :
    let lam₁ : ℝ≥0 := 9 / 10
    let lam₂ : ℝ≥0 := 1 / 5
    let g : ℝ → ℝ := excursionOvershootDensity lam₁ lam₂
    0 < lam₁ ∧
      0 < lam₂ ∧
      (lam₁ : ℝ) < 1 ∧
      1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ) ∧
      (md1StationaryDist lam₁).real {1} < (partialMD1StationaryDist lam₁ g).real {1} ∧
      ¬ (∀ i : ℕ, 1 ≤ i →
        (partialMD1StationaryDist lam₁ g).real {i} ≤ (md1StationaryDist lam₁).real {i}) := by
  intro lam₁ lam₂ g
  have hpos₁ : 0 < lam₁ := by norm_num [lam₁]
  have hpos₂ : 0 < lam₂ := by norm_num [lam₂]
  have hlt : (lam₁ : ℝ) < 1 := by norm_num [lam₁]
  have hr_eq : ((lam₁ + lam₂ : ℝ≥0) : ℝ) = 11 / 10 := by norm_num [lam₁, lam₂]
  have hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ) := by rw [hr_eq]; norm_num
  have hlam₁_coe : (lam₁ : ℝ) = 9 / 10 := by norm_num [lam₁]
  have hlam₂_coe : (lam₂ : ℝ) = 1 / 5 := by norm_num [lam₂]
  obtain ⟨hν_lo, hν_hi⟩ := excursionRoot_eleven_tenths_bounds
  set ν : ℝ := excursionRoot 0 (11 / 10 : ℝ) 1
  have hψ1_le : (md1StationaryDist lam₁).real {1} ≤ 1467 / 10000 := by
    rw [md1StationaryDist_one hpos₁ hlt, hlam₁_coe]
    linarith [exp_nine_tenths_le]
  have hω0_gt : 19 / 109 < (partialMD1StationaryDist lam₁ g).real {0} := by
    rw [partialMD1StationaryDist_excursionOvershootDensity_zero hpos₁ hlt hgt,
      hr_eq, hlam₁_coe, excursionRate_def]
    change (19 / 109 : ℝ) <
      (1 - 9 / 10) / (1 - 9 / 10 + 9 / 10 * ((11 / 10 - 1) / (0 + 11 / 10 - 1 * ν)))
    have hκ_gt : 19 / 100 < 0 + 11 / 10 - 1 * ν := by linarith
    have hdiv_lt : (11 / 10 - 1) / (0 + 11 / 10 - 1 * ν) < 10 / 19 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hden_pos : 0 < 1 - 9 / 10 + 9 / 10 * ((11 / 10 - 1) / (0 + 11 / 10 - 1 * ν)) := by
      have hnn : 0 ≤ (11 / 10 - 1) / (0 + 11 / 10 - 1 * ν) :=
        div_nonneg (by norm_num) (by linarith)
      linarith
    rw [lt_div_iff₀ hden_pos]
    linarith
  have hν_ne : excursionRoot 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1 ≠ (lam₂ : ℝ) := by
    rw [hr_eq, hlam₂_coe]
    linarith
  have hω1_gt : 57627 / 386950 < (partialMD1StationaryDist lam₁ g).real {1} := by
    rw [partialMD1StationaryDist_excursionOvershootDensity_one_of_ne hpos₁ hlt hgt hν_ne,
      hr_eq, hlam₁_coe, hlam₂_coe]
    change 57627 / 386950 <
      (partialMD1StationaryDist lam₁ g).real {0} *
        (((1 / 5 : ℝ) * Real.exp (9 / 10 : ℝ) - 11 / 10) / (1 / 5 - ν))
    have hfac_eq : (((1 / 5 : ℝ) * Real.exp (9 / 10 : ℝ) - 11 / 10) / (1 / 5 - ν)) =
        (11 / 10 - (1 / 5 : ℝ) * Real.exp (9 / 10 : ℝ)) / (ν - 1 / 5) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    rw [hfac_eq]
    have hfac_gt : 3033 / 3550 <
        (11 / 10 - (1 / 5 : ℝ) * Real.exp (9 / 10 : ℝ)) / (ν - 1 / 5) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith [exp_nine_tenths_le]
    have hmul : (19 / 109 : ℝ) * (3033 / 3550) <
        (partialMD1StationaryDist lam₁ g).real {0} *
          ((11 / 10 - (1 / 5 : ℝ) * Real.exp (9 / 10 : ℝ)) / (ν - 1 / 5)) :=
      mul_lt_mul'' hω0_gt hfac_gt (by norm_num) (by norm_num)
    linarith
  have hlt_one : (md1StationaryDist lam₁).real {1} < (partialMD1StationaryDist lam₁ g).real {1} :=
    by linarith
  exact ⟨hpos₁, hpos₂, hlt, hgt, hlt_one, fun hall ↦ (hall 1 le_rfl).not_gt hlt_one⟩

/-! ### 3. Sharp Repaired Stationary Tail and First-Moment Domination -/

/-- Sharp repaired stationary comparison between the partial-initial-job `M/D/1` chain `𝒬'` under
`g = excursionOvershootDensity lam₁ lam₂` and the standard `M/D/1` chain `𝒬`: for all
`0 < lam₁ < 1` and `1 < lam₁ + lam₂`, every stationary upper tail `Set.Ici k` of `𝒬'` is bounded
above by that of `𝒬`, both chains have finite stationary first moments, and the stationary mean
queue length of `𝒬'` is bounded above by that of `𝒬`. -/
theorem erratum_line312_repaired {lam₁ lam₂ : ℝ≥0} (hpos : 0 < lam₁) (hlt : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    let g : ℝ → ℝ := excursionOvershootDensity lam₁ lam₂
    (∀ k : ℕ,
      (partialMD1StationaryDist lam₁ g).real (Set.Ici k) ≤
        (md1StationaryDist lam₁).real (Set.Ici k)) ∧
      Summable (fun i : ℕ ↦ (partialMD1StationaryDist lam₁ g).real {i} * (i : ℝ)) ∧
      Summable (fun i : ℕ ↦ (md1StationaryDist lam₁).real {i} * (i : ℝ)) ∧
      (∑' i : ℕ, (partialMD1StationaryDist lam₁ g).real {i} * (i : ℝ)) ≤
        ∑' i : ℕ, (md1StationaryDist lam₁).real {i} * (i : ℝ) := by
  intro g
  have hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u :=
    fun u _ ↦ excursionOvershootDensity_nonneg lam₁ lam₂ u
  have hg_int : IntegrableOn g (Set.Ioc 0 1) := integrableOn_excursionOvershootDensity lam₁ lam₂
  have hg1 : ∫ u in (0 : ℝ)..1, g u = 1 := integral_excursionOvershootDensity_eq_one hgt
  exact ⟨partialMD1StationaryDist_Ici_le hpos hlt hg0 hg_int hg1,
    summable_mul_partialMD1StationaryDist hpos hlt hg0 hg_int hg1,
    summable_mul_md1StationaryDist hpos hlt,
    tsum_mul_partialMD1StationaryDist_le hpos hlt hg0 hg_int hg1⟩

end Papers.arxiv_2403_11443
