module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Falcó, Rebecca M. Crossley, Ruth E.
   Baker, "Travelling waves in a minimal go-or-grow model of cell invasion", arXiv:2404.11251,
   https://arxiv.org/abs/2404.11251. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Monotone.Defs
public import Papers.arxiv_2404_11251.Dispersion
public import Papers.arxiv_2404_11251.FastLimit
public import Papers.arxiv_2404_11251.Model
public import Papers.arxiv_2404_11251.TravelingWave

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Synthesis and Joint Non-Vacuity Witnesses (`arXiv:2404.11251`)

This module formalizes in Lean with standard axioms joint multi-module synthesis witnesses
connecting the minimal go-or-grow PDE model (`Model`), its fast-switching limit (`FastLimit`), the
linearized dispersion relation (`Dispersion`), and nonlinear travelling wave steady states and
connecting fronts (`TravelingWave`) across all concrete benchmark regimes of Carles Falcó,
Rebecca M. Crossley, and Ruth E. Baker, *Travelling waves in a minimal go-or-grow model of cell
invasion* (`arXiv:2404.11251`).

Specifically, we prove joint witnesses for:

* **Constant switching (`γ₁ = 1 / 2`, `γ₂ = 1`)**: monotonicity, exact steady-state
  classification (`(0, 0)` and `(2 / 3, 1 / 3)`), PDE steady state on `ℝ^d × [0, ∞)`,
  quasi-steady equilibrium fractions, dispersion slope `1 / 3 > 0` at `σ = 1`, minimum speed
  `c_min < 1` attained at `σ* ∈ (0, 1)` with a strictly positive exponential linear wave, and
  Fisher–KPP fast-limit front and planar PDE lift at threshold `2 √2 / 3 < 1`.
* **Constant + linear switching (`γ₁ = 1 / 2`, `Γ₂(ρ) = (3 / 2) ρ`)**: monotonicity, steady-state
  classification (`(0, 0)` and `(3 / 4, 1 / 4)`), PDE steady state, dispersion minimum
  `c_min = √(2 / 3) < 1` at `σ* = √(3 / 2) > 1`, and degenerate diffusivity `D(0) = 0`,
  `D'(0) = 6`, `D(ρ) - 6 ρ = O(ρ²)`, `D ≥ 0`, `r' ≤ 0`.
* **Bounded-range linear decreasing + linear (`Γ₁(ρ) = (1 / 2)(1 - ρ)`, `Γ₂(ρ) = (3 / 2) ρ`)**:
  monotonicity and nonnegativity on `[0, 1]` versus failure on `[0, ∞)`, boundary steady state
  `(1, 0)` and PDE solution, dispersion minimum `√(2 / 3) < 1`, and explicit effective
  diffusivity `D(ρ) = 6 ρ (1 + ρ) / (1 + 2 ρ)²` on `[0, 1]` with `D(0) = 0`, `D'(0) = 6`,
  `D ≥ 0`, `r' ≤ 0`.
* **Hill-type switching (`γ₁ = 1 / 2`, `β = 3 / 2`, `k = 1 / 2`)**: monotonicity, steady-state
  classification (`(0, 0)` and `(12 / 13, 1 / 13)`), PDE steady state, dispersion minimum
  `√(2 / 3) < 1`, and quadratic diffusivity vanishing `D(ρ) = O(ρ²)` with `D ≥ 0`, `r' ≤ 0`.
* **Logistic front benchmark (`Γ₁ = 1 / 2`, `Γ₂ = 0`)**: monotonicity, strictly decreasing
  connecting front `(0, (1 + exp (z / c))⁻¹)` for any `c > 0`, exact speed integral
  `c = ∫ U₂ (1 - U₂)`, planar wave PDE solution and total-density equation on `ℝ^d × [0, ∞)`,
  and spatially homogeneous logistic PDE solution `(0, (1 + exp (-t))⁻¹)`.
* **Balanced critical-speed benchmark (`γ₁ = γ₂ = 1 / 2`, `θ = 1 / 2`)**: unique minimizer
  `σ* = 1` attaining `c_min = 1` with `c'(1) = 0`, matching the fast-limit Fisher–KPP threshold
  `2 √((1 / 2)(1 - 1 / 2)) = 1`, critical front, and planar `IsFastLimitSol` lift.
* **Fast-scaling dispersion convergence and non-degenerate spatial instantiation**: `ε → 0⁺`
  dispersion convergence for `(γ₁, γ₂) = (1 / 2, 1)` and explicit positive-dimension planar
  wave witnesses.

## Main declarations

* `Papers.arxiv_2404_11251.benchmarkA_const_half_one_witness`
* `Papers.arxiv_2404_11251.benchmarkB_const_linear_witness`
* `Papers.arxiv_2404_11251.benchmarkC_oneSub_linear_witness`
* `Papers.arxiv_2404_11251.benchmarkD_hill_witness`
* `Papers.arxiv_2404_11251.logistic_benchmark_witness`
* `Papers.arxiv_2404_11251.balanced_critical_speed_witness`
* `Papers.arxiv_2404_11251.benchmarkA_fast_scaling_witness`
* `Papers.arxiv_2404_11251.positive_dim_planar_wave_witness`

## Source correspondence

Synthesizes Sections 2, 2.1, 3, 3.1, and 3.2 together with the concrete switching pairs of
Figures 1 and 2 of `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_11251

open Asymptotics Filter InnerProductSpace MeasureTheory Set
open scoped Laplacian Topology

/-! ### Private synthesis helpers -/

private lemma isGoOrGrowSol_of_steadyState {d : ℕ} {Γ₁ Γ₂ : ℝ → ℝ} {u₁ u₂ : ℝ}
    (h : IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂) :
    IsGoOrGrowSol Γ₁ Γ₂ (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ u₁)
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ u₂) :=
  (isGoOrGrowSol_const_iff Γ₁ Γ₂ u₁ u₂).mpr ⟨h.nonneg_one, h.nonneg_two, h.balance, h.logistic⟩

private lemma exists_pos_exp_ansatz_isLinearTW_dispSpeed {γ₁ γ₂ σ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hσ : 0 < σ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      IsLinearTW γ₁ γ₂ (dispSpeed γ₁ γ₂ σ)
        (fun z ↦ A * Real.exp (-σ * z)) (fun z ↦ B * Real.exp (-σ * z)) := by
  obtain ⟨A, B, hA_nn, hB_nn, hne, htw⟩ :=
    exists_nonneg_exp_ansatz_isLinearTW_dispSpeed hγ₁.le hγ₂.le hσ
  have hmul : (dispMatrix γ₁ γ₂ (dispSpeed γ₁ γ₂ σ) σ).mulVec ![A, B] = 0 :=
    (exp_ansatz_isLinearTW_iff γ₁ γ₂ (dispSpeed γ₁ γ₂ σ) σ A B).mp htw
  rw [dispMatrix_mulVec] at hmul
  have hr0 : (-dispSpeed γ₁ γ₂ σ * σ + σ ^ 2 - γ₁) * A + γ₂ * B = 0 := by
    simpa using congrFun hmul 0
  have hr1 : γ₁ * A + (-dispSpeed γ₁ γ₂ σ * σ + 1 - γ₂) * B = 0 := by
    simpa using congrFun hmul 1
  have hA_ne : A ≠ 0 := by
    intro hA
    rw [hA, mul_zero, zero_add] at hr0
    have hB : B = 0 := (mul_eq_zero.mp hr0).resolve_left hγ₂.ne'
    rcases hne with h | h
    · exact h hA
    · exact h hB
  have hB_ne : B ≠ 0 := by
    intro hB
    rw [hB, mul_zero, add_zero] at hr1
    have hA : A = 0 := (mul_eq_zero.mp hr1).resolve_left hγ₁.ne'
    rcases hne with h | h
    · exact h hA
    · exact h hB
  exact ⟨A, B, lt_of_le_of_ne hA_nn hA_ne.symm, lt_of_le_of_ne hB_nn hB_ne.symm, htw⟩

private lemma dispersion_half_zero :
    dispMinSpeed (1 / 2) 0 = 1 / Real.sqrt (3 / 2) ∧
      1 / Real.sqrt (3 / 2) = Real.sqrt (2 / 3) ∧
      Real.sqrt (2 / 3) < 1 ∧
      1 < Real.sqrt (3 / 2) ∧
      dispSpeed (1 / 2) 0 (Real.sqrt (3 / 2)) = dispMinSpeed (1 / 2) 0 ∧
      ∀ σ ∈ Ioi (0 : ℝ),
        dispSpeed (1 / 2) 0 (Real.sqrt (3 / 2)) ≤ dispSpeed (1 / 2) 0 σ := by
  have hmin : dispMinSpeed (1 / 2) 0 = 1 / Real.sqrt (3 / 2) := by
    rw [dispMinSpeed_gamma2_zero (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hsqrt_eq : 1 / Real.sqrt (3 / 2) = Real.sqrt (2 / 3) := by
    rw [one_div, ← Real.sqrt_inv]
    norm_num
  have hlt_one : Real.sqrt (2 / 3) < 1 := by
    calc
      Real.sqrt (2 / 3) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1 := Real.sqrt_one
  have hgt_one : 1 < Real.sqrt (3 / 2) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (3 / 2) := Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hat : dispSpeed (1 / 2) 0 (Real.sqrt (3 / 2)) = dispMinSpeed (1 / 2) 0 := by
    have hs := dispSpeed_gamma2_zero_at_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hs
    rw [hs, hmin]
  refine ⟨hmin, hsqrt_eq, hlt_one, hgt_one, hat, fun σ hσ ↦ ?_⟩
  rw [hat]
  exact dispMinSpeed_le (by norm_num) le_rfl hσ

/-! ### Benchmark (a): Constant switching `Γ₁ = 1 / 2`, `Γ₂ = 1` -/

section BenchmarkA

/-- Joint synthesis witness for constant switching rates `Γ₁(ρ) = 1 / 2` and `Γ₂(ρ) = 1`,
connecting monotonicity, steady-state classification and coexistence PDE solution in `ℝ^d`,
quasi-steady equilibrium fractions, dispersion relation with positive linear wave at a sub-unit
minimizer `σ* ∈ (0, 1)`, and fast-limit Fisher–KPP travelling fronts and planar PDE lifts. -/
theorem benchmarkA_const_half_one_witness (d : ℕ) :
    let Γ₁ : ℝ → ℝ := constSwitching (1 / 2)
    let Γ₂ : ℝ → ℝ := constSwitching 1
    IsMonotoneSwitching Γ₁ Γ₂ ∧
      (∀ u₁ u₂ : ℝ, IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂ ↔
        (u₁ = 0 ∧ u₂ = 0) ∨ (u₁ = 2 / 3 ∧ u₂ = 1 / 3)) ∧
      IsGoOrGrowSteadyState Γ₁ Γ₂ (2 / 3) (1 / 3) ∧
      IsGoOrGrowSol Γ₁ Γ₂
        (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 2 / 3)
        (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 1 / 3) ∧
      (quasiSteady₁ Γ₁ Γ₂ 1 = 2 / 3 ∧ quasiSteady₂ Γ₁ Γ₂ 1 = 1 / 3) ∧
      dispSpeed (1 / 2) 1 1 = 1 ∧
      deriv (dispSpeed (1 / 2) 1) 1 = 1 / 3 ∧
      0 < deriv (dispSpeed (1 / 2) 1) 1 ∧
      dispMinSpeed (1 / 2) 1 < 1 ∧
      (∃ σ_star ∈ Ioo (0 : ℝ) 1,
        dispSpeed (1 / 2) 1 σ_star = dispMinSpeed (1 / 2) 1 ∧
        (∀ σ ∈ Ioi (0 : ℝ), dispSpeed (1 / 2) 1 σ_star ≤ dispSpeed (1 / 2) 1 σ) ∧
        ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
          IsLinearTW (1 / 2) 1 (dispSpeed (1 / 2) 1 σ_star)
            (fun z ↦ A * Real.exp (-σ_star * z)) (fun z ↦ B * Real.exp (-σ_star * z))) ∧
      (effectiveDiffusivity Γ₁ Γ₂ = fun _ ↦ 2 / 3) ∧
      (∀ ρ : ℝ, effectiveProliferation Γ₁ Γ₂ ρ * ρ = (1 / 3) * (ρ * (1 - ρ))) ∧
      2 * Real.sqrt ((2 / 3 : ℝ) * (1 - 2 / 3)) = 2 * Real.sqrt 2 / 3 ∧
      2 * Real.sqrt 2 / 3 < 1 ∧
      (∃ U : ℝ → ℝ, IsFKPPDiffTravelingFront (2 / 3) 1 U ∧ U 0 = 1 / 2 ∧
        ∀ r : EuclideanSpace ℝ (Fin d), ‖r‖ = 1 → IsFastLimitSol Γ₁ Γ₂ (planarWave U r 1)) := by
  intro Γ₁ Γ₂
  have hmono : IsMonotoneSwitching Γ₁ Γ₂ :=
    isMonotoneSwitching_const (by norm_num) (by norm_num)
  have hss : IsGoOrGrowSteadyState Γ₁ Γ₂ (2 / 3) (1 / 3) :=
    (isGoOrGrowSteadyState_const_half_one_iff (2 / 3) (1 / 3)).mpr (Or.inr ⟨rfl, rfl⟩)
  have hsol : IsGoOrGrowSol Γ₁ Γ₂
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 2 / 3)
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 1 / 3) :=
    isGoOrGrowSol_of_steadyState hss
  have hqs₁ : quasiSteady₁ Γ₁ Γ₂ 1 = 2 / 3 := by
    rw [quasiSteady₁_apply, fastFrac₁_const]
    norm_num
  have hqs₂ : quasiSteady₂ Γ₁ Γ₂ 1 = 1 / 3 := by
    rw [quasiSteady₂_apply, fastFrac₂_const]
    norm_num
  have hc1 : dispSpeed (1 / 2) 1 1 = 1 := dispSpeed_at_one (by norm_num) (by norm_num)
  have hdc1 : deriv (dispSpeed (1 / 2) 1) 1 = 1 / 3 := by
    rw [deriv_dispSpeed_at_one (by norm_num : (0 : ℝ) < 1 / 2 + 1)]
    norm_num
  obtain ⟨σ_star, hσ_mem, hσ_eq, hmin_lt⟩ :=
    exists_dispSpeed_minimizer_lt_one_of_lt (γ₁ := 1 / 2) (γ₂ := 1)
      (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have hσ_min : ∀ σ ∈ Ioi (0 : ℝ), dispSpeed (1 / 2) 1 σ_star ≤ dispSpeed (1 / 2) 1 σ := by
    intro σ hσ
    rw [hσ_eq]
    exact dispMinSpeed_le (by norm_num) (by norm_num) hσ
  obtain ⟨A, B, hA_pos, hB_pos, htw⟩ :=
    exists_pos_exp_ansatz_isLinearTW_dispSpeed (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1) hσ_mem.1
  have hD_eq : effectiveDiffusivity Γ₁ Γ₂ = fun _ ↦ 2 / 3 := by
    funext ρ
    rw [effectiveDiffusivity_constSwitching]
    norm_num
  have hr_eq : ∀ ρ : ℝ, effectiveProliferation Γ₁ Γ₂ ρ * ρ = (1 / 3) * (ρ * (1 - ρ)) := by
    intro ρ
    rw [effectiveProliferation_constSwitching (by norm_num)]
    ring
  have hthresh_eq : 2 * Real.sqrt ((2 / 3 : ℝ) * (1 - 2 / 3)) = 2 * Real.sqrt 2 / 3 := by
    have hprod : (2 / 3 : ℝ) * (1 - 2 / 3) = 2 / 3 ^ 2 := by norm_num
    rw [hprod, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hthresh_lt : 2 * Real.sqrt ((2 / 3 : ℝ) * (1 - 2 / 3)) < 1 :=
    fkppDiffMinSpeed_lt_one_of_ne_half (by norm_num) (by norm_num) (by norm_num)
  have hthresh_lt' : 2 * Real.sqrt 2 / 3 < 1 := hthresh_eq ▸ hthresh_lt
  obtain ⟨U, hU, hU0⟩ := exists_isFKPPDiffTravelingFront_of_ge (by norm_num : (0 : ℝ) < 2 / 3)
    (by norm_num : (2 / 3 : ℝ) < 1) hthresh_lt.le
  have hfast : ∀ r : EuclideanSpace ℝ (Fin d), ‖r‖ = 1 →
      IsFastLimitSol Γ₁ Γ₂ (planarWave U r 1) := by
    intro r hr
    have hsol_fkpp : IsFKPPDiffSol (2 / 3) (planarWave U r 1) := by
      simpa [planarWave_def] using hU.to_isFKPPDiffSol hr
    have htheta : (1 : ℝ) / (1 / 2 + 1) = 2 / 3 := by norm_num
    rw [isFastLimitSol_constSwitching_iff (by norm_num), htheta]
    exact hsol_fkpp
  refine ⟨hmono, isGoOrGrowSteadyState_const_half_one_iff, hss, hsol, ⟨hqs₁, hqs₂⟩, hc1, hdc1,
    by linarith, hmin_lt, ⟨σ_star, hσ_mem, hσ_eq, hσ_min, A, B, hA_pos, hB_pos, htw⟩,
    hD_eq, hr_eq, hthresh_eq, hthresh_lt', ⟨U, hU, hU0, hfast⟩⟩

end BenchmarkA

/-! ### Benchmark (b): Constant `Γ₁ = 1 / 2` and linear `Γ₂(ρ) = (3 / 2) ρ` -/

section BenchmarkB

/-- Joint synthesis witness for constant `Γ₁(ρ) = 1 / 2` and linear `Γ₂(ρ) = (3 / 2) ρ`,
connecting monotonicity, steady-state classification (`(0, 0)` and `(3 / 4, 1 / 4)`), PDE steady
state in `ℝ^d`, quasi-steady fractions, dispersion minimum `c_min = √(2 / 3) < 1` attained at
`σ* = √(3 / 2) > 1`, and degenerate fast-limit diffusivity `D(0) = 0`, `D'(0) = 6`,
`D(ρ) - 6 ρ = O(ρ²)`, `D ≥ 0`, and `r' ≤ 0` on `[0, 1]`. -/
theorem benchmarkB_const_linear_witness (d : ℕ) :
    let Γ₁ : ℝ → ℝ := constSwitching (1 / 2)
    let Γ₂ : ℝ → ℝ := linearSwitching (3 / 2)
    IsMonotoneSwitching Γ₁ Γ₂ ∧
      (∀ u₁ u₂ : ℝ, IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂ ↔
        (u₁ = 0 ∧ u₂ = 0) ∨ (u₁ = 3 / 4 ∧ u₂ = 1 / 4)) ∧
      IsGoOrGrowSteadyState Γ₁ Γ₂ (3 / 4) (1 / 4) ∧
      IsGoOrGrowSol Γ₁ Γ₂
        (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 3 / 4)
        (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 1 / 4) ∧
      (quasiSteady₁ Γ₁ Γ₂ 1 = 3 / 4 ∧ quasiSteady₂ Γ₁ Γ₂ 1 = 1 / 4) ∧
      (Γ₁ 0 = 1 / 2 ∧ Γ₂ 0 = 0 ∧
        dispMinSpeed (1 / 2) 0 = 1 / Real.sqrt (3 / 2) ∧
        1 / Real.sqrt (3 / 2) = Real.sqrt (2 / 3) ∧
        Real.sqrt (2 / 3) < 1 ∧
        1 < Real.sqrt (3 / 2) ∧
        dispSpeed (1 / 2) 0 (Real.sqrt (3 / 2)) = dispMinSpeed (1 / 2) 0 ∧
        ∀ σ ∈ Ioi (0 : ℝ),
          dispSpeed (1 / 2) 0 (Real.sqrt (3 / 2)) ≤ dispSpeed (1 / 2) 0 σ) ∧
      effectiveDiffusivity Γ₁ Γ₂ 0 = 0 ∧
      deriv (effectiveDiffusivity Γ₁ Γ₂) 0 = 6 ∧
      (fun ρ ↦ effectiveDiffusivity Γ₁ Γ₂ ρ - 6 * ρ) =O[𝓝 0] (fun ρ ↦ ρ ^ 2) ∧
      (∀ ρ ≥ 0, 0 ≤ effectiveDiffusivity Γ₁ Γ₂ ρ) ∧
      AntitoneOn (effectiveProliferation Γ₁ Γ₂) (Icc 0 1) ∧
      (∀ ρ ∈ Icc (0 : ℝ) 1, deriv (effectiveProliferation Γ₁ Γ₂) ρ ≤ 0) := by
  intro Γ₁ Γ₂
  have hmono : IsMonotoneSwitching Γ₁ Γ₂ :=
    isMonotoneSwitching_const_linear (by norm_num) (by norm_num)
  have hss : IsGoOrGrowSteadyState Γ₁ Γ₂ (3 / 4) (1 / 4) :=
    (isGoOrGrowSteadyState_const_half_linear_iff (3 / 4) (1 / 4)).mpr (Or.inr ⟨rfl, rfl⟩)
  have hsol : IsGoOrGrowSol Γ₁ Γ₂
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 3 / 4)
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 1 / 4) :=
    isGoOrGrowSol_of_steadyState hss
  have hqs₁ : quasiSteady₁ Γ₁ Γ₂ 1 = 3 / 4 := by
    dsimp only [Γ₁, Γ₂]
    rw [quasiSteady₁_apply, fastFrac₁_apply, constSwitching_apply, linearSwitching_apply]
    norm_num
  have hqs₂ : quasiSteady₂ Γ₁ Γ₂ 1 = 1 / 4 := by
    dsimp only [Γ₁, Γ₂]
    rw [quasiSteady₂_apply, fastFrac₂_apply, constSwitching_apply, linearSwitching_apply]
    norm_num
  obtain ⟨hD0, hD'0, hDO, hD_nn, hr_deriv⟩ := fastLimit_const_linear_witness
  refine ⟨hmono, isGoOrGrowSteadyState_const_half_linear_iff, hss, hsol, ⟨hqs₁, hqs₂⟩,
    ⟨constSwitching_apply (1 / 2) 0, linearSwitching_zero (3 / 2), dispersion_half_zero⟩,
    hD0, hD'0, hDO, hD_nn, hmono.antitoneOn_effectiveProliferation_Icc, hr_deriv⟩

end BenchmarkB

/-! ### Benchmark (c): Bounded-range linear `Γ₁ = (1 / 2)(1 - ρ)` and linear `Γ₂ = (3 / 2) ρ` -/

section BenchmarkC

/-- Joint synthesis witness for `Γ₁(ρ) = (1 / 2) (1 - ρ)` and `Γ₂(ρ) = (3 / 2) ρ`, showing
switching nonnegativity and monotonicity on `[0, 1]` versus failure on `[0, ∞)`, boundary
steady state `(1, 0)` and constant PDE solution in `ℝ^d`, dispersion minimum `√(2 / 3) < 1`,
and explicit fast-limit diffusivity `D(ρ) = 6 ρ (1 + ρ) / (1 + 2 ρ)²` on `[0, 1]` with
`D(0) = 0`, `D'(0) = 6`, `D(ρ) - 6 ρ = O(ρ²)`, `D ≥ 0`, and `r' ≤ 0` on `[0, 1]`. -/
theorem benchmarkC_oneSub_linear_witness (d : ℕ) :
    let Γ₁ : ℝ → ℝ := oneSubSwitching (1 / 2)
    let Γ₂ : ℝ → ℝ := linearSwitching (3 / 2)
    ((∀ ρ ∈ Icc (0 : ℝ) 1, 0 ≤ Γ₁ ρ ∧ 0 ≤ Γ₂ ρ) ∧
        AntitoneOn Γ₁ (Icc 0 1) ∧ MonotoneOn Γ₂ (Icc 0 1) ∧
        ¬ IsMonotoneSwitching Γ₁ Γ₂) ∧
      (∀ u₁ u₂ : ℝ, IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂ ↔
        (u₁ = 0 ∧ u₂ = 0) ∨ (u₁ = 1 ∧ u₂ = 0)) ∧
      IsGoOrGrowSteadyState Γ₁ Γ₂ 1 0 ∧
      IsGoOrGrowSol Γ₁ Γ₂
        (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 1)
        (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 0) ∧
      (quasiSteady₁ Γ₁ Γ₂ 1 = 1 ∧ quasiSteady₂ Γ₁ Γ₂ 1 = 0) ∧
      (Γ₁ 0 = 1 / 2 ∧ Γ₂ 0 = 0 ∧ dispMinSpeed (1 / 2) 0 = Real.sqrt (2 / 3) ∧
        Real.sqrt (2 / 3) < 1 ∧ 1 < Real.sqrt (3 / 2) ∧
        dispSpeed (1 / 2) 0 (Real.sqrt (3 / 2)) = dispMinSpeed (1 / 2) 0) ∧
      effectiveDiffusivity Γ₁ Γ₂ 0 = 0 ∧
      deriv (effectiveDiffusivity Γ₁ Γ₂) 0 = 6 ∧
      (fun ρ ↦ effectiveDiffusivity Γ₁ Γ₂ ρ - 6 * ρ) =O[𝓝 0] (fun ρ ↦ ρ ^ 2) ∧
      (∀ ρ : ℝ, effectiveDiffusivity Γ₁ Γ₂ ρ = 6 * ρ * (1 + ρ) / (1 + 2 * ρ) ^ 2) ∧
      (∀ ρ ∈ Icc (0 : ℝ) 1, 0 ≤ effectiveDiffusivity Γ₁ Γ₂ ρ) ∧
      AntitoneOn (effectiveProliferation Γ₁ Γ₂) (Icc 0 1) ∧
      (∀ ρ ∈ Icc (0 : ℝ) 1, deriv (effectiveProliferation Γ₁ Γ₂) ρ ≤ 0) := by
  intro Γ₁ Γ₂
  obtain ⟨hnn_Icc, hanti_Icc, hmono_Icc⟩ :=
    oneSub_linear_switching_on_Icc (γ₁ := 1 / 2) (β := 3 / 2) (by norm_num) (by norm_num)
  have hnot_mono : ¬ IsMonotoneSwitching Γ₁ Γ₂ :=
    not_isMonotoneSwitching_oneSub (by norm_num : (0 : ℝ) < 1 / 2) Γ₂
  have hss : IsGoOrGrowSteadyState Γ₁ Γ₂ 1 0 :=
    (isGoOrGrowSteadyState_oneSub_half_linear_iff 1 0).mpr (Or.inr ⟨rfl, rfl⟩)
  have hsol : IsGoOrGrowSol Γ₁ Γ₂
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 1)
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 0) :=
    isGoOrGrowSol_of_steadyState hss
  have hqs₁ : quasiSteady₁ Γ₁ Γ₂ 1 = 1 := by
    dsimp only [Γ₁, Γ₂]
    rw [quasiSteady₁_apply, fastFrac₁_apply, oneSubSwitching_one, linearSwitching_apply]
    norm_num
  have hqs₂ : quasiSteady₂ Γ₁ Γ₂ 1 = 0 := by
    dsimp only [Γ₁, Γ₂]
    rw [quasiSteady₂_apply, fastFrac₂_apply, oneSubSwitching_one, linearSwitching_apply]
    norm_num
  have hD0 : effectiveDiffusivity Γ₁ Γ₂ 0 = 0 :=
    effectiveDiffusivity_zero_of_gamma2_zero (linearSwitching_zero (3 / 2))
  have hcd₁ : ContDiffAt ℝ 3 Γ₁ 0 := (contDiff_oneSubSwitching (1 / 2)).contDiffAt
  have hcd₂ : ContDiffAt ℝ 3 Γ₂ 0 := (contDiff_linearSwitching (3 / 2)).contDiffAt
  have hΓ₁0 : Γ₁ 0 = 1 / 2 := oneSubSwitching_zero (1 / 2)
  have hΓ₂0 : Γ₂ 0 = 0 := linearSwitching_zero (3 / 2)
  have hD'0 : deriv (effectiveDiffusivity Γ₁ Γ₂) 0 = 6 := by
    rw [deriv_effectiveDiffusivity_zero (hcd₁.of_le (by norm_num)) (hcd₂.of_le (by norm_num))
      hΓ₂0 (by rw [hΓ₁0]; norm_num), deriv_linearSwitching, hΓ₁0]
    norm_num
  have hDO : (fun ρ ↦ effectiveDiffusivity Γ₁ Γ₂ ρ - 6 * ρ) =O[𝓝 0] (fun ρ ↦ ρ ^ 2) := by
    have hO := effectiveDiffusivity_isBigO_sq hcd₁ hcd₂ hΓ₂0 (by rw [hΓ₁0]; norm_num)
    rw [deriv_linearSwitching, hΓ₁0] at hO
    norm_num at hO
    exact hO
  have hD_eq : ∀ ρ : ℝ, effectiveDiffusivity Γ₁ Γ₂ ρ = 6 * ρ * (1 + ρ) / (1 + 2 * ρ) ^ 2 := by
    intro ρ
    dsimp only [Γ₁, Γ₂]
    rw [effectiveDiffusivity_apply, deriv_oneSubSwitching, deriv_linearSwitching,
      oneSubSwitching_apply, linearSwitching_apply]
    by_cases hden : (1 / 2 : ℝ) * (1 - ρ) + 3 / 2 * ρ = 0
    · have hρ : ρ = -(1 / 2) := by linarith
      rw [hρ]
      norm_num
    · have hsum : (1 / 2 : ℝ) * (1 - ρ) + 3 / 2 * ρ = (1 + 2 * ρ) / 2 := by ring
      have hden2 : 1 + 2 * ρ ≠ 0 := by intro h; apply hden; linarith
      rw [hsum]
      field_simp [hden2]
      ring
  have hD_nn : ∀ ρ ∈ Icc (0 : ℝ) 1, 0 ≤ effectiveDiffusivity Γ₁ Γ₂ ρ := by
    intro ρ hρ
    exact effectiveDiffusivity_nonneg_of_deriv (hnn_Icc ρ hρ).1 (hnn_Icc ρ hρ).2
      (by rw [deriv_oneSubSwitching]; norm_num) (by rw [deriv_linearSwitching]; norm_num) hρ.1
  have hr_anti : AntitoneOn (effectiveProliferation Γ₁ Γ₂) (Icc 0 1) :=
    antitoneOn_effectiveProliferation_Icc hnn_Icc hanti_Icc hmono_Icc
  have hr_deriv : ∀ ρ ∈ Icc (0 : ℝ) 1, deriv (effectiveProliferation Γ₁ Γ₂) ρ ≤ 0 := by
    intro ρ hρ
    have hsum : Γ₁ ρ + Γ₂ ρ ≠ 0 := by
      dsimp only [Γ₁, Γ₂]
      rw [oneSubSwitching_apply, linearSwitching_apply]
      linarith [hρ.1]
    exact deriv_effectiveProliferation_nonpos_of_deriv (hnn_Icc ρ hρ).1 (hnn_Icc ρ hρ).2
      (by rw [deriv_oneSubSwitching]; norm_num) (by rw [deriv_linearSwitching]; norm_num)
      hρ.2 (hasDerivAt_oneSubSwitching (1 / 2) ρ).differentiableAt
      (hasDerivAt_linearSwitching (3 / 2) ρ).differentiableAt hsum
  obtain ⟨hmin, hsqrt_eq, hlt_one, hgt_one, hat, _⟩ := dispersion_half_zero
  refine ⟨⟨hnn_Icc, hanti_Icc, hmono_Icc, hnot_mono⟩, isGoOrGrowSteadyState_oneSub_half_linear_iff,
    hss, hsol, ⟨hqs₁, hqs₂⟩, ⟨hΓ₁0, hΓ₂0, hmin.trans hsqrt_eq, hlt_one, hgt_one, hat⟩,
    hD0, hD'0, hDO, hD_eq, hD_nn, hr_anti, hr_deriv⟩

end BenchmarkC

/-! ### Benchmark (d): Hill-type switching (`γ₁ = 1 / 2`, `β = 3 / 2`, `k = 1 / 2`) -/

section BenchmarkD

/-- Joint synthesis witness for the Hill-type pair `Γ₁(ρ) = (1 / 2)(1 - ρ² / (1 / 4 + ρ²))` and
`Γ₂(ρ) = (3 / 2) ρ² / (1 / 4 + ρ²)`, connecting `IsMonotoneSwitching`, steady-state
classification (`(0, 0)` and `(12 / 13, 1 / 13)`), PDE steady state in `ℝ^d`, quasi-steady
fractions, dispersion minimum `√(2 / 3) < 1`, and quadratic diffusivity vanishing
`D(ρ) = O(ρ²)` with `D ≥ 0` on `[0, ∞)` and `r' ≤ 0` on `[0, 1]`. -/
theorem benchmarkD_hill_witness (d : ℕ) :
    let Γ₁ : ℝ → ℝ := hillDecSwitching (1 / 2) (1 / 2)
    let Γ₂ : ℝ → ℝ := hillIncSwitching (3 / 2) (1 / 2)
    IsMonotoneSwitching Γ₁ Γ₂ ∧
      (∀ u₁ u₂ : ℝ, IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂ ↔
        (u₁ = 0 ∧ u₂ = 0) ∨ (u₁ = 12 / 13 ∧ u₂ = 1 / 13)) ∧
      IsGoOrGrowSteadyState Γ₁ Γ₂ (12 / 13) (1 / 13) ∧
      IsGoOrGrowSol Γ₁ Γ₂
        (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 12 / 13)
        (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 1 / 13) ∧
      (quasiSteady₁ Γ₁ Γ₂ 1 = 12 / 13 ∧ quasiSteady₂ Γ₁ Γ₂ 1 = 1 / 13) ∧
      (Γ₁ 0 = 1 / 2 ∧ Γ₂ 0 = 0 ∧ dispMinSpeed (1 / 2) 0 = Real.sqrt (2 / 3) ∧
        Real.sqrt (2 / 3) < 1 ∧ 1 < Real.sqrt (3 / 2) ∧
        dispSpeed (1 / 2) 0 (Real.sqrt (3 / 2)) = dispMinSpeed (1 / 2) 0) ∧
      effectiveDiffusivity Γ₁ Γ₂ 0 = 0 ∧
      effectiveDiffusivity Γ₁ Γ₂ =O[𝓝 0] (fun ρ ↦ ρ ^ 2) ∧
      (∀ ρ ≥ 0, 0 ≤ effectiveDiffusivity Γ₁ Γ₂ ρ) ∧
      AntitoneOn (effectiveProliferation Γ₁ Γ₂) (Icc 0 1) ∧
      (∀ ρ ∈ Icc (0 : ℝ) 1, deriv (effectiveProliferation Γ₁ Γ₂) ρ ≤ 0) := by
  intro Γ₁ Γ₂
  have hmono : IsMonotoneSwitching Γ₁ Γ₂ :=
    isMonotoneSwitching_hill (by norm_num) (by norm_num) (by norm_num)
  have hss : IsGoOrGrowSteadyState Γ₁ Γ₂ (12 / 13) (1 / 13) :=
    (isGoOrGrowSteadyState_hill_benchmark_iff (12 / 13) (1 / 13)).mpr (Or.inr ⟨rfl, rfl⟩)
  have hsol : IsGoOrGrowSol Γ₁ Γ₂
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 12 / 13)
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 1 / 13) :=
    isGoOrGrowSol_of_steadyState hss
  have hqs₁ : quasiSteady₁ Γ₁ Γ₂ 1 = 12 / 13 := by
    dsimp only [Γ₁, Γ₂]
    rw [quasiSteady₁_apply, fastFrac₁_apply, hillDecSwitching_apply, hillIncSwitching_apply]
    norm_num
  have hqs₂ : quasiSteady₂ Γ₁ Γ₂ 1 = 1 / 13 := by
    dsimp only [Γ₁, Γ₂]
    rw [quasiSteady₂_apply, fastFrac₂_apply, hillDecSwitching_apply, hillIncSwitching_apply]
    norm_num
  obtain ⟨hD0, hDO, hD_nn, hr_deriv⟩ := fastLimit_hill_witness
  obtain ⟨hmin, hsqrt_eq, hlt_one, hgt_one, hat, _⟩ := dispersion_half_zero
  refine ⟨hmono, isGoOrGrowSteadyState_hill_benchmark_iff, hss, hsol, ⟨hqs₁, hqs₂⟩,
    ⟨hillDecSwitching_zero (1 / 2) (1 / 2), hillIncSwitching_zero (3 / 2) (1 / 2),
      hmin.trans hsqrt_eq, hlt_one, hgt_one, hat⟩,
    hD0, hDO, hD_nn, hmono.antitoneOn_effectiveProliferation_Icc, hr_deriv⟩

end BenchmarkD

/-! ### Logistic front benchmark (`Γ₁ = 1 / 2`, `Γ₂ = 0`) -/

section LogisticBenchmark

/-- Joint synthesis witness for `Γ₁(ρ) = 1 / 2` and `Γ₂(ρ) = 0`, connecting monotonicity, the
explicit strictly decreasing connecting front `(0, (1 + exp (z / c))⁻¹)` for any `c > 0`, the
exact integral speed identity `c = ∫ U₂ (1 - U₂)`, planar wave PDE solutions and their total
density evolution equation on `ℝ^d × [0, ∞)`, and the spatially uniform logistic PDE solution
`(0, (1 + exp (-t))⁻¹)`. -/
theorem logistic_benchmark_witness {d : ℕ} {c : ℝ} (hc : 0 < c) :
    let Γ₁ : ℝ → ℝ := constSwitching (1 / 2)
    let Γ₂ : ℝ → ℝ := constSwitching 0
    let U₂ : ℝ → ℝ := fun z ↦ (1 + Real.exp (z / c))⁻¹
    IsMonotoneSwitching Γ₁ Γ₂ ∧
      IsGoOrGrowConnectingFront Γ₁ Γ₂ c 0 1 (fun _ ↦ 0) U₂ ∧
      StrictAnti U₂ ∧
      (∀ z : ℝ, U₂ z ∈ Ioo 0 1) ∧
      U₂ 0 = 1 / 2 ∧
      Integrable (fun z ↦ U₂ z * (1 - U₂ z)) ∧
      c = ∫ z : ℝ, U₂ z * (1 - U₂ z) ∧
      (∀ r : EuclideanSpace ℝ (Fin d), ‖r‖ = 1 →
        IsGoOrGrowSol Γ₁ Γ₂ (planarWave (fun _ ↦ 0) r c) (planarWave U₂ r c) ∧
        ∀ t ≥ 0, ∀ x,
          deriv (fun s ↦ planarWave (fun _ ↦ 0) r c s x + planarWave U₂ r c s x) t =
            Δ (planarWave (fun _ ↦ 0) r c t) x +
              planarWave U₂ r c t x *
                (1 - (planarWave (fun _ ↦ 0) r c t x + planarWave U₂ r c t x))) ∧
      IsGoOrGrowSol Γ₁ Γ₂
        (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 0)
        (fun t (_ : EuclideanSpace ℝ (Fin d)) ↦ (1 + Real.exp (-t))⁻¹) := by
  intro Γ₁ Γ₂ U₂
  have hmono : IsMonotoneSwitching Γ₁ Γ₂ := isMonotoneSwitching_const (by norm_num) le_rfl
  have hcf : IsGoOrGrowConnectingFront Γ₁ Γ₂ c 0 1 (fun _ ↦ 0) U₂ :=
    isGoOrGrowConnectingFront_logistic Γ₁ hc
  have hU₂_anti : StrictAnti U₂ := by
    intro a b hab
    have hpos_a : 0 < 1 + Real.exp (a / c) := by positivity
    have hpos_b : 0 < 1 + Real.exp (b / c) := by positivity
    have hexp : Real.exp (a / c) < Real.exp (b / c) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hab hc)
    exact (inv_lt_inv₀ hpos_b hpos_a).mpr (by linarith)
  have hU₂_Ioo : ∀ z : ℝ, U₂ z ∈ Ioo 0 1 := fun z ↦
    ⟨by positivity, inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos (z / c)))⟩
  have hU₂_zero : U₂ 0 = 1 / 2 := by
    simp only [U₂, zero_div, Real.exp_zero]
    norm_num
  obtain ⟨hint, hspeed⟩ := isGoOrGrowConnectingFront_logistic_integral Γ₁ hc
  have hplanar : ∀ r : EuclideanSpace ℝ (Fin d), ‖r‖ = 1 →
      IsGoOrGrowSol Γ₁ Γ₂ (planarWave (fun _ ↦ 0) r c) (planarWave U₂ r c) ∧
      ∀ t ≥ 0, ∀ x,
        deriv (fun s ↦ planarWave (fun _ ↦ 0) r c s x + planarWave U₂ r c s x) t =
          Δ (planarWave (fun _ ↦ 0) r c t) x +
            planarWave U₂ r c t x *
              (1 - (planarWave (fun _ ↦ 0) r c t x + planarWave U₂ r c t x)) := by
    intro r hr
    have hsol := isGoOrGrowConnectingFront_logistic_planarWave Γ₁ hc hr
    exact ⟨hsol, fun t ht x ↦ hsol.totalDensity_pde ht x⟩
  have hunif : IsGoOrGrowSol Γ₁ Γ₂
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 0)
      (fun t (_ : EuclideanSpace ℝ (Fin d)) ↦ (1 + Real.exp (-t))⁻¹) :=
    isGoOrGrowSol_logistic_inv_one_add_exp (fun _ _ ↦ rfl)
  exact ⟨hmono, hcf, hU₂_anti, hU₂_Ioo, hU₂_zero, hint, hspeed, hplanar, hunif⟩

end LogisticBenchmark

/-! ### Balanced-rates / critical-speed witness (`γ₁ = γ₂ = 1 / 2`, `θ = 1 / 2`) -/

section BalancedCritical

/-- Joint synthesis witness for balanced constant switching rates `Γ₁ = Γ₂ = 1 / 2` (`θ = 1 / 2`),
showing that `σ* = 1` is the unique global minimizer attaining `dispMinSpeed (1 / 2) (1 / 2) = 1`
with zero dispersion slope at `σ = 1`, matching the fast-limit Fisher–KPP threshold
`2 √((1 / 2)(1 - 1 / 2)) = 1`, critical travelling front, and planar `IsFastLimitSol` lift. -/
theorem balanced_critical_speed_witness (d : ℕ) :
    let Γ₁ : ℝ → ℝ := constSwitching (1 / 2)
    let Γ₂ : ℝ → ℝ := constSwitching (1 / 2)
    IsMonotoneSwitching Γ₁ Γ₂ ∧
      (∀ u₁ u₂ : ℝ, IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂ ↔
        (u₁ = 0 ∧ u₂ = 0) ∨ (u₁ = 1 / 2 ∧ u₂ = 1 / 2)) ∧
      IsGoOrGrowSteadyState Γ₁ Γ₂ (1 / 2) (1 / 2) ∧
      IsGoOrGrowSol Γ₁ Γ₂
        (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 1 / 2)
        (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 1 / 2) ∧
      dispMinSpeed (1 / 2) (1 / 2) = 1 ∧
      dispSpeed (1 / 2) (1 / 2) 1 = 1 ∧
      deriv (dispSpeed (1 / 2) (1 / 2)) 1 = 0 ∧
      (∀ σ ∈ Ioi (0 : ℝ), dispSpeed (1 / 2) (1 / 2) 1 ≤ dispSpeed (1 / 2) (1 / 2) σ) ∧
      (∀ σ > 0, (∀ τ ∈ Ioi (0 : ℝ),
        dispSpeed (1 / 2) (1 / 2) σ ≤ dispSpeed (1 / 2) (1 / 2) τ) → σ = 1) ∧
      (∀ σ > 0, dispSpeed (1 / 2) (1 / 2) σ = 1 ↔ σ = 1) ∧
      (effectiveDiffusivity Γ₁ Γ₂ = fun _ ↦ 1 / 2) ∧
      (∀ ρ : ℝ, effectiveProliferation Γ₁ Γ₂ ρ * ρ = (1 / 2) * (ρ * (1 - ρ))) ∧
      2 * Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 ∧
      sInf (fastLimitSpeed (1 / 2) '' Ioi 0) = 1 ∧
      (∃ U : ℝ → ℝ, IsFKPPDiffTravelingFront (1 / 2) 1 U ∧ U 0 = 1 / 2 ∧
        ∀ r : EuclideanSpace ℝ (Fin d), ‖r‖ = 1 → IsFastLimitSol Γ₁ Γ₂ (planarWave U r 1)) := by
  intro Γ₁ Γ₂
  have hmono : IsMonotoneSwitching Γ₁ Γ₂ := isMonotoneSwitching_const (by norm_num) (by norm_num)
  have hss_iff : ∀ u₁ u₂ : ℝ, IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂ ↔
      (u₁ = 0 ∧ u₂ = 0) ∨ (u₁ = 1 / 2 ∧ u₂ = 1 / 2) := by
    intro u₁ u₂
    rw [isGoOrGrowSteadyState_const_iff (by norm_num) (by norm_num)]
    norm_num
  have hss : IsGoOrGrowSteadyState Γ₁ Γ₂ (1 / 2) (1 / 2) :=
    (hss_iff (1 / 2) (1 / 2)).mpr (Or.inr ⟨rfl, rfl⟩)
  have hsol : IsGoOrGrowSol Γ₁ Γ₂
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 1 / 2)
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 1 / 2) :=
    isGoOrGrowSol_of_steadyState hss
  have hcmin : dispMinSpeed (1 / 2) (1 / 2) = 1 := dispMinSpeed_eq_one_of_eq (by norm_num)
  have hc1 : dispSpeed (1 / 2) (1 / 2) 1 = 1 := dispSpeed_at_one (by norm_num) (by norm_num)
  have hdc1 : deriv (dispSpeed (1 / 2) (1 / 2)) 1 = 0 := by
    rw [deriv_dispSpeed_at_one (by norm_num : (0 : ℝ) < 1 / 2 + 1 / 2)]
    norm_num
  have hmin1 : ∀ σ ∈ Ioi (0 : ℝ),
      dispSpeed (1 / 2) (1 / 2) 1 ≤ dispSpeed (1 / 2) (1 / 2) σ := fun σ hσ ↦ by
    rw [hc1]
    exact one_le_dispSpeed_of_eq (by norm_num) hσ
  have huniq : ∀ σ > 0, (∀ τ ∈ Ioi (0 : ℝ),
      dispSpeed (1 / 2) (1 / 2) σ ≤ dispSpeed (1 / 2) (1 / 2) τ) → σ = 1 := fun σ hσ hmin ↦
    eq_one_of_isMin_dispSpeed_eq (by norm_num) hσ hmin
  have heq1 : ∀ σ > 0, dispSpeed (1 / 2) (1 / 2) σ = 1 ↔ σ = 1 := fun σ hσ ↦ by
    constructor
    · intro h
      by_contra hne
      linarith [one_lt_dispSpeed_of_eq_ne (by norm_num : (0 : ℝ) ≤ 1 / 2) hσ hne]
    · rintro rfl
      exact hc1
  have hD_eq : effectiveDiffusivity Γ₁ Γ₂ = fun _ ↦ 1 / 2 := by
    funext ρ
    rw [effectiveDiffusivity_constSwitching]
    norm_num
  have hr_eq : ∀ ρ : ℝ, effectiveProliferation Γ₁ Γ₂ ρ * ρ = (1 / 2) * (ρ * (1 - ρ)) := by
    intro ρ
    rw [effectiveProliferation_constSwitching (by norm_num)]
    ring
  have hthresh : 2 * Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsInf : sInf (fastLimitSpeed (1 / 2) '' Ioi 0) = 1 := by
    rw [sInf_fastLimitSpeed (by norm_num) (by norm_num), hthresh]
  obtain ⟨U, hU, hU0⟩ := exists_isFKPPDiffTravelingFront_of_ge (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hthresh.le
  have hfast : ∀ r : EuclideanSpace ℝ (Fin d), ‖r‖ = 1 →
      IsFastLimitSol Γ₁ Γ₂ (planarWave U r 1) := by
    intro r hr
    have hsol_fkpp : IsFKPPDiffSol (1 / 2) (planarWave U r 1) := by
      simpa [planarWave_def] using hU.to_isFKPPDiffSol hr
    have htheta : (1 / 2 : ℝ) / (1 / 2 + 1 / 2) = 1 / 2 := by norm_num
    rw [isFastLimitSol_constSwitching_iff (by norm_num), htheta]
    exact hsol_fkpp
  refine ⟨hmono, hss_iff, hss, hsol, hcmin, hc1, hdc1, hmin1, huniq, heq1,
    hD_eq, hr_eq, hthresh, hsInf, ⟨U, hU, hU0, hfast⟩⟩

end BalancedCritical

/-! ### Fast-scaling dispersion convergence and positive-dimension planar witnesses -/

section FastScalingAndSpatialWitnesses

/-- Fast-switching scaling witness for `γ₁ = 1 / 2`, `γ₂ = 1` (`θ = 2 / 3`): as `ε → 0⁺`, the
dispersion relation `dispSpeed ((1 / 2) / ε) (1 / ε) σ` converges pointwise to the single-population
dispersion profile `fastLimitSpeed (2 / 3) σ`, while at the optimal spatial decay rate
`σ* = √((1 / 2) / 1) = √(1 / 2)` the minimum speed is bounded above by a quantity converging to
`2 √2 / 3 < 1`. -/
theorem benchmarkA_fast_scaling_witness :
    (∀ σ > 0, Tendsto (fun ε : ℝ ↦ dispSpeed ((1 / 2) / ε) (1 / ε) σ) (𝓝[>] 0)
      (𝓝 (fastLimitSpeed (2 / 3) σ))) ∧
    (∀ ε > 0, dispMinSpeed ((1 / 2) / ε) (1 / ε) ≤
      dispSpeed ((1 / 2) / ε) (1 / ε) (Real.sqrt (1 / 2))) ∧
    Tendsto (fun ε : ℝ ↦ dispSpeed ((1 / 2) / ε) (1 / ε) (Real.sqrt (1 / 2))) (𝓝[>] 0)
      (𝓝 (2 * Real.sqrt 2 / 3)) := by
  have htheta : (1 : ℝ) / (1 / 2 + 1) = 2 / 3 := by norm_num
  have hthresh : 2 * Real.sqrt ((2 / 3 : ℝ) * (1 - 2 / 3)) = 2 * Real.sqrt 2 / 3 := by
    have hprod : (2 / 3 : ℝ) * (1 - 2 / 3) = 2 / 3 ^ 2 := by norm_num
    rw [hprod, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  obtain ⟨hbnd, hlim⟩ := dispMinSpeed_fast_limit_bound (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1)
  rw [show (1 / 2 : ℝ) / 1 = 1 / 2 by norm_num] at hbnd hlim
  rw [htheta, hthresh] at hlim
  refine ⟨fun σ hσ ↦ ?_, fun ε hε ↦ hbnd hε, hlim⟩
  have h := tendsto_dispSpeed_fast_limit_theta (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 2 + 1) hσ
  rwa [htheta] at h

/-- Non-vacuous positive-dimension spatial instantiation: in every spatial dimension `d ≥ 1`
(`[NeZero d]`), unit propagation directions exist and realize explicit planar-wave `IsFastLimitSol`
and logistic `IsGoOrGrowSol` PDE solutions for the constant-switching benchmarks. -/
theorem positive_dim_planar_wave_witness (d : ℕ) [NeZero d] {c : ℝ} (hc : 0 < c) :
    let r : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    ‖r‖ = 1 ∧
      (∃ U : ℝ → ℝ, IsFKPPDiffTravelingFront (2 / 3) 1 U ∧
        IsFastLimitSol (constSwitching (1 / 2)) (constSwitching 1) (planarWave U r 1)) ∧
      (∃ U : ℝ → ℝ, IsFKPPDiffTravelingFront (1 / 2) 1 U ∧
        IsFastLimitSol (constSwitching (1 / 2)) (constSwitching (1 / 2)) (planarWave U r 1)) ∧
      IsGoOrGrowSol (constSwitching (1 / 2)) (constSwitching 0)
        (planarWave (fun _ ↦ 0) r c)
        (planarWave (fun z ↦ (1 + Real.exp (z / c))⁻¹) r c) := by
  intro r
  have hr : ‖r‖ = 1 := by simp [r]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, U₁, hU₁, _, hfast₁⟩ :=
    benchmarkA_const_half_one_witness d
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, U₂, hU₂, _, hfast₂⟩ :=
    balanced_critical_speed_witness d
  obtain ⟨_, _, _, _, _, _, _, hlog, _⟩ := logistic_benchmark_witness (d := d) hc
  exact ⟨hr, ⟨U₁, hU₁, hfast₁ r hr⟩, ⟨U₂, hU₂, hfast₂ r hr⟩, (hlog r hr).1⟩

end FastScalingAndSpatialWitnesses

end Papers.arxiv_2404_11251
