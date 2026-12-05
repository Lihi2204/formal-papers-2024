/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eduardo D. Sontag, "A concept of antifragility for dynamical systems", arXiv:2410.17953 (v2),
https://arxiv.org/abs/2410.17953v2. Original paper copyright (c) 2024 Eduardo D. Sontag, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases

/-!
# Logarithmic Rate, Parameterized ODEs, and Antifragility

This module formalizes Section 1 (Subsections 1.1–1.3) of Eduardo D. Sontag,
*A concept of antifragility for dynamical systems* (`arXiv:2410.17953v2`):

1. **Motivation — pulsed vs uniform protocols (Section 1.1)**:
   * One-dimensional periodic pulsed growth `pulsedPop` and average rate `avgRate` versus uniform
     average dose `uniformPop`, proving `pulsedPop_eq_exp_avgRate`, comparison equivalences
     `uniformPop_le_pulsedPop_iff` / `pulsedPop_le_uniformPop_iff`, and midpoint Jensen inequalities
     `convex_midpoint_rate` / `concave_midpoint_rate` (`eq:convex`).
   * Concrete `Fin 2` non-commuting matrix exponential failure `exists_fin_two_exp_mul_ne_exp_add`
     (`exp ((1/2) • A₂) * exp ((1/2) • A₁) ≠ exp ((1/2) • A₁ + (1/2) • A₂)`).
2. **Parameterized ODEs and logarithmic rate (Section 1.2, Definition 1 `def:rate`, Remark 1)**:
   * Solution predicate `IsParamODESolution` (`\dot x = f(x, u), x(0) = x₀` with
     `∀ t ≥ 0, x t ∈ X`).
   * Extended-real logarithmic rate `logRate` defining `limsup_{t→+∞} (1/t) ln |y t|` with
     `-∞` (`⊥`) whenever `y t = 0`.
   * Limit reduction `logRate_eq_coe_of_tendsto_pos` when `y t > 0` eventually and
     `(1/t) ln(y t) → L`, exact 1D linear system formula `logRate_one_dim_linear`
     (`ρ = λ` independent of `x₀ > 0` and `c > 0`), and incremental logarithmic rate
     `incrementalLogRate` (`rem:lyap_exponents`).
3. **Antifragility for reward maximization / cost minimization (Section 1.3, Definition 2)**:
   * `IsAntifragileReward` (`ConvexOn ℝ U ρ`) and `IsAntifragileCost` (`ConcaveOn ℝ U ρ`) matching
     `def:antifragility`, midpoint stochastic payoff interpretations (`rem:stochastic`), and
     concrete strictly convex / concave examples.

## Main declarations

* `avgRate`, `avgRate_def`, `pulsedPop`, `pulsedPop_def`, `uniformPop`, `uniformPop_def`,
  `pulsedPop_eq_exp_avgRate`, `uniformPop_le_pulsedPop_iff`, `pulsedPop_le_uniformPop_iff`,
  `convex_midpoint_rate`, `concave_midpoint_rate`, `uniformPop_le_pulsedPop_of_convex`,
  `pulsedPop_le_uniformPop_of_concave`, `exists_fin_two_exp_mul_ne_exp_add`.
* `IsParamODESolution`, `isParamODESolution_def`, `logRate`, `logRate_def`,
  `logRate_one_dim_linear`, `logRate_eq_coe_of_tendsto_pos`, `logRate_eq_coe_of_exp_mul`,
  `incrementalLogRate`, `incrementalLogRate_def`, `incrementalLogRate_one_dim_linear`.
* `IsAntifragileReward`, `isAntifragileReward_def`, `isAntifragileReward_iff`,
  `IsAntifragileReward.midpoint_le`, `IsAntifragileCost`, `isAntifragileCost_def`,
  `isAntifragileCost_iff`, `IsAntifragileCost.le_midpoint`,
  `quadratic_isAntifragileReward`, `negQuadratic_isAntifragileCost`.

## Source correspondence

Corresponds to `2024_11_arxiv_v2_fragility_sontag.tex`
(`arXiv:2410.17953v2`):
* Section 1.1 (`eq:convex`, lines 213–383): `avgRate`, `pulsedPop`, `uniformPop`,
  `pulsedPop_eq_exp_avgRate`, `uniformPop_le_pulsedPop_iff`, `pulsedPop_le_uniformPop_iff`,
  `convex_midpoint_rate`, `concave_midpoint_rate`, `uniformPop_le_pulsedPop_of_convex`,
  `pulsedPop_le_uniformPop_of_concave`, `exists_fin_two_exp_mul_ne_exp_add`.
* Section 1.2 (`eq:nonlinear`, `def:rate`, `rem:lyap_exponents`, lines 401–476):
  `IsParamODESolution`, `logRate`, `logRate_eq_coe_of_tendsto_pos`, `logRate_eq_coe_of_exp_mul`,
  `logRate_one_dim_linear`, `incrementalLogRate`, `incrementalLogRate_one_dim_linear`.
* Section 1.3 (`def:antifragility`, `rem:stochastic`, lines 478–511):
  `IsAntifragileReward`, `IsAntifragileCost`, `IsAntifragileReward.midpoint_le`,
  `IsAntifragileCost.le_midpoint`, `quadratic_isAntifragileReward`,
  `negQuadratic_isAntifragileCost`.

## Formalization Notes

None in Section 1.
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix

namespace Papers.arxiv_2410_17953

/-! ### 1. Section 1.1: One-dimensional pulsed vs uniform protocol and matrix non-commutativity -/

section Motivation

/-- Equivalent average rate `(ρ u + ρ v) / 2` over alternating half-periods of inputs `u` and
`v`. -/
noncomputable def avgRate {α : Type*} (ρ : α → ℝ) (u v : α) : ℝ :=
  (ρ u + ρ v) / 2

theorem avgRate_def {α : Type*} (ρ : α → ℝ) (u v : α) :
    avgRate ρ u v = (ρ u + ρ v) / 2 := rfl

/-- Population size after `N` periods under the alternating pulsed protocol with rates `ρ u`, `ρ v`
(each applied for duration `1 / 2` per unit period) from initial state `x₀`. -/
noncomputable def pulsedPop {α : Type*} (ρ : α → ℝ) (u v : α) (x₀ : ℝ) (N : ℕ) : ℝ :=
  (Real.exp (ρ v / 2) * Real.exp (ρ u / 2)) ^ N * x₀

theorem pulsedPop_def {α : Type*} (ρ : α → ℝ) (u v : α) (x₀ : ℝ) (N : ℕ) :
    pulsedPop ρ u v x₀ N = (Real.exp (ρ v / 2) * Real.exp (ρ u / 2)) ^ N * x₀ := rfl

/-- Population size after time `N` under the uniform protocol with constant dose `(u + v) / 2`. -/
noncomputable def uniformPop {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ρ : E → ℝ) (u v : E) (x₀ : ℝ) (N : ℕ) : ℝ :=
  Real.exp (ρ (((1 : ℝ) / 2) • (u + v)) * (N : ℝ)) * x₀

theorem uniformPop_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ρ : E → ℝ) (u v : E) (x₀ : ℝ) (N : ℕ) :
    uniformPop ρ u v x₀ N = Real.exp (ρ (((1 : ℝ) / 2) • (u + v)) * (N : ℝ)) * x₀ := rfl

/-- Closed form for 1D pulsed population: `pulsedPop ρ u v x₀ N = exp (avgRate ρ u v * N) * x₀`. -/
theorem pulsedPop_eq_exp_avgRate {α : Type*} (ρ : α → ℝ) (u v : α) (x₀ : ℝ) (N : ℕ) :
    pulsedPop ρ u v x₀ N = Real.exp (avgRate ρ u v * (N : ℝ)) * x₀ := by
  rw [pulsedPop_def, avgRate_def, ← Real.exp_add, ← Real.exp_nat_mul]
  congr 2
  ring

/-- For `x₀ > 0` and `N > 0`, the uniform protocol produces at most the pulsed population if and
only if `ρ ((1/2) • (u + v)) ≤ avgRate ρ u v`. -/
theorem uniformPop_le_pulsedPop_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ρ : E → ℝ} {u v : E} {x₀ : ℝ} (hx₀ : 0 < x₀) {N : ℕ} (hN : 0 < N) :
    uniformPop ρ u v x₀ N ≤ pulsedPop ρ u v x₀ N ↔
      ρ (((1 : ℝ) / 2) • (u + v)) ≤ avgRate ρ u v := by
  rw [uniformPop_def, pulsedPop_eq_exp_avgRate, mul_le_mul_iff_left₀ hx₀, Real.exp_le_exp]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  exact mul_le_mul_iff_left₀ hNpos

/-- Reverse comparison for concave rates: pulsed yields at most uniform iff `avgRate ≤ ρ w`. -/
theorem pulsedPop_le_uniformPop_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ρ : E → ℝ} {u v : E} {x₀ : ℝ} (hx₀ : 0 < x₀) {N : ℕ} (hN : 0 < N) :
    pulsedPop ρ u v x₀ N ≤ uniformPop ρ u v x₀ N ↔
      avgRate ρ u v ≤ ρ (((1 : ℝ) / 2) • (u + v)) := by
  rw [uniformPop_def, pulsedPop_eq_exp_avgRate, mul_le_mul_iff_left₀ hx₀, Real.exp_le_exp]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  exact mul_le_mul_iff_left₀ hNpos

/-- Convexity of `ρ` on `U` implies midpoint inequality `ρ ((u + v) / 2) ≤ (ρ u + ρ v) / 2`. -/
theorem convex_midpoint_rate {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {U : Set E} {ρ : E → ℝ} (hconv : ConvexOn ℝ U ρ) {u v : E} (hu : u ∈ U) (hv : v ∈ U) :
    ρ (((1 : ℝ) / 2) • u + ((1 : ℝ) / 2) • v) ≤ avgRate ρ u v := by
  have hhalf : (0 : ℝ) ≤ (1 : ℝ) / 2 := by norm_num
  have hsum : (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1 := by norm_num
  have h := hconv.2 hu hv hhalf hhalf hsum
  simpa [avgRate_def, smul_eq_mul] using h.trans_eq (by ring)

/-- Concavity of `ρ` on `U` implies `(ρ u + ρ v) / 2 ≤ ρ ((u + v) / 2)`. -/
theorem concave_midpoint_rate {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {U : Set E} {ρ : E → ℝ} (hconc : ConcaveOn ℝ U ρ) {u v : E} (hu : u ∈ U) (hv : v ∈ U) :
    avgRate ρ u v ≤ ρ (((1 : ℝ) / 2) • u + ((1 : ℝ) / 2) • v) := by
  have hhalf : (0 : ℝ) ≤ (1 : ℝ) / 2 := by norm_num
  have hsum : (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1 := by norm_num
  have h := hconc.2 hu hv hhalf hhalf hsum
  have havg : avgRate ρ u v = ((1 : ℝ) / 2) • ρ u + ((1 : ℝ) / 2) • ρ v := by
    rw [avgRate_def, smul_eq_mul, smul_eq_mul]
    ring
  exact havg.le.trans h

/-- If `ρ` is convex on `U`, the uniform protocol yields at most the pulsed population size for all
`u, v ∈ U`, `x₀ > 0`, and `N > 0`. -/
theorem uniformPop_le_pulsedPop_of_convex {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {U : Set E} {ρ : E → ℝ} (hconv : ConvexOn ℝ U ρ) {u v : E} (hu : u ∈ U) (hv : v ∈ U)
    {x₀ : ℝ} (hx₀ : 0 < x₀) {N : ℕ} (hN : 0 < N) :
    uniformPop ρ u v x₀ N ≤ pulsedPop ρ u v x₀ N := by
  rw [uniformPop_le_pulsedPop_iff hx₀ hN, smul_add]
  exact convex_midpoint_rate hconv hu hv

/-- If `ρ` is concave on `U`, the pulsed protocol yields at most the uniform population size for
all `u, v ∈ U`, `x₀ > 0`, and `N > 0`. -/
theorem pulsedPop_le_uniformPop_of_concave {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {U : Set E} {ρ : E → ℝ} (hconc : ConcaveOn ℝ U ρ) {u v : E} (hu : u ∈ U) (hv : v ∈ U)
    {x₀ : ℝ} (hx₀ : 0 < x₀) {N : ℕ} (hN : 0 < N) :
    pulsedPop ρ u v x₀ N ≤ uniformPop ρ u v x₀ N := by
  rw [pulsedPop_le_uniformPop_iff hx₀ hN, smul_add]
  exact concave_midpoint_rate hconc hu hv

private lemma matrix_nilpotent_sq_exp {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ^ 2 = 0) :
    NormedSpace.exp M = 1 + M := by
  have hpow : ∀ k : ℕ, 2 ≤ k → M ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_add, hM, mul_zero]
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hfin : ∑' m : ℕ, (m.factorial : ℝ)⁻¹ • M ^ m =
      ∑ m ∈ Finset.range 2, (m.factorial : ℝ)⁻¹ • M ^ m := by
    refine tsum_eq_sum fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    rw [hpow m hm, smul_zero]
  rw [hfin, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Concrete `Fin 2` counterexample illustrating the failure of the scalar exponential addition
formula for non-commuting matrices:
`exp ((1/2) • A₂) * exp ((1/2) • A₁) ≠ exp ((1/2) • A₁ + (1/2) • A₂)`.
Indeed, for `A₁ = [[0, 2], [0, 0]]` and `A₂ = [[0, 0], [2, 0]]`, `(A₂/2)` and `(A₁/2)` square to
zero so `exp(A₂/2) * exp(A₁/2)` has trace `3`, whereas `A₁/2 + A₂/2` is the swap matrix whose
exponential has diagonal entries `cosh 1 = (e + e⁻¹)/2 < 3/2`. -/
theorem exists_fin_two_exp_mul_ne_exp_add :
    ∃ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ,
      NormedSpace.exp (((1 : ℝ) / 2) • A₂) * NormedSpace.exp (((1 : ℝ) / 2) • A₁) ≠
        NormedSpace.exp (((1 : ℝ) / 2) • A₁ + ((1 : ℝ) / 2) • A₂) := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![0, 0]]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![2, 0]]
  refine ⟨A₁, A₂, ?_⟩
  have hhalf1 : ((1 : ℝ) / 2) • A₁ = Matrix.of ![![0, 1], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₁]
  have hhalf2 : ((1 : ℝ) / 2) • A₂ = Matrix.of ![![0, 0], ![1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₂]
  have hsq1 : (((1 : ℝ) / 2) • A₁) ^ 2 = 0 := by
    rw [hhalf1, sq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hsq2 : (((1 : ℝ) / 2) • A₂) ^ 2 = 0 := by
    rw [hhalf2, sq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hexp1 : NormedSpace.exp (((1 : ℝ) / 2) • A₁) = 1 + ((1 : ℝ) / 2) • A₁ :=
    matrix_nilpotent_sq_exp hsq1
  have hexp2 : NormedSpace.exp (((1 : ℝ) / 2) • A₂) = 1 + ((1 : ℝ) / 2) • A₂ :=
    matrix_nilpotent_sq_exp hsq2
  have hsum : ((1 : ℝ) / 2) • A₁ + ((1 : ℝ) / 2) • A₂ = Matrix.of ![![0, 1], ![1, 0]] := by
    rw [hhalf1, hhalf2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hexp_S : NormedSpace.exp S =
      Real.cosh 1 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sinh 1 • S := by
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
    let Pinv : Matrix (Fin 2) (Fin 2) ℝ := ((1 : ℝ) / 2) • P
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    have hD_mat : D = Matrix.of ![![(1 : ℝ), 0], ![0, -1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D]
    have hPPinv : P * Pinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hPinvP : Pinv * P = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    let uP : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨P, Pinv, hPPinv, hPinvP⟩
    have hu1 : (uP : Matrix (Fin 2) (Fin 2) ℝ) = P := rfl
    have hu2 : ((uP⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) = Pinv := rfl
    have hS_conj :
        S = (uP : Matrix (Fin 2) (Fin 2) ℝ) * D *
          ((uP⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hu1, hu2, hD_mat]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S, P, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hexpD : NormedSpace.exp D = Matrix.of ![![Real.exp 1, 0], ![0, Real.exp (-1)]] := by
      rw [Matrix.exp_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]
    have hconj :
        NormedSpace.exp ((uP : Matrix (Fin 2) (Fin 2) ℝ) * D *
          ((uP⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ)) =
          (uP : Matrix (Fin 2) (Fin 2) ℝ) * NormedSpace.exp D *
            ((uP⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) :=
      Matrix.exp_units_conj uP D
    rw [hS_conj, hconj, hexpD, ← hS_conj, hu1, hu2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, S, Real.cosh_eq, Real.sinh_eq, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring
  have h11_rhs : NormedSpace.exp S 1 1 = Real.cosh 1 := by
    rw [hexp_S]
    simp [S]
  have h11_lhs :
      (NormedSpace.exp (((1 : ℝ) / 2) • A₂) * NormedSpace.exp (((1 : ℝ) / 2) • A₁)) 1 1 = 2 := by
    rw [hexp1, hexp2, hhalf1, hhalf2, Matrix.mul_apply, Fin.sum_univ_two]
    simp
    norm_num
  have hcosh_lt : Real.cosh 1 < 2 := by
    rw [Real.cosh_eq]
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have he2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  intro heq
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) heq
  rw [hsum] at h11
  change (NormedSpace.exp (((1 : ℝ) / 2) • A₂) * NormedSpace.exp (((1 : ℝ) / 2) • A₁)) 1 1 =
    NormedSpace.exp S 1 1 at h11
  rw [h11_lhs, h11_rhs] at h11
  linarith

end Motivation

/-! ### 2. Section 1.2: Parameterized ODEs, logarithmic rate, and Remark 1 -/

section LogarithmicRate

/-- A curve `x : ℝ → E` is a forward solution on `[0, ∞)` of the parameterized autonomous ODE
`\dot x = f(x, u)` with `x 0 = x₀`, remaining in `X` and satisfying
`HasDerivWithinAt x (f (x t) u) (Set.Ici 0) t` for all `t ≥ 0`. -/
def IsParamODESolution {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (X : Set E) (u : U) (x₀ : E) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧ (∀ t ≥ (0 : ℝ), x t ∈ X) ∧ ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (f (x t) u) (Set.Ici 0) t

theorem isParamODESolution_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (X : Set E) (u : U) (x₀ : E) (x : ℝ → E) :
    IsParamODESolution f X u x₀ x ↔
      x 0 = x₀ ∧ (∀ t ≥ (0 : ℝ), x t ∈ X) ∧
        ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (f (x t) u) (Set.Ici 0) t := Iff.rfl

/-- The **logarithmic rate** of an output trajectory `y : ℝ → ℝ`:
$$\rho(y) := \limsup_{t \to +\infty} \frac{1}{t} \ln |y(t)|,$$
where `y t = 0` maps to `-∞` (`⊥ : EReal`). -/
noncomputable def logRate (y : ℝ → ℝ) : EReal :=
  atTop.limsup fun t : ℝ ↦
    if y t = 0 then (⊥ : EReal) else ((t⁻¹ * Real.log |y t| : ℝ) : EReal)

theorem logRate_def (y : ℝ → ℝ) :
    logRate y = atTop.limsup fun t : ℝ ↦
      if y t = 0 then (⊥ : EReal) else ((t⁻¹ * Real.log |y t| : ℝ) : EReal) := rfl

/-- When an output trajectory is eventually strictly positive and `(1 / t) * Real.log (y t)`
converges in `ℝ` to `L`, its logarithmic rate `logRate y` equals `(L : EReal)`. -/
theorem logRate_eq_coe_of_tendsto_pos {y : ℝ → ℝ} {L : ℝ}
    (hy_pos : ∀ᶠ t : ℝ in atTop, 0 < y t)
    (hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (y t)) atTop (𝓝 L)) :
    logRate y = (L : EReal) := by
  have hE : Tendsto (fun t : ℝ ↦
      if y t = 0 then (⊥ : EReal) else ((t⁻¹ * Real.log |y t| : ℝ) : EReal))
      atTop (𝓝 (L : EReal)) := by
    have hcont : Tendsto (fun t : ℝ ↦ ((t⁻¹ * Real.log (y t) : ℝ) : EReal))
        atTop (𝓝 (L : EReal)) :=
      (continuous_coe_real_ereal.tendsto L).comp hlim
    refine hcont.congr' ?_
    filter_upwards [hy_pos] with t ht
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht.ne', abs_of_pos ht]
  rw [logRate_def]
  exact hE.limsup_eq

/-- Exponential amplitude product rule: if `y t = Real.exp (λ * t) * g t` where `g t → κ > 0`,
then `y t` is eventually positive, `t⁻¹ * Real.log (y t) → λ` in `ℝ`, and
`logRate y = (λ : EReal)`. -/
theorem logRate_eq_coe_of_exp_mul {y g : ℝ → ℝ} {lam κ : ℝ} (hκ : 0 < κ)
    (hy : ∀ t : ℝ, y t = Real.exp (lam * t) * g t)
    (hg : Tendsto g atTop (𝓝 κ)) :
    (∀ᶠ t : ℝ in atTop, 0 < y t) ∧
      Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (y t)) atTop (𝓝 lam) ∧
      logRate y = (lam : EReal) := by
  have hg_pos : ∀ᶠ t : ℝ in atTop, 0 < g t := hg.eventually (lt_mem_nhds hκ)
  have hy_pos : ∀ᶠ t : ℝ in atTop, 0 < y t := by
    filter_upwards [hg_pos] with t ht
    rw [hy t]
    exact mul_pos (Real.exp_pos _) ht
  have hlog_g : Tendsto (fun t : ℝ ↦ Real.log (g t)) atTop (𝓝 (Real.log κ)) :=
    (Real.continuousAt_log hκ.ne').tendsto.comp hg
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hdiv : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (g t)) atTop (𝓝 0) := by
    simpa using hinv.mul hlog_g
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (y t)) atTop (𝓝 lam) := by
    have hlam_add : Tendsto (fun t : ℝ ↦ lam + t⁻¹ * Real.log (g t)) atTop (𝓝 lam) := by
      simpa using tendsto_const_nhds.add hdiv
    refine hlam_add.congr' ?_
    filter_upwards [hg_pos, eventually_gt_atTop (0 : ℝ)] with t ht ht0
    rw [hy t, Real.log_mul (Real.exp_pos _).ne' ht.ne', Real.log_exp]
    field_simp [ht0.ne']
  exact ⟨hy_pos, hlim, logRate_eq_coe_of_tendsto_pos hy_pos hlim⟩

/-- Motivating 1D linear system calculation: for `y t = c * (Real.exp (lam * t) * x₀)` with
`x₀ > 0` and `c > 0`, the logarithmic rate equals `(lam : EReal)` independently of `x₀` and
`c`. -/
theorem logRate_one_dim_linear {lam x₀ c : ℝ} (hx₀ : 0 < x₀) (hc : 0 < c) :
    logRate (fun t : ℝ ↦ c * (Real.exp (lam * t) * x₀)) = (lam : EReal) := by
  have hcx : 0 < c * x₀ := mul_pos hc hx₀
  have hmain := (logRate_eq_coe_of_exp_mul (y := fun t : ℝ ↦ c * (Real.exp (lam * t) * x₀))
    (g := fun _ : ℝ ↦ c * x₀) (lam := lam) hcx (fun t ↦ by ring) tendsto_const_nhds).2.2
  exact hmain

/-- Incremental logarithmic rate comparing trajectories from two initial states `x₁, x₂` via
`limsup_{t → +∞} (1 / t) ln ‖x₁ t - x₂ t‖` (with `⊥` when `‖x₁ t - x₂ t‖ = 0`). -/
noncomputable def incrementalLogRate {E : Type*} [NormedAddCommGroup E]
    (x₁ x₂ : ℝ → E) : EReal :=
  atTop.limsup fun t : ℝ ↦
    if ‖x₁ t - x₂ t‖ = 0 then (⊥ : EReal)
    else ((t⁻¹ * Real.log ‖x₁ t - x₂ t‖ : ℝ) : EReal)

theorem incrementalLogRate_def {E : Type*} [NormedAddCommGroup E] (x₁ x₂ : ℝ → E) :
    incrementalLogRate x₁ x₂ =
      atTop.limsup fun t : ℝ ↦
        if ‖x₁ t - x₂ t‖ = 0 then (⊥ : EReal)
        else ((t⁻¹ * Real.log ‖x₁ t - x₂ t‖ : ℝ) : EReal) := rfl

/-- For 1D linear trajectories `xᵢ(t) = exp (λ t) * xᵢ₀` with distinct initial states
`x₁₀ ≠ x₂₀`, the incremental logarithmic rate equals `(lam : EReal)`. -/
theorem incrementalLogRate_one_dim_linear {lam x₁₀ x₂₀ : ℝ} (hne : x₁₀ ≠ x₂₀) :
    incrementalLogRate (fun t : ℝ ↦ Real.exp (lam * t) * x₁₀)
        (fun t : ℝ ↦ Real.exp (lam * t) * x₂₀) = (lam : EReal) := by
  have hdiff : 0 < |x₁₀ - x₂₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have heq :
      incrementalLogRate (fun t : ℝ ↦ Real.exp (lam * t) * x₁₀)
          (fun t : ℝ ↦ Real.exp (lam * t) * x₂₀) =
        logRate (fun t : ℝ ↦ Real.exp (lam * t) * |x₁₀ - x₂₀|) := by
    rw [incrementalLogRate_def, logRate_def]
    refine congrArg atTop.limsup (funext fun t ↦ ?_)
    have hnorm : ‖Real.exp (lam * t) * x₁₀ - Real.exp (lam * t) * x₂₀‖ =
        Real.exp (lam * t) * |x₁₀ - x₂₀| := by
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have habs : |(Real.exp (lam * t) * |x₁₀ - x₂₀|)| = Real.exp (lam * t) * |x₁₀ - x₂₀| :=
      abs_of_pos (mul_pos (Real.exp_pos _) hdiff)
    rw [hnorm, habs]
  rw [heq]
  exact (logRate_eq_coe_of_exp_mul hdiff (fun _ ↦ rfl) tendsto_const_nhds).2.2

end LogarithmicRate

/-! ### 3. Section 1.3: Antifragility for reward maximization and cost minimization -/

section AntifragilityDef

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- **Antifragility for reward maximization**: the rate function `ρ` is convex on domain `U`. -/
def IsAntifragileReward (U : Set E) (ρ : E → ℝ) : Prop :=
  ConvexOn ℝ U ρ

theorem isAntifragileReward_def (U : Set E) (ρ : E → ℝ) :
    IsAntifragileReward U ρ ↔ ConvexOn ℝ U ρ := Iff.rfl

/-- Explicit convex-combination characterization of reward antifragility on domain `U`. -/
@[simp, grind =]
theorem isAntifragileReward_iff {U : Set E} {ρ : E → ℝ} :
    IsAntifragileReward U ρ ↔
      Convex ℝ U ∧ ∀ ⦃u₁⦄, u₁ ∈ U → ∀ ⦃u₂⦄, u₂ ∈ U → ∀ ⦃α₁ α₂ : ℝ⦄,
        0 ≤ α₁ → 0 ≤ α₂ → α₁ + α₂ = 1 →
        ρ (α₁ • u₁ + α₂ • u₂) ≤ α₁ * ρ u₁ + α₂ * ρ u₂ :=
  convexOn_iff_forall_pos.trans <| by
    constructor
    · intro ⟨hU, h⟩
      refine ⟨hU, fun u₁ hu₁ u₂ hu₂ α₁ α₂ h1 h2 hsum ↦ ?_⟩
      rcases eq_or_lt_of_le h1 with rfl | h1_pos
      · have ha2 : α₂ = 1 := by linarith
        subst ha2
        simp
      · rcases eq_or_lt_of_le h2 with rfl | h2_pos
        · have ha1 : α₁ = 1 := by linarith
          subst ha1
          simp
        · simpa [smul_eq_mul] using h hu₁ hu₂ h1_pos h2_pos hsum
    · intro ⟨hU, h⟩
      exact ⟨hU, fun u₁ hu₁ u₂ hu₂ α₁ α₂ h1 h2 hsum ↦ h hu₁ hu₂ h1.le h2.le hsum⟩

/-- Stochastic bet comparison for convex payoff `ρ`: the midpoint payoff is at most the average
payoff of placing half the bets on `u` and half on `v`. -/
theorem IsAntifragileReward.midpoint_le {U : Set E} {ρ : E → ℝ}
    (h : IsAntifragileReward U ρ) {u v : E} (hu : u ∈ U) (hv : v ∈ U) :
    ρ (((1 : ℝ) / 2) • u + ((1 : ℝ) / 2) • v) ≤ avgRate ρ u v :=
  convex_midpoint_rate h hu hv

/-- **Antifragility for cost minimization**: the rate function `ρ` is concave on domain `U`. -/
def IsAntifragileCost (U : Set E) (ρ : E → ℝ) : Prop :=
  ConcaveOn ℝ U ρ

theorem isAntifragileCost_def (U : Set E) (ρ : E → ℝ) :
    IsAntifragileCost U ρ ↔ ConcaveOn ℝ U ρ := Iff.rfl

/-- Explicit concave-combination characterization of cost antifragility on domain `U`. -/
@[simp, grind =]
theorem isAntifragileCost_iff {U : Set E} {ρ : E → ℝ} :
    IsAntifragileCost U ρ ↔
      Convex ℝ U ∧ ∀ ⦃u₁⦄, u₁ ∈ U → ∀ ⦃u₂⦄, u₂ ∈ U → ∀ ⦃α₁ α₂ : ℝ⦄,
        0 ≤ α₁ → 0 ≤ α₂ → α₁ + α₂ = 1 →
        α₁ * ρ u₁ + α₂ * ρ u₂ ≤ ρ (α₁ • u₁ + α₂ • u₂) := by
  rw [isAntifragileCost_def, ConcaveOn]
  constructor
  · intro ⟨hU, h⟩
    exact ⟨hU, fun u₁ hu₁ u₂ hu₂ α₁ α₂ h1 h2 hsum ↦ by
      simpa [smul_eq_mul] using h hu₁ hu₂ h1 h2 hsum⟩
  · intro ⟨hU, h⟩
    exact ⟨hU, fun u₁ hu₁ u₂ hu₂ α₁ α₂ h1 h2 hsum ↦ by
      simpa [smul_eq_mul] using h hu₁ hu₂ h1 h2 hsum⟩

/-- Stochastic bet comparison for concave payoff `ρ`: placing the average bet `(u + v) / 2`
yields at least the average payoff of placing half the bets on `u` and half on `v`. -/
theorem IsAntifragileCost.le_midpoint {U : Set E} {ρ : E → ℝ}
    (h : IsAntifragileCost U ρ) {u v : E} (hu : u ∈ U) (hv : v ∈ U) :
    avgRate ρ u v ≤ ρ (((1 : ℝ) / 2) • u + ((1 : ℝ) / 2) • v) :=
  concave_midpoint_rate h hu hv

/-- Concrete witness of antifragility for reward maximization: `u ↦ u ^ 2` on `Set.univ`. -/
theorem quadratic_isAntifragileReward : IsAntifragileReward Set.univ (fun u : ℝ ↦ u ^ 2) :=
  (even_two).convexOn_pow

/-- Concrete witness of antifragility for cost minimization: `u ↦ -(u ^ 2)` on `Set.univ`. -/
theorem negQuadratic_isAntifragileCost :
    IsAntifragileCost Set.univ (fun u : ℝ ↦ -(u ^ 2)) :=
  ((even_two).convexOn_pow).neg

end AntifragilityDef

end Papers.arxiv_2410_17953
