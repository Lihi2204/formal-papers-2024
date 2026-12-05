module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Cesar Agustin Sangay, Alexis
   Rodriguez Carranza, George J. Bautista, Juan Carlos Ponte Bejarano, Jose Luis Ponte Bejarano,
   Eddy Cristiam Miranda Ramos, "Numerical approximation of the insitu combustion model using
   the nonlinear mixed complementarity method", arXiv:2409.19502 (v1),
   https://arxiv.org/abs/2409.19502. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19502.Discretization

/-!
# Discrete In-Situ Combustion Mixed Complementarity Solvability and Time-Stepping Trajectories

This module formalizes under standard Lean axioms the single-step nonlinear mixed
complementarity problem (MNCP) for the Crank–Nicolson discretization of the one-dimensional
in-situ combustion equations, its exact algebraic reduction to a pure-temperature nonlinear
complementarity problem (NCP), unconditional single-step and multi-step trajectory existence,
fuel conversion `[0, 1]` invariance and monotonicity, reservoir ignition positivity, and the
joint non-vacuity benchmark instantiation on the simulation parameters of `arXiv:2409.19502v1`.

## Main declarations

- `Papers.arxiv_2409_19502.resolvedFuelCoord`,
  `Papers.arxiv_2409_19502.resolvedFuelVec`,
  `Papers.arxiv_2409_19502.two_le_two_add_mul_arrheniusFactor`,
  `Papers.arxiv_2409_19502.discreteFuelMapQ_eq_zero_iff_resolvedFuelVec`,
  `Papers.arxiv_2409_19502.one_sub_resolvedFuelCoord`,
  `Papers.arxiv_2409_19502.dimlessReactionRate_resolvedFuelCoord`,
  `Papers.arxiv_2409_19502.abs_dimlessReactionRate_resolvedFuelCoord_le`,
  `Papers.arxiv_2409_19502.le_resolvedFuelCoord`,
  `Papers.arxiv_2409_19502.resolvedFuelCoord_mem_Icc`,
  `Papers.arxiv_2409_19502.lt_resolvedFuelCoord_of_lt_one`,
  `Papers.arxiv_2409_19502.resolvedFuelCoord_lt_one_of_lt_one`,
  `Papers.arxiv_2409_19502.continuousOn_resolvedFuelVec`:
  closed-form nodal and vector fuel resolution of `Q^n(θ^{n+1}, η^{n+1}) = 0`, uniform reaction
  bounds, `[0, 1]` conversion invariance, strict conversion progress, and continuity on the
  nonnegative orthant.
- `Papers.arxiv_2409_19502.IsCombustionMNCPStep`,
  `Papers.arxiv_2409_19502.reducedThermalNCPMap`,
  `Papers.arxiv_2409_19502.isCombustionMNCPStep_iff_reduced_ncp`,
  `Papers.arxiv_2409_19502.isCombustionMNCPStep_iff_isVariationalInequalitySol`,
  `Papers.arxiv_2409_19502.isCombustionMNCPStep_iff_max_smul_eq`,
  `Papers.arxiv_2409_19502.IsCombustionMNCPStep.cn_thermal_ineq`,
  `Papers.arxiv_2409_19502.IsCombustionMNCPStep.cn_thermal_eq_zero_of_pos`,
  `Papers.arxiv_2409_19502.IsCombustionMNCPStep.cn_fuel_eq_zero`:
  single-step discrete combustion MNCP predicate, exact equivalence with the reduced pure-NCP
  operator `reducedThermalNCPMap` (establishing mathematical coincidence of the MNCP and reduced
  NCP step formulations), variational inequality and projected fixed-point characterizations, and
  nodal Crank–Nicolson PDE/ODE recovery on active zones.
- `Papers.arxiv_2409_19502.isCompact_ncpSolutionSet_reducedThermalNCPMap`,
  `Papers.arxiv_2409_19502.exists_isNCPSolution_reducedThermalNCPMap`,
  `Papers.arxiv_2409_19502.exists_isCombustionMNCPStep`,
  `Papers.arxiv_2409_19502.exists_isCombustionMNCPStep_cn`,
  `Papers.arxiv_2409_19502.reservoir_ignition_pos_of_isCombustionMNCPStep`:
  compactness of the reduced NCP solution set, unconditional single-step solvability for every
  previous state `(θ_curr, η_curr)` and left boundary value `θ₀_bnd`, and strict first-step
  thermal ignition and partial fuel conversion from the cold unburned reservoir state.
- `Papers.arxiv_2409_19502.IsCombustionMNCPTrajectory`,
  `Papers.arxiv_2409_19502.exists_isCombustionMNCPTrajectory`,
  `Papers.arxiv_2409_19502.IsCombustionMNCPTrajectory.eta_mem_Icc_and_monotone`,
  `Papers.arxiv_2409_19502.exists_benchmark_combustion_trajectory`,
  `Papers.arxiv_2409_19502.exists_refined_mesh_combustion_trajectory`:
  multi-step time-marching trajectory predicate, coherent recursive trajectory existence over any
  horizon `N`, fuel monotonicity in `[0, 1]`, and joint non-vacuity verification on the `M = 50`,
  `N = 100,000` benchmark simulation parameters and general spatial mesh refinements.

## Source correspondence

Corresponds to `articlecomplehiper.tex` (`arXiv:2409.19502v1`),
Sections 3 and 4:
- Discrete thermal and fuel operators `\label{Fdiscre ensitu}` and `\label{Qdiscre ensitu}`:
  `resolvedFuelCoord`, `resolvedFuelVec`, `discreteFuelMapQ_eq_zero_iff_resolvedFuelVec`,
  `reducedThermalNCPMap`.
- Coupled discrete mixed complementarity system `\label{FQ ensitu}` and `\label{theta ensitu}`:
  `IsCombustionMNCPStep`, `isCombustionMNCPStep_iff_reduced_ncp`, `exists_isCombustionMNCPStep`,
  `reservoir_ignition_pos_of_isCombustionMNCPStep`.
- Time-stepping procedure Algorithm 3.1 `\label{implementaofda-mncp para insitu}`:
  `IsCombustionMNCPTrajectory`, `exists_isCombustionMNCPTrajectory`,
  `IsCombustionMNCPTrajectory.eta_mem_Icc_and_monotone`.
- Section 4 simulation parameters, spatial refinements (`M = 50, 100, 200, 400`, `N = 10^5`),
  and mathematical agreement between the MNCP and reduced NCP step problems:
  `isCombustionMNCPStep_iff_reduced_ncp`, `exists_benchmark_combustion_trajectory`,
  `exists_refined_mesh_combustion_trajectory`.

## Formalization notes

See `Papers/arxiv_2409_19502/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2409_19502

/-! ### 1. Exact Closed-Form Fuel Resolution and `[0, 1]` Conversion Invariance -/

/-- Closed-form nodal fuel conversion resolving the Crank–Nicolson fuel balance equation at
next-step temperature `θ_next_i` from previous nodal state `(θ_curr_i, η_curr_i)`. -/
noncomputable def resolvedFuelCoord (k β E θ₀ θ_curr_i η_curr_i θ_next_i : ℝ) : ℝ :=
  (2 * η_curr_i + k * dimlessReactionRate β E θ₀ θ_curr_i η_curr_i +
      k * arrheniusFactor β E θ₀ θ_next_i) /
    (2 + k * arrheniusFactor β E θ₀ θ_next_i)

/-- Unfolding identity for `resolvedFuelCoord`. -/
lemma resolvedFuelCoord_def (k β E θ₀ θ_curr_i η_curr_i θ_next_i : ℝ) :
    resolvedFuelCoord k β E θ₀ θ_curr_i η_curr_i θ_next_i =
      (2 * η_curr_i + k * dimlessReactionRate β E θ₀ θ_curr_i η_curr_i +
          k * arrheniusFactor β E θ₀ θ_next_i) /
        (2 + k * arrheniusFactor β E θ₀ θ_next_i) := rfl

/-- Nodal vector of closed-form resolved fuel conversions across `Fin M` at next-step temperature
vector `θ_next`. -/
noncomputable def resolvedFuelVec (M : ℕ) (k β E θ₀ : ℝ)
    (θ_curr η_curr θ_next : Fin M → ℝ) : Fin M → ℝ :=
  fun i ↦ resolvedFuelCoord k β E θ₀ (θ_curr i) (η_curr i) (θ_next i)

/-- Function-level unfolding identity for `resolvedFuelVec`. -/
lemma resolvedFuelVec_def (M : ℕ) (k β E θ₀ : ℝ) (θ_curr η_curr θ_next : Fin M → ℝ) :
    resolvedFuelVec M k β E θ₀ θ_curr η_curr θ_next =
      fun i ↦ resolvedFuelCoord k β E θ₀ (θ_curr i) (η_curr i) (θ_next i) := rfl

/-- Nodal evaluation of `resolvedFuelVec`. -/
@[simp, grind =]
lemma resolvedFuelVec_apply (M : ℕ) (k β E θ₀ : ℝ)
    (θ_curr η_curr θ_next : Fin M → ℝ) (i : Fin M) :
    resolvedFuelVec M k β E θ₀ θ_curr η_curr θ_next i =
      resolvedFuelCoord k β E θ₀ (θ_curr i) (η_curr i) (θ_next i) := rfl

/-- Uniform lower bound `2 ≤ 2 + k * arrheniusFactor β E θ₀ s` for `0 ≤ k` and `0 ≤ β`. -/
theorem two_le_two_add_mul_arrheniusFactor {k β : ℝ} (hk : 0 ≤ k) (hβ : 0 ≤ β) (E θ₀ s : ℝ) :
    2 ≤ 2 + k * arrheniusFactor β E θ₀ s := by
  linarith [mul_nonneg hk (arrheniusFactor_nonneg hβ E θ₀ s)]

/-- Strict positivity `0 < 2 + k * arrheniusFactor β E θ₀ s` of the fuel-resolution denominator
for `0 ≤ k` and `0 ≤ β`. -/
theorem two_add_mul_arrheniusFactor_pos {k β : ℝ} (hk : 0 ≤ k) (hβ : 0 ≤ β) (E θ₀ s : ℝ) :
    0 < 2 + k * arrheniusFactor β E θ₀ s := by
  linarith [two_le_two_add_mul_arrheniusFactor hk hβ E θ₀ s]

/-- Nodal equivalence between vanishing of `discreteFuelMapQ` at coordinate `i` and
`η_next i = resolvedFuelCoord ...` whenever `0 ≤ k` and `0 ≤ β`. -/
theorem discreteFuelMapQ_apply_eq_zero_iff_resolvedFuelCoord (M : ℕ) {k β : ℝ}
    (hk : 0 ≤ k) (hβ : 0 ≤ β) (E θ₀ : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) (i : Fin M) :
    discreteFuelMapQ M k β E θ₀ θ_curr η_curr θ_next η_next i = 0 ↔
      η_next i = resolvedFuelCoord k β E θ₀ (θ_curr i) (η_curr i) (θ_next i) := by
  have hden : 0 < 2 + k * arrheniusFactor β E θ₀ (θ_next i) :=
    two_add_mul_arrheniusFactor_pos hk hβ E θ₀ (θ_next i)
  rw [discreteFuelMapQ_apply, resolvedFuelCoord_def,
    dimlessReactionRate_eq_arrheniusFactor_mul β E θ₀ (θ_next i) (η_next i),
    eq_div_iff hden.ne']
  constructor <;> intro h <;> linarith

/-- **Exact vector fuel-block resolution**: for `0 ≤ k` and `0 ≤ β`, the discrete fuel equation
`discreteFuelMapQ M k β E θ₀ θ_curr η_curr θ_next η_next = 0` holds if and only if
`η_next = resolvedFuelVec M k β E θ₀ θ_curr η_curr θ_next`. -/
theorem discreteFuelMapQ_eq_zero_iff_resolvedFuelVec (M : ℕ) {k β : ℝ}
    (hk : 0 ≤ k) (hβ : 0 ≤ β) (E θ₀ : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) :
    discreteFuelMapQ M k β E θ₀ θ_curr η_curr θ_next η_next = 0 ↔
      η_next = resolvedFuelVec M k β E θ₀ θ_curr η_curr θ_next := by
  rw [funext_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.zero_apply, resolvedFuelVec_apply,
    discreteFuelMapQ_apply_eq_zero_iff_resolvedFuelCoord M hk hβ E θ₀ θ_curr η_curr θ_next
      η_next i]

/-- Exact increment identity expressing `resolvedFuelCoord ... s - η_curr_i` in terms of the
remaining unburned fraction `1 - η_curr_i`. -/
theorem resolvedFuelCoord_sub_curr {k β : ℝ} (hk : 0 ≤ k) (hβ : 0 ≤ β)
    (E θ₀ θ_curr_i η_curr_i s : ℝ) :
    resolvedFuelCoord k β E θ₀ θ_curr_i η_curr_i s - η_curr_i =
      k * (arrheniusFactor β E θ₀ θ_curr_i + arrheniusFactor β E θ₀ s) * (1 - η_curr_i) /
        (2 + k * arrheniusFactor β E θ₀ s) := by
  have hden : (2 + k * arrheniusFactor β E θ₀ s) ≠ 0 :=
    (two_add_mul_arrheniusFactor_pos hk hβ E θ₀ s).ne'
  rw [resolvedFuelCoord_def, dimlessReactionRate_eq_arrheniusFactor_mul]
  field_simp
  ring

/-- Complete fuel conversion `η_curr_i = 1` is an exact fixed point of `resolvedFuelCoord` for
`0 ≤ k` and `0 ≤ β`. -/
theorem resolvedFuelCoord_one {k β : ℝ} (hk : 0 ≤ k) (hβ : 0 ≤ β) (E θ₀ θ_curr_i s : ℝ) :
    resolvedFuelCoord k β E θ₀ θ_curr_i 1 s = 1 := by
  have hsub := resolvedFuelCoord_sub_curr hk hβ E θ₀ θ_curr_i 1 s
  rw [sub_self, mul_zero, zero_div, sub_eq_zero] at hsub
  exact hsub

/-- Exact closed-form identity for the remaining fuel fraction `1 - resolvedFuelCoord ...`. -/
theorem one_sub_resolvedFuelCoord {k β : ℝ} (hk : 0 ≤ k) (hβ : 0 ≤ β)
    (E θ₀ θ_curr_i η_curr_i θ_next_i : ℝ) :
    1 - resolvedFuelCoord k β E θ₀ θ_curr_i η_curr_i θ_next_i =
      (2 * (1 - η_curr_i) - k * dimlessReactionRate β E θ₀ θ_curr_i η_curr_i) /
        (2 + k * arrheniusFactor β E θ₀ θ_next_i) := by
  have hden : (2 + k * arrheniusFactor β E θ₀ θ_next_i) ≠ 0 :=
    (two_add_mul_arrheniusFactor_pos hk hβ E θ₀ θ_next_i).ne'
  rw [resolvedFuelCoord_def]
  field_simp
  ring

/-- Factored form of `1 - resolvedFuelCoord ...` separating `(2 - k * ψ(θ_curr_i))` and
`(1 - η_curr_i)`. -/
theorem one_sub_resolvedFuelCoord_eq_mul {k β : ℝ} (hk : 0 ≤ k) (hβ : 0 ≤ β)
    (E θ₀ θ_curr_i η_curr_i θ_next_i : ℝ) :
    1 - resolvedFuelCoord k β E θ₀ θ_curr_i η_curr_i θ_next_i =
      (2 - k * arrheniusFactor β E θ₀ θ_curr_i) * (1 - η_curr_i) /
        (2 + k * arrheniusFactor β E θ₀ θ_next_i) := by
  rw [one_sub_resolvedFuelCoord hk hβ, dimlessReactionRate_eq_arrheniusFactor_mul]
  ring

/-- Closed-form expression for the next-step reaction rate `dimlessReactionRate` evaluated at
`resolvedFuelCoord`. -/
theorem dimlessReactionRate_resolvedFuelCoord {k β : ℝ} (hk : 0 ≤ k) (hβ : 0 ≤ β)
    (E θ₀ θ_curr_i η_curr_i θ_next_i : ℝ) :
    dimlessReactionRate β E θ₀ θ_next_i
        (resolvedFuelCoord k β E θ₀ θ_curr_i η_curr_i θ_next_i) =
      arrheniusFactor β E θ₀ θ_next_i *
        (2 * (1 - η_curr_i) - k * dimlessReactionRate β E θ₀ θ_curr_i η_curr_i) /
        (2 + k * arrheniusFactor β E θ₀ θ_next_i) := by
  rw [dimlessReactionRate_eq_arrheniusFactor_mul β E θ₀ θ_next_i,
    one_sub_resolvedFuelCoord hk hβ, mul_div_assoc']

/-- Uniform magnitude bound on `dimlessReactionRate` evaluated at `(s, resolvedFuelCoord ... s)`
across all nonnegative temperatures `0 ≤ s` when `0 ≤ k`, `0 ≤ β`, and `0 < θ₀`. -/
theorem abs_dimlessReactionRate_resolvedFuelCoord_le {k β : ℝ} (hk : 0 ≤ k) (hβ : 0 ≤ β)
    (E : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (θ_curr_i η_curr_i : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    |dimlessReactionRate β E θ₀ s (resolvedFuelCoord k β E θ₀ θ_curr_i η_curr_i s)| ≤
      2⁻¹ * (β * Real.exp (|E| / θ₀)) *
        |2 * (1 - η_curr_i) - k * dimlessReactionRate β E θ₀ θ_curr_i η_curr_i| := by
  have hψ_nn : 0 ≤ arrheniusFactor β E θ₀ s := arrheniusFactor_nonneg hβ E θ₀ s
  have hψ_le : arrheniusFactor β E θ₀ s ≤ β * Real.exp (|E| / θ₀) :=
    arrheniusFactor_le_mul_exp_abs hβ E hθ₀ hs
  have hden_le : 2 ≤ 2 + k * arrheniusFactor β E θ₀ s :=
    two_le_two_add_mul_arrheniusFactor hk hβ E θ₀ s
  have hden_pos : 0 < 2 + k * arrheniusFactor β E θ₀ s := by linarith
  have hquot_le :
      arrheniusFactor β E θ₀ s / (2 + k * arrheniusFactor β E θ₀ s) ≤
        2⁻¹ * (β * Real.exp (|E| / θ₀)) := by
    calc
      arrheniusFactor β E θ₀ s / (2 + k * arrheniusFactor β E θ₀ s)
          ≤ arrheniusFactor β E θ₀ s / 2 :=
            div_le_div_of_nonneg_left hψ_nn two_pos hden_le
      _ ≤ (β * Real.exp (|E| / θ₀)) / 2 :=
            div_le_div_of_nonneg_right hψ_le two_pos.le
      _ = 2⁻¹ * (β * Real.exp (|E| / θ₀)) := by ring
  rw [dimlessReactionRate_resolvedFuelCoord hk hβ, abs_div, abs_mul,
    abs_of_nonneg hψ_nn, abs_of_pos hden_pos, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hquot_le (abs_nonneg _)

/-- Monotonicity of fuel conversion across a Crank–Nicolson step: for `0 ≤ k`, `0 ≤ β`, and
`η_curr_i ≤ 1`, `η_curr_i ≤ resolvedFuelCoord k β E θ₀ θ_curr_i η_curr_i s`. -/
theorem le_resolvedFuelCoord {k β η_curr_i : ℝ} (hk : 0 ≤ k) (hβ : 0 ≤ β)
    (hη₁ : η_curr_i ≤ 1) (E θ₀ θ_curr_i s : ℝ) :
    η_curr_i ≤ resolvedFuelCoord k β E θ₀ θ_curr_i η_curr_i s := by
  have hsub := resolvedFuelCoord_sub_curr hk hβ E θ₀ θ_curr_i η_curr_i s
  have hnonneg :
      0 ≤ k * (arrheniusFactor β E θ₀ θ_curr_i + arrheniusFactor β E θ₀ s) * (1 - η_curr_i) /
        (2 + k * arrheniusFactor β E θ₀ s) :=
    div_nonneg
      (mul_nonneg
        (mul_nonneg hk (add_nonneg (arrheniusFactor_nonneg hβ E θ₀ θ_curr_i)
          (arrheniusFactor_nonneg hβ E θ₀ s)))
        (sub_nonneg.mpr hη₁))
      (two_add_mul_arrheniusFactor_pos hk hβ E θ₀ s).le
  linarith

/-- Upper bound `resolvedFuelCoord ... ≤ 1` under the step reaction bound
`k * arrheniusFactor β E θ₀ θ_curr_i ≤ 2`. -/
theorem resolvedFuelCoord_le_one {k β E θ₀ θ_curr_i η_curr_i : ℝ}
    (hk : 0 ≤ k) (hβ : 0 ≤ β) (hη₁ : η_curr_i ≤ 1)
    (hkψ : k * arrheniusFactor β E θ₀ θ_curr_i ≤ 2) (s : ℝ) :
    resolvedFuelCoord k β E θ₀ θ_curr_i η_curr_i s ≤ 1 := by
  have h1 := one_sub_resolvedFuelCoord_eq_mul hk hβ E θ₀ θ_curr_i η_curr_i s
  have hnonneg :
      0 ≤ (2 - k * arrheniusFactor β E θ₀ θ_curr_i) * (1 - η_curr_i) /
        (2 + k * arrheniusFactor β E θ₀ s) :=
    div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hη₁))
      (two_add_mul_arrheniusFactor_pos hk hβ E θ₀ s).le
  linarith

/-- Invariance of the physical fuel conversion interval `[0, 1]` under `resolvedFuelCoord` when
`0 ≤ k`, `0 ≤ β`, `0 ≤ η_curr_i`, `η_curr_i ≤ 1`, and `k * arrheniusFactor β E θ₀ θ_curr_i ≤ 2`. -/
theorem resolvedFuelCoord_mem_Icc {k β E θ₀ θ_curr_i η_curr_i : ℝ}
    (hk : 0 ≤ k) (hβ : 0 ≤ β) (hη₀ : 0 ≤ η_curr_i) (hη₁ : η_curr_i ≤ 1)
    (hkψ : k * arrheniusFactor β E θ₀ θ_curr_i ≤ 2) (s : ℝ) :
    resolvedFuelCoord k β E θ₀ θ_curr_i η_curr_i s ∈ Set.Icc 0 1 :=
  ⟨hη₀.trans (le_resolvedFuelCoord hk hβ hη₁ E θ₀ θ_curr_i s),
    resolvedFuelCoord_le_one hk hβ hη₁ hkψ s⟩

/-- Strict fuel conversion progress `η_curr_i < resolvedFuelCoord ...` whenever `0 < k`, `0 < β`,
and `η_curr_i < 1`. -/
theorem lt_resolvedFuelCoord_of_lt_one {k β η_curr_i : ℝ} (hk : 0 < k) (hβ : 0 < β)
    (hη₁ : η_curr_i < 1) (E θ₀ θ_curr_i s : ℝ) :
    η_curr_i < resolvedFuelCoord k β E θ₀ θ_curr_i η_curr_i s := by
  have hsub := resolvedFuelCoord_sub_curr hk.le hβ.le E θ₀ θ_curr_i η_curr_i s
  have hpos :
      0 < k * (arrheniusFactor β E θ₀ θ_curr_i + arrheniusFactor β E θ₀ s) * (1 - η_curr_i) /
        (2 + k * arrheniusFactor β E θ₀ s) :=
    div_pos
      (mul_pos
        (mul_pos hk (add_pos (arrheniusFactor_pos hβ E θ₀ θ_curr_i)
          (arrheniusFactor_pos hβ E θ₀ s)))
        (sub_pos.mpr hη₁))
      (two_add_mul_arrheniusFactor_pos hk.le hβ.le E θ₀ s)
  linarith

/-- Strict incomplete fuel conversion `resolvedFuelCoord ... < 1` whenever `0 ≤ k`, `0 ≤ β`,
`η_curr_i < 1`, and `k * arrheniusFactor β E θ₀ θ_curr_i < 2`. -/
theorem resolvedFuelCoord_lt_one_of_lt_one {k β E θ₀ θ_curr_i η_curr_i : ℝ}
    (hk : 0 ≤ k) (hβ : 0 ≤ β) (hη₁ : η_curr_i < 1)
    (hkψ : k * arrheniusFactor β E θ₀ θ_curr_i < 2) (s : ℝ) :
    resolvedFuelCoord k β E θ₀ θ_curr_i η_curr_i s < 1 := by
  have h1 := one_sub_resolvedFuelCoord_eq_mul hk hβ E θ₀ θ_curr_i η_curr_i s
  have hpos :
      0 < (2 - k * arrheniusFactor β E θ₀ θ_curr_i) * (1 - η_curr_i) /
        (2 + k * arrheniusFactor β E θ₀ s) :=
    div_pos (mul_pos (by linarith) (sub_pos.mpr hη₁))
      (two_add_mul_arrheniusFactor_pos hk hβ E θ₀ s)
  linarith

/-- Continuity of `s ↦ resolvedFuelCoord k β E θ₀ θ_curr_i η_curr_i s` on `[0, ∞)` for `0 ≤ k`,
`0 ≤ β`, and `0 < θ₀`. -/
theorem continuousOn_resolvedFuelCoord {k β : ℝ} (hk : 0 ≤ k) (hβ : 0 ≤ β)
    (E : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (θ_curr_i η_curr_i : ℝ) :
    ContinuousOn (resolvedFuelCoord k β E θ₀ θ_curr_i η_curr_i) {s : ℝ | 0 ≤ s} := by
  have hψ : ContinuousOn (arrheniusFactor β E θ₀) {s : ℝ | 0 ≤ s} :=
    continuousOn_arrheniusFactor β E hθ₀
  have hnum : ContinuousOn
      (fun s ↦ 2 * η_curr_i + k * dimlessReactionRate β E θ₀ θ_curr_i η_curr_i +
        k * arrheniusFactor β E θ₀ s) {s : ℝ | 0 ≤ s} :=
    continuousOn_const.add (continuousOn_const.mul hψ)
  have hden : ContinuousOn (fun s ↦ 2 + k * arrheniusFactor β E θ₀ s) {s : ℝ | 0 ≤ s} :=
    continuousOn_const.add (continuousOn_const.mul hψ)
  exact hnum.div hden fun s _ ↦ (two_add_mul_arrheniusFactor_pos hk hβ E θ₀ s).ne'

/-- Continuity of `resolvedFuelVec M k β E θ₀ θ_curr η_curr` on
`Complementarity.nonnegOrthant (Fin M)` for `0 ≤ k`, `0 ≤ β`, and `0 < θ₀`. -/
theorem continuousOn_resolvedFuelVec (M : ℕ) {k β : ℝ} (hk : 0 ≤ k) (hβ : 0 ≤ β)
    (E : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (θ_curr η_curr : Fin M → ℝ) :
    ContinuousOn (resolvedFuelVec M k β E θ₀ θ_curr η_curr)
      (Complementarity.nonnegOrthant (Fin M)) := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  exact (continuousOn_resolvedFuelCoord hk hβ E hθ₀ (θ_curr i) (η_curr i)).comp
    (continuous_apply i).continuousOn fun θ hθ ↦ Complementarity.mem_nonnegOrthant.mp hθ i

/-! ### 2. Discrete Combustion MNCP Step and Exact Reduction to Pure NCP -/

/-- Single-step discrete Crank–Nicolson mixed complementarity solution predicate advancing state
`(θ_curr, η_curr)` to `(θ_next, η_next)` with left Dirichlet boundary temperature `θ₀_bnd`. -/
def IsCombustionMNCPStep (M : ℕ) (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) : Prop :=
  IsMNCPSolution
    (discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr)
    (discreteFuelMapQ M k β E θ₀ θ_curr η_curr)
    θ_next η_next

/-- Definitional expansion of `IsCombustionMNCPStep`. -/
theorem isCombustionMNCPStep_def (M : ℕ) (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) :
    IsCombustionMNCPStep M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next ↔
      IsMNCPSolution
        (discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr)
        (discreteFuelMapQ M k β E θ₀ θ_curr η_curr)
        θ_next η_next := Iff.rfl

/-- Logical equivalence unfolding `IsCombustionMNCPStep`. -/
@[simp, grind =]
theorem isCombustionMNCPStep_iff {M : ℕ} {μ H lam k β E θ₀ : ℝ} {F : ℝ → ℝ} {θ₀_bnd : ℝ}
    {θ_curr η_curr θ_next η_next : Fin M → ℝ} :
    IsCombustionMNCPStep M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next ↔
      IsMNCPSolution
        (discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr)
        (discreteFuelMapQ M k β E θ₀ θ_curr η_curr)
        θ_next η_next := Iff.rfl

/-- Componentwise nonnegativity `0 ≤ θ_next i` of the temperature in `IsCombustionMNCPStep`. -/
theorem IsCombustionMNCPStep.theta_nonneg {M : ℕ} {μ H lam k β E θ₀ : ℝ} {F : ℝ → ℝ}
    {θ₀_bnd : ℝ} {θ_curr η_curr θ_next η_next : Fin M → ℝ}
    (h : IsCombustionMNCPStep M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next)
    (i : Fin M) : 0 ≤ θ_next i :=
  IsMNCPSolution.theta_nonneg h i

/-- Componentwise nonnegativity `0 ≤ discreteThermalMapG ... i` in `IsCombustionMNCPStep`. -/
theorem IsCombustionMNCPStep.mapG_nonneg {M : ℕ} {μ H lam k β E θ₀ : ℝ} {F : ℝ → ℝ}
    {θ₀_bnd : ℝ} {θ_curr η_curr θ_next η_next : Fin M → ℝ}
    (h : IsCombustionMNCPStep M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next)
    (i : Fin M) :
    0 ≤ discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next i :=
  IsMNCPSolution.mapG_nonneg h i

/-- Inner-product orthogonality `discreteThermalMapG ... ⬝ᵥ θ_next = 0` in
`IsCombustionMNCPStep`. -/
theorem IsCombustionMNCPStep.dotProduct_eq_zero {M : ℕ} {μ H lam k β E θ₀ : ℝ} {F : ℝ → ℝ}
    {θ₀_bnd : ℝ} {θ_curr η_curr θ_next η_next : Fin M → ℝ}
    (h : IsCombustionMNCPStep M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next) :
    discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next ⬝ᵥ θ_next = 0 :=
  IsMNCPSolution.dotProduct_eq_zero h

/-- Nodal complementarity `discreteThermalMapG ... i * θ_next i = 0` in
`IsCombustionMNCPStep`. -/
theorem IsCombustionMNCPStep.mul_eq_zero {M : ℕ} {μ H lam k β E θ₀ : ℝ} {F : ℝ → ℝ}
    {θ₀_bnd : ℝ} {θ_curr η_curr θ_next η_next : Fin M → ℝ}
    (h : IsCombustionMNCPStep M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next)
    (i : Fin M) :
    discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next i *
        θ_next i = 0 :=
  IsMNCPSolution.mul_eq_zero h i

/-- At any active node where `0 < θ_next i`, `discreteThermalMapG ... i = 0`. -/
theorem IsCombustionMNCPStep.mapG_eq_zero_of_pos {M : ℕ} {μ H lam k β E θ₀ : ℝ} {F : ℝ → ℝ}
    {θ₀_bnd : ℝ} {θ_curr η_curr θ_next η_next : Fin M → ℝ}
    (h : IsCombustionMNCPStep M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next)
    {i : Fin M} (hpos : 0 < θ_next i) :
    discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next i = 0 :=
  IsMNCPSolution.mapG_eq_zero_of_pos h hpos

/-- Exact satisfaction of the discrete fuel balance `discreteFuelMapQ ... = 0` in
`IsCombustionMNCPStep`. -/
theorem IsCombustionMNCPStep.mapQ_eq_zero {M : ℕ} {μ H lam k β E θ₀ : ℝ} {F : ℝ → ℝ}
    {θ₀_bnd : ℝ} {θ_curr η_curr θ_next η_next : Fin M → ℝ}
    (h : IsCombustionMNCPStep M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next) :
    discreteFuelMapQ M k β E θ₀ θ_curr η_curr θ_next η_next = 0 :=
  IsMNCPSolution.mapQ_eq_zero h

/-- Reduced pure-temperature nonlinear complementarity operator obtained by substituting
`resolvedFuelVec` into `discreteThermalMapG`. -/
noncomputable def reducedThermalNCPMap (M : ℕ) (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ)
    (θ₀_bnd : ℝ) (θ_curr η_curr θ_next : Fin M → ℝ) : Fin M → ℝ :=
  discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next
    (resolvedFuelVec M k β E θ₀ θ_curr η_curr θ_next)

/-- Function-level unfolding identity for `reducedThermalNCPMap`. -/
lemma reducedThermalNCPMap_def (M : ℕ) (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ)
    (θ₀_bnd : ℝ) (θ_curr η_curr θ_next : Fin M → ℝ) :
    reducedThermalNCPMap M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next =
      discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next
        (resolvedFuelVec M k β E θ₀ θ_curr η_curr θ_next) := rfl

/-- Nodal evaluation of `reducedThermalNCPMap`. -/
@[simp, grind =]
lemma reducedThermalNCPMap_apply (M : ℕ) (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ)
    (θ₀_bnd : ℝ) (θ_curr η_curr θ_next : Fin M → ℝ) (i : Fin M) :
    reducedThermalNCPMap M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next i =
      discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next
        (resolvedFuelVec M k β E θ₀ θ_curr η_curr θ_next) i := rfl

/-- Decomposition of `reducedThermalNCPMap` into its principal linear diffusion operator
`diffusionMatrixA M μ H *ᵥ θ_next` plus the reduced convective-reaction perturbation. -/
theorem reducedThermalNCPMap_eq_diffusionMatrixA_add (M : ℕ) (μ H lam k β E θ₀ : ℝ)
    (F : ℝ → ℝ) (θ₀_bnd : ℝ) (θ_curr η_curr θ_next : Fin M → ℝ) :
    reducedThermalNCPMap M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next =
      diffusionMatrixA M μ H *ᵥ θ_next +
        (lam • fluxDiffVec M F θ₀_bnd θ_next -
          (2 * k) • reactionVec M β E θ₀ θ_next
            (resolvedFuelVec M k β E θ₀ θ_curr η_curr θ_next) -
          thermalRhsLD M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr) := by
  rw [reducedThermalNCPMap_def, discreteThermalMapG_eq_diffusionMatrixA_add]

/-- **Exact MNCP ↔ Reduced NCP Equivalence**: for `0 ≤ k` and `0 ≤ β`, `(θ_next, η_next)` solves
the coupled `2 M`-variable mixed complementarity step `IsCombustionMNCPStep` if and only if
`θ_next` solves the reduced `M`-variable nonlinear complementarity problem for
`reducedThermalNCPMap` and `η_next = resolvedFuelVec M k β E θ₀ θ_curr η_curr θ_next`. -/
theorem isCombustionMNCPStep_iff_reduced_ncp (M : ℕ) (μ H lam : ℝ) {k β : ℝ}
    (hk : 0 ≤ k) (hβ : 0 ≤ β) (E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) :
    IsCombustionMNCPStep M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next ↔
      Complementarity.IsNCPSolution
        (reducedThermalNCPMap M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr) θ_next ∧
      η_next = resolvedFuelVec M k β E θ₀ θ_curr η_curr θ_next := by
  rw [isCombustionMNCPStep_def,
    isMNCPSolution_iff_reduced_isNCPSolution fun θ _ η ↦
      discreteFuelMapQ_eq_zero_iff_resolvedFuelVec M hk hβ E θ₀ θ_curr η_curr θ η]
  rfl

/-- Stampacchia variational-inequality characterization of `IsCombustionMNCPStep` on the
nonnegative orthant of `EuclideanSpace ℝ (Fin M)`. -/
theorem isCombustionMNCPStep_iff_isVariationalInequalitySol (M : ℕ)
    (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr : Fin M → ℝ) (θ_next : EuclideanSpace ℝ (Fin M)) (η_next : Fin M → ℝ) :
    IsCombustionMNCPStep M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next.ofLp η_next ↔
      GameTheory.IsVariationalInequalitySol {z : EuclideanSpace ℝ (Fin M) | ∀ i, 0 ≤ z i}
        (fun z ↦ WithLp.toLp 2
          (discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr z.ofLp η_next))
        θ_next ∧
      discreteFuelMapQ M k β E θ₀ θ_curr η_curr θ_next.ofLp η_next = 0 := by
  rw [isCombustionMNCPStep_def, isMNCPSolution_iff_isVariationalInequalitySol]

/-- Componentwise projected fixed-point characterization of `IsCombustionMNCPStep` for any step
parameter `0 < τ`. -/
theorem isCombustionMNCPStep_iff_max_smul_eq {M : ℕ} {μ H lam k β E θ₀ : ℝ}
    {F : ℝ → ℝ} {θ₀_bnd : ℝ} {θ_curr η_curr θ_next η_next : Fin M → ℝ}
    {τ : ℝ} (hτ : 0 < τ) :
    IsCombustionMNCPStep M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next ↔
      (∀ i, max (θ_next i -
          τ * discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next i)
        0 = θ_next i) ∧
      discreteFuelMapQ M k β E θ₀ θ_curr η_curr θ_next η_next = 0 := by
  rw [isCombustionMNCPStep_def, isMNCPSolution_iff_max_smul_eq hτ]

/-- Every solution `(θ_next, η_next)` of `IsCombustionMNCPStep` with `0 ≤ k` and `0 ≤ β`
satisfies `η_next = resolvedFuelVec M k β E θ₀ θ_curr η_curr θ_next`. -/
theorem IsCombustionMNCPStep.eta_eq_resolvedFuelVec {M : ℕ} {μ H lam k β E θ₀ : ℝ}
    {F : ℝ → ℝ} {θ₀_bnd : ℝ} {θ_curr η_curr θ_next η_next : Fin M → ℝ}
    (hstep : IsCombustionMNCPStep M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next)
    (hk : 0 ≤ k) (hβ : 0 ≤ β) :
    η_next = resolvedFuelVec M k β E θ₀ θ_curr η_curr θ_next :=
  (discreteFuelMapQ_eq_zero_iff_resolvedFuelVec M hk hβ E θ₀ θ_curr η_curr θ_next η_next).mp
    hstep.mapQ_eq_zero

/-- Nodal `[0, 1]` invariance and conversion monotonicity across a single `IsCombustionMNCPStep`
under `k * arrheniusFactor β E θ₀ (θ_curr i) ≤ 2`. -/
theorem IsCombustionMNCPStep.eta_mem_Icc_and_le {M : ℕ} {μ H lam k β E θ₀ : ℝ}
    {F : ℝ → ℝ} {θ₀_bnd : ℝ} {θ_curr η_curr θ_next η_next : Fin M → ℝ}
    (hstep : IsCombustionMNCPStep M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next)
    (hk : 0 ≤ k) (hβ : 0 ≤ β) {i : Fin M}
    (hη₀ : 0 ≤ η_curr i) (hη₁ : η_curr i ≤ 1)
    (hkψ : k * arrheniusFactor β E θ₀ (θ_curr i) ≤ 2) :
    η_next i ∈ Set.Icc 0 1 ∧ η_curr i ≤ η_next i := by
  rw [hstep.eta_eq_resolvedFuelVec hk hβ, resolvedFuelVec_apply]
  exact ⟨resolvedFuelCoord_mem_Icc hk hβ hη₀ hη₁ hkψ (θ_next i),
    le_resolvedFuelCoord hk hβ hη₁ E θ₀ (θ_curr i) (θ_next i)⟩

/-- **Crank–Nicolson discrete thermal differential inequality**: for `2 ≤ M`, `h ≠ 0`, and
`0 < k`, every `IsCombustionMNCPStep` solution with `μ = k / h ^ 2` and `lam = k / h` satisfies
the Crank–Nicolson discrete heat inequality at every node `i : Fin M`. -/
theorem IsCombustionMNCPStep.cn_thermal_ineq {M : ℕ} {h k H β E θ₀ : ℝ} {F : ℝ → ℝ}
    {θ₀_bnd : ℝ} {θ_curr η_curr θ_next η_next : Fin M → ℝ}
    (hstep : IsCombustionMNCPStep M (k / h ^ 2) H (k / h) k β E θ₀ F θ₀_bnd
      θ_curr η_curr θ_next η_next)
    (hM : 2 ≤ M) (hh : h ≠ 0) (hk : 0 < k) (i : Fin M) :
    0 ≤ cnTimeDiff k θ_curr θ_next i +
      cnCentralFluxDiff h (F ∘ extendGridVec θ₀_bnd θ_curr)
        (F ∘ extendGridVec θ₀_bnd θ_next) i -
      H * cnSecondSpaceDiff h (extendGridVec θ₀_bnd θ_curr)
        (extendGridVec θ₀_bnd θ_next) i -
      cnReactionAvg (reactionVec M β E θ₀ θ_curr η_curr)
        (reactionVec M β E θ₀ θ_next η_next) i :=
  (nonneg_discreteThermalMapG_apply_iff_cn hM hh hk H β E θ₀ F θ₀_bnd
    θ_curr η_curr θ_next η_next i).mp (hstep.mapG_nonneg i)

/-- **Active-zone Crank–Nicolson discrete thermal PDE exactness**: for `2 ≤ M`, `h ≠ 0`, and
`0 < k`, at every active node `0 < θ_next i`, an `IsCombustionMNCPStep` solution satisfies the
exact Crank–Nicolson discrete heat equation (`= 0`). -/
theorem IsCombustionMNCPStep.cn_thermal_eq_zero_of_pos {M : ℕ} {h k H β E θ₀ : ℝ}
    {F : ℝ → ℝ} {θ₀_bnd : ℝ} {θ_curr η_curr θ_next η_next : Fin M → ℝ}
    (hstep : IsCombustionMNCPStep M (k / h ^ 2) H (k / h) k β E θ₀ F θ₀_bnd
      θ_curr η_curr θ_next η_next)
    (hM : 2 ≤ M) (hh : h ≠ 0) (hk : 0 < k) {i : Fin M} (hpos : 0 < θ_next i) :
    cnTimeDiff k θ_curr θ_next i +
        cnCentralFluxDiff h (F ∘ extendGridVec θ₀_bnd θ_curr)
          (F ∘ extendGridVec θ₀_bnd θ_next) i -
        H * cnSecondSpaceDiff h (extendGridVec θ₀_bnd θ_curr)
          (extendGridVec θ₀_bnd θ_next) i -
        cnReactionAvg (reactionVec M β E θ₀ θ_curr η_curr)
          (reactionVec M β E θ₀ θ_next η_next) i = 0 := by
  have hG0 := hstep.mapG_eq_zero_of_pos hpos
  rw [discreteThermalMapG_eq_four_mul_k_cn hM hh hk.ne' H β E θ₀ F θ₀_bnd
    θ_curr η_curr θ_next η_next i] at hG0
  exact (_root_.mul_eq_zero.mp hG0).resolve_left (mul_ne_zero (by norm_num) hk.ne')

/-- **Crank–Nicolson discrete fuel equation exactness**: for `0 < k`, every `IsCombustionMNCPStep`
solution satisfies the exact Crank–Nicolson discrete fuel ODE (`= 0`) at every node `i : Fin M`. -/
theorem IsCombustionMNCPStep.cn_fuel_eq_zero {M : ℕ} {μ H lam k β E θ₀ : ℝ}
    {F : ℝ → ℝ} {θ₀_bnd : ℝ} {θ_curr η_curr θ_next η_next : Fin M → ℝ}
    (hstep : IsCombustionMNCPStep M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next)
    (hk : 0 < k) (i : Fin M) :
    cnTimeDiff k η_curr η_next i -
      cnReactionAvg (reactionVec M β E θ₀ θ_curr η_curr)
        (reactionVec M β E θ₀ θ_next η_next) i = 0 :=
  (discreteFuelMapQ_eq_zero_iff_cn M hk.ne' β E θ₀ θ_curr η_curr θ_next η_next).mp
    hstep.mapQ_eq_zero i

/-! ### 3. Unconditional Single-Step Solvability and Reservoir Ignition Positivity -/

private noncomputable def reducedThermalPerturbation (M : ℕ) (μ H lam k β E θ₀ u θ₀_bnd : ℝ)
    (θ_curr η_curr θ_next : Fin M → ℝ) : Fin M → ℝ :=
  lam • fluxDiffVec M (convectiveFlux u θ₀) θ₀_bnd θ_next -
    (2 * k) • reactionVec M β E θ₀ θ_next
      (resolvedFuelVec M k β E θ₀ θ_curr η_curr θ_next) -
    thermalRhsLD M μ H lam k β E θ₀ (convectiveFlux u θ₀) θ₀_bnd θ_curr η_curr

private lemma continuousOn_fluxDiffVec_convectiveFlux (M : ℕ) (u : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (θ₀_bnd : ℝ) :
    ContinuousOn (fluxDiffVec M (convectiveFlux u θ₀) θ₀_bnd)
      (Complementarity.nonnegOrthant (Fin M)) := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  have hF : ContinuousOn (convectiveFlux u θ₀) {s : ℝ | 0 ≤ s} :=
    continuousOn_convectiveFlux u hθ₀
  rcases Nat.lt_or_ge (i.1 + 1) M with hlast | hlast
  · rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hM2 : 2 ≤ M := by omega
      have hfun :
          (fun θ : Fin M → ℝ ↦ fluxDiffVec M (convectiveFlux u θ₀) θ₀_bnd θ i) =
            fun θ ↦ convectiveFlux u θ₀ (θ ⟨1, by omega⟩) - convectiveFlux u θ₀ θ₀_bnd := by
        ext θ
        exact fluxDiffVec_of_val_eq_zero hM2 (convectiveFlux u θ₀) θ₀_bnd θ hi0
      rw [hfun]
      exact (hF.comp (continuous_apply (⟨1, by omega⟩ : Fin M)).continuousOn
        fun θ hθ ↦ Complementarity.mem_nonnegOrthant.mp hθ _).sub continuousOn_const
    · have hfun :
          (fun θ : Fin M → ℝ ↦ fluxDiffVec M (convectiveFlux u θ₀) θ₀_bnd θ i) =
            fun θ ↦ convectiveFlux u θ₀ (θ ⟨i.1 + 1, hlast⟩) -
              convectiveFlux u θ₀ (θ ⟨i.1 - 1, by omega⟩) := by
        ext θ
        exact fluxDiffVec_of_interior (convectiveFlux u θ₀) θ₀_bnd θ hipos hlast
      rw [hfun]
      exact (hF.comp (continuous_apply (⟨i.1 + 1, hlast⟩ : Fin M)).continuousOn
          fun θ hθ ↦ Complementarity.mem_nonnegOrthant.mp hθ _).sub
        (hF.comp (continuous_apply (⟨i.1 - 1, by omega⟩ : Fin M)).continuousOn
          fun θ hθ ↦ Complementarity.mem_nonnegOrthant.mp hθ _)
  · have heq : i.1 + 1 = M := by omega
    have hfun :
        (fun θ : Fin M → ℝ ↦ fluxDiffVec M (convectiveFlux u θ₀) θ₀_bnd θ i) = fun _ ↦ 0 := by
      ext θ
      exact fluxDiffVec_of_val_add_one_eq (convectiveFlux u θ₀) θ₀_bnd θ heq
    rw [hfun]
    exact continuousOn_const

private lemma continuousOn_reducedThermalPerturbation (M : ℕ) (μ H lam : ℝ) {k β : ℝ}
    (hk : 0 ≤ k) (hβ : 0 ≤ β) (E : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (u θ₀_bnd : ℝ)
    (θ_curr η_curr : Fin M → ℝ) :
    ContinuousOn (reducedThermalPerturbation M μ H lam k β E θ₀ u θ₀_bnd θ_curr η_curr)
      (Complementarity.nonnegOrthant (Fin M)) := by
  have hflux : ContinuousOn
      (fun θ ↦ lam • fluxDiffVec M (convectiveFlux u θ₀) θ₀_bnd θ)
      (Complementarity.nonnegOrthant (Fin M)) :=
    (continuousOn_fluxDiffVec_convectiveFlux M u hθ₀ θ₀_bnd).const_smul lam
  have hreac_vec : ContinuousOn
      (fun θ : Fin M → ℝ ↦ reactionVec M β E θ₀ θ
        (resolvedFuelVec M k β E θ₀ θ_curr η_curr θ))
      (Complementarity.nonnegOrthant (Fin M)) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    have hfun :
        (fun θ : Fin M → ℝ ↦ reactionVec M β E θ₀ θ
          (resolvedFuelVec M k β E θ₀ θ_curr η_curr θ) i) =
          fun θ ↦ arrheniusFactor β E θ₀ (θ i) *
            (1 - resolvedFuelCoord k β E θ₀ (θ_curr i) (η_curr i) (θ i)) := by
      ext θ
      rw [reactionVec_apply, resolvedFuelVec_apply, dimlessReactionRate_eq_arrheniusFactor_mul]
    rw [hfun]
    have hψ : ContinuousOn (fun θ : Fin M → ℝ ↦ arrheniusFactor β E θ₀ (θ i))
        (Complementarity.nonnegOrthant (Fin M)) :=
      (continuousOn_arrheniusFactor β E hθ₀).comp (continuous_apply i).continuousOn
        fun θ hθ ↦ Complementarity.mem_nonnegOrthant.mp hθ i
    have hres : ContinuousOn
        (fun θ : Fin M → ℝ ↦ resolvedFuelCoord k β E θ₀ (θ_curr i) (η_curr i) (θ i))
        (Complementarity.nonnegOrthant (Fin M)) :=
      (continuousOn_resolvedFuelCoord hk hβ E hθ₀ (θ_curr i) (η_curr i)).comp
        (continuous_apply i).continuousOn
        fun θ hθ ↦ Complementarity.mem_nonnegOrthant.mp hθ i
    exact hψ.mul (continuousOn_const.sub hres)
  exact (hflux.sub (hreac_vec.const_smul (2 * k))).sub continuousOn_const

private lemma abs_fluxDiffVec_convectiveFlux_le (M : ℕ) (u : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (θ₀_bnd : ℝ) {θ : Fin M → ℝ} (hθ : θ ∈ Complementarity.nonnegOrthant (Fin M)) (i : Fin M) :
    |fluxDiffVec M (convectiveFlux u θ₀) θ₀_bnd θ i| ≤
      2 * (|u| * θ₀) + |convectiveFlux u θ₀ θ₀_bnd| := by
  have hθ_nn : ∀ j : Fin M, 0 ≤ θ j := Complementarity.mem_nonnegOrthant.mp hθ
  have huθ₀ : 0 ≤ |u| * θ₀ := mul_nonneg (abs_nonneg u) hθ₀.le
  rcases Nat.lt_or_ge (i.1 + 1) M with hlast | hlast
  · rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hM2 : 2 ≤ M := by omega
      rw [fluxDiffVec_of_val_eq_zero hM2 (convectiveFlux u θ₀) θ₀_bnd θ hi0]
      have hsub := abs_sub (convectiveFlux u θ₀ (θ ⟨1, by omega⟩)) (convectiveFlux u θ₀ θ₀_bnd)
      have hb1 := abs_convectiveFlux_le u hθ₀ (hθ_nn ⟨1, by omega⟩)
      linarith
    · rw [fluxDiffVec_of_interior (convectiveFlux u θ₀) θ₀_bnd θ hipos hlast]
      have hsub := abs_sub (convectiveFlux u θ₀ (θ ⟨i.1 + 1, hlast⟩))
        (convectiveFlux u θ₀ (θ ⟨i.1 - 1, by omega⟩))
      have hb1 := abs_convectiveFlux_le u hθ₀ (hθ_nn ⟨i.1 + 1, hlast⟩)
      have hb2 := abs_convectiveFlux_le u hθ₀ (hθ_nn ⟨i.1 - 1, by omega⟩)
      have hFbnd : 0 ≤ |convectiveFlux u θ₀ θ₀_bnd| := abs_nonneg _
      linarith
  · have heq : i.1 + 1 = M := by omega
    rw [fluxDiffVec_of_val_add_one_eq (convectiveFlux u θ₀) θ₀_bnd θ heq, abs_zero]
    have hFbnd : 0 ≤ |convectiveFlux u θ₀ θ₀_bnd| := abs_nonneg _
    linarith

private noncomputable def reducedThermalBoundConst (M : ℕ) (μ H lam k β E θ₀ u θ₀_bnd : ℝ)
    (θ_curr η_curr : Fin M → ℝ) : ℝ :=
  |lam| * (2 * (|u| * θ₀) + |convectiveFlux u θ₀ θ₀_bnd|) +
    k * (β * Real.exp (|E| / θ₀)) *
      (∑ j : Fin M, |2 * (1 - η_curr j) -
        k * dimlessReactionRate β E θ₀ (θ_curr j) (η_curr j)|) +
    ∑ j : Fin M,
      |thermalRhsLD M μ H lam k β E θ₀ (convectiveFlux u θ₀) θ₀_bnd θ_curr η_curr j|

private lemma reducedThermalBoundConst_nonneg (M : ℕ) (μ H lam : ℝ) {k β : ℝ}
    (hk : 0 ≤ k) (hβ : 0 ≤ β) (E : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (u θ₀_bnd : ℝ)
    (θ_curr η_curr : Fin M → ℝ) :
    0 ≤ reducedThermalBoundConst M μ H lam k β E θ₀ u θ₀_bnd θ_curr η_curr := by
  dsimp only [reducedThermalBoundConst]
  have h1 : 0 ≤ |lam| * (2 * (|u| * θ₀) + |convectiveFlux u θ₀ θ₀_bnd|) := by positivity
  have h2 : 0 ≤ k * (β * Real.exp (|E| / θ₀)) *
      (∑ j : Fin M, |2 * (1 - η_curr j) -
        k * dimlessReactionRate β E θ₀ (θ_curr j) (η_curr j)|) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have h3 : 0 ≤ ∑ j : Fin M,
      |thermalRhsLD M μ H lam k β E θ₀ (convectiveFlux u θ₀) θ₀_bnd θ_curr η_curr j| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith

private lemma neg_reducedThermalBoundConst_le (M : ℕ) (μ H lam : ℝ) {k β : ℝ}
    (hk : 0 ≤ k) (hβ : 0 ≤ β) (E : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (u θ₀_bnd : ℝ)
    (θ_curr η_curr : Fin M → ℝ) {θ : Fin M → ℝ}
    (hθ : θ ∈ Complementarity.nonnegOrthant (Fin M)) (i : Fin M) :
    -reducedThermalBoundConst M μ H lam k β E θ₀ u θ₀_bnd θ_curr η_curr ≤
      reducedThermalPerturbation M μ H lam k β E θ₀ u θ₀_bnd θ_curr η_curr θ i := by
  have hθi : 0 ≤ θ i := Complementarity.mem_nonnegOrthant.mp hθ i
  have hflux :
      |lam * fluxDiffVec M (convectiveFlux u θ₀) θ₀_bnd θ i| ≤
        |lam| * (2 * (|u| * θ₀) + |convectiveFlux u θ₀ θ₀_bnd|) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_fluxDiffVec_convectiveFlux_le M u hθ₀ θ₀_bnd hθ i)
      (abs_nonneg lam)
  have hreac_i :
      |2 * k * dimlessReactionRate β E θ₀ (θ i)
          (resolvedFuelCoord k β E θ₀ (θ_curr i) (η_curr i) (θ i))| ≤
        k * (β * Real.exp (|E| / θ₀)) *
          (∑ j : Fin M, |2 * (1 - η_curr j) -
            k * dimlessReactionRate β E θ₀ (θ_curr j) (η_curr j)|) := by
    have h2k : 0 ≤ 2 * k := by linarith
    have habs_rate := abs_dimlessReactionRate_resolvedFuelCoord_le hk hβ E hθ₀
      (θ_curr i) (η_curr i) hθi
    have hsum_le :
        |2 * (1 - η_curr i) - k * dimlessReactionRate β E θ₀ (θ_curr i) (η_curr i)| ≤
          ∑ j : Fin M, |2 * (1 - η_curr j) -
            k * dimlessReactionRate β E θ₀ (θ_curr j) (η_curr j)| :=
      Finset.single_le_sum
        (f := fun j : Fin M ↦
          |2 * (1 - η_curr j) - k * dimlessReactionRate β E θ₀ (θ_curr j) (η_curr j)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    rw [abs_mul, abs_of_nonneg h2k]
    calc
      2 * k * |dimlessReactionRate β E θ₀ (θ i)
          (resolvedFuelCoord k β E θ₀ (θ_curr i) (η_curr i) (θ i))|
          ≤ 2 * k * (2⁻¹ * (β * Real.exp (|E| / θ₀)) *
              |2 * (1 - η_curr i) - k * dimlessReactionRate β E θ₀ (θ_curr i) (η_curr i)|) :=
            mul_le_mul_of_nonneg_left habs_rate h2k
      _ = k * (β * Real.exp (|E| / θ₀)) *
            |2 * (1 - η_curr i) - k * dimlessReactionRate β E θ₀ (θ_curr i) (η_curr i)| := by
            ring
      _ ≤ k * (β * Real.exp (|E| / θ₀)) *
            (∑ j : Fin M, |2 * (1 - η_curr j) -
              k * dimlessReactionRate β E θ₀ (θ_curr j) (η_curr j)|) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hLD_i :
      |thermalRhsLD M μ H lam k β E θ₀ (convectiveFlux u θ₀) θ₀_bnd θ_curr η_curr i| ≤
        ∑ j : Fin M,
          |thermalRhsLD M μ H lam k β E θ₀ (convectiveFlux u θ₀) θ₀_bnd θ_curr η_curr j| :=
    Finset.single_le_sum
      (f := fun j : Fin M ↦
        |thermalRhsLD M μ H lam k β E θ₀ (convectiveFlux u θ₀) θ₀_bnd θ_curr η_curr j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have heval :
      reducedThermalPerturbation M μ H lam k β E θ₀ u θ₀_bnd θ_curr η_curr θ i =
        lam * fluxDiffVec M (convectiveFlux u θ₀) θ₀_bnd θ i -
          2 * k * dimlessReactionRate β E θ₀ (θ i)
            (resolvedFuelCoord k β E θ₀ (θ_curr i) (η_curr i) (θ i)) -
          thermalRhsLD M μ H lam k β E θ₀ (convectiveFlux u θ₀) θ₀_bnd θ_curr η_curr i := by
    simp only [reducedThermalPerturbation, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      reactionVec_apply, resolvedFuelVec_apply]
  rw [heval]
  dsimp only [reducedThermalBoundConst]
  have hlow1 := neg_abs_le (lam * fluxDiffVec M (convectiveFlux u θ₀) θ₀_bnd θ i)
  have hup2 := le_abs_self (2 * k * dimlessReactionRate β E θ₀ (θ i)
    (resolvedFuelCoord k β E θ₀ (θ_curr i) (η_curr i) (θ i)))
  have hup3 := le_abs_self
    (thermalRhsLD M μ H lam k β E θ₀ (convectiveFlux u θ₀) θ₀_bnd θ_curr η_curr i)
  linarith

/-- Compactness of the reduced single-step NCP solution set
`Complementarity.ncpSolutionSet (reducedThermalNCPMap ...)` for `2 ≤ M`, `0 ≤ μ * H`, `0 ≤ k`,
`0 ≤ β`, and `0 < θ₀`. -/
theorem isCompact_ncpSolutionSet_reducedThermalNCPMap {M : ℕ} (hM : 2 ≤ M)
    {μ H : ℝ} (hμH : 0 ≤ μ * H) (lam : ℝ) {k β : ℝ} (hk : 0 ≤ k) (hβ : 0 ≤ β)
    (E : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (u θ₀_bnd : ℝ) (θ_curr η_curr : Fin M → ℝ) :
    IsCompact (Complementarity.ncpSolutionSet
      (reducedThermalNCPMap M μ H lam k β E θ₀ (convectiveFlux u θ₀) θ₀_bnd θ_curr η_curr)) := by
  have hfun :
      reducedThermalNCPMap M μ H lam k β E θ₀ (convectiveFlux u θ₀) θ₀_bnd θ_curr η_curr =
        fun z ↦ diffusionMatrixA M μ H *ᵥ z +
          reducedThermalPerturbation M μ H lam k β E θ₀ u θ₀_bnd θ_curr η_curr z := by
    ext z i
    rw [reducedThermalNCPMap_eq_diffusionMatrixA_add]
    rfl
  rw [hfun]
  exact isCompact_ncpSolutionSet_diffusionMatrixA_add hM hμH
    (continuousOn_reducedThermalPerturbation M μ H lam hk hβ E hθ₀ u θ₀_bnd θ_curr η_curr)
    (reducedThermalBoundConst_nonneg M μ H lam hk hβ E hθ₀ u θ₀_bnd θ_curr η_curr)
    fun θ hθ i ↦ neg_reducedThermalBoundConst_le M μ H lam hk hβ E hθ₀ u θ₀_bnd θ_curr η_curr
      hθ i

/-- Unconditional existence of a reduced single-step NCP solution `θ_next` for
`reducedThermalNCPMap` whenever `2 ≤ M`, `0 ≤ μ * H`, `0 ≤ k`, `0 ≤ β`, and `0 < θ₀`. -/
theorem exists_isNCPSolution_reducedThermalNCPMap {M : ℕ} (hM : 2 ≤ M)
    {μ H : ℝ} (hμH : 0 ≤ μ * H) (lam : ℝ) {k β : ℝ} (hk : 0 ≤ k) (hβ : 0 ≤ β)
    (E : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (u θ₀_bnd : ℝ) (θ_curr η_curr : Fin M → ℝ) :
    ∃ θ_next : Fin M → ℝ,
      Complementarity.IsNCPSolution
        (reducedThermalNCPMap M μ H lam k β E θ₀ (convectiveFlux u θ₀) θ₀_bnd θ_curr η_curr)
        θ_next := by
  obtain ⟨θ_next, hsol, -⟩ := exists_isNCPSolution_diffusionMatrixA_add hM hμH
    (continuousOn_reducedThermalPerturbation M μ H lam hk hβ E hθ₀ u θ₀_bnd θ_curr η_curr)
    (reducedThermalBoundConst_nonneg M μ H lam hk hβ E hθ₀ u θ₀_bnd θ_curr η_curr)
    fun θ hθ i ↦ neg_reducedThermalBoundConst_le M μ H lam hk hβ E hθ₀ u θ₀_bnd θ_curr η_curr
      hθ i
  have hfun :
      (fun z ↦ diffusionMatrixA M μ H *ᵥ z +
          reducedThermalPerturbation M μ H lam k β E θ₀ u θ₀_bnd θ_curr η_curr z) =
        reducedThermalNCPMap M μ H lam k β E θ₀ (convectiveFlux u θ₀) θ₀_bnd θ_curr η_curr := by
    ext z i
    rw [reducedThermalNCPMap_eq_diffusionMatrixA_add]
    rfl
  rw [hfun] at hsol
  exact ⟨θ_next, hsol⟩

/-- **Unconditional Single-Step Combustion MNCP Solvability**: for every `2 ≤ M`, `0 ≤ μ * H`,
`0 ≤ k`, `0 ≤ β`, `0 < θ₀`, arbitrary `lam E u θ₀_bnd : ℝ`, and arbitrary previous state
`θ_curr η_curr : Fin M → ℝ`, there exists `(θ_next, η_next)` solving `IsCombustionMNCPStep`. -/
theorem exists_isCombustionMNCPStep {M : ℕ} (hM : 2 ≤ M)
    {μ H : ℝ} (hμH : 0 ≤ μ * H) (lam : ℝ) {k β : ℝ} (hk : 0 ≤ k) (hβ : 0 ≤ β)
    (E : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (u θ₀_bnd : ℝ) (θ_curr η_curr : Fin M → ℝ) :
    ∃ θ_next η_next : Fin M → ℝ,
      IsCombustionMNCPStep M μ H lam k β E θ₀ (convectiveFlux u θ₀) θ₀_bnd
        θ_curr η_curr θ_next η_next := by
  obtain ⟨θ_next, η_next, hsol, -, -⟩ := exists_isMNCPSolution_diffusionMatrixA_add hM hμH
    (G := discreteThermalMapG M μ H lam k β E θ₀ (convectiveFlux u θ₀) θ₀_bnd θ_curr η_curr)
    (Q := discreteFuelMapQ M k β E θ₀ θ_curr η_curr)
    (φ := resolvedFuelVec M k β E θ₀ θ_curr η_curr)
    (fun θ _ η ↦ discreteFuelMapQ_eq_zero_iff_resolvedFuelVec M hk hβ E θ₀ θ_curr η_curr θ η)
    (R := reducedThermalPerturbation M μ H lam k β E θ₀ u θ₀_bnd θ_curr η_curr)
    (fun θ _ ↦ discreteThermalMapG_eq_diffusionMatrixA_add M μ H lam k β E θ₀
      (convectiveFlux u θ₀) θ₀_bnd θ_curr η_curr θ
      (resolvedFuelVec M k β E θ₀ θ_curr η_curr θ))
    (continuousOn_reducedThermalPerturbation M μ H lam hk hβ E hθ₀ u θ₀_bnd θ_curr η_curr)
    (reducedThermalBoundConst_nonneg M μ H lam hk hβ E hθ₀ u θ₀_bnd θ_curr η_curr)
    fun θ hθ i ↦ neg_reducedThermalBoundConst_le M μ H lam hk hβ E hθ₀ u θ₀_bnd θ_curr η_curr
      hθ i
  exact ⟨θ_next, η_next, hsol⟩

/-- Specialization of `exists_isCombustionMNCPStep` to Crank–Nicolson physical mesh parameters
`0 < h`, `0 < k`, `0 < P_e_T` with `μ = k / h ^ 2`, `H = 1 / P_e_T`, and `lam = k / h`. -/
theorem exists_isCombustionMNCPStep_cn {M : ℕ} (hM : 2 ≤ M)
    {h k P_e_T β θ₀ : ℝ} (hh : 0 < h) (hk : 0 < k) (hPe : 0 < P_e_T)
    (hβ : 0 ≤ β) (hθ₀ : 0 < θ₀) (u E θ₀_bnd : ℝ) (θ_curr η_curr : Fin M → ℝ) :
    ∃ θ_next η_next : Fin M → ℝ,
      IsCombustionMNCPStep M (k / h ^ 2) (1 / P_e_T) (k / h) k β E θ₀
        (convectiveFlux u θ₀) θ₀_bnd θ_curr η_curr θ_next η_next := by
  have hμH : 0 ≤ (k / h ^ 2) * (1 / P_e_T) := by positivity
  exact exists_isCombustionMNCPStep hM hμH (k / h) hk.le hβ E hθ₀ u θ₀_bnd θ_curr η_curr

/-- **Strict Ignition Positivity from Reservoir Initial State**: for `2 ≤ M`, `0 < k`, `0 < β`,
and `k * arrheniusFactor β E θ₀ 0 < 2`, every single-step MNCP solution `(θ_next, η_next)`
starting from the unburned reservoir state `(θ_curr, η_curr) = (0, 0)` with injection boundary
temperature `θ₀_bnd = 0` satisfies `0 < η_next i < 1` at every node `i : Fin M` and exhibits
strictly positive temperature `0 < θ_next i` at some node `i : Fin M`. -/
theorem reservoir_ignition_pos_of_isCombustionMNCPStep {M : ℕ} (hM : 2 ≤ M)
    {μ H lam k β E θ₀ u : ℝ} (hk : 0 < k) (hβ : 0 < β)
    (hkψ : k * arrheniusFactor β E θ₀ 0 < 2)
    {θ_next η_next : Fin M → ℝ}
    (hstep : IsCombustionMNCPStep M μ H lam k β E θ₀ (convectiveFlux u θ₀) 0 0 0
      θ_next η_next) :
    (∀ i : Fin M, 0 < η_next i ∧ η_next i < 1) ∧ (∃ i : Fin M, 0 < θ_next i) := by
  have hη_eq : η_next = resolvedFuelVec M k β E θ₀ 0 0 θ_next :=
    hstep.eta_eq_resolvedFuelVec hk.le hβ.le
  have hη_bounds : ∀ i : Fin M, 0 < η_next i ∧ η_next i < 1 := by
    intro i
    rw [hη_eq, resolvedFuelVec_apply]
    exact ⟨lt_resolvedFuelCoord_of_lt_one hk hβ zero_lt_one E θ₀ 0 (θ_next i),
      resolvedFuelCoord_lt_one_of_lt_one hk.le hβ.le zero_lt_one hkψ (θ_next i)⟩
  refine ⟨hη_bounds, ?_⟩
  by_contra hnot
  push Not at hnot
  have hθ_zero : θ_next = 0 := funext fun i ↦ le_antisymm (hnot i) (hstep.theta_nonneg i)
  let i₀ : Fin M := ⟨0, by omega⟩
  have hG_nn : 0 ≤ discreteThermalMapG M μ H lam k β E θ₀ (convectiveFlux u θ₀) 0 0 0
      θ_next η_next i₀ := hstep.mapG_nonneg i₀
  rw [hθ_zero, discreteThermalMapG_apply_of_val_eq_zero hM μ H lam k β E θ₀
    (convectiveFlux u θ₀) 0 0 0 0 η_next (rfl : i₀.1 = 0)] at hG_nn
  simp only [Pi.zero_apply, convectiveFlux_zero] at hG_nn
  have hψ0_pos : 0 < arrheniusFactor β E θ₀ 0 := arrheniusFactor_pos hβ E θ₀ 0
  have hΦ_curr_pos : 0 < dimlessReactionRate β E θ₀ 0 0 := by
    rw [dimlessReactionRate_eq_arrheniusFactor_mul]
    linarith
  have hΦ_next_pos : 0 < dimlessReactionRate β E θ₀ 0 (η_next i₀) := by
    rw [dimlessReactionRate_eq_arrheniusFactor_mul]
    exact mul_pos hψ0_pos (sub_pos.mpr (hη_bounds i₀).2)
  nlinarith

/-! ### 4. Multi-Step Time-Stepping Trajectories and Benchmark Non-Vacuity -/

/-- Multi-step Crank–Nicolson mixed complementarity trajectory over `N` steps starting from
`(θ_init, η_init)` with time-indexed left Dirichlet boundary temperatures `θ₀_bnd`. -/
def IsCombustionMNCPTrajectory (M N : ℕ) (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ)
    (θ₀_bnd : ℕ → ℝ) (θ_init η_init : Fin M → ℝ)
    (θ_seq η_seq : Fin (N + 1) → Fin M → ℝ) : Prop :=
  θ_seq 0 = θ_init ∧ η_seq 0 = η_init ∧
    ∀ n : Fin N,
      IsCombustionMNCPStep M μ H lam k β E θ₀ F (θ₀_bnd n.1)
        (θ_seq n.castSucc) (η_seq n.castSucc) (θ_seq n.succ) (η_seq n.succ)

/-- Definitional expansion of `IsCombustionMNCPTrajectory`. -/
theorem isCombustionMNCPTrajectory_def (M N : ℕ) (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ)
    (θ₀_bnd : ℕ → ℝ) (θ_init η_init : Fin M → ℝ)
    (θ_seq η_seq : Fin (N + 1) → Fin M → ℝ) :
    IsCombustionMNCPTrajectory M N μ H lam k β E θ₀ F θ₀_bnd θ_init η_init θ_seq η_seq ↔
      θ_seq 0 = θ_init ∧ η_seq 0 = η_init ∧
        ∀ n : Fin N,
          IsCombustionMNCPStep M μ H lam k β E θ₀ F (θ₀_bnd n.1)
            (θ_seq n.castSucc) (η_seq n.castSucc) (θ_seq n.succ) (η_seq n.succ) := Iff.rfl

/-- Logical equivalence unfolding `IsCombustionMNCPTrajectory`. -/
@[simp, grind =]
theorem isCombustionMNCPTrajectory_iff {M N : ℕ} {μ H lam k β E θ₀ : ℝ} {F : ℝ → ℝ}
    {θ₀_bnd : ℕ → ℝ} {θ_init η_init : Fin M → ℝ}
    {θ_seq η_seq : Fin (N + 1) → Fin M → ℝ} :
    IsCombustionMNCPTrajectory M N μ H lam k β E θ₀ F θ₀_bnd θ_init η_init θ_seq η_seq ↔
      θ_seq 0 = θ_init ∧ η_seq 0 = η_init ∧
        ∀ n : Fin N,
          IsCombustionMNCPStep M μ H lam k β E θ₀ F (θ₀_bnd n.1)
            (θ_seq n.castSucc) (η_seq n.castSucc) (θ_seq n.succ) (η_seq n.succ) := Iff.rfl

/-- Initial temperature vector identity `θ_seq 0 = θ_init` of `IsCombustionMNCPTrajectory`. -/
theorem IsCombustionMNCPTrajectory.theta_zero {M N : ℕ} {μ H lam k β E θ₀ : ℝ} {F : ℝ → ℝ}
    {θ₀_bnd : ℕ → ℝ} {θ_init η_init : Fin M → ℝ}
    {θ_seq η_seq : Fin (N + 1) → Fin M → ℝ}
    (htraj : IsCombustionMNCPTrajectory M N μ H lam k β E θ₀ F θ₀_bnd θ_init η_init θ_seq η_seq) :
    θ_seq 0 = θ_init :=
  htraj.1

/-- Initial fuel conversion vector identity `η_seq 0 = η_init` of `IsCombustionMNCPTrajectory`. -/
theorem IsCombustionMNCPTrajectory.eta_zero {M N : ℕ} {μ H lam k β E θ₀ : ℝ} {F : ℝ → ℝ}
    {θ₀_bnd : ℕ → ℝ} {θ_init η_init : Fin M → ℝ}
    {θ_seq η_seq : Fin (N + 1) → Fin M → ℝ}
    (htraj : IsCombustionMNCPTrajectory M N μ H lam k β E θ₀ F θ₀_bnd θ_init η_init θ_seq η_seq) :
    η_seq 0 = η_init :=
  htraj.2.1

/-- Step transition property at step `n : Fin N` along `IsCombustionMNCPTrajectory`. -/
theorem IsCombustionMNCPTrajectory.step {M N : ℕ} {μ H lam k β E θ₀ : ℝ} {F : ℝ → ℝ}
    {θ₀_bnd : ℕ → ℝ} {θ_init η_init : Fin M → ℝ}
    {θ_seq η_seq : Fin (N + 1) → Fin M → ℝ}
    (htraj : IsCombustionMNCPTrajectory M N μ H lam k β E θ₀ F θ₀_bnd θ_init η_init θ_seq η_seq)
    (n : Fin N) :
    IsCombustionMNCPStep M μ H lam k β E θ₀ F (θ₀_bnd n.1)
      (θ_seq n.castSucc) (η_seq n.castSucc) (θ_seq n.succ) (η_seq n.succ) :=
  htraj.2.2 n

/-- Nonnegativity of `θ_seq m i` at all instants `m : Fin (N + 1)` when `θ_init` is nonnegative. -/
theorem IsCombustionMNCPTrajectory.theta_nonneg {M N : ℕ} {μ H lam k β E θ₀ : ℝ} {F : ℝ → ℝ}
    {θ₀_bnd : ℕ → ℝ} {θ_init η_init : Fin M → ℝ}
    {θ_seq η_seq : Fin (N + 1) → Fin M → ℝ}
    (htraj : IsCombustionMNCPTrajectory M N μ H lam k β E θ₀ F θ₀_bnd θ_init η_init θ_seq η_seq)
    (hθ_init : ∀ i : Fin M, 0 ≤ θ_init i) (m : Fin (N + 1)) (i : Fin M) :
    0 ≤ θ_seq m i := by
  refine Fin.cases ?_ (fun n ↦ (htraj.step n).theta_nonneg i) m
  rw [htraj.theta_zero]
  exact hθ_init i

/-- Along any `IsCombustionMNCPTrajectory` with `0 ≤ k` and `0 ≤ β`, every step `n : Fin N`
simultaneously solves the reduced pure-temperature NCP (`reducedThermalNCPMap`) and updates fuel
conversion via `resolvedFuelVec`. -/
theorem IsCombustionMNCPTrajectory.reduced_ncp_and_eta {M N : ℕ} {μ H lam k β E θ₀ : ℝ}
    {F : ℝ → ℝ} {θ₀_bnd : ℕ → ℝ} {θ_init η_init : Fin M → ℝ}
    {θ_seq η_seq : Fin (N + 1) → Fin M → ℝ}
    (htraj : IsCombustionMNCPTrajectory M N μ H lam k β E θ₀ F θ₀_bnd θ_init η_init θ_seq η_seq)
    (hk : 0 ≤ k) (hβ : 0 ≤ β) (n : Fin N) :
    Complementarity.IsNCPSolution
      (reducedThermalNCPMap M μ H lam k β E θ₀ F (θ₀_bnd n.1)
        (θ_seq n.castSucc) (η_seq n.castSucc))
      (θ_seq n.succ) ∧
    η_seq n.succ =
      resolvedFuelVec M k β E θ₀ (θ_seq n.castSucc) (η_seq n.castSucc) (θ_seq n.succ) :=
  (isCombustionMNCPStep_iff_reduced_ncp M μ H lam hk hβ E θ₀ F (θ₀_bnd n.1)
    (θ_seq n.castSucc) (η_seq n.castSucc) (θ_seq n.succ) (η_seq n.succ)).mp (htraj.step n)

/-- **Fuel `[0, 1]` Invariance and Monotonicity along Trajectories**: if `0 ≤ k`, `0 ≤ β`,
`η_init i ∈ Set.Icc 0 1` for every `i`, and `k * arrheniusFactor β E θ₀ (θ_seq n.castSucc i) ≤ 2`
at every step `n : Fin N`, then `η_seq m i ∈ Set.Icc 0 1` for all `m : Fin (N + 1)` and
`m ↦ η_seq m i` is monotone nondecreasing at every spatial node `i : Fin M`. -/
theorem IsCombustionMNCPTrajectory.eta_mem_Icc_and_monotone {M N : ℕ} {μ H lam k β E θ₀ : ℝ}
    {F : ℝ → ℝ} {θ₀_bnd : ℕ → ℝ} {θ_init η_init : Fin M → ℝ}
    {θ_seq η_seq : Fin (N + 1) → Fin M → ℝ}
    (htraj : IsCombustionMNCPTrajectory M N μ H lam k β E θ₀ F θ₀_bnd θ_init η_init θ_seq η_seq)
    (hk : 0 ≤ k) (hβ : 0 ≤ β)
    (hη_init : ∀ i : Fin M, η_init i ∈ Set.Icc 0 1)
    (hkψ : ∀ (n : Fin N) (i : Fin M),
      k * arrheniusFactor β E θ₀ (θ_seq n.castSucc i) ≤ 2) :
    (∀ (m : Fin (N + 1)) (i : Fin M), η_seq m i ∈ Set.Icc 0 1) ∧
      (∀ i : Fin M, Monotone fun m : Fin (N + 1) ↦ η_seq m i) := by
  have hmem_nat : ∀ (m : ℕ) (hm : m < N + 1) (i : Fin M), η_seq ⟨m, hm⟩ i ∈ Set.Icc 0 1 := by
    intro m
    induction m with
    | zero =>
      intro hm i
      have h0 : (⟨0, hm⟩ : Fin (N + 1)) = 0 := rfl
      rw [h0, htraj.eta_zero]
      exact hη_init i
    | succ m ih =>
      intro hm i
      let n : Fin N := ⟨m, by omega⟩
      have hcs : n.castSucc = ⟨m, by omega⟩ := Fin.ext (Fin.val_castSucc n)
      have hsc : n.succ = ⟨m + 1, hm⟩ := Fin.ext (Fin.val_succ n)
      have hprev : η_seq n.castSucc i ∈ Set.Icc 0 1 := by
        rw [hcs]
        exact ih (by omega) i
      rw [← hsc]
      exact ((htraj.step n).eta_mem_Icc_and_le hk hβ hprev.1 hprev.2 (hkψ n i)).1
  have hmem : ∀ (m : Fin (N + 1)) (i : Fin M), η_seq m i ∈ Set.Icc 0 1 :=
    fun m i ↦ hmem_nat m.1 m.2 i
  have hstep_le : ∀ (n : Fin N) (i : Fin M), η_seq n.castSucc i ≤ η_seq n.succ i := by
    intro n i
    have hprev := hmem n.castSucc i
    exact ((htraj.step n).eta_mem_Icc_and_le hk hβ hprev.1 hprev.2 (hkψ n i)).2
  refine ⟨hmem, fun i a b hab ↦ ?_⟩
  have hchain : ∀ (d : ℕ) (c : Fin (N + 1)), a.1 + d = c.1 → η_seq a i ≤ η_seq c i := by
    intro d
    induction d with
    | zero =>
      intro c hc
      have hac : a = c := Fin.ext (by omega)
      rw [hac]
    | succ d ih =>
      intro c hc
      let n : Fin N := ⟨a.1 + d, by omega⟩
      have hprev : η_seq a i ≤ η_seq n.castSucc i :=
        ih n.castSucc (by rw [Fin.val_castSucc])
      have hsc : n.succ = c := Fin.ext (by rw [Fin.val_succ]; dsimp [n]; omega)
      rw [← hsc]
      exact hprev.trans (hstep_le n i)
  exact hchain (b.1 - a.1) b (by have hab' : a.1 ≤ b.1 := hab; omega)

/-- Coherent recursive existence of an `N`-step `IsCombustionMNCPTrajectory` for general
parameters satisfying `2 ≤ M`, `0 ≤ μ * H`, `0 ≤ k`, `0 ≤ β`, and `0 < θ₀`. -/
theorem exists_isCombustionMNCPTrajectory_of_mul_nonneg {M : ℕ} (hM : 2 ≤ M) (N : ℕ)
    {μ H : ℝ} (hμH : 0 ≤ μ * H) (lam : ℝ) {k β : ℝ} (hk : 0 ≤ k) (hβ : 0 ≤ β)
    (E : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (u : ℝ) (θ₀_bnd : ℕ → ℝ)
    (θ_init η_init : Fin M → ℝ) :
    ∃ θ_seq η_seq : Fin (N + 1) → Fin M → ℝ,
      IsCombustionMNCPTrajectory M N μ H lam k β E θ₀ (convectiveFlux u θ₀) θ₀_bnd
        θ_init η_init θ_seq η_seq := by
  classical
  let nextPair : ℕ → (Fin M → ℝ) × (Fin M → ℝ) → (Fin M → ℝ) × (Fin M → ℝ) :=
    fun m p ↦
      let hex := exists_isCombustionMNCPStep hM hμH lam hk hβ E hθ₀ u (θ₀_bnd m) p.1 p.2
      (hex.choose, hex.choose_spec.choose)
  let pairSeq : ℕ → (Fin M → ℝ) × (Fin M → ℝ) :=
    Nat.rec (θ_init, η_init) nextPair
  have hstep_nat : ∀ m : ℕ,
      IsCombustionMNCPStep M μ H lam k β E θ₀ (convectiveFlux u θ₀) (θ₀_bnd m)
        (pairSeq m).1 (pairSeq m).2 (pairSeq (m + 1)).1 (pairSeq (m + 1)).2 := by
    intro m
    exact (exists_isCombustionMNCPStep hM hμH lam hk hβ E hθ₀ u (θ₀_bnd m)
      (pairSeq m).1 (pairSeq m).2).choose_spec.choose_spec
  refine ⟨fun m ↦ (pairSeq m.1).1, fun m ↦ (pairSeq m.1).2, rfl, rfl, fun n ↦ ?_⟩
  change IsCombustionMNCPStep M μ H lam k β E θ₀ (convectiveFlux u θ₀) (θ₀_bnd n.1)
    (pairSeq n.castSucc.1).1 (pairSeq n.castSucc.1).2
    (pairSeq n.succ.1).1 (pairSeq n.succ.1).2
  rw [Fin.val_castSucc, Fin.val_succ]
  exact hstep_nat n.1

/-- **Unconditional Multi-Step Trajectory Solvability**: for every `2 ≤ M`, horizon `N : ℕ`,
`0 < h`, `0 < k`, `0 < P_e_T`, `0 < θ₀`, `0 ≤ β`, `u E : ℝ`, boundary sequence `θ₀_bnd : ℕ → ℝ`,
and initial state `(θ_init, η_init)`, there exists a coherent `(N + 1)`-instant trajectory
`(θ_seq, η_seq)` solving `IsCombustionMNCPTrajectory` with `μ = k / h ^ 2`, `H = 1 / P_e_T`,
and `lam = k / h`. -/
theorem exists_isCombustionMNCPTrajectory {M : ℕ} (hM : 2 ≤ M) (N : ℕ)
    {h k P_e_T θ₀ β : ℝ} (hh : 0 < h) (hk : 0 < k) (hPe : 0 < P_e_T)
    (hθ₀ : 0 < θ₀) (hβ : 0 ≤ β) (u E : ℝ) (θ₀_bnd : ℕ → ℝ)
    (θ_init η_init : Fin M → ℝ) :
    ∃ θ_seq η_seq : Fin (N + 1) → Fin M → ℝ,
      IsCombustionMNCPTrajectory M N (k / h ^ 2) (1 / P_e_T) (k / h) k β E θ₀
        (convectiveFlux u θ₀) θ₀_bnd θ_init η_init θ_seq η_seq := by
  have hμH : 0 ≤ (k / h ^ 2) * (1 / P_e_T) := by positivity
  exact exists_isCombustionMNCPTrajectory_of_mul_nonneg hM N hμH (k / h) hk.le hβ E hθ₀ u
    θ₀_bnd θ_init η_init

/-- Verification of the initial-reservoir reaction step bound
`benchmarkDt * arrheniusFactor benchmarkBeta benchmarkE benchmarkTheta0 0 < 2` on the benchmark
simulation constants. -/
theorem benchmarkDt_mul_arrheniusFactor_zero_lt_two :
    benchmarkDt * arrheniusFactor benchmarkBeta benchmarkE benchmarkTheta0 0 < 2 := by
  rw [arrheniusFactor_def, benchmarkDt_def, benchmarkBeta_def, benchmarkE_def,
    benchmarkTheta0_def]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have h1 := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hpow : (2 : ℝ) ^ 25 ≤ Real.exp 25 := by
    calc
      (2 : ℝ) ^ 25 ≤ (Real.exp 1) ^ 25 := pow_le_pow_left₀ (by norm_num) h2 25
      _ = Real.exp (25 * 1) := (Real.exp_nat_mul 1 25).symm
      _ = Real.exp 25 := by ring_nf
  have hexp_lt : Real.exp (-93.8 / (0 + 3.67)) < Real.exp (-25) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have hexp_inv : Real.exp (-25) ≤ (1 : ℝ) / (2 ^ 25 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) hpow
  have hbound : Real.exp (-93.8 / (0 + 3.67)) < (1 : ℝ) / (2 ^ 25 : ℝ) :=
    hexp_lt.trans_le hexp_inv
  calc
    1 / 100000 * (7.44 * 10 ^ 10 * Real.exp (-93.8 / (0 + 3.67)))
        < 1 / 100000 * (7.44 * 10 ^ 10 * ((1 : ℝ) / (2 ^ 25 : ℝ))) := by nlinarith
    _ < 2 := by norm_num

/-- Spatial mesh-refinement trajectory existence on `[0, 1 / 20]` (`h = (1 / 20) / M`) for every
partition size `2 ≤ M` (covering `M = 50, 100, 200, 400` and arbitrary refinements) over the
`N = 100,000` benchmark horizon, with reduced NCP equivalence, Crank–Nicolson PDE/ODE laws, and
strict step-`1` thermal ignition and partial fuel conversion. -/
theorem exists_refined_mesh_combustion_trajectory {M : ℕ} (hM : 2 ≤ M) :
    let h : ℝ := (1 / 20) / (M : ℝ)
    let k := benchmarkDt
    let H := 1 / benchmarkPeT
    let μ := k / h ^ 2
    let lam := k / h
    let F := convectiveFlux benchmarkU benchmarkTheta0
    (diffusionMatrixA M μ H).IsStrictlyRowDiagDominant ∧
    (diffusionMatrixA M μ H).IsNonsingularMMatrix ∧
    ∃ θ_seq η_seq : Fin (benchmarkHorizonN + 1) → Fin M → ℝ,
      IsCombustionMNCPTrajectory M benchmarkHorizonN μ H lam k
        benchmarkBeta benchmarkE benchmarkTheta0 F (fun _ ↦ 0) 0 0 θ_seq η_seq ∧
      (∀ n : Fin benchmarkHorizonN,
        Complementarity.IsNCPSolution
          (reducedThermalNCPMap M μ H lam k benchmarkBeta benchmarkE benchmarkTheta0 F 0
            (θ_seq n.castSucc) (η_seq n.castSucc))
          (θ_seq n.succ) ∧
        η_seq n.succ =
          resolvedFuelVec M k benchmarkBeta benchmarkE benchmarkTheta0
            (θ_seq n.castSucc) (η_seq n.castSucc) (θ_seq n.succ) ∧
        (∀ i : Fin M,
          0 ≤ cnTimeDiff k (θ_seq n.castSucc) (θ_seq n.succ) i +
            cnCentralFluxDiff h (F ∘ extendGridVec 0 (θ_seq n.castSucc))
              (F ∘ extendGridVec 0 (θ_seq n.succ)) i -
            H * cnSecondSpaceDiff h (extendGridVec 0 (θ_seq n.castSucc))
              (extendGridVec 0 (θ_seq n.succ)) i -
            cnReactionAvg
              (reactionVec M benchmarkBeta benchmarkE benchmarkTheta0
                (θ_seq n.castSucc) (η_seq n.castSucc))
              (reactionVec M benchmarkBeta benchmarkE benchmarkTheta0
                (θ_seq n.succ) (η_seq n.succ)) i) ∧
        (∀ i : Fin M, 0 < θ_seq n.succ i →
          cnTimeDiff k (θ_seq n.castSucc) (θ_seq n.succ) i +
            cnCentralFluxDiff h (F ∘ extendGridVec 0 (θ_seq n.castSucc))
              (F ∘ extendGridVec 0 (θ_seq n.succ)) i -
            H * cnSecondSpaceDiff h (extendGridVec 0 (θ_seq n.castSucc))
              (extendGridVec 0 (θ_seq n.succ)) i -
            cnReactionAvg
              (reactionVec M benchmarkBeta benchmarkE benchmarkTheta0
                (θ_seq n.castSucc) (η_seq n.castSucc))
              (reactionVec M benchmarkBeta benchmarkE benchmarkTheta0
                (θ_seq n.succ) (η_seq n.succ)) i = 0) ∧
        (∀ i : Fin M,
          cnTimeDiff k (η_seq n.castSucc) (η_seq n.succ) i -
            cnReactionAvg
              (reactionVec M benchmarkBeta benchmarkE benchmarkTheta0
                (θ_seq n.castSucc) (η_seq n.castSucc))
              (reactionVec M benchmarkBeta benchmarkE benchmarkTheta0
                (θ_seq n.succ) (η_seq n.succ)) i = 0)) ∧
      (∃ i : Fin M, 0 < θ_seq 1 i) ∧
      (∀ i : Fin M, 0 < η_seq 1 i ∧ η_seq 1 i < 1) := by
  intro h k H μ lam F
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hh : 0 < h := div_pos (by norm_num) hM_pos
  have hk : 0 < k := by dsimp [k]; rw [benchmarkDt_def]; norm_num
  have hPe : 0 < benchmarkPeT := by rw [benchmarkPeT_def]; norm_num
  have hθ₀ : 0 < benchmarkTheta0 := by rw [benchmarkTheta0_def]; norm_num
  have hβ : 0 < benchmarkBeta := by rw [benchmarkBeta_def]; norm_num
  have hμH : 0 ≤ μ * H := by
    have hH : 0 < H := one_div_pos.mpr hPe
    have hμ : 0 < μ := div_pos hk (sq_pos_of_pos hh)
    exact (mul_pos hμ hH).le
  obtain ⟨θ_seq, η_seq, htraj⟩ := exists_isCombustionMNCPTrajectory (M := M) hM
    benchmarkHorizonN hh hk hPe hθ₀ hβ.le benchmarkU benchmarkE (fun _ ↦ 0) 0 0
  let n₀ : Fin benchmarkHorizonN := ⟨0, by rw [benchmarkHorizonN_def]; norm_num⟩
  have hcs₀ : n₀.castSucc = 0 := Fin.ext (Fin.val_castSucc n₀)
  have hsc₀ : n₀.succ = 1 := Fin.ext (by
    rw [Fin.val_succ]
    change 0 + 1 = 1 % (benchmarkHorizonN + 1)
    rw [benchmarkHorizonN_def])
  have hstep₀ : IsCombustionMNCPStep M μ H lam k
      benchmarkBeta benchmarkE benchmarkTheta0 F 0 0 0 (θ_seq 1) (η_seq 1) := by
    have hs := htraj.step n₀
    rw [hcs₀, htraj.theta_zero, htraj.eta_zero, hsc₀] at hs
    exact hs
  obtain ⟨hη1, hθ1⟩ := reservoir_ignition_pos_of_isCombustionMNCPStep hM hk hβ
    benchmarkDt_mul_arrheniusFactor_zero_lt_two hstep₀
  refine ⟨isStrictlyRowDiagDominant_diffusionMatrixA hM hμH,
    isNonsingularMMatrix_diffusionMatrixA hM hμH, θ_seq, η_seq, htraj, ?_, hθ1, hη1⟩
  intro n
  obtain ⟨hncp, hη_res⟩ := htraj.reduced_ncp_and_eta hk.le hβ.le n
  have hsn := htraj.step n
  exact ⟨hncp, hη_res, fun i ↦ hsn.cn_thermal_ineq hM hh.ne' hk i,
    fun i hpos ↦ hsn.cn_thermal_eq_zero_of_pos hM hh.ne' hk hpos,
    fun i ↦ hsn.cn_fuel_eq_zero hk i⟩

/-- **Headline Benchmark Non-Vacuity Theorem**: on the concrete simulation constants (`M = 50`,
`N = 100,000`, `h = 10^{-3}`, `k = 10^{-5}`, `P_{e_T} = 1406`, `β = 7.44 × 10^{10}`, `E = 93.8`,
`θ_0 = 3.67`, `u = 3.76`, left injection temperature `θ_{0,bnd} = 0`, and reservoir initial state
`θ_init = 0`, `η_init = 0`):
1. `diffusionMatrixA` is a strictly row diagonally dominant nonsingular M-matrix;
2. there exists a `100,000`-step trajectory `(θ_seq, η_seq)` solving
   `IsCombustionMNCPTrajectory`;
3. at every step `n : Fin benchmarkHorizonN`, `(θ_seq, η_seq)` solves the reduced pure-NCP
   problem (`reducedThermalNCPMap`) with `η_seq n.succ = resolvedFuelVec ...` and satisfies the
   nodal Crank–Nicolson discrete heat inequality (with exact equality wherever
   `0 < θ_seq n.succ i`) and exact Crank–Nicolson discrete fuel equation; and
4. at step `1`, the trajectory exhibits strict thermal ignition (`∃ i, 0 < θ_seq 1 i`) and
   strictly interior fuel conversion (`∀ i, 0 < η_seq 1 i ∧ η_seq 1 i < 1`). -/
theorem exists_benchmark_combustion_trajectory :
    let h := benchmarkDx
    let k := benchmarkDt
    let H := 1 / benchmarkPeT
    let μ := k / h ^ 2
    let lam := k / h
    let F := convectiveFlux benchmarkU benchmarkTheta0
    (diffusionMatrixA benchmarkM μ H).IsStrictlyRowDiagDominant ∧
    (diffusionMatrixA benchmarkM μ H).IsNonsingularMMatrix ∧
    ∃ θ_seq η_seq : Fin (benchmarkHorizonN + 1) → Fin benchmarkM → ℝ,
      IsCombustionMNCPTrajectory benchmarkM benchmarkHorizonN μ H lam k
        benchmarkBeta benchmarkE benchmarkTheta0 F (fun _ ↦ 0) 0 0 θ_seq η_seq ∧
      (∀ n : Fin benchmarkHorizonN,
        Complementarity.IsNCPSolution
          (reducedThermalNCPMap benchmarkM μ H lam k benchmarkBeta benchmarkE benchmarkTheta0 F 0
            (θ_seq n.castSucc) (η_seq n.castSucc))
          (θ_seq n.succ) ∧
        η_seq n.succ =
          resolvedFuelVec benchmarkM k benchmarkBeta benchmarkE benchmarkTheta0
            (θ_seq n.castSucc) (η_seq n.castSucc) (θ_seq n.succ) ∧
        (∀ i : Fin benchmarkM,
          0 ≤ cnTimeDiff k (θ_seq n.castSucc) (θ_seq n.succ) i +
            cnCentralFluxDiff h (F ∘ extendGridVec 0 (θ_seq n.castSucc))
              (F ∘ extendGridVec 0 (θ_seq n.succ)) i -
            H * cnSecondSpaceDiff h (extendGridVec 0 (θ_seq n.castSucc))
              (extendGridVec 0 (θ_seq n.succ)) i -
            cnReactionAvg
              (reactionVec benchmarkM benchmarkBeta benchmarkE benchmarkTheta0
                (θ_seq n.castSucc) (η_seq n.castSucc))
              (reactionVec benchmarkM benchmarkBeta benchmarkE benchmarkTheta0
                (θ_seq n.succ) (η_seq n.succ)) i) ∧
        (∀ i : Fin benchmarkM, 0 < θ_seq n.succ i →
          cnTimeDiff k (θ_seq n.castSucc) (θ_seq n.succ) i +
            cnCentralFluxDiff h (F ∘ extendGridVec 0 (θ_seq n.castSucc))
              (F ∘ extendGridVec 0 (θ_seq n.succ)) i -
            H * cnSecondSpaceDiff h (extendGridVec 0 (θ_seq n.castSucc))
              (extendGridVec 0 (θ_seq n.succ)) i -
            cnReactionAvg
              (reactionVec benchmarkM benchmarkBeta benchmarkE benchmarkTheta0
                (θ_seq n.castSucc) (η_seq n.castSucc))
              (reactionVec benchmarkM benchmarkBeta benchmarkE benchmarkTheta0
                (θ_seq n.succ) (η_seq n.succ)) i = 0) ∧
        (∀ i : Fin benchmarkM,
          cnTimeDiff k (η_seq n.castSucc) (η_seq n.succ) i -
            cnReactionAvg
              (reactionVec benchmarkM benchmarkBeta benchmarkE benchmarkTheta0
                (θ_seq n.castSucc) (η_seq n.castSucc))
              (reactionVec benchmarkM benchmarkBeta benchmarkE benchmarkTheta0
                (θ_seq n.succ) (η_seq n.succ)) i = 0)) ∧
      (∃ i : Fin benchmarkM, 0 < θ_seq 1 i) ∧
      (∀ i : Fin benchmarkM, 0 < η_seq 1 i ∧ η_seq 1 i < 1) := by
  have hM : 2 ≤ benchmarkM := by rw [benchmarkM_def]; norm_num
  have hdx : benchmarkDx = (1 / 20 : ℝ) / (benchmarkM : ℝ) := by
    rw [benchmarkDx_def, benchmarkM_def]
    norm_num
  dsimp only
  rw [hdx]
  exact exists_refined_mesh_combustion_trajectory hM

end Papers.arxiv_2409_19502
