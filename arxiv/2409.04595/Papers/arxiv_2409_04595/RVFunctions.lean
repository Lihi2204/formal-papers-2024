/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renebeth B. Payod, Vasil A. Saroka, "On a
   solution to the Dirac equation with a triangular potential well", arXiv:2409.04595,
   https://arxiv.org/abs/2409.04595, DOI: https://doi.org/10.1063/5.0214567. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.SpecialFunctions.Airy

/-!
# The $R$ and $V$ Special Functions for Graphene Nanoribbons in an Electric Field

This module defines the $R$ and $V$ special functions introduced by V. A. Saroka and R. B. Payod
(`manuscript.tex`) as power series solutions around the regular
singular point $z = 0$ of the transformed Dirac spinor equation, and proves their convergence,
analyticity, termwise differentiation, linear independence, structural differential equations,
tail remainder estimates, and non-reducibility to Airy functions.

## Main declarations

* `Papers.arxiv_2409_04595.rvCoeff`: recursive Taylor coefficients `aₙ` determined by `(μ, ν,
  lam)` and initial
  values `(a₀, a₂)` with `a₁ = 0`.
* `Papers.arxiv_2409_04595.rvSeries`, `Papers.arxiv_2409_04595.rvR`,
  `Papers.arxiv_2409_04595.rvV`, `Papers.arxiv_2409_04595.rvDerivDivZ`: the general power
  series `∑' n, rvCoeff μ ν lam a₀ a₂ n * z ^ n`, the fundamental solutions `R(z, μ, ν, λ)` and
  `V(z, μ, ν, λ)`, and the smooth derivative quotient `g'(z)/z`.
* `Papers.arxiv_2409_04595.summable_norm_rvCoeff_mul_pow`,
  `Papers.arxiv_2409_04595.hasSum_rvSeries`, `Papers.arxiv_2409_04595.hasSum_rvDerivDivZ`,
`Papers.arxiv_2409_04595.analyticAt_rvSeries`, `Papers.arxiv_2409_04595.analyticAt_rvR`,
  `Papers.arxiv_2409_04595.analyticAt_rvV`,
`Papers.arxiv_2409_04595.analyticAt_rvDerivDivZ`,
  `Papers.arxiv_2409_04595.differentiable_rvSeries`,
  `Papers.arxiv_2409_04595.differentiable_rvR`,
`Papers.arxiv_2409_04595.differentiable_rvV`,
  `Papers.arxiv_2409_04595.differentiable_rvDerivDivZ`: entire convergence and
  analyticity on `ℂ`.
* `Papers.arxiv_2409_04595.hasDerivAt_rvSeries`,
  `Papers.arxiv_2409_04595.deriv_rvSeries_eq_mul_rvDerivDivZ`,
`Papers.arxiv_2409_04595.hasDerivAt_rvDerivDivZ`,
  `Papers.arxiv_2409_04595.deriv_rvDerivDivZ_zero`: termwise differentiation and
  regularity at the origin.
* `Papers.arxiv_2409_04595.deriv_deriv_rvSeries_eq_zero`,
  `Papers.arxiv_2409_04595.deriv_deriv_rvSeries_div_eq_zero`,
`Papers.arxiv_2409_04595.deriv_deriv_rvR_eq_zero`,
  `Papers.arxiv_2409_04595.deriv_deriv_rvV_eq_zero`: the nonsingular and divided
  forms of the governing second-order ODE.
* `Papers.arxiv_2409_04595.rvSeries_eq_mul_rvR_add_mul_rvV`,
  `Papers.arxiv_2409_04595.linearIndependent_rvR_rvV`,
`Papers.arxiv_2409_04595.rvSeries_conj`, `Papers.arxiv_2409_04595.rvR_conj`,
  `Papers.arxiv_2409_04595.rvV_conj`, `Papers.arxiv_2409_04595.rvDerivDivZ_conj`:
  linearity in initial data, linear independence, and Schwarz reflection.
* `Papers.arxiv_2409_04595.norm_rvSeries_sub_finset_sum_le`,
  `Papers.arxiv_2409_04595.norm_rvDerivDivZ_sub_finset_sum_le`:
  explicit geometric remainder bounds for truncations of `rvSeries` and `rvDerivDivZ`.
* `Papers.arxiv_2409_04595.airyCoeff`, `Papers.arxiv_2409_04595.airyF`,
  `Papers.arxiv_2409_04595.airyG`: Abramowitz–Stegun §10.4 fundamental Airy
  solutions `f` and `g`, with Maclaurin series, Airy ODEs, and exact linear relations with
  `TauCeti.airyAi` and `TauCeti.airyBi`.
* `Papers.arxiv_2409_04595.rvCoeff_zero_zero_neg_one_rec`,
  `Papers.arxiv_2409_04595.rvCoeff_three_mul_add_one_eq_zero`,
`Papers.arxiv_2409_04595.rvR_not_in_span_airy`, `Papers.arxiv_2409_04595.rvV_not_in_span_airy`,
`Papers.arxiv_2409_04595.rvR_not_in_span_airyFG`,
  `Papers.arxiv_2409_04595.rvV_not_in_span_airyFG`,
`Papers.arxiv_2409_04595.rvR_c3_symm`, `Papers.arxiv_2409_04595.rvV_c3_symm`: comparison with
  Airy functions at `(0, 0, -1)`,
  non-membership in the Airy span, and $C_3$ rotational symmetry.

## Source correspondence

Corresponds to `manuscript.tex`:
* `\label{eq:DiracEquation4GNRSingleComponentphiBEfield2ugSimplify}`:
`Papers.arxiv_2409_04595.deriv_deriv_rvSeries_eq_zero`,
  `Papers.arxiv_2409_04595.deriv_deriv_rvSeries_div_eq_zero`,
`Papers.arxiv_2409_04595.deriv_deriv_rvR_eq_zero`,
  `Papers.arxiv_2409_04595.deriv_deriv_rvV_eq_zero`.
* `\label{eq:DiracEquation4GNRSingleComponentphiBEfield2ugSubPE}`,
  `\label{eq:DiracEquation4GNRSingleComponentphiBEfieldRR1}`:
`Papers.arxiv_2409_04595.rvCoeff`, `Papers.arxiv_2409_04595.rvCoeff_zero`,
  `Papers.arxiv_2409_04595.rvCoeff_one`, `Papers.arxiv_2409_04595.rvCoeff_two`,
  `Papers.arxiv_2409_04595.rvCoeff_succ_add_two`.
* `\label{eq:DiracEquation4GNRSingleComponentphiBEfieldGenSol}`:
`Papers.arxiv_2409_04595.rvR`, `Papers.arxiv_2409_04595.rvV`,
  `Papers.arxiv_2409_04595.rvSeries_eq_mul_rvR_add_mul_rvV`,
  `Papers.arxiv_2409_04595.linearIndependent_rvR_rvV`.
* `\label{eq:RecurrenceRelationsAiryFunctions}`, `\label{eq:OurAiryBi}`:
`Papers.arxiv_2409_04595.airyCoeff`, `Papers.arxiv_2409_04595.airyF`,
  `Papers.arxiv_2409_04595.airyG`, `Papers.arxiv_2409_04595.hasSum_airyF_triple`,
`Papers.arxiv_2409_04595.hasSum_airyG_triple`,
  `Papers.arxiv_2409_04595.airyAi_eq_mul_airyF_sub_mul_airyG`,
`Papers.arxiv_2409_04595.airyBi_eq_mul_airyF_add_mul_airyG`,
  `Papers.arxiv_2409_04595.rvCoeff_zero_zero_neg_one_rec`,
`Papers.arxiv_2409_04595.rvCoeff_three_mul_add_one_eq_zero`,
  `Papers.arxiv_2409_04595.rvR_not_in_span_airy`,
`Papers.arxiv_2409_04595.rvV_not_in_span_airy`,
  `Papers.arxiv_2409_04595.rvR_not_in_span_airyFG`,
`Papers.arxiv_2409_04595.rvV_not_in_span_airyFG`, `Papers.arxiv_2409_04595.rvR_c3_symm`,
  `Papers.arxiv_2409_04595.rvV_c3_symm`
  (and `\label{fig:RVAiBi}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Finset
open scoped Nat Topology

namespace Papers.arxiv_2409_04595

open Complex

/-! ### Recursive coefficients `rvCoeff` -/

/-- Recursive power-series coefficients of the $R$ and $V$ differential equation around $z = 0$,
corresponding to `\label{eq:DiracEquation4GNRSingleComponentphiBEfieldRR1}` with initial data
`a₀` at index `0`, `0` at index `1`, and `a₂` at index `2`. -/
def rvCoeff (μ ν lam a₀ a₂ : ℂ) : ℕ → ℂ
  | 0 => a₀
  | 1 => 0
  | 2 => a₂
  | n + 3 =>
    -((μ * ((n : ℂ) + 2)) / (((n : ℂ) + 3) * ((n : ℂ) + 1))) * rvCoeff μ ν lam a₀ a₂ (n + 2) -
      (ν / ((n : ℂ) + 3)) * rvCoeff μ ν lam a₀ a₂ (n + 1) -
      (lam / (((n : ℂ) + 3) * ((n : ℂ) + 1))) * rvCoeff μ ν lam a₀ a₂ n

/-- Definitional unfolding of `rvCoeff`. -/
theorem rvCoeff_def (μ ν lam a₀ a₂ : ℂ) :
    rvCoeff μ ν lam a₀ a₂ = fun
      | 0 => a₀
      | 1 => 0
      | 2 => a₂
      | n + 3 =>
        -((μ * ((n : ℂ) + 2)) / (((n : ℂ) + 3) * ((n : ℂ) + 1))) *
          rvCoeff μ ν lam a₀ a₂ (n + 2) -
          (ν / ((n : ℂ) + 3)) * rvCoeff μ ν lam a₀ a₂ (n + 1) -
          (lam / (((n : ℂ) + 3) * ((n : ℂ) + 1))) * rvCoeff μ ν lam a₀ a₂ n := by
  ext n; rcases n with _ | _ | _ | n <;> rfl

@[simp]
theorem rvCoeff_zero (μ ν lam a₀ a₂ : ℂ) : rvCoeff μ ν lam a₀ a₂ 0 = a₀ := rfl

@[simp]
theorem rvCoeff_one (μ ν lam a₀ a₂ : ℂ) : rvCoeff μ ν lam a₀ a₂ 1 = 0 := rfl

@[simp]
theorem rvCoeff_two (μ ν lam a₀ a₂ : ℂ) : rvCoeff μ ν lam a₀ a₂ 2 = a₂ := rfl

@[simp]
theorem rvCoeff_succ_add_two (μ ν lam a₀ a₂ : ℂ) (n : ℕ) :
    rvCoeff μ ν lam a₀ a₂ (n + 3) =
      -((μ * ((n : ℂ) + 2)) / (((n : ℂ) + 3) * ((n : ℂ) + 1))) * rvCoeff μ ν lam a₀ a₂ (n + 2) -
        (ν / ((n : ℂ) + 3)) * rvCoeff μ ν lam a₀ a₂ (n + 1) -
        (lam / (((n : ℂ) + 3) * ((n : ℂ) + 1))) * rvCoeff μ ν lam a₀ a₂ n := rfl

/-- Additivity of `rvCoeff` in the initial coefficients `(a₀, a₂)`. -/
theorem rvCoeff_add_init (μ ν lam a₀ a₂ b₀ b₂ : ℂ) (n : ℕ) :
    rvCoeff μ ν lam (a₀ + b₀) (a₂ + b₂) n =
      rvCoeff μ ν lam a₀ a₂ n + rvCoeff μ ν lam b₀ b₂ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · simp
    · rw [rvCoeff_succ_add_two, rvCoeff_succ_add_two, rvCoeff_succ_add_two,
        ih (n + 2) (by omega), ih (n + 1) (by omega), ih n (by omega)]; ring

/-- Homogeneity of `rvCoeff` in the initial coefficients `(a₀, a₂)`. -/
theorem rvCoeff_smul_init (μ ν lam c a₀ a₂ : ℂ) (n : ℕ) :
    rvCoeff μ ν lam (c * a₀) (c * a₂) n = c * rvCoeff μ ν lam a₀ a₂ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · simp
    · rw [rvCoeff_succ_add_two, rvCoeff_succ_add_two,
        ih (n + 2) (by omega), ih (n + 1) (by omega), ih n (by omega)]; ring

/-- Decomposition of `rvCoeff μ ν lam a₀ a₂ n` into the fundamental bases `(1, 0)` and `(0, 1)`. -/
theorem rvCoeff_eq_a0_mul_add_a2_mul (μ ν lam a₀ a₂ : ℂ) (n : ℕ) :
    rvCoeff μ ν lam a₀ a₂ n =
      a₀ * rvCoeff μ ν lam 1 0 n + a₂ * rvCoeff μ ν lam 0 1 n := by
  have h1 := rvCoeff_add_init μ ν lam (a₀ * 1) (a₀ * 0) (a₂ * 0) (a₂ * 1) n
  rw [rvCoeff_smul_init, rvCoeff_smul_init] at h1
  simpa [mul_one, mul_zero, add_zero, zero_add] using h1

/-- Complex conjugation commutes with `rvCoeff`. -/
theorem rvCoeff_conj (μ ν lam a₀ a₂ : ℂ) (n : ℕ) :
    starRingEnd ℂ (rvCoeff μ ν lam a₀ a₂ n) =
      rvCoeff (starRingEnd ℂ μ) (starRingEnd ℂ ν) (starRingEnd ℂ lam)
        (starRingEnd ℂ a₀) (starRingEnd ℂ a₂) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · simp
    · rw [rvCoeff_succ_add_two, rvCoeff_succ_add_two]
      simp only [map_sub, map_mul, map_neg, map_div₀, map_add, map_natCast, map_one, map_ofNat]
      rw [ih (n + 2) (by omega), ih (n + 1) (by omega), ih n (by omega)]

/-- First six Taylor coefficients of `rvR` (`a₀ = 1, a₂ = 0`). -/
theorem rvCoeff_R_first_six (μ ν lam : ℂ) :
    rvCoeff μ ν lam 1 0 0 = 1 ∧ rvCoeff μ ν lam 1 0 1 = 0 ∧ rvCoeff μ ν lam 1 0 2 = 0 ∧
    rvCoeff μ ν lam 1 0 3 = -(lam / 3) ∧ rvCoeff μ ν lam 1 0 4 = lam * μ / 8 ∧
    rvCoeff μ ν lam 1 0 5 = (lam / 15) * (ν - μ ^ 2 / 2) := by
  have h3 : rvCoeff μ ν lam 1 0 3 = -(lam / 3) := by rw [rvCoeff_succ_add_two]; simp
  have h4 : rvCoeff μ ν lam 1 0 4 = lam * μ / 8 := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, rvCoeff_succ_add_two, h3]; simp; norm_num; ring
  have h5 : rvCoeff μ ν lam 1 0 5 = (lam / 15) * (ν - μ ^ 2 / 2) := by
    rw [show (5 : ℕ) = 2 + 3 by rfl, rvCoeff_succ_add_two, h4, h3]; simp; norm_num; ring
  exact ⟨rfl, rfl, rfl, h3, h4, h5⟩

/-- First six Taylor coefficients of `rvV` (`a₀ = 0, a₂ = 1`). -/
theorem rvCoeff_V_first_six (μ ν lam : ℂ) :
    rvCoeff μ ν lam 0 1 0 = 0 ∧ rvCoeff μ ν lam 0 1 1 = 0 ∧ rvCoeff μ ν lam 0 1 2 = 1 ∧
    rvCoeff μ ν lam 0 1 3 = -(2 * μ / 3) ∧ rvCoeff μ ν lam 0 1 4 = (μ ^ 2 - ν) / 4 ∧
    rvCoeff μ ν lam 0 1 5 = (-lam - μ ^ 3 + 3 * μ * ν) / 15 := by
  have h3 : rvCoeff μ ν lam 0 1 3 = -(2 * μ / 3) := by rw [rvCoeff_succ_add_two]; simp; ring
  have h4 : rvCoeff μ ν lam 0 1 4 = (μ ^ 2 - ν) / 4 := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, rvCoeff_succ_add_two, h3]; simp; norm_num; ring
  have h5 : rvCoeff μ ν lam 0 1 5 = (-lam - μ ^ 3 + 3 * μ * ν) / 15 := by
    rw [show (5 : ℕ) = 2 + 3 by rfl, rvCoeff_succ_add_two, h4, h3]; simp; norm_num; ring
  exact ⟨rfl, rfl, rfl, h3, h4, h5⟩

/-! ### Power series `rvSeries`, `rvR`, `rvV`, `rvDerivDivZ`, and entire convergence -/

/-- General power series solution `∑' n, rvCoeff μ ν lam a₀ a₂ n * z ^ n`. -/
def rvSeries (μ ν lam a₀ a₂ z : ℂ) : ℂ :=
  ∑' n : ℕ, rvCoeff μ ν lam a₀ a₂ n * z ^ n

/-- Definitional unfolding of `rvSeries`. -/
theorem rvSeries_def (μ ν lam a₀ a₂ z : ℂ) :
    rvSeries μ ν lam a₀ a₂ z = ∑' n : ℕ, rvCoeff μ ν lam a₀ a₂ n * z ^ n := rfl

/-- Fundamental solution `R(z, μ, ν, λ)` with `R(0) = 1`, `R'(0) = 0`, `R''(0) = 0`. -/
def rvR (z μ ν lam : ℂ) : ℂ := rvSeries μ ν lam 1 0 z

/-- Definitional unfolding of `rvR`. -/
theorem rvR_def (z μ ν lam : ℂ) : rvR z μ ν lam = rvSeries μ ν lam 1 0 z := rfl

/-- Fundamental solution `V(z, μ, ν, λ)` with `V(0) = 0`, `V'(0) = 0`, `V''(0) = 2`. -/
def rvV (z μ ν lam : ℂ) : ℂ := rvSeries μ ν lam 0 1 z

/-- Definitional unfolding of `rvV`. -/
theorem rvV_def (z μ ν lam : ℂ) : rvV z μ ν lam = rvSeries μ ν lam 0 1 z := rfl

/-- Smooth derivative quotient `g'(z) / z = ∑' n, (n + 2) * rvCoeff μ ν lam a₀ a₂ (n + 2) * z ^ n`,
which is entire on `ℂ` because the linear term `a₁` vanishes. -/
def rvDerivDivZ (μ ν lam a₀ a₂ z : ℂ) : ℂ :=
  ∑' n : ℕ, ((n : ℂ) + 2) * rvCoeff μ ν lam a₀ a₂ (n + 2) * z ^ n

/-- Definitional unfolding of `rvDerivDivZ`. -/
theorem rvDerivDivZ_def (μ ν lam a₀ a₂ z : ℂ) :
    rvDerivDivZ μ ν lam a₀ a₂ z =
      ∑' n : ℕ, ((n : ℂ) + 2) * rvCoeff μ ν lam a₀ a₂ (n + 2) * z ^ n := rfl

private lemma norm_nat_add_eq (n k : ℕ) :
    ‖(n : ℂ) + (k : ℂ)‖ = (n : ℝ) + (k : ℝ) := by
  rw [show (n : ℂ) + (k : ℂ) = ((n + k : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
  push_cast; rfl

private lemma factorial_half_add_three_bounds (n : ℕ) :
    ((n + 3) / 2)! ≤ (n + 1) * ((n + 2) / 2)! ∧
    ((n + 3) / 2)! ≤ (n + 3) * ((n + 1) / 2)! ∧
    ((n + 3) / 2)! ≤ (n + 3) * (n + 1) * (n / 2)! := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k + 3) / 2 = k + 1 := by omega
    have h2 : (2 * k + 2) / 2 = k + 1 := by omega
    have h3 : (2 * k + 1) / 2 = k := by omega
    have h4 : (2 * k) / 2 = k := by omega
    rw [h1, h2, h3, h4, Nat.factorial_succ]
    exact ⟨Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul_right _ (by omega),
      Nat.mul_le_mul_right _ (by nlinarith)⟩
  · have h1 : (2 * k + 1 + 3) / 2 = k + 2 := by omega
    have h2 : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    have h3 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h4 : (2 * k + 1) / 2 = k := by omega
    rw [h1, h2, h3, h4, Nat.factorial_succ (k + 1)]
    refine ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega), ?_⟩
    rw [Nat.factorial_succ k, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith)

private lemma rvCoeff_norm_step_one (μ ν lam a₀ a₂ : ℂ) (n : ℕ) :
    ‖rvCoeff μ ν lam a₀ a₂ (n + 3)‖ ≤
      ‖μ‖ * ((n : ℝ) + 2) / (((n : ℝ) + 3) * ((n : ℝ) + 1)) * ‖rvCoeff μ ν lam a₀ a₂ (n + 2)‖ +
      ‖ν‖ / ((n : ℝ) + 3) * ‖rvCoeff μ ν lam a₀ a₂ (n + 1)‖ +
      ‖lam‖ / (((n : ℝ) + 3) * ((n : ℝ) + 1)) * ‖rvCoeff μ ν lam a₀ a₂ n‖ := by
  rw [rvCoeff_succ_add_two]
  have hd1 : ‖(n : ℂ) + 3‖ = (n : ℝ) + 3 := by simpa using norm_nat_add_eq n 3
  have hd2 : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by simpa using norm_nat_add_eq n 2
  have hd0 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by simpa using norm_nat_add_eq n 1
  have ht1 := norm_sub_le
    (-((μ * ((n : ℂ) + 2)) / (((n : ℂ) + 3) * ((n : ℂ) + 1))) * rvCoeff μ ν lam a₀ a₂ (n + 2) -
      (ν / ((n : ℂ) + 3)) * rvCoeff μ ν lam a₀ a₂ (n + 1))
    ((lam / (((n : ℂ) + 3) * ((n : ℂ) + 1))) * rvCoeff μ ν lam a₀ a₂ n)
  have ht2 := norm_sub_le
    (-((μ * ((n : ℂ) + 2)) / (((n : ℂ) + 3) * ((n : ℂ) + 1))) * rvCoeff μ ν lam a₀ a₂ (n + 2))
    ((ν / ((n : ℂ) + 3)) * rvCoeff μ ν lam a₀ a₂ (n + 1))
  simp only [norm_mul, norm_neg, norm_div, hd2, hd1, hd0] at ht1 ht2
  linarith

private lemma norm_rvCoeff_le_majorant (μ ν lam a₀ a₂ : ℂ) :
    ∃ C > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∀ n : ℕ,
      ‖rvCoeff μ ν lam a₀ a₂ n‖ ≤ C * K ^ n / ((n / 2)! : ℝ) := by
  let C : ℝ := max (max ‖a₀‖ ‖a₂‖) 1
  let K : ℝ := max (‖μ‖ + ‖ν‖ + ‖lam‖ + 1) 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), K, le_max_right _ _, fun n ↦ ?_⟩
  have hK : 1 ≤ K := le_max_right _ _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · simp only [rvCoeff_zero, Nat.zero_div, Nat.factorial_zero, Nat.cast_one, pow_zero,
        mul_one, div_one]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    · rw [show (0 : ℕ) + 1 = 1 by rfl, rvCoeff_one, norm_zero]
      exact div_nonneg (mul_nonneg (le_trans zero_le_one (le_max_right _ _))
        (pow_nonneg (le_trans zero_le_one hK) _)) (Nat.cast_nonneg _)
    · rw [show (0 : ℕ) + 1 + 1 = 2 by rfl, rvCoeff_two]
      simp only [show (2 : ℕ) / 2 = 1 by decide, Nat.factorial_one, Nat.cast_one, div_one]
      have ha2 : ‖a₂‖ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
      have hK2 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hK
      calc ‖a₂‖ ≤ C * 1 := by linarith
        _ ≤ C * K ^ 2 := by gcongr
    · have ih2 := ih (n + 2) (by omega)
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      obtain ⟨hf2, hf1, hf0⟩ := factorial_half_add_three_bounds n
      have hf2r : (((n + 3) / 2)! : ℝ) ≤ ((n : ℝ) + 1) * (((n + 2) / 2)! : ℝ) := by
        exact_mod_cast hf2
      have hf1r : (((n + 3) / 2)! : ℝ) ≤ ((n : ℝ) + 3) * (((n + 1) / 2)! : ℝ) := by
        exact_mod_cast hf1
      have hf0r : (((n + 3) / 2)! : ℝ) ≤ ((n : ℝ) + 3) * ((n : ℝ) + 1) * ((n / 2)! : ℝ) := by
        exact_mod_cast hf0
      have htri := rvCoeff_norm_step_one μ ν lam a₀ a₂ n
      have hK12 : K ^ (n + 1) ≤ K ^ (n + 2) := pow_le_pow_right₀ hK (by omega)
      have hK02 : K ^ n ≤ K ^ (n + 2) := pow_le_pow_right₀ hK (by omega)
      have h1 : ‖μ‖ * ((n : ℝ) + 2) / (((n : ℝ) + 3) * ((n : ℝ) + 1)) *
          ‖rvCoeff μ ν lam a₀ a₂ (n + 2)‖ ≤ ‖μ‖ * (C * K ^ (n + 2) / (((n + 3) / 2)! : ℝ)) := by
        have hratio : ((n : ℝ) + 2) / ((n : ℝ) + 3) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        have hstep : ((n : ℝ) + 2) / (((n : ℝ) + 3) * ((n : ℝ) + 1)) / (((n + 2) / 2)! : ℝ) ≤
            1 / (((n + 3) / 2)! : ℝ) := by
          calc _ = (((n : ℝ) + 2) / ((n : ℝ) + 3)) / (((n : ℝ) + 1) * (((n + 2) / 2)! : ℝ)) := by
                field_simp
            _ ≤ 1 / (((n + 3) / 2)! : ℝ) := by gcongr
        calc _ ≤ ‖μ‖ * ((n : ℝ) + 2) / (((n : ℝ) + 3) * ((n : ℝ) + 1)) *
                (C * K ^ (n + 2) / (((n + 2) / 2)! : ℝ)) := by gcongr
          _ = ‖μ‖ * (C * K ^ (n + 2)) *
                (((n : ℝ) + 2) / (((n : ℝ) + 3) * ((n : ℝ) + 1)) / (((n + 2) / 2)! : ℝ)) := by
              field_simp
          _ ≤ ‖μ‖ * (C * K ^ (n + 2)) * (1 / (((n + 3) / 2)! : ℝ)) := by gcongr
          _ = ‖μ‖ * (C * K ^ (n + 2) / (((n + 3) / 2)! : ℝ)) := by ring
      have h2 : ‖ν‖ / ((n : ℝ) + 3) * ‖rvCoeff μ ν lam a₀ a₂ (n + 1)‖ ≤
          ‖ν‖ * (C * K ^ (n + 2) / (((n + 3) / 2)! : ℝ)) := by
        have hstep : 1 / (((n : ℝ) + 3) * (((n + 1) / 2)! : ℝ)) ≤ 1 / (((n + 3) / 2)! : ℝ) := by
          gcongr
        calc _ ≤ ‖ν‖ / ((n : ℝ) + 3) * (C * K ^ (n + 1) / (((n + 1) / 2)! : ℝ)) := by gcongr
          _ = ‖ν‖ * (C * K ^ (n + 1)) * (1 / (((n : ℝ) + 3) * (((n + 1) / 2)! : ℝ))) := by
              field_simp
          _ ≤ ‖ν‖ * (C * K ^ (n + 2)) * (1 / (((n + 3) / 2)! : ℝ)) := by gcongr
          _ = ‖ν‖ * (C * K ^ (n + 2) / (((n + 3) / 2)! : ℝ)) := by ring
      have h3 : ‖lam‖ / (((n : ℝ) + 3) * ((n : ℝ) + 1)) * ‖rvCoeff μ ν lam a₀ a₂ n‖ ≤
          ‖lam‖ * (C * K ^ (n + 2) / (((n + 3) / 2)! : ℝ)) := by
        have hstep : 1 / (((n : ℝ) + 3) * ((n : ℝ) + 1) * ((n / 2)! : ℝ)) ≤
            1 / (((n + 3) / 2)! : ℝ) := by gcongr
        calc _ ≤ ‖lam‖ / (((n : ℝ) + 3) * ((n : ℝ) + 1)) * (C * K ^ n / ((n / 2)! : ℝ)) := by
              gcongr
          _ = ‖lam‖ * (C * K ^ n) * (1 / (((n : ℝ) + 3) * ((n : ℝ) + 1) * ((n / 2)! : ℝ))) := by
              field_simp
          _ ≤ ‖lam‖ * (C * K ^ (n + 2)) * (1 / (((n + 3) / 2)! : ℝ)) := by gcongr
          _ = ‖lam‖ * (C * K ^ (n + 2) / (((n + 3) / 2)! : ℝ)) := by ring
      have hsum : ‖μ‖ + ‖ν‖ + ‖lam‖ ≤ K := le_trans (by linarith) (le_max_left _ _)
      calc ‖rvCoeff μ ν lam a₀ a₂ (n + 3)‖
          ≤ (‖μ‖ + ‖ν‖ + ‖lam‖) * (C * K ^ (n + 2) / (((n + 3) / 2)! : ℝ)) := by linarith
        _ ≤ K * (C * K ^ (n + 2) / (((n + 3) / 2)! : ℝ)) := by gcongr
        _ = C * K ^ (n + 3) / (((n + 3) / 2)! : ℝ) := by rw [pow_succ]; ring

private lemma summable_pow_div_half_factorial (r : ℝ) :
    Summable fun n : ℕ ↦ r ^ n / ((n / 2)! : ℝ) := by
  have heven : Summable fun m : ℕ ↦ r ^ (2 * m) / (((2 * m) / 2)! : ℝ) := by
    refine ((Real.summable_pow_div_factorial (r ^ 2)).hasSum.congr_fun fun m ↦ ?_).summable
    rw [show (2 * m) / 2 = m by omega, pow_mul]
  have hodd : Summable fun m : ℕ ↦ r ^ (2 * m + 1) / (((2 * m + 1) / 2)! : ℝ) := by
    refine (((Real.summable_pow_div_factorial (r ^ 2)).mul_left r).hasSum.congr_fun
      fun m ↦ ?_).summable
    rw [show (2 * m + 1) / 2 = m by omega, pow_succ', pow_mul]; ring
  exact heven.even_add_odd hodd

/-- Absolute convergence of `rvSeries μ ν lam a₀ a₂ z` for all complex `z`. -/
theorem summable_norm_rvCoeff_mul_pow (μ ν lam a₀ a₂ z : ℂ) :
    Summable fun n : ℕ ↦ ‖rvCoeff μ ν lam a₀ a₂ n * z ^ n‖ := by
  obtain ⟨C, _, K, _, hbound⟩ := norm_rvCoeff_le_majorant μ ν lam a₀ a₂
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_pow_div_half_factorial (K * ‖z‖)).mul_left C)
  rw [norm_mul, norm_pow]
  calc ‖rvCoeff μ ν lam a₀ a₂ n‖ * ‖z‖ ^ n
      ≤ (C * K ^ n / ((n / 2)! : ℝ)) * ‖z‖ ^ n := by gcongr; exact hbound n
    _ = C * ((K * ‖z‖) ^ n / ((n / 2)! : ℝ)) := by rw [mul_pow]; ring

/-- `rvSeries μ ν lam a₀ a₂ z` is the `HasSum` limit of its Taylor series everywhere on `ℂ`. -/
theorem hasSum_rvSeries (μ ν lam a₀ a₂ z : ℂ) :
    HasSum (fun n : ℕ ↦ rvCoeff μ ν lam a₀ a₂ n * z ^ n) (rvSeries μ ν lam a₀ a₂ z) :=
  (summable_norm_rvCoeff_mul_pow μ ν lam a₀ a₂ z).of_norm.hasSum

/-- Absolute convergence of the derivative quotient series `rvDerivDivZ μ ν lam a₀ a₂ z` on `ℂ`. -/
theorem summable_norm_rvDerivDivZ_terms (μ ν lam a₀ a₂ z : ℂ) :
    Summable fun n : ℕ ↦ ‖((n : ℂ) + 2) * rvCoeff μ ν lam a₀ a₂ (n + 2) * z ^ n‖ := by
  obtain ⟨C, _, K, _, hbound⟩ := norm_rvCoeff_le_majorant μ ν lam a₀ a₂
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_pow_div_half_factorial (K * ‖z‖)).mul_left (3 * C * K ^ 2))
  have hd2 : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by simpa using norm_nat_add_eq n 2
  have hfac : ((n + 2) / 2)! = (n / 2 + 1) * (n / 2)! := by
    rw [show (n + 2) / 2 = n / 2 + 1 by omega, Nat.factorial_succ]
  have hnum : (n : ℝ) + 2 ≤ 3 * ((n / 2 : ℕ) + 1 : ℝ) := by norm_cast; omega
  have hdiv : ((n : ℝ) + 2) / (((n + 2) / 2)! : ℝ) ≤ 3 / ((n / 2)! : ℝ) := by
    rw [hfac]; push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right (by simpa using hnum) (Nat.cast_nonneg ((n / 2)!))
    linarith
  rw [norm_mul, norm_mul, norm_pow, hd2]
  calc ((n : ℝ) + 2) * ‖rvCoeff μ ν lam a₀ a₂ (n + 2)‖ * ‖z‖ ^ n
      ≤ ((n : ℝ) + 2) * (C * K ^ (n + 2) / (((n + 2) / 2)! : ℝ)) * ‖z‖ ^ n := by
        gcongr; exact hbound (n + 2)
    _ = (((n : ℝ) + 2) / (((n + 2) / 2)! : ℝ)) * (C * K ^ (n + 2) * ‖z‖ ^ n) := by ring
    _ ≤ (3 / ((n / 2)! : ℝ)) * (C * K ^ (n + 2) * ‖z‖ ^ n) := by gcongr
    _ = (3 * C * K ^ 2) * ((K * ‖z‖) ^ n / ((n / 2)! : ℝ)) := by rw [mul_pow, pow_add]; ring

/-- `rvDerivDivZ μ ν lam a₀ a₂ z` is the `HasSum` limit of its Taylor series on `ℂ`. -/
theorem hasSum_rvDerivDivZ (μ ν lam a₀ a₂ z : ℂ) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) + 2) * rvCoeff μ ν lam a₀ a₂ (n + 2) * z ^ n)
      (rvDerivDivZ μ ν lam a₀ a₂ z) :=
  (summable_norm_rvDerivDivZ_terms μ ν lam a₀ a₂ z).of_norm.hasSum

/-- Evaluation of `rvSeries` at the origin: `rvSeries μ ν lam a₀ a₂ 0 = a₀`. -/
@[simp]
theorem rvSeries_zero (μ ν lam a₀ a₂ : ℂ) : rvSeries μ ν lam a₀ a₂ 0 = a₀ := by
  refine (hasSum_rvSeries μ ν lam a₀ a₂ 0).unique ?_
  convert hasSum_single (0 : ℕ) (fun b hb ↦ ?_) using 1
  · simp only [pow_zero, mul_one, rvCoeff_zero]
  · simp [hb]

/-- Evaluation of `rvR` at the origin: `rvR 0 μ ν lam = 1`. -/
@[simp]
theorem rvR_zero (μ ν lam : ℂ) : rvR 0 μ ν lam = 1 := by rw [rvR_def, rvSeries_zero]

/-- Evaluation of `rvV` at the origin: `rvV 0 μ ν lam = 0`. -/
@[simp]
theorem rvV_zero (μ ν lam : ℂ) : rvV 0 μ ν lam = 0 := by rw [rvV_def, rvSeries_zero]

/-- Evaluation of `rvDerivDivZ` at the origin: `rvDerivDivZ μ ν lam a₀ a₂ 0 = 2 * a₂`. -/
@[simp]
theorem rvDerivDivZ_zero (μ ν lam a₀ a₂ : ℂ) : rvDerivDivZ μ ν lam a₀ a₂ 0 = 2 * a₂ := by
  refine (hasSum_rvDerivDivZ μ ν lam a₀ a₂ 0).unique ?_
  convert hasSum_single (0 : ℕ) (fun b hb ↦ ?_) using 1
  · simp only [Nat.cast_zero, zero_add, rvCoeff_two, pow_zero, mul_one]
  · simp [hb]

/-! ### Differentiability, analyticity, and termwise differentiation -/

private lemma differentiable_power_series {c : ℕ → ℂ}
    (hsum : ∀ z : ℂ, Summable fun n ↦ ‖c n * z ^ n‖) :
    Differentiable ℂ (fun z ↦ ∑' n : ℕ, c n * z ^ n) := by
  intro z
  set R : ℝ := ‖z‖ + 1
  have hz : z ∈ Metric.ball (0 : ℂ) R := by simp [R]
  refine (differentiableOn_tsum_of_summable_norm (hsum (R : ℂ))
    (fun n ↦ ((differentiable_pow n).const_mul _).differentiableOn)
    Metric.isOpen_ball (fun n w hw ↦ ?_)).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hRpos : (0 : ℝ) ≤ R := by positivity
  rw [norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hRpos]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw.le _) (norm_nonneg _)

/-- `rvSeries μ ν lam a₀ a₂` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_rvSeries (μ ν lam a₀ a₂ : ℂ) :
    Differentiable ℂ (rvSeries μ ν lam a₀ a₂) :=
  differentiable_power_series (summable_norm_rvCoeff_mul_pow μ ν lam a₀ a₂)

/-- `rvR · μ ν lam` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_rvR (μ ν lam : ℂ) : Differentiable ℂ (fun z ↦ rvR z μ ν lam) := by
  simpa only [rvR_def] using differentiable_rvSeries μ ν lam 1 0

/-- `rvV · μ ν lam` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_rvV (μ ν lam : ℂ) : Differentiable ℂ (fun z ↦ rvV z μ ν lam) := by
  simpa only [rvV_def] using differentiable_rvSeries μ ν lam 0 1

/-- `rvDerivDivZ μ ν lam a₀ a₂` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_rvDerivDivZ (μ ν lam a₀ a₂ : ℂ) :
    Differentiable ℂ (rvDerivDivZ μ ν lam a₀ a₂) :=
  differentiable_power_series (summable_norm_rvDerivDivZ_terms μ ν lam a₀ a₂)

/-- `rvSeries μ ν lam a₀ a₂` is complex-analytic at every `z : ℂ`. -/
@[fun_prop]
theorem analyticAt_rvSeries (μ ν lam a₀ a₂ z : ℂ) :
    AnalyticAt ℂ (rvSeries μ ν lam a₀ a₂) z :=
  ((differentiable_rvSeries μ ν lam a₀ a₂).differentiableOn.analyticOnNhd isOpen_univ)
    z (mem_univ z)

/-- `rvR · μ ν lam` is complex-analytic at every `z : ℂ`. -/
@[fun_prop]
theorem analyticAt_rvR (μ ν lam z : ℂ) : AnalyticAt ℂ (fun w ↦ rvR w μ ν lam) z :=
  ((differentiable_rvR μ ν lam).differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)

/-- `rvV · μ ν lam` is complex-analytic at every `z : ℂ`. -/
@[fun_prop]
theorem analyticAt_rvV (μ ν lam z : ℂ) : AnalyticAt ℂ (fun w ↦ rvV w μ ν lam) z :=
  ((differentiable_rvV μ ν lam).differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)

/-- `rvDerivDivZ μ ν lam a₀ a₂` is complex-analytic at every `z : ℂ`. -/
@[fun_prop]
theorem analyticAt_rvDerivDivZ (μ ν lam a₀ a₂ z : ℂ) :
    AnalyticAt ℂ (rvDerivDivZ μ ν lam a₀ a₂) z :=
  ((differentiable_rvDerivDivZ μ ν lam a₀ a₂).differentiableOn.analyticOnNhd isOpen_univ)
    z (mem_univ z)

private lemma hasSum_deriv_power_series {c : ℕ → ℂ}
    (hsum : ∀ z : ℂ, Summable fun n ↦ ‖c n * z ^ n‖) (z : ℂ) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * c (n + 1) * z ^ n)
      (deriv (fun w ↦ ∑' n : ℕ, c n * w ^ n) z) := by
  set R : ℝ := ‖z‖ + 1
  have hd := hasSum_deriv_of_summable_norm (hsum (R : ℂ))
    (F := fun n w ↦ c n * w ^ n) (U := Metric.ball 0 R)
    (fun n ↦ ((differentiable_pow n).const_mul _).differentiableOn)
    Metric.isOpen_ball (fun n w hw ↦ ?_) (z := z) (by simp [R])
  · convert (hasSum_nat_add_iff' 1).mpr hd using 1
    · ext n; simp only [deriv_const_mul_field', deriv_pow_field, add_tsub_cancel_right]
      push_cast; ring
    · simp
  · rw [Metric.mem_ball, dist_zero_right] at hw
    have hRpos : (0 : ℝ) ≤ R := by positivity
    rw [norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hRpos]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw.le _) (norm_nonneg _)

/-- Termwise derivative of `rvSeries`:
`(rvSeries μ ν lam a₀ a₂)'(z) = z * rvDerivDivZ μ ν lam a₀ a₂ z` at every `z : ℂ`. -/
theorem hasDerivAt_rvSeries (μ ν lam a₀ a₂ z : ℂ) :
    HasDerivAt (rvSeries μ ν lam a₀ a₂) (z * rvDerivDivZ μ ν lam a₀ a₂ z) z := by
  refine (differentiable_rvSeries μ ν lam a₀ a₂ z).hasDerivAt.congr_deriv ?_
  have hd := hasSum_deriv_power_series (summable_norm_rvCoeff_mul_pow μ ν lam a₀ a₂) z
  have hterm : HasSum (fun n : ℕ ↦
      ((n : ℂ) + 2) * rvCoeff μ ν lam a₀ a₂ (n + 2) * z ^ (n + 1))
      (z * rvDerivDivZ μ ν lam a₀ a₂ z) := by
    convert (hasSum_rvDerivDivZ μ ν lam a₀ a₂ z).mul_left z using 1
    ext n; rw [pow_succ']; ring
  have hq : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * rvCoeff μ ν lam a₀ a₂ (n + 1) * z ^ n)
      (z * rvDerivDivZ μ ν lam a₀ a₂ z) := by
    rw [← hasSum_nat_add_iff' 1]
    convert hterm using 1
    · ext n; push_cast; ring
    · simp
  exact hd.unique hq

/-- Pointwise formula `deriv (rvSeries μ ν lam a₀ a₂) z = z * rvDerivDivZ μ ν lam a₀ a₂ z`
for all `z : ℂ`. -/
theorem deriv_rvSeries_eq_mul_rvDerivDivZ (μ ν lam a₀ a₂ z : ℂ) :
    deriv (rvSeries μ ν lam a₀ a₂) z = z * rvDerivDivZ μ ν lam a₀ a₂ z :=
  (hasDerivAt_rvSeries μ ν lam a₀ a₂ z).deriv

@[simp]
theorem deriv_rvSeries_zero (μ ν lam a₀ a₂ : ℂ) : deriv (rvSeries μ ν lam a₀ a₂) 0 = 0 := by
  rw [deriv_rvSeries_eq_mul_rvDerivDivZ, zero_mul]

@[simp]
theorem deriv_rvR_zero (μ ν lam : ℂ) : deriv (fun z ↦ rvR z μ ν lam) 0 = 0 := by
  simpa only [rvR_def] using deriv_rvSeries_zero μ ν lam 1 0

@[simp]
theorem deriv_rvV_zero (μ ν lam : ℂ) : deriv (fun z ↦ rvV z μ ν lam) 0 = 0 := by
  simpa only [rvV_def] using deriv_rvSeries_zero μ ν lam 0 1

private lemma hasSum_deriv_rvDerivDivZ (μ ν lam a₀ a₂ z : ℂ) :
    HasSum (fun n : ℕ ↦
        ((n : ℂ) + 1) * ((n : ℂ) + 3) * rvCoeff μ ν lam a₀ a₂ (n + 3) * z ^ n)
      (deriv (rvDerivDivZ μ ν lam a₀ a₂) z) := by
  rw [funext (rvDerivDivZ_def μ ν lam a₀ a₂)]
  convert hasSum_deriv_power_series (summable_norm_rvDerivDivZ_terms μ ν lam a₀ a₂) z using 1
  ext n; push_cast; ring

/-- Termwise derivative of `rvDerivDivZ` everywhere on `ℂ`. -/
theorem hasDerivAt_rvDerivDivZ (μ ν lam a₀ a₂ z : ℂ) :
    HasDerivAt (rvDerivDivZ μ ν lam a₀ a₂)
      (∑' n : ℕ, ((n : ℂ) + 1) * ((n : ℂ) + 3) * rvCoeff μ ν lam a₀ a₂ (n + 3) * z ^ n) z :=
  (differentiable_rvDerivDivZ μ ν lam a₀ a₂ z).hasDerivAt.congr_deriv
    (hasSum_deriv_rvDerivDivZ μ ν lam a₀ a₂ z).tsum_eq.symm

@[simp]
theorem deriv_rvDerivDivZ_zero (μ ν lam a₀ a₂ : ℂ) :
    deriv (rvDerivDivZ μ ν lam a₀ a₂) 0 = -(2 * μ * a₂ + lam * a₀) := by
  have hs : HasSum (fun n : ℕ ↦
      ((n : ℂ) + 1) * ((n : ℂ) + 3) * rvCoeff μ ν lam a₀ a₂ (n + 3) * (0 : ℂ) ^ n)
      (-(2 * μ * a₂ + lam * a₀)) := by
    convert hasSum_single (0 : ℕ) (fun b hb ↦ ?_) using 1
    · simp only [Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one, rvCoeff_succ_add_two,
        rvCoeff_two, rvCoeff_one, rvCoeff_zero]
      ring
    · simp [hb]
  exact (hasSum_deriv_rvDerivDivZ μ ν lam a₀ a₂ 0).unique hs

@[simp]
theorem deriv_deriv_rvSeries_zero (μ ν lam a₀ a₂ : ℂ) :
    deriv (deriv (rvSeries μ ν lam a₀ a₂)) 0 = 2 * a₂ := by
  rw [show deriv (rvSeries μ ν lam a₀ a₂) = fun w ↦ w * rvDerivDivZ μ ν lam a₀ a₂ w
    from funext (deriv_rvSeries_eq_mul_rvDerivDivZ μ ν lam a₀ a₂)]
  simpa using ((hasDerivAt_id' (0 : ℂ)).fun_mul
    (differentiable_rvDerivDivZ μ ν lam a₀ a₂ 0).hasDerivAt).deriv

@[simp]
theorem deriv_deriv_rvR_zero (μ ν lam : ℂ) :
    deriv (deriv (fun z ↦ rvR z μ ν lam)) 0 = 0 := by
  simpa only [rvR_def, mul_zero] using deriv_deriv_rvSeries_zero μ ν lam 1 0

@[simp]
theorem deriv_deriv_rvV_zero (μ ν lam : ℂ) :
    deriv (deriv (fun z ↦ rvV z μ ν lam)) 0 = 2 := by
  simpa only [rvV_def, mul_one] using deriv_deriv_rvSeries_zero μ ν lam 0 1

/-- Double zero of `rvV` at the origin for all `(μ, ν, lam)`:
`rvV 0 = 0`, `deriv (rvV ·) 0 = 0`, and `deriv (deriv (rvV ·)) 0 = 2`. -/
theorem rvV_double_zero_at_origin (μ ν lam : ℂ) :
    rvV 0 μ ν lam = 0 ∧ deriv (fun z ↦ rvV z μ ν lam) 0 = 0 ∧
      deriv (deriv (fun z ↦ rvV z μ ν lam)) 0 = 2 :=
  ⟨rvV_zero μ ν lam, deriv_rvV_zero μ ν lam, deriv_deriv_rvV_zero μ ν lam⟩

/-! ### Governing ODE -/

/-- First-order ODE satisfied by the smooth derivative quotient `rvDerivDivZ`. -/
theorem rvDerivDivZ_ode (μ ν lam a₀ a₂ z : ℂ) :
    deriv (rvDerivDivZ μ ν lam a₀ a₂) z +
      (ν * z + μ) * rvDerivDivZ μ ν lam a₀ a₂ z +
      lam * rvSeries μ ν lam a₀ a₂ z = 0 := by
  have h1 := hasSum_deriv_rvDerivDivZ μ ν lam a₀ a₂ z
  have h2 := (hasSum_rvDerivDivZ μ ν lam a₀ a₂ z).mul_left μ
  have h3_shift : HasSum (fun n : ℕ ↦
      (ν * z) * (((n : ℂ) + 2) * rvCoeff μ ν lam a₀ a₂ (n + 2) * z ^ n))
      ((ν * z) * rvDerivDivZ μ ν lam a₀ a₂ z) :=
    (hasSum_rvDerivDivZ μ ν lam a₀ a₂ z).mul_left (ν * z)
  have h3 : HasSum (fun n : ℕ ↦
      ν * ((n : ℂ) + 1) * rvCoeff μ ν lam a₀ a₂ (n + 1) * z ^ n)
      ((ν * z) * rvDerivDivZ μ ν lam a₀ a₂ z) := by
    rw [← hasSum_nat_add_iff' 1]
    convert h3_shift using 1
    · ext n; push_cast; rw [pow_succ']; ring
    · simp
  have hsum := ((h1.add h2).add h3).add ((hasSum_rvSeries μ ν lam a₀ a₂ z).mul_left lam)
  have hzero : HasSum (fun n : ℕ ↦
      (((n : ℂ) + 1) * ((n : ℂ) + 3) * rvCoeff μ ν lam a₀ a₂ (n + 3) * z ^ n +
        μ * (((n : ℂ) + 2) * rvCoeff μ ν lam a₀ a₂ (n + 2) * z ^ n)) +
        ν * ((n : ℂ) + 1) * rvCoeff μ ν lam a₀ a₂ (n + 1) * z ^ n +
        lam * (rvCoeff μ ν lam a₀ a₂ n * z ^ n)) 0 := by
    convert hasSum_zero with n
    rw [rvCoeff_succ_add_two]
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hn3 : (n : ℂ) + 3 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 2)
    field_simp [hn1, hn3]; ring
  linear_combination hsum.unique hzero

/-- Nonsingular form of the governing second-order ODE
`\label{eq:DiracEquation4GNRSingleComponentphiBEfield2ugSimplify}`, holding everywhere on `ℂ`:
`z g''(z) + (ν z² + μ z - 1) g'(z) + λ z² g(z) = 0`. -/
theorem deriv_deriv_rvSeries_eq_zero (μ ν lam a₀ a₂ z : ℂ) :
    z * deriv (deriv (rvSeries μ ν lam a₀ a₂)) z +
      (ν * z ^ 2 + μ * z - 1) * deriv (rvSeries μ ν lam a₀ a₂) z +
      lam * z ^ 2 * rvSeries μ ν lam a₀ a₂ z = 0 := by
  have hd2 : deriv (deriv (rvSeries μ ν lam a₀ a₂)) z =
      rvDerivDivZ μ ν lam a₀ a₂ z + z * deriv (rvDerivDivZ μ ν lam a₀ a₂) z := by
    rw [show deriv (rvSeries μ ν lam a₀ a₂) = fun w ↦ w * rvDerivDivZ μ ν lam a₀ a₂ w
      from funext (deriv_rvSeries_eq_mul_rvDerivDivZ μ ν lam a₀ a₂)]
    simpa [one_mul] using
      ((hasDerivAt_id' z).fun_mul (differentiable_rvDerivDivZ μ ν lam a₀ a₂ z).hasDerivAt).deriv
  rw [hd2, deriv_rvSeries_eq_mul_rvDerivDivZ]
  linear_combination z ^ 2 * rvDerivDivZ_ode μ ν lam a₀ a₂ z

/-- Divided form of the governing second-order ODE
`\label{eq:DiracEquation4GNRSingleComponentphiBEfield2ugSimplify}` for `z ≠ 0`:
`g''(z) + (ν z + μ - 1/z) g'(z) + λ z g(z) = 0`. -/
theorem deriv_deriv_rvSeries_div_eq_zero (μ ν lam a₀ a₂ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    deriv (deriv (rvSeries μ ν lam a₀ a₂)) z +
      (ν * z + μ - 1 / z) * deriv (rvSeries μ ν lam a₀ a₂) z +
      lam * z * rvSeries μ ν lam a₀ a₂ z = 0 := by
  have h := deriv_deriv_rvSeries_eq_zero μ ν lam a₀ a₂ z
  field_simp [hz]; linear_combination h

/-- Nonsingular governing ODE specialized to `rvR`. -/
theorem deriv_deriv_rvR_eq_zero (μ ν lam z : ℂ) :
    z * deriv (deriv (fun w ↦ rvR w μ ν lam)) z +
      (ν * z ^ 2 + μ * z - 1) * deriv (fun w ↦ rvR w μ ν lam) z +
      lam * z ^ 2 * rvR z μ ν lam = 0 := by
  simpa only [rvR_def] using deriv_deriv_rvSeries_eq_zero μ ν lam 1 0 z

/-- Divided governing ODE specialized to `rvR` (`z ≠ 0`). -/
theorem deriv_deriv_rvR_div_eq_zero (μ ν lam : ℂ) {z : ℂ} (hz : z ≠ 0) :
    deriv (deriv (fun w ↦ rvR w μ ν lam)) z +
      (ν * z + μ - 1 / z) * deriv (fun w ↦ rvR w μ ν lam) z +
      lam * z * rvR z μ ν lam = 0 := by
  simpa only [rvR_def] using deriv_deriv_rvSeries_div_eq_zero μ ν lam 1 0 hz

/-- Nonsingular governing ODE specialized to `rvV`. -/
theorem deriv_deriv_rvV_eq_zero (μ ν lam z : ℂ) :
    z * deriv (deriv (fun w ↦ rvV w μ ν lam)) z +
      (ν * z ^ 2 + μ * z - 1) * deriv (fun w ↦ rvV w μ ν lam) z +
      lam * z ^ 2 * rvV z μ ν lam = 0 := by
  simpa only [rvV_def] using deriv_deriv_rvSeries_eq_zero μ ν lam 0 1 z

/-- Divided governing ODE specialized to `rvV` (`z ≠ 0`). -/
theorem deriv_deriv_rvV_div_eq_zero (μ ν lam : ℂ) {z : ℂ} (hz : z ≠ 0) :
    deriv (deriv (fun w ↦ rvV w μ ν lam)) z +
      (ν * z + μ - 1 / z) * deriv (fun w ↦ rvV w μ ν lam) z +
      lam * z * rvV z μ ν lam = 0 := by
  simpa only [rvV_def] using deriv_deriv_rvSeries_div_eq_zero μ ν lam 0 1 hz

/-! ### Linearity, linear independence, and Schwarz reflection -/

/-- Superposition of `rvSeries` in terms of the fundamental solutions `rvR` and `rvV`,
corresponding to `\label{eq:DiracEquation4GNRSingleComponentphiBEfieldGenSol}`. -/
theorem rvSeries_eq_mul_rvR_add_mul_rvV (μ ν lam a₀ a₂ z : ℂ) :
    rvSeries μ ν lam a₀ a₂ z = a₀ * rvR z μ ν lam + a₂ * rvV z μ ν lam := by
  have hs := ((hasSum_rvSeries μ ν lam 1 0 z).mul_left a₀).add
    ((hasSum_rvSeries μ ν lam 0 1 z).mul_left a₂)
  refine (hasSum_rvSeries μ ν lam a₀ a₂ z).unique (hs.congr_fun fun n ↦ ?_)
  rw [rvCoeff_eq_a0_mul_add_a2_mul]; ring

/-- Linear independence of `rvR` and `rvV` over `ℂ` for arbitrary `(μ, ν, λ)`. -/
theorem linearIndependent_rvR_rvV (μ ν lam : ℂ) :
    ∀ {c₁ c₂ : ℂ}, (∀ z : ℂ, c₁ * rvR z μ ν lam + c₂ * rvV z μ ν lam = 0) →
      c₁ = 0 ∧ c₂ = 0 := by
  intro c₁ c₂ h
  have hc1 : c₁ = 0 := by simpa using h 0
  subst hc1
  have hV : ∀ z : ℂ, c₂ * rvV z μ ν lam = 0 := fun z ↦ by simpa using h z
  have hd1 : deriv (fun z ↦ c₂ * rvV z μ ν lam) =
      fun z ↦ c₂ * deriv (fun w ↦ rvV w μ ν lam) z := by
    ext z; exact (((differentiable_rvV μ ν lam z).hasDerivAt).const_mul c₂).deriv
  have hd2_zero : deriv (deriv (fun z ↦ c₂ * rvV z μ ν lam)) 0 = 0 := by
    rw [show (fun z ↦ c₂ * rvV z μ ν lam) = fun _ ↦ (0 : ℂ) from funext hV]; simp
  have hderivV : Differentiable ℂ (deriv (fun w ↦ rvV w μ ν lam)) := by
    rw [show deriv (fun w ↦ rvV w μ ν lam) = fun w ↦ w * rvDerivDivZ μ ν lam 0 1 w from
      funext fun w ↦ by
        simpa only [rvV_def] using deriv_rvSeries_eq_mul_rvDerivDivZ μ ν lam 0 1 w]
    fun_prop
  have hd2_eval : deriv (deriv (fun z ↦ c₂ * rvV z μ ν lam)) 0 =
      c₂ * deriv (deriv (fun w ↦ rvV w μ ν lam)) 0 := by
    rw [hd1]; exact (((hderivV 0).hasDerivAt).const_mul c₂).deriv
  rw [deriv_deriv_rvV_zero] at hd2_eval
  exact ⟨rfl, (mul_eq_zero.mp (hd2_eval.symm.trans hd2_zero)).resolve_right (by norm_num)⟩

/-- Schwarz reflection for `rvSeries`. -/
theorem rvSeries_conj (μ ν lam a₀ a₂ z : ℂ) :
    starRingEnd ℂ (rvSeries μ ν lam a₀ a₂ z) =
      rvSeries (starRingEnd ℂ μ) (starRingEnd ℂ ν) (starRingEnd ℂ lam)
        (starRingEnd ℂ a₀) (starRingEnd ℂ a₂) (starRingEnd ℂ z) := by
  have hs1 := conjCLE.toContinuousLinearMap.hasSum (hasSum_rvSeries μ ν lam a₀ a₂ z)
  have hs2 := hasSum_rvSeries (starRingEnd ℂ μ) (starRingEnd ℂ ν) (starRingEnd ℂ lam)
    (starRingEnd ℂ a₀) (starRingEnd ℂ a₂) (starRingEnd ℂ z)
  refine hs1.unique (hs2.congr_fun fun n ↦ ?_)
  simp [ContinuousLinearEquiv.coe_coe, rvCoeff_conj, map_mul, map_pow]

/-- Schwarz reflection for `rvR`. -/
theorem rvR_conj (z μ ν lam : ℂ) :
    starRingEnd ℂ (rvR z μ ν lam) =
      rvR (starRingEnd ℂ z) (starRingEnd ℂ μ) (starRingEnd ℂ ν) (starRingEnd ℂ lam) := by
  simpa [rvR_def] using rvSeries_conj μ ν lam 1 0 z

/-- Schwarz reflection for `rvV`. -/
theorem rvV_conj (z μ ν lam : ℂ) :
    starRingEnd ℂ (rvV z μ ν lam) =
      rvV (starRingEnd ℂ z) (starRingEnd ℂ μ) (starRingEnd ℂ ν) (starRingEnd ℂ lam) := by
  simpa [rvV_def] using rvSeries_conj μ ν lam 0 1 z

/-- Schwarz reflection for `rvDerivDivZ`. -/
theorem rvDerivDivZ_conj (μ ν lam a₀ a₂ z : ℂ) :
    starRingEnd ℂ (rvDerivDivZ μ ν lam a₀ a₂ z) =
      rvDerivDivZ (starRingEnd ℂ μ) (starRingEnd ℂ ν) (starRingEnd ℂ lam)
        (starRingEnd ℂ a₀) (starRingEnd ℂ a₂) (starRingEnd ℂ z) := by
  have hs1 := conjCLE.toContinuousLinearMap.hasSum (hasSum_rvDerivDivZ μ ν lam a₀ a₂ z)
  have hs2 := hasSum_rvDerivDivZ (starRingEnd ℂ μ) (starRingEnd ℂ ν) (starRingEnd ℂ lam)
    (starRingEnd ℂ a₀) (starRingEnd ℂ a₂) (starRingEnd ℂ z)
  refine hs1.unique (hs2.congr_fun fun n ↦ ?_)
  simp [ContinuousLinearEquiv.coe_coe, rvCoeff_conj, map_mul, map_pow, map_add,
    map_natCast, map_ofNat]

/-! ### Geometric tail remainder estimates -/

private lemma geom_three_step_induction {u α β γ : ℕ → ℝ} {N : ℕ} {q B : ℝ}
    (hq0 : 0 < q) (hB : 0 ≤ B)
    (hnonneg : ∀ n ≥ N + 3, 0 ≤ α n ∧ 0 ≤ β n ∧ 0 ≤ γ n)
    (hbase : ∀ k ∈ Finset.Ico N (N + 3), u k ≤ B * q ^ (k - N))
    (hrec : ∀ m ≥ N, u (m + 3) ≤ α (m + 3) * u (m + 2) + β (m + 3) * u (m + 1) +
      γ (m + 3) * u m)
    (hstep : ∀ n ≥ N + 3, α n / q + β n / q ^ 2 + γ n / q ^ 3 ≤ 1) :
    ∀ n ≥ N, u n ≤ B * q ^ (n - N) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < N + 3
    · exact hbase n (Finset.mem_Ico.mpr ⟨hn, hlt⟩)
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
      have hm_ge : N ≤ m := by omega
      have ih2 := ih (m + 2) (by omega) (by omega)
      have ih1 := ih (m + 1) (by omega) (by omega)
      have ih0 := ih m (by omega) hm_ge
      obtain ⟨ha, hb, hc⟩ := hnonneg (m + 3) (by omega)
      have hq3 : q ^ (m + 3 - N) = q * q ^ (m + 2 - N) := by
        rw [show m + 3 - N = (m + 2 - N) + 1 by omega, pow_succ]; ring
      have hq2 : q ^ (m + 3 - N) = q ^ 2 * q ^ (m + 1 - N) := by
        rw [show m + 3 - N = (m + 1 - N) + 2 by omega, pow_add]; ring
      have hq1 : q ^ (m + 3 - N) = q ^ 3 * q ^ (m - N) := by
        rw [show m + 3 - N = (m - N) + 3 by omega, pow_add]; ring
      have hq_ne : q ≠ 0 := hq0.ne'
      have hcomb : α (m + 3) * (B * q ^ (m + 2 - N)) + β (m + 3) * (B * q ^ (m + 1 - N)) +
          γ (m + 3) * (B * q ^ (m - N)) =
          (B * q ^ (m + 3 - N)) * (α (m + 3) / q + β (m + 3) / q ^ 2 + γ (m + 3) / q ^ 3) := by
        rw [mul_add, mul_add]
        have t1 : (B * q ^ (m + 3 - N)) * (α (m + 3) / q) = α (m + 3) * (B * q ^ (m + 2 - N)) := by
          rw [hq3]; field_simp [hq_ne]
        have t2 : (B * q ^ (m + 3 - N)) * (β (m + 3) / q ^ 2) =
            β (m + 3) * (B * q ^ (m + 1 - N)) := by
          rw [hq2]; field_simp [hq_ne]
        have t3 : (B * q ^ (m + 3 - N)) * (γ (m + 3) / q ^ 3) = γ (m + 3) * (B * q ^ (m - N)) := by
          rw [hq1]; field_simp [hq_ne]
        rw [t1, t2, t3]
      have hs := hstep (m + 3) (by omega)
      have hBnn : 0 ≤ B * q ^ (m + 3 - N) := mul_nonneg hB (pow_nonneg hq0.le _)
      calc u (m + 3)
          ≤ α (m + 3) * u (m + 2) + β (m + 3) * u (m + 1) + γ (m + 3) * u m := hrec m hm_ge
        _ ≤ α (m + 3) * (B * q ^ (m + 2 - N)) + β (m + 3) * (B * q ^ (m + 1 - N)) +
            γ (m + 3) * (B * q ^ (m - N)) := by gcongr
        _ = (B * q ^ (m + 3 - N)) *
            (α (m + 3) / q + β (m + 3) / q ^ 2 + γ (m + 3) / q ^ 3) := hcomb
        _ ≤ (B * q ^ (m + 3 - N)) * 1 := by gcongr
        _ = B * q ^ (m + 3 - N) := mul_one _

private lemma mul_pow_add_three_split (a b c R : ℝ) (m : ℕ) :
    (a + b + c) * R ^ (m + 3) =
      (a * R) * R ^ (m + 2) + (b * R ^ 2) * R ^ (m + 1) + (c * R ^ 3) * R ^ m := by
  ring

private lemma rvCoeff_norm_step_bound (μ ν lam a₀ a₂ : ℂ) {R : ℝ} (hR : 0 ≤ R) (m : ℕ) :
    ‖rvCoeff μ ν lam a₀ a₂ (m + 3)‖ * R ^ (m + 3) ≤
      (‖μ‖ * ((m : ℝ) + 2) / (((m : ℝ) + 3) * ((m : ℝ) + 1)) * R) *
        (‖rvCoeff μ ν lam a₀ a₂ (m + 2)‖ * R ^ (m + 2)) +
      (‖ν‖ / ((m : ℝ) + 3) * R ^ 2) *
        (‖rvCoeff μ ν lam a₀ a₂ (m + 1)‖ * R ^ (m + 1)) +
      (‖lam‖ / (((m : ℝ) + 3) * ((m : ℝ) + 1)) * R ^ 3) *
        (‖rvCoeff μ ν lam a₀ a₂ m‖ * R ^ m) := by
  calc ‖rvCoeff μ ν lam a₀ a₂ (m + 3)‖ * R ^ (m + 3)
      ≤ _ := mul_le_mul_of_nonneg_right (rvCoeff_norm_step_one μ ν lam a₀ a₂ m) (pow_nonneg hR _)
    _ = _ := by rw [mul_pow_add_three_split]; ring

/-- Geometric tail remainder bound for `rvSeries` truncated after `N` terms when the three
starting tail terms satisfy `‖aₖ‖ R^k ≤ B q^(k - N)` and the recurrence step contraction holds. -/
theorem norm_rvSeries_sub_finset_sum_le {μ ν lam a₀ a₂ z : ℂ} {N : ℕ} (hN : 3 ≤ N)
    {R q B : ℝ} (hR : 0 ≤ R) (hq0 : 0 < q) (hq1 : q < 1) (hB : 0 ≤ B) (hz : ‖z‖ ≤ R)
    (hbase : ∀ k ∈ Finset.Ico N (N + 3), ‖rvCoeff μ ν lam a₀ a₂ k‖ * R ^ k ≤ B * q ^ (k - N))
    (hstep : ∀ n ≥ N + 3,
      ‖μ‖ * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 2)) * R / q +
        ‖ν‖ / (n : ℝ) * R ^ 2 / q ^ 2 +
        ‖lam‖ / ((n : ℝ) * ((n : ℝ) - 2)) * R ^ 3 / q ^ 3 ≤ 1) :
    ‖rvSeries μ ν lam a₀ a₂ z - ∑ n ∈ Finset.range N, rvCoeff μ ν lam a₀ a₂ n * z ^ n‖ ≤
      B / (1 - q) := by
  have hgeom : ∀ n ≥ N, ‖rvCoeff μ ν lam a₀ a₂ n‖ * R ^ n ≤ B * q ^ (n - N) := by
    refine geom_three_step_induction
      (u := fun n ↦ ‖rvCoeff μ ν lam a₀ a₂ n‖ * R ^ n)
      (α := fun n ↦ ‖μ‖ * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 2)) * R)
      (β := fun n ↦ ‖ν‖ / (n : ℝ) * R ^ 2)
      (γ := fun n ↦ ‖lam‖ / ((n : ℝ) * ((n : ℝ) - 2)) * R ^ 3)
      hq0 hB (fun n hn ↦ ?_) hbase (fun m hm ↦ ?_) hstep
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
      have hm1 : ((m + 3 : ℕ) : ℝ) - 1 = (m : ℝ) + 2 := by push_cast; ring
      have hm2 : ((m + 3 : ℕ) : ℝ) - 2 = (m : ℝ) + 1 := by push_cast; ring
      rw [hm1, hm2]; exact ⟨by positivity, by positivity, by positivity⟩
    · have _ : 3 ≤ m := hN.trans hm
      convert rvCoeff_norm_step_bound μ ν lam a₀ a₂ hR m using 2 <;> push_cast <;> ring
  have htail : HasSum (fun m : ℕ ↦ rvCoeff μ ν lam a₀ a₂ (m + N) * z ^ (m + N))
      (rvSeries μ ν lam a₀ a₂ z - ∑ n ∈ Finset.range N, rvCoeff μ ν lam a₀ a₂ n * z ^ n) :=
    (hasSum_nat_add_iff' N).mpr (hasSum_rvSeries μ ν lam a₀ a₂ z)
  have hrhs : HasSum (fun m : ℕ ↦ B * q ^ m) (B / (1 - q)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hq0.le hq1).mul_left B
  refine htail.norm_le_of_bounded hrhs fun m ↦ ?_
  rw [norm_mul, norm_pow]
  calc ‖rvCoeff μ ν lam a₀ a₂ (m + N)‖ * ‖z‖ ^ (m + N)
      ≤ ‖rvCoeff μ ν lam a₀ a₂ (m + N)‖ * R ^ (m + N) := by gcongr
    _ ≤ B * q ^ (m + N - N) := hgeom (m + N) (by omega)
    _ = B * q ^ m := by rw [add_tsub_cancel_right]

private lemma rvDerivCoeff_succ_add_two (μ ν lam a₀ a₂ : ℂ) (m : ℕ) :
    ((m : ℂ) + 5) * rvCoeff μ ν lam a₀ a₂ (m + 5) =
      -(μ / ((m : ℂ) + 3)) * (((m : ℂ) + 4) * rvCoeff μ ν lam a₀ a₂ (m + 4)) -
        (ν / ((m : ℂ) + 3)) * (((m : ℂ) + 3) * rvCoeff μ ν lam a₀ a₂ (m + 3)) -
        (lam / (((m : ℂ) + 3) * ((m : ℂ) + 2))) *
          (((m : ℂ) + 2) * rvCoeff μ ν lam a₀ a₂ (m + 2)) := by
  rw [show m + 5 = (m + 2) + 3 by rfl, rvCoeff_succ_add_two]
  have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
  have hm3 : (m : ℂ) + 3 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 2)
  have hm5 : (m : ℂ) + 5 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 4)
  push_cast
  have h1 : (m : ℂ) + 2 + 1 = (m : ℂ) + 3 := by ring
  have h2 : (m : ℂ) + 2 + 2 = (m : ℂ) + 4 := by ring
  have h3 : (m : ℂ) + 2 + 3 = (m : ℂ) + 5 := by ring
  rw [h1, h2, h3]
  field_simp [hm2, hm3, hm5]

/-- Geometric tail remainder bound for `rvDerivDivZ` truncated after `N` terms. -/
theorem norm_rvDerivDivZ_sub_finset_sum_le {μ ν lam a₀ a₂ z : ℂ} {N : ℕ} (hN : 3 ≤ N)
    {R q B : ℝ} (hR : 0 ≤ R) (hq0 : 0 < q) (hq1 : q < 1) (hB : 0 ≤ B) (hz : ‖z‖ ≤ R)
    (hbase : ∀ k ∈ Finset.Ico N (N + 3),
      ((k : ℝ) + 2) * ‖rvCoeff μ ν lam a₀ a₂ (k + 2)‖ * R ^ k ≤ B * q ^ (k - N))
    (hstep : ∀ n ≥ N + 3,
      ‖μ‖ / (n : ℝ) * R / q +
        ‖ν‖ / (n : ℝ) * R ^ 2 / q ^ 2 +
        ‖lam‖ / ((n : ℝ) * ((n : ℝ) - 1)) * R ^ 3 / q ^ 3 ≤ 1) :
    ‖rvDerivDivZ μ ν lam a₀ a₂ z -
        ∑ n ∈ Finset.range N, ((n : ℂ) + 2) * rvCoeff μ ν lam a₀ a₂ (n + 2) * z ^ n‖ ≤
      B / (1 - q) := by
  have hgeom : ∀ n ≥ N,
      ((n : ℝ) + 2) * ‖rvCoeff μ ν lam a₀ a₂ (n + 2)‖ * R ^ n ≤ B * q ^ (n - N) := by
    refine geom_three_step_induction
      (u := fun n ↦ ((n : ℝ) + 2) * ‖rvCoeff μ ν lam a₀ a₂ (n + 2)‖ * R ^ n)
      (α := fun n ↦ ‖μ‖ / (n : ℝ) * R)
      (β := fun n ↦ ‖ν‖ / (n : ℝ) * R ^ 2)
      (γ := fun n ↦ ‖lam‖ / ((n : ℝ) * ((n : ℝ) - 1)) * R ^ 3)
      hq0 hB (fun n hn ↦ ?_) hbase (fun m hm ↦ ?_) hstep
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
      have hm1 : ((m + 3 : ℕ) : ℝ) - 1 = (m : ℝ) + 2 := by push_cast; ring
      rw [hm1]; exact ⟨by positivity, by positivity, by positivity⟩
    · have _ : 3 ≤ m := hN.trans hm
      have hd5 : ‖(m : ℂ) + 5‖ = (m : ℝ) + 5 := by simpa using norm_nat_add_eq m 5
      have hd4 : ‖(m : ℂ) + 4‖ = (m : ℝ) + 4 := by simpa using norm_nat_add_eq m 4
      have hd3 : ‖(m : ℂ) + 3‖ = (m : ℝ) + 3 := by simpa using norm_nat_add_eq m 3
      have hd2 : ‖(m : ℂ) + 2‖ = (m : ℝ) + 2 := by simpa using norm_nat_add_eq m 2
      have hrec := congrArg norm (rvDerivCoeff_succ_add_two μ ν lam a₀ a₂ m)
      have ht1 := norm_sub_le
        (-(μ / ((m : ℂ) + 3)) * (((m : ℂ) + 4) * rvCoeff μ ν lam a₀ a₂ (m + 4)) -
          (ν / ((m : ℂ) + 3)) * (((m : ℂ) + 3) * rvCoeff μ ν lam a₀ a₂ (m + 3)))
        ((lam / (((m : ℂ) + 3) * ((m : ℂ) + 2))) *
          (((m : ℂ) + 2) * rvCoeff μ ν lam a₀ a₂ (m + 2)))
      have ht2 := norm_sub_le
        (-(μ / ((m : ℂ) + 3)) * (((m : ℂ) + 4) * rvCoeff μ ν lam a₀ a₂ (m + 4)))
        ((ν / ((m : ℂ) + 3)) * (((m : ℂ) + 3) * rvCoeff μ ν lam a₀ a₂ (m + 3)))
      rw [norm_mul, hd5] at hrec
      simp only [norm_mul, norm_neg, norm_div, hd4, hd3, hd2] at ht1 ht2
      have htri : ((m : ℝ) + 5) * ‖rvCoeff μ ν lam a₀ a₂ (m + 5)‖ ≤
          ‖μ‖ / ((m : ℝ) + 3) * (((m : ℝ) + 4) * ‖rvCoeff μ ν lam a₀ a₂ (m + 4)‖) +
          ‖ν‖ / ((m : ℝ) + 3) * (((m : ℝ) + 3) * ‖rvCoeff μ ν lam a₀ a₂ (m + 3)‖) +
          ‖lam‖ / (((m : ℝ) + 3) * ((m : ℝ) + 2)) *
            (((m : ℝ) + 2) * ‖rvCoeff μ ν lam a₀ a₂ (m + 2)‖) := by linarith
      push_cast
      calc ((m : ℝ) + 3 + 2) * ‖rvCoeff μ ν lam a₀ a₂ (m + 3 + 2)‖ * R ^ (m + 3)
          = ((m : ℝ) + 5) * ‖rvCoeff μ ν lam a₀ a₂ (m + 5)‖ * R ^ (m + 3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right htri (pow_nonneg hR _)
        _ = _ := by rw [mul_pow_add_three_split]; ring
  have htail : HasSum (fun m : ℕ ↦
      ((m + N : ℕ) + 2 : ℂ) * rvCoeff μ ν lam a₀ a₂ (m + N + 2) * z ^ (m + N))
      (rvDerivDivZ μ ν lam a₀ a₂ z -
        ∑ n ∈ Finset.range N, ((n : ℂ) + 2) * rvCoeff μ ν lam a₀ a₂ (n + 2) * z ^ n) := by
    have h := (hasSum_nat_add_iff' N).mpr (hasSum_rvDerivDivZ μ ν lam a₀ a₂ z)
    convert h using 2
  have hrhs : HasSum (fun m : ℕ ↦ B * q ^ m) (B / (1 - q)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hq0.le hq1).mul_left B
  refine htail.norm_le_of_bounded hrhs fun m ↦ ?_
  have hnorm : ‖((m + N : ℕ) : ℂ) + 2‖ = ((m + N : ℕ) : ℝ) + 2 := by
    simpa using norm_nat_add_eq (m + N) 2
  rw [norm_mul, norm_mul, norm_pow, hnorm]
  calc (((m + N : ℕ) : ℝ) + 2) * ‖rvCoeff μ ν lam a₀ a₂ (m + N + 2)‖ * ‖z‖ ^ (m + N)
      ≤ (((m + N : ℕ) : ℝ) + 2) * ‖rvCoeff μ ν lam a₀ a₂ (m + N + 2)‖ * R ^ (m + N) := by gcongr
    _ ≤ B * q ^ (m + N - N) := hgeom (m + N) (by omega)
    _ = B * q ^ m := by rw [add_tsub_cancel_right]


end Papers.arxiv_2409_04595

end
