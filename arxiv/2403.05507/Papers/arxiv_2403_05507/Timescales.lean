/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Justin Eilertsen, Santiago Schnell, and Sebastian Walcher, "The Michaelis--Menten reaction at low
substrate concentrations: Pseudo-first-order kinetics and conditions for timescale separation",
arXiv:2403.05507 (2024-03-08), https://arxiv.org/abs/2403.05507. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Papers.arxiv_2403_05507.GlobalApprox

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Timescale Separation and Singular Perturbation Reduction for the Linear System

Formalization of Section 2.3 (`\eqref{evaldisc}`, Remark 5, Proposition `\ref{timescaleprop}`, and
Remark 6):

1. **Discriminant and eigenvalue parameterization (`\eqref{evaldisc}`)**: `linDisc`, `linDelta`
   (`δ = 4 K e₀ / (K_M + e₀)² ∈ (0, 1]`), `linEigvalSlow` (`λ₁`), and `linEigvalFast` (`λ₂`),
   matching `placeholderEigvalPlus`/`Minus`.
2. **Remark 5 (timescale separation ratio)**: exact formula `|λ₁| / |λ₂| = δ / (1 + √(1 - δ))² ≤ δ`,
   absence of separation at `K_S = 0, K_M = e₀` (`|λ₁| = |λ₂|`), and sufficient smallness bounds
   `δ ≤ 4 e₀ / K_M` and `δ ≤ K / K_M`.
3. **Proposition 3**: explicit quantitative error bounds in `δ` for the
   slow eigenvalue `λ₁ ≈ -k₂ e₀ / (K_M + e₀)`, uniform-in-`t ≥ 0` error bound for the reduced 1D
   equation along the slow eigenspace, and explicit `O(δ²)` closeness of `v₁^*` to `2 \widehat v₁`.
4. **Remark 6 (Goeke--Walcher singular perturbation reduction)**: exact oblique projections onto
   `ker A₀` along `im A₀` in both the partial-equilibrium (`k₂ → 0`) and quasi-steady-state
   (`e₀ → 0`) regimes, matching the reduced equation of Proposition `\ref{timescaleprop}`.

## Main declarations

- `Papers.arxiv_2403_05507.linDelta`, `Papers.arxiv_2403_05507.linEigvalSlow`,
  `Papers.arxiv_2403_05507.linEigvalFast`
- `Papers.arxiv_2403_05507.remark5_timescaleRatio_eq`,
  `Papers.arxiv_2403_05507.remark5a_equal_timescales`,
  `Papers.arxiv_2403_05507.remark5b_small_delta_bounds`
- `Papers.arxiv_2403_05507.linSlowEigvalApprox`, `Papers.arxiv_2403_05507.linSlowEigvecApprox`,
  `Papers.arxiv_2403_05507.linSlowEigvecExact`
- `Papers.arxiv_2403_05507.prop3a_slowEigval_approx`,
  `Papers.arxiv_2403_05507.prop3a_reduced_ode_uniform_bound`,
  `Papers.arxiv_2403_05507.prop3b_slowEigvecExact_is_eigvec`,
  `Papers.arxiv_2403_05507.prop3b_slowEigvec_approx`
- `Papers.arxiv_2403_05507.gwPartialEqProj`, `Papers.arxiv_2403_05507.gwQSSProj`,
  `Papers.arxiv_2403_05507.remark6_goekeWalcher_partialEq`,
  `Papers.arxiv_2403_05507.remark6_goekeWalcher_qss`

## Source correspondence

- Source: `sm_5.tex` (`arXiv:2403.05507`, 2024-03-08).
- Section 2.3 (`\eqref{evaldisc}`, `\eqref{timescalecond}`, Remark 5,
  Remark 6).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2403_05507

open ODE

/-! ### 1. Eigenvalue Parameterization `\eqref{evaldisc}` and Remark 5 -/

section EigenvaluesAndRemark5

/-- Discriminant `k₁² * ((K_M + e₀)² - 4 K e₀)` of the linearized matrix `\eqref{eqmmlin}`. -/
def linDisc (k₁ km₁ k₂ e₀ : ℝ) : ℝ :=
  k₁ ^ 2 * ((michaelisConst k₁ km₁ k₂ + e₀) ^ 2 - 4 * vanSlykeCullenConst k₁ k₂ * e₀)

/-- Dimensionless timescale-separation parameter `δ := 4 K e₀ / (K_M + e₀)²`
from `\eqref{timescalecond}`. -/
def linDelta (k₁ km₁ k₂ e₀ : ℝ) : ℝ :=
  4 * vanSlykeCullenConst k₁ k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀) ^ 2

/-- Slow eigenvalue `λ₁ = (k₁ / 2) * (K_M + e₀) * (-1 + √(1 - δ))` from `\eqref{evaldisc}`. -/
def linEigvalSlow (k₁ km₁ k₂ e₀ : ℝ) : ℝ :=
  k₁ / 2 * (michaelisConst k₁ km₁ k₂ + e₀) * (-1 + Real.sqrt (1 - linDelta k₁ km₁ k₂ e₀))

/-- Fast eigenvalue `λ₂ = (k₁ / 2) * (K_M + e₀) * (-1 - √(1 - δ))` from `\eqref{evaldisc}`. -/
def linEigvalFast (k₁ km₁ k₂ e₀ : ℝ) : ℝ :=
  k₁ / 2 * (michaelisConst k₁ km₁ k₂ + e₀) * (-1 - Real.sqrt (1 - linDelta k₁ km₁ k₂ e₀))

theorem linDisc_def (k₁ km₁ k₂ e₀ : ℝ) :
    linDisc k₁ km₁ k₂ e₀ =
      k₁ ^ 2 * ((michaelisConst k₁ km₁ k₂ + e₀) ^ 2 - 4 * vanSlykeCullenConst k₁ k₂ * e₀) :=
  rfl

theorem linDelta_def (k₁ km₁ k₂ e₀ : ℝ) :
    linDelta k₁ km₁ k₂ e₀ =
      4 * vanSlykeCullenConst k₁ k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀) ^ 2 := rfl

theorem linDisc_eq_sub_add (k₁ km₁ k₂ e₀ : ℝ) :
    linDisc k₁ km₁ k₂ e₀ =
      k₁ ^ 2 * ((michaelisConst k₁ km₁ k₂ - e₀) ^ 2 + 4 * dissociationConst k₁ km₁ * e₀) := by
  dsimp only [linDisc]
  have hK : vanSlykeCullenConst k₁ k₂ =
      michaelisConst k₁ km₁ k₂ - dissociationConst k₁ km₁ :=
    vanSlykeCullenConst_eq_sub k₁ km₁ k₂
  rw [hK]; ring

theorem linDisc_eq_placeholderDisc {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (km₁ k₂ e₀ : ℝ) :
    linDisc k₁ km₁ k₂ e₀ = placeholderDisc (k₁ * e₀) km₁ (km₁ + k₂) := by
  rw [linDisc_eq_sub_add, placeholderDisc_def, michaelisConst_def, dissociationConst_def]
  field_simp [hk₁]
  ring

theorem linDelta_nonneg {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 ≤ k₂) (he₀ : 0 ≤ e₀) :
    0 ≤ linDelta k₁ km₁ k₂ e₀ := by
  dsimp only [linDelta]
  rw [vanSlykeCullenConst_def, michaelisConst_def]
  positivity

private lemma michaelisConst_pos_of_nonneg {k₁ km₁ k₂ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) :
    0 < michaelisConst k₁ km₁ k₂ := by
  rw [michaelisConst_def]
  exact div_pos (add_pos_of_nonneg_of_pos hkm₁ hk₂) hk₁

theorem linDelta_pos {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂)
    (he₀ : 0 < e₀) : 0 < linDelta k₁ km₁ k₂ e₀ := by
  have hK : 0 < vanSlykeCullenConst k₁ k₂ := vanSlykeCullenConst_pos hk₁ hk₂
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos_of_nonneg hk₁ hkm₁ hk₂
  dsimp only [linDelta]; positivity

private lemma linDisc_factor_nonneg {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (he₀ : 0 ≤ e₀) :
    0 ≤ (michaelisConst k₁ km₁ k₂ + e₀) ^ 2 - 4 * vanSlykeCullenConst k₁ k₂ * e₀ := by
  have hK : vanSlykeCullenConst k₁ k₂ = michaelisConst k₁ km₁ k₂ - dissociationConst k₁ km₁ :=
    vanSlykeCullenConst_eq_sub k₁ km₁ k₂
  have hKS : 0 ≤ dissociationConst k₁ km₁ := by rw [dissociationConst_def]; positivity
  rw [hK]
  nlinarith [sq_nonneg (michaelisConst k₁ km₁ k₂ - e₀), mul_nonneg hKS he₀]

theorem linDelta_le_one {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁)
    (he₀ : 0 ≤ e₀) (hne : michaelisConst k₁ km₁ k₂ + e₀ ≠ 0) :
    linDelta k₁ km₁ k₂ e₀ ≤ 1 := by
  have hsq_pos : 0 < (michaelisConst k₁ km₁ k₂ + e₀) ^ 2 := sq_pos_of_ne_zero hne
  dsimp only [linDelta]
  rw [div_le_one hsq_pos]
  linarith [linDisc_factor_nonneg hk₁ hkm₁ he₀ (k₂ := k₂)]

theorem linDelta_lt_one {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 ≤ k₂)
    (he₀ : 0 < e₀) : linDelta k₁ km₁ k₂ e₀ < 1 := by
  have hKS : 0 < dissociationConst k₁ km₁ := dissociationConst_pos hk₁ hkm₁
  have hKM_pos : 0 < michaelisConst k₁ km₁ k₂ := by
    rw [michaelisConst_def]; positivity
  have hsq_pos : 0 < (michaelisConst k₁ km₁ k₂ + e₀) ^ 2 :=
    sq_pos_of_ne_zero (add_pos hKM_pos he₀).ne'
  dsimp only [linDelta]
  rw [div_lt_one hsq_pos]
  have hK : vanSlykeCullenConst k₁ k₂ = michaelisConst k₁ km₁ k₂ - dissociationConst k₁ km₁ :=
    vanSlykeCullenConst_eq_sub k₁ km₁ k₂
  rw [hK]
  nlinarith [sq_nonneg (michaelisConst k₁ km₁ k₂ - e₀), mul_pos hKS he₀]

theorem linEigvalSlow_eq_placeholderEigvalPlus {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁)
    (hkm₁ : 0 ≤ km₁) (he₀ : 0 ≤ e₀) (hsum : 0 < michaelisConst k₁ km₁ k₂ + e₀) :
    linEigvalSlow k₁ km₁ k₂ e₀ = placeholderEigvalPlus (k₁ * e₀) km₁ (km₁ + k₂) := by
  have hsum_ne : michaelisConst k₁ km₁ k₂ + e₀ ≠ 0 := hsum.ne'
  have hdisc_nn := linDisc_factor_nonneg hk₁ hkm₁ he₀ (k₂ := k₂)
  have h_one_sub :
      1 - linDelta k₁ km₁ k₂ e₀ =
        ((michaelisConst k₁ km₁ k₂ + e₀) ^ 2 - 4 * vanSlykeCullenConst k₁ k₂ * e₀) /
          (michaelisConst k₁ km₁ k₂ + e₀) ^ 2 := by
    dsimp only [linDelta]; field_simp [hsum_ne]
  have hsqrt_rel :
      (michaelisConst k₁ km₁ k₂ + e₀) * Real.sqrt (1 - linDelta k₁ km₁ k₂ e₀) =
        Real.sqrt ((michaelisConst k₁ km₁ k₂ + e₀) ^ 2 - 4 * vanSlykeCullenConst k₁ k₂ * e₀) := by
    rw [h_one_sub, Real.sqrt_div hdisc_nn, Real.sqrt_sq hsum.le]
    field_simp [hsum_ne]
  have hsqrt_disc :
      Real.sqrt (placeholderDisc (k₁ * e₀) km₁ (km₁ + k₂)) =
        k₁ * Real.sqrt ((michaelisConst k₁ km₁ k₂ + e₀) ^ 2 -
          4 * vanSlykeCullenConst k₁ k₂ * e₀) := by
    rw [← linDisc_eq_placeholderDisc hk₁.ne', linDisc_def,
      Real.sqrt_mul (sq_nonneg k₁), Real.sqrt_sq hk₁.le]
  dsimp only [linEigvalSlow]
  rw [placeholderEigvalPlus_def, hsqrt_disc, ← hsqrt_rel]
  have h_sum_id : k₁ * (michaelisConst k₁ km₁ k₂ + e₀) = k₁ * e₀ + (km₁ + k₂) := by
    rw [michaelisConst_def]; field_simp [hk₁.ne']; ring
  calc k₁ / 2 * (michaelisConst k₁ km₁ k₂ + e₀) * (-1 + Real.sqrt (1 - linDelta k₁ km₁ k₂ e₀))
    _ = (-(k₁ * (michaelisConst k₁ km₁ k₂ + e₀)) +
          k₁ * ((michaelisConst k₁ km₁ k₂ + e₀) * Real.sqrt (1 - linDelta k₁ km₁ k₂ e₀))) / 2 := by
        ring
    _ = (-(k₁ * e₀ + (km₁ + k₂)) +
          k₁ * ((michaelisConst k₁ km₁ k₂ + e₀) * Real.sqrt (1 - linDelta k₁ km₁ k₂ e₀))) / 2 := by
        rw [h_sum_id]

theorem linEigvalFast_eq_placeholderEigvalMinus {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁)
    (hkm₁ : 0 ≤ km₁) (he₀ : 0 ≤ e₀) (hsum : 0 < michaelisConst k₁ km₁ k₂ + e₀) :
    linEigvalFast k₁ km₁ k₂ e₀ = placeholderEigvalMinus (k₁ * e₀) km₁ (km₁ + k₂) := by
  have hsum_ne : michaelisConst k₁ km₁ k₂ + e₀ ≠ 0 := hsum.ne'
  have hdisc_nn := linDisc_factor_nonneg hk₁ hkm₁ he₀ (k₂ := k₂)
  have h_one_sub :
      1 - linDelta k₁ km₁ k₂ e₀ =
        ((michaelisConst k₁ km₁ k₂ + e₀) ^ 2 - 4 * vanSlykeCullenConst k₁ k₂ * e₀) /
          (michaelisConst k₁ km₁ k₂ + e₀) ^ 2 := by
    dsimp only [linDelta]; field_simp [hsum_ne]
  have hsqrt_rel :
      (michaelisConst k₁ km₁ k₂ + e₀) * Real.sqrt (1 - linDelta k₁ km₁ k₂ e₀) =
        Real.sqrt ((michaelisConst k₁ km₁ k₂ + e₀) ^ 2 - 4 * vanSlykeCullenConst k₁ k₂ * e₀) := by
    rw [h_one_sub, Real.sqrt_div hdisc_nn, Real.sqrt_sq hsum.le]
    field_simp [hsum_ne]
  have hsqrt_disc :
      Real.sqrt (placeholderDisc (k₁ * e₀) km₁ (km₁ + k₂)) =
        k₁ * Real.sqrt ((michaelisConst k₁ km₁ k₂ + e₀) ^ 2 -
          4 * vanSlykeCullenConst k₁ k₂ * e₀) := by
    rw [← linDisc_eq_placeholderDisc hk₁.ne', linDisc_def,
      Real.sqrt_mul (sq_nonneg k₁), Real.sqrt_sq hk₁.le]
  dsimp only [linEigvalFast]
  rw [placeholderEigvalMinus_def, hsqrt_disc, ← hsqrt_rel]
  have h_sum_id : k₁ * (michaelisConst k₁ km₁ k₂ + e₀) = k₁ * e₀ + (km₁ + k₂) := by
    rw [michaelisConst_def]; field_simp [hk₁.ne']; ring
  calc k₁ / 2 * (michaelisConst k₁ km₁ k₂ + e₀) * (-1 - Real.sqrt (1 - linDelta k₁ km₁ k₂ e₀))
    _ = (-(k₁ * (michaelisConst k₁ km₁ k₂ + e₀)) -
          k₁ * ((michaelisConst k₁ km₁ k₂ + e₀) * Real.sqrt (1 - linDelta k₁ km₁ k₂ e₀))) / 2 := by
        ring
    _ = (-(k₁ * e₀ + (km₁ + k₂)) -
          k₁ * ((michaelisConst k₁ km₁ k₂ + e₀) * Real.sqrt (1 - linDelta k₁ km₁ k₂ e₀))) / 2 := by
        rw [h_sum_id]

theorem linEigvalSlow_neg {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂)
    (he₀ : 0 < e₀) : linEigvalSlow k₁ km₁ k₂ e₀ < 0 := by
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos_of_nonneg hk₁ hkm₁ hk₂
  have hsum : 0 < michaelisConst k₁ km₁ k₂ + e₀ := add_pos hKM he₀
  have hδ_pos : 0 < linDelta k₁ km₁ k₂ e₀ := linDelta_pos hk₁ hkm₁ hk₂ he₀
  have hsqrt_lt : Real.sqrt (1 - linDelta k₁ km₁ k₂ e₀) < 1 := by
    by_cases h1 : 1 - linDelta k₁ km₁ k₂ e₀ ≤ 0
    · rw [Real.sqrt_eq_zero_of_nonpos h1]; exact zero_lt_one
    · push Not at h1
      calc Real.sqrt (1 - linDelta k₁ km₁ k₂ e₀) < Real.sqrt 1 :=
            Real.sqrt_lt_sqrt h1.le (by linarith)
        _ = 1 := Real.sqrt_one
  have hfac : 0 < k₁ / 2 * (michaelisConst k₁ km₁ k₂ + e₀) := mul_pos (half_pos hk₁) hsum
  dsimp only [linEigvalSlow]
  exact mul_neg_of_pos_of_neg hfac (by linarith)

theorem linEigvalFast_neg {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂)
    (he₀ : 0 < e₀) : linEigvalFast k₁ km₁ k₂ e₀ < 0 := by
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos_of_nonneg hk₁ hkm₁ hk₂
  have hsum : 0 < michaelisConst k₁ km₁ k₂ + e₀ := add_pos hKM he₀
  have hfac : 0 < k₁ / 2 * (michaelisConst k₁ km₁ k₂ + e₀) := mul_pos (half_pos hk₁) hsum
  have hsqrt_nn : 0 ≤ Real.sqrt (1 - linDelta k₁ km₁ k₂ e₀) := Real.sqrt_nonneg _
  dsimp only [linEigvalFast]
  exact mul_neg_of_pos_of_neg hfac (by linarith)

/-- **Remark 5 (eigenvalue/timescale ratio)**: for positive `k₁, k₂, e₀` and `km₁ ≥ 0`, writing
`δ = 4 K e₀ / (K_M + e₀)² ∈ (0, 1]`, the ratio of absolute eigenvalues equals
`|λ₁| / |λ₂| = (1 - √(1 - δ)) / (1 + √(1 - δ)) = δ / (1 + √(1 - δ))² ≤ δ`. -/
theorem remark5_timescaleRatio_eq {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    let δ := linDelta k₁ km₁ k₂ e₀
    |linEigvalSlow k₁ km₁ k₂ e₀| / |linEigvalFast k₁ km₁ k₂ e₀| =
        (1 - Real.sqrt (1 - δ)) / (1 + Real.sqrt (1 - δ)) ∧
      |linEigvalSlow k₁ km₁ k₂ e₀| / |linEigvalFast k₁ km₁ k₂ e₀| =
        δ / (1 + Real.sqrt (1 - δ)) ^ 2 ∧
      |linEigvalSlow k₁ km₁ k₂ e₀| / |linEigvalFast k₁ km₁ k₂ e₀| ≤ δ := by
  intro δ
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos_of_nonneg hk₁ hkm₁ hk₂
  have hsum : 0 < michaelisConst k₁ km₁ k₂ + e₀ := add_pos hKM he₀
  have hδ_le : δ ≤ 1 := linDelta_le_one hk₁ hkm₁ he₀.le hsum.ne'
  have h1 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ_le
  have hsq : Real.sqrt (1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt h1
  have hfac_pos : 0 < k₁ / 2 * (michaelisConst k₁ km₁ k₂ + e₀) := mul_pos (half_pos hk₁) hsum
  have hl1_neg := linEigvalSlow_neg hk₁ hkm₁ hk₂ he₀
  have hl2_neg := linEigvalFast_neg hk₁ hkm₁ hk₂ he₀
  have hsqrt_nn : 0 ≤ Real.sqrt (1 - δ) := Real.sqrt_nonneg _
  have hden_pos : 0 < 1 + Real.sqrt (1 - δ) := by linarith
  have h_eq1 :
      |linEigvalSlow k₁ km₁ k₂ e₀| / |linEigvalFast k₁ km₁ k₂ e₀| =
        (1 - Real.sqrt (1 - δ)) / (1 + Real.sqrt (1 - δ)) := by
    rw [abs_of_neg hl1_neg, abs_of_neg hl2_neg]
    dsimp only [linEigvalSlow, linEigvalFast]
    change -(k₁ / 2 * (michaelisConst k₁ km₁ k₂ + e₀) * (-1 + Real.sqrt (1 - δ))) /
        -(k₁ / 2 * (michaelisConst k₁ km₁ k₂ + e₀) * (-1 - Real.sqrt (1 - δ))) =
      (1 - Real.sqrt (1 - δ)) / (1 + Real.sqrt (1 - δ))
    have hden_neg : -1 - Real.sqrt (1 - δ) ≠ 0 := by linarith
    field_simp [hfac_pos.ne', hden_pos.ne', hden_neg]
    ring
  have h_eq2 :
      (1 - Real.sqrt (1 - δ)) / (1 + Real.sqrt (1 - δ)) =
        δ / (1 + Real.sqrt (1 - δ)) ^ 2 := by
    have hnum : (1 - Real.sqrt (1 - δ)) * (1 + Real.sqrt (1 - δ)) = δ := by
      linear_combination -hsq
    field_simp [hden_pos.ne']
    linarith
  have h_le : δ / (1 + Real.sqrt (1 - δ)) ^ 2 ≤ δ := by
    have h_ge1 : 1 ≤ (1 + Real.sqrt (1 - δ)) ^ 2 := by nlinarith
    exact div_le_self (linDelta_nonneg hk₁ hk₂.le he₀.le) h_ge1
  exact ⟨h_eq1, h_eq1.trans h_eq2, (h_eq1.trans h_eq2).le.trans h_le⟩

/-- **Remark 5(a) (equal timescales)**: when `K_S = 0` (`km₁ = 0`) and `K_M = e₀` (`k₂ / k₁ = e₀`),
we have `4 K e₀ = (K_M + e₀)²`, so `δ = 1` and `λ₁ = λ₂` (timescales are equal; no separation). -/
theorem remark5a_equal_timescales {k₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (he₀ : 0 < e₀)
    (hKe : vanSlykeCullenConst k₁ k₂ = e₀) :
    linDelta k₁ 0 k₂ e₀ = 1 ∧
      linEigvalSlow k₁ 0 k₂ e₀ = linEigvalFast k₁ 0 k₂ e₀ ∧
      |linEigvalSlow k₁ 0 k₂ e₀| / |linEigvalFast k₁ 0 k₂ e₀| = 1 := by
  have hKM : michaelisConst k₁ 0 k₂ = e₀ := by
    rw [michaelisConst_def, zero_add, ← vanSlykeCullenConst_def, hKe]
  have hδ : linDelta k₁ 0 k₂ e₀ = 1 := by
    dsimp only [linDelta]
    rw [hKM, hKe]
    have he₀_ne : e₀ ≠ 0 := he₀.ne'
    field_simp [he₀_ne]; ring
  have heq : linEigvalSlow k₁ 0 k₂ e₀ = linEigvalFast k₁ 0 k₂ e₀ := by
    dsimp only [linEigvalSlow, linEigvalFast]
    rw [hδ, sub_self, Real.sqrt_zero, add_zero, sub_zero]
  have hratio : |linEigvalSlow k₁ 0 k₂ e₀| / |linEigvalFast k₁ 0 k₂ e₀| = 1 := by
    rw [heq]
    have hne : linEigvalFast k₁ 0 k₂ e₀ ≠ 0 := by
      dsimp only [linEigvalFast]
      rw [hδ, sub_self, Real.sqrt_zero, hKM]
      positivity
    exact div_self (abs_ne_zero.mpr hne)
  exact ⟨hδ, heq, hratio⟩

/-- **Remark 5(b) (sufficient smallness bounds for `δ`)**: for `k₁, k₂, e₀ > 0` and `km₁ ≥ 0`,
`δ ≤ 4 * e₀ / K_M` and `δ ≤ K / K_M`; hence `δ` is small whenever `e₀ / K_M` is small or `K / K_M`
is small. -/
theorem remark5b_small_delta_bounds {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    linDelta k₁ km₁ k₂ e₀ ≤ 4 * e₀ / michaelisConst k₁ km₁ k₂ ∧
      linDelta k₁ km₁ k₂ e₀ ≤ vanSlykeCullenConst k₁ k₂ / michaelisConst k₁ km₁ k₂ := by
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos_of_nonneg hk₁ hkm₁ hk₂
  have hK : 0 < vanSlykeCullenConst k₁ k₂ := vanSlykeCullenConst_pos hk₁ hk₂
  have hK_le : vanSlykeCullenConst k₁ k₂ ≤ michaelisConst k₁ km₁ k₂ := by
    rw [vanSlykeCullenConst_eq_sub k₁ km₁ k₂]
    linarith [show 0 ≤ dissociationConst k₁ km₁ by rw [dissociationConst_def]; positivity]
  have hsum : 0 < michaelisConst k₁ km₁ k₂ + e₀ := add_pos hKM he₀
  constructor
  · dsimp only [linDelta]
    have h1 : 4 * vanSlykeCullenConst k₁ k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀) ^ 2 ≤
        4 * michaelisConst k₁ km₁ k₂ * e₀ / michaelisConst k₁ km₁ k₂ ^ 2 := by
      refine div_le_div₀ (by positivity) (by gcongr) (sq_pos_of_pos hKM) ?_
      exact pow_le_pow_left₀ hKM.le (le_add_of_nonneg_right he₀.le) 2
    have h2 : 4 * michaelisConst k₁ km₁ k₂ * e₀ / michaelisConst k₁ km₁ k₂ ^ 2 =
        4 * e₀ / michaelisConst k₁ km₁ k₂ := by
      field_simp [hKM.ne']
    exact h1.trans_eq h2
  · dsimp only [linDelta]
    have hamgm : 4 * michaelisConst k₁ km₁ k₂ * e₀ ≤ (michaelisConst k₁ km₁ k₂ + e₀) ^ 2 := by
      nlinarith [sq_nonneg (michaelisConst k₁ km₁ k₂ - e₀)]
    calc 4 * vanSlykeCullenConst k₁ k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀) ^ 2
      _ ≤ 4 * vanSlykeCullenConst k₁ k₂ * e₀ / (4 * michaelisConst k₁ km₁ k₂ * e₀) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hamgm
      _ = vanSlykeCullenConst k₁ k₂ / michaelisConst k₁ km₁ k₂ := by
          field_simp [hKM.ne', he₀.ne']

end EigenvaluesAndRemark5

/-! ### 2. Proposition 3 and Remark 6 (Goeke--Walcher) -/

section Proposition3AndRemark6

/-- Slow-eigenvalue asymptotic approximation `-(k₂ e₀ / (K_M + e₀))` from
Proposition `\ref{timescaleprop}`(a). -/
def linSlowEigvalApprox (k₁ km₁ k₂ e₀ : ℝ) : ℝ :=
  -(k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀))

/-- Asymptotic slow-eigenspace direction `\widehat v₁ = ![K_M - K e₀ / (K_M + e₀), e₀]` from
Proposition `\ref{timescaleprop}`(b). -/
def linSlowEigvecApprox (k₁ km₁ k₂ e₀ : ℝ) : Fin 2 → ℝ :=
  ![michaelisConst k₁ km₁ k₂ - vanSlykeCullenConst k₁ k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀), e₀]

/-- Exact slow eigenvector `v₁^* = ![(K_M - e₀) + √((K_M + e₀)² - 4 K e₀), 2 e₀]` of
`mmLinMatrix`. -/
def linSlowEigvecExact (k₁ km₁ k₂ e₀ : ℝ) : Fin 2 → ℝ :=
  ![(michaelisConst k₁ km₁ k₂ - e₀) +
      Real.sqrt ((michaelisConst k₁ km₁ k₂ + e₀) ^ 2 - 4 * vanSlykeCullenConst k₁ k₂ * e₀),
    2 * e₀]

theorem linSlowEigvalApprox_eq_vanSlykeCullen {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (km₁ k₂ e₀ : ℝ) :
    linSlowEigvalApprox k₁ km₁ k₂ e₀ =
      -k₁ * (vanSlykeCullenConst k₁ k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀)) := by
  dsimp only [linSlowEigvalApprox]
  rw [vanSlykeCullenConst_def]
  field_simp [hk₁]

private lemma sqrt_one_sub_taylor_bound {δ : ℝ} (hδ1 : δ ≤ 1) :
    0 ≤ (1 - δ / 2) - Real.sqrt (1 - δ) ∧
      (1 - δ / 2) - Real.sqrt (1 - δ) ≤ δ ^ 2 / 2 := by
  have h1 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have hhalf : 1 / 2 ≤ 1 - δ / 2 := by linarith
  have hsq : Real.sqrt (1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt h1
  have hdiff : (1 - δ / 2) ^ 2 - Real.sqrt (1 - δ) ^ 2 = δ ^ 2 / 4 := by
    rw [hsq]; ring
  have hfac : ((1 - δ / 2) - Real.sqrt (1 - δ)) * ((1 - δ / 2) + Real.sqrt (1 - δ)) =
      δ ^ 2 / 4 := by
    linarith [show ((1 - δ / 2) - Real.sqrt (1 - δ)) * ((1 - δ / 2) + Real.sqrt (1 - δ)) =
      (1 - δ / 2) ^ 2 - Real.sqrt (1 - δ) ^ 2 by ring]
  have hsum_ge : 1 / 2 ≤ (1 - δ / 2) + Real.sqrt (1 - δ) := by
    linarith [Real.sqrt_nonneg (1 - δ)]
  have hnn : 0 ≤ (1 - δ / 2) - Real.sqrt (1 - δ) := by
    nlinarith [sq_nonneg δ]
  have hle : (1 - δ / 2) - Real.sqrt (1 - δ) ≤ δ ^ 2 / 2 := by
    have h2 : ((1 - δ / 2) - Real.sqrt (1 - δ)) * (1 / 2) ≤ δ ^ 2 / 4 :=
      (mul_le_mul_of_nonneg_left hsum_ge hnn).trans hfac.le
    linarith
  exact ⟨hnn, hle⟩

/-- **Proposition 3(a) (slow eigenvalue error bound)**: for `k₁, k₂, e₀ > 0` and `km₁ ≥ 0`, with
`δ = 4 K e₀ / (K_M + e₀)²`, we have `λ₁ ≤ λ_red < 0`,
`|λ₁ - λ_red| ≤ |λ_red| * δ`, and `|(λ₁ - λ_red) / λ_red| ≤ δ`. -/
theorem prop3a_slowEigval_approx {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    let δ := linDelta k₁ km₁ k₂ e₀
    let lam1 := linEigvalSlow k₁ km₁ k₂ e₀
    let lamRed := linSlowEigvalApprox k₁ km₁ k₂ e₀
    lam1 ≤ lamRed ∧ lamRed < 0 ∧
      |lam1 - lamRed| ≤ |lamRed| * δ ∧ |(lam1 - lamRed) / lamRed| ≤ δ := by
  intro δ lam1 lamRed
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos_of_nonneg hk₁ hkm₁ hk₂
  have hsum : 0 < michaelisConst k₁ km₁ k₂ + e₀ := add_pos hKM he₀
  have hδ_pos : 0 < δ := linDelta_pos hk₁ hkm₁ hk₂ he₀
  have hδ_le : δ ≤ 1 := linDelta_le_one hk₁ hkm₁ he₀.le hsum.ne'
  obtain ⟨htay_nn, htay_le⟩ := sqrt_one_sub_taylor_bound hδ_le
  have hred_neg : lamRed < 0 := by
    dsimp only [lamRed, linSlowEigvalApprox]
    exact neg_neg_iff_pos.mpr (div_pos (mul_pos hk₂ he₀) hsum)
  have hred_eq : lamRed = k₁ / 2 * (michaelisConst k₁ km₁ k₂ + e₀) * (-(δ / 2)) := by
    rw [show lamRed = linSlowEigvalApprox k₁ km₁ k₂ e₀ from rfl,
      linSlowEigvalApprox_eq_vanSlykeCullen hk₁.ne']
    dsimp only [δ, linDelta]
    field_simp [hsum.ne']; ring
  have hdiff_eq : lam1 - lamRed =
      -(k₁ / 2 * (michaelisConst k₁ km₁ k₂ + e₀) * ((1 - δ / 2) - Real.sqrt (1 - δ))) := by
    dsimp only [lam1, linEigvalSlow]
    rw [hred_eq]
    ring
  have hfac_pos : 0 < k₁ / 2 * (michaelisConst k₁ km₁ k₂ + e₀) := mul_pos (half_pos hk₁) hsum
  have hle : lam1 ≤ lamRed := by linarith [mul_nonneg hfac_pos.le htay_nn]
  have h_abs_red : |lamRed| = k₁ / 2 * (michaelisConst k₁ km₁ k₂ + e₀) * (δ / 2) := by
    rw [abs_of_neg hred_neg, hred_eq]; ring
  have h_err : |lam1 - lamRed| ≤ |lamRed| * δ := by
    rw [abs_of_nonpos (sub_nonpos.mpr hle), hdiff_eq, neg_neg, h_abs_red]
    calc k₁ / 2 * (michaelisConst k₁ km₁ k₂ + e₀) * ((1 - δ / 2) - Real.sqrt (1 - δ))
      _ ≤ k₁ / 2 * (michaelisConst k₁ km₁ k₂ + e₀) * (δ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left htay_le hfac_pos.le
      _ = k₁ / 2 * (michaelisConst k₁ km₁ k₂ + e₀) * (δ / 2) * δ := by ring
  have h_rel : |(lam1 - lamRed) / lamRed| ≤ δ := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hred_neg.ne), mul_comm]
    exact h_err
  exact ⟨hle, hred_neg, h_err, h_rel⟩

/-- **Proposition 3(a) (uniform-in-time reduced 1D equation bound)**: for any vector `v` in the
slow eigenspace of `mmLinMatrix`, the full linear solution `y(t) = exp(λ₁ t) • v` and the reduced
1D solution `y_red(t) = exp(-(k₂ e₀ / (K_M + e₀)) t) • v` satisfy `‖y(t) - y_red(t)‖ ≤ δ * ‖v‖`
uniformly for all `t ≥ 0`. -/
theorem prop3a_reduced_ode_uniform_bound {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    {v : Fin 2 → ℝ} (hv : mmLinMatrix k₁ km₁ k₂ e₀ *ᵥ v = linEigvalSlow k₁ km₁ k₂ e₀ • v) :
    let δ := linDelta k₁ km₁ k₂ e₀
    let y : ℝ → (Fin 2 → ℝ) := fun t ↦ Real.exp (linEigvalSlow k₁ km₁ k₂ e₀ * t) • v
    let yRed : ℝ → (Fin 2 → ℝ) := fun t ↦ Real.exp (linSlowEigvalApprox k₁ km₁ k₂ e₀ * t) • v
    (∀ t : ℝ, HasDerivAt y (mmLinMatrix k₁ km₁ k₂ e₀ *ᵥ y t) t) ∧
      (∀ t : ℝ, HasDerivAt yRed (linSlowEigvalApprox k₁ km₁ k₂ e₀ • yRed t) t) ∧
      ∀ t ≥ (0 : ℝ), ‖y t - yRed t‖ ≤ δ * ‖v‖ := by
  intro δ y yRed
  obtain ⟨hle, hred_neg, h_err, _⟩ := prop3a_slowEigval_approx hk₁ hkm₁ hk₂ he₀
  let l1 := linEigvalSlow k₁ km₁ k₂ e₀
  let lr := linSlowEigvalApprox k₁ km₁ k₂ e₀
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (mmLinMatrix k₁ km₁ k₂ e₀ *ᵥ y t) t := fun t ↦ by
    have hs : HasDerivAt (fun s : ℝ ↦ Real.exp (l1 * s)) (l1 * Real.exp (l1 * t)) t := by
      have h := ((hasDerivAt_id' t).const_mul l1).exp
      simpa only [id_eq] using h.congr_deriv (by ring)
    refine (hs.smul_const v).congr_deriv ?_
    change (l1 * Real.exp (l1 * t)) • v = mmLinMatrix k₁ km₁ k₂ e₀ *ᵥ (Real.exp (l1 * t) • v)
    rw [Matrix.mulVec_smul, hv, ← smul_assoc, smul_eq_mul, mul_comm]
  have hyRed_deriv : ∀ t : ℝ, HasDerivAt yRed (lr • yRed t) t := fun t ↦ by
    have hs : HasDerivAt (fun s : ℝ ↦ Real.exp (lr * s)) (lr * Real.exp (lr * t)) t := by
      have h := ((hasDerivAt_id' t).const_mul lr).exp
      simpa only [id_eq] using h.congr_deriv (by ring)
    refine (hs.smul_const v).congr_deriv ?_
    change (lr * Real.exp (lr * t)) • v = lr • (Real.exp (lr * t) • v)
    rw [smul_smul]
  refine ⟨hy_deriv, hyRed_deriv, fun t ht ↦ ?_⟩
  have hnorm_eq : ‖y t - yRed t‖ = |Real.exp (l1 * t) - Real.exp (lr * t)| * ‖v‖ := by
    rw [show y t - yRed t = (Real.exp (l1 * t) - Real.exp (lr * t)) • v by
      dsimp only [y, yRed]; rw [sub_smul], norm_smul, Real.norm_eq_abs]
  rw [hnorm_eq]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
  rcases hle.eq_or_lt with heq | hlt
  · simp only [l1, lr, heq, sub_self, abs_zero]; exact linDelta_nonneg hk₁ hk₂.le he₀.le
  · let g : ℝ → ℝ := fun s ↦ Real.exp (s * t)
    let g' : ℝ → ℝ := fun s ↦ t * Real.exp (s * t)
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
      have h := ((hasDerivAt_id' s).mul_const t).exp
      simpa only [id_eq] using h.congr_deriv (by dsimp only [g']; ring)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt) fun s _ ↦ hg_deriv s
    have hξ_neg : ξ < 0 := hξ_mem.2.trans hred_neg
    have hξ_le : ξ ≤ lr := hξ_mem.2.le
    have hexp_le : Real.exp (ξ * t) ≤ Real.exp (lr * t) := by
      rw [Real.exp_le_exp]; exact mul_le_mul_of_nonneg_right hξ_le ht
    have h_mvt : Real.exp (lr * t) - Real.exp (l1 * t) = (lr - l1) * (t * Real.exp (ξ * t)) := by
      have hsub : lr - l1 ≠ 0 := sub_ne_zero.mpr hlt.ne'
      dsimp only [g, g'] at hξ_eq
      field_simp [hsub] at hξ_eq ⊢
      linarith
    have hr_pos : 0 < -lr := neg_pos.mpr hred_neg
    have ht_bd : t * Real.exp (lr * t) ≤ 1 / (-lr) := by
      have hu : 0 ≤ (-lr) * t := mul_nonneg hr_pos.le ht
      have hexp : (-lr) * t ≤ Real.exp ((-lr) * t) := by linarith [Real.add_one_le_exp ((-lr) * t)]
      have hpos : 0 < Real.exp ((-lr) * t) := Real.exp_pos _
      have h1 : (-lr) * t * Real.exp (lr * t) ≤ 1 := by
        calc (-lr) * t * Real.exp (lr * t)
          _ = (-lr) * t * (Real.exp ((-lr) * t))⁻¹ := by
              rw [← Real.exp_neg]; ring_nf
          _ ≤ Real.exp ((-lr) * t) * (Real.exp ((-lr) * t))⁻¹ :=
              mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr hpos.le)
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      have hlr_ne : lr ≠ 0 := hred_neg.ne
      calc t * Real.exp (lr * t) = ((-lr) * t * Real.exp (lr * t)) / (-lr) := by
            field_simp [hr_pos.ne', hlr_ne]
        _ ≤ 1 / (-lr) := div_le_div_of_nonneg_right h1 hr_pos.le
    have hdiff_abs :
        |Real.exp (l1 * t) - Real.exp (lr * t)| = Real.exp (lr * t) - Real.exp (l1 * t) := by
      rw [abs_sub_comm, abs_of_nonneg]
      rw [sub_nonneg, Real.exp_le_exp]; exact mul_le_mul_of_nonneg_right hle ht
    rw [hdiff_abs, h_mvt]
    calc (lr - l1) * (t * Real.exp (ξ * t))
      _ ≤ (lr - l1) * (t * Real.exp (lr * t)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_le ht) (sub_nonneg.mpr hle)
      _ ≤ (lr - l1) * (1 / (-lr)) :=
          mul_le_mul_of_nonneg_left ht_bd (sub_nonneg.mpr hle)
      _ = |l1 - lr| / |lr| := by
          rw [abs_of_neg hred_neg, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      _ ≤ δ := by
          rw [div_le_iff₀ (abs_pos.mpr hred_neg.ne), mul_comm]
          exact h_err

/-- **Proposition 3(b) (exact slow eigenvector)**: `linSlowEigvecExact` is an eigenvector of
`mmLinMatrix` for `linEigvalSlow`. -/
theorem prop3b_slowEigvecExact_is_eigvec {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (he₀ : 0 ≤ e₀)
    (hsum : 0 < michaelisConst k₁ km₁ k₂ + e₀) :
    mmLinMatrix k₁ km₁ k₂ e₀ *ᵥ linSlowEigvecExact k₁ km₁ k₂ e₀ =
      linEigvalSlow k₁ km₁ k₂ e₀ • linSlowEigvecExact k₁ km₁ k₂ e₀ := by
  have hdisc_nn := linDisc_factor_nonneg hk₁ hkm₁ he₀ (k₂ := k₂)
  have hsq : Real.sqrt ((michaelisConst k₁ km₁ k₂ + e₀) ^ 2 -
      4 * vanSlykeCullenConst k₁ k₂ * e₀) ^ 2 =
      (michaelisConst k₁ km₁ k₂ + e₀) ^ 2 - 4 * vanSlykeCullenConst k₁ k₂ * e₀ :=
    Real.sq_sqrt hdisc_nn
  let d := Real.sqrt ((michaelisConst k₁ km₁ k₂ + e₀) ^ 2 - 4 * vanSlykeCullenConst k₁ k₂ * e₀)
  have h_one_sub :
      1 - linDelta k₁ km₁ k₂ e₀ =
        ((michaelisConst k₁ km₁ k₂ + e₀) ^ 2 - 4 * vanSlykeCullenConst k₁ k₂ * e₀) /
          (michaelisConst k₁ km₁ k₂ + e₀) ^ 2 := by
    dsimp only [linDelta]; field_simp [hsum.ne']
  have hsqrt_rel : (michaelisConst k₁ km₁ k₂ + e₀) * Real.sqrt (1 - linDelta k₁ km₁ k₂ e₀) = d := by
    dsimp only [d]
    rw [h_one_sub, Real.sqrt_div hdisc_nn, Real.sqrt_sq hsum.le]
    field_simp [hsum.ne']
  have hl1 : linEigvalSlow k₁ km₁ k₂ e₀ = k₁ / 2 * (-(michaelisConst k₁ km₁ k₂ + e₀) + d) := by
    dsimp only [linEigvalSlow]
    calc k₁ / 2 * (michaelisConst k₁ km₁ k₂ + e₀) * (-1 + Real.sqrt (1 - linDelta k₁ km₁ k₂ e₀))
      _ = k₁ / 2 * (-(michaelisConst k₁ km₁ k₂ + e₀) +
            (michaelisConst k₁ km₁ k₂ + e₀) * Real.sqrt (1 - linDelta k₁ km₁ k₂ e₀)) := by ring
      _ = k₁ / 2 * (-(michaelisConst k₁ km₁ k₂ + e₀) + d) := by rw [hsqrt_rel]
  have hkm₁_eq : km₁ = k₁ * (michaelisConst k₁ km₁ k₂ - vanSlykeCullenConst k₁ k₂) := by
    rw [michaelisConst_def, vanSlykeCullenConst_def]; field_simp [hk₁.ne']; ring
  have hkm_eq : km₁ + k₂ = k₁ * michaelisConst k₁ km₁ k₂ := by
    rw [michaelisConst_def]; field_simp [hk₁.ne']
  ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      mmLinMatrix_apply_zero_zero, mmLinMatrix_apply_zero_one, linSlowEigvecExact,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, hl1]
    generalize hKM : michaelisConst k₁ km₁ k₂ = KM
    generalize hK : vanSlykeCullenConst k₁ k₂ = K
    have hd_val : d = Real.sqrt ((KM + e₀) ^ 2 - 4 * K * e₀) := by
      dsimp only [d]; rw [← hKM, ← hK]
    rw [hd_val]
    have hkm₁' : km₁ = k₁ * (KM - K) := by rw [← hKM, ← hK]; exact hkm₁_eq
    have hsq' : Real.sqrt ((KM + e₀) ^ 2 - 4 * K * e₀) ^ 2 = (KM + e₀) ^ 2 - 4 * K * e₀ := by
      rw [← hKM, ← hK]; exact hsq
    generalize Real.sqrt ((KM + e₀) ^ 2 - 4 * K * e₀) = d₀ at hsq' ⊢
    change -k₁ * e₀ * (KM - e₀ + d₀) + km₁ * (2 * e₀) =
      k₁ / 2 * (-(KM + e₀) + d₀) * (KM - e₀ + d₀)
    rw [hkm₁']
    linear_combination -(k₁ / 2) * hsq'
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      mmLinMatrix_apply_one_zero, mmLinMatrix_apply_one_one, linSlowEigvecExact,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, hl1]
    rw [hkm_eq]
    ring

/-- **Proposition 3(b) (slow eigenspace approximation error)**: for `k₁, k₂, e₀ > 0` and `km₁ ≥ 0`,
`v₁^*` satisfies `‖v₁^* - 2 • \widehat v₁‖ ≤ (K_M + e₀) * δ² / 2`. -/
theorem prop3b_slowEigvec_approx {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    let δ := linDelta k₁ km₁ k₂ e₀
    ‖linSlowEigvecExact k₁ km₁ k₂ e₀ - (2 : ℝ) • linSlowEigvecApprox k₁ km₁ k₂ e₀‖ ≤
      (michaelisConst k₁ km₁ k₂ + e₀) * δ ^ 2 / 2 := by
  intro δ
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos_of_nonneg hk₁ hkm₁ hk₂
  have hsum : 0 < michaelisConst k₁ km₁ k₂ + e₀ := add_pos hKM he₀
  have hδ_pos : 0 < δ := linDelta_pos hk₁ hkm₁ hk₂ he₀
  have hδ_le : δ ≤ 1 := linDelta_le_one hk₁ hkm₁ he₀.le hsum.ne'
  obtain ⟨htay_nn, htay_le⟩ := sqrt_one_sub_taylor_bound hδ_le
  have hdisc_nn := linDisc_factor_nonneg hk₁ hkm₁ he₀.le (k₂ := k₂)
  have h_one_sub :
      1 - δ = ((michaelisConst k₁ km₁ k₂ + e₀) ^ 2 - 4 * vanSlykeCullenConst k₁ k₂ * e₀) /
          (michaelisConst k₁ km₁ k₂ + e₀) ^ 2 := by
    dsimp only [δ, linDelta]; field_simp [hsum.ne']
  have hsqrt_rel :
      Real.sqrt ((michaelisConst k₁ km₁ k₂ + e₀) ^ 2 - 4 * vanSlykeCullenConst k₁ k₂ * e₀) =
        (michaelisConst k₁ km₁ k₂ + e₀) * Real.sqrt (1 - δ) := by
    rw [h_one_sub, Real.sqrt_div hdisc_nn, Real.sqrt_sq hsum.le]
    field_simp [hsum.ne']
  have hcoord0 :
      (linSlowEigvecExact k₁ km₁ k₂ e₀ - (2 : ℝ) • linSlowEigvecApprox k₁ km₁ k₂ e₀) 0 =
        -((michaelisConst k₁ km₁ k₂ + e₀) * ((1 - δ / 2) - Real.sqrt (1 - δ))) := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, linSlowEigvecExact, linSlowEigvecApprox,
      Matrix.cons_val_zero, hsqrt_rel]
    dsimp only [δ, linDelta]
    field_simp [hsum.ne']; ring
  have hcoord1 :
      (linSlowEigvecExact k₁ km₁ k₂ e₀ - (2 : ℝ) • linSlowEigvecApprox k₁ km₁ k₂ e₀) 1 = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, linSlowEigvecExact, linSlowEigvecApprox,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [hcoord0, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hsum.le htay_nn)]
    calc (michaelisConst k₁ km₁ k₂ + e₀) * ((1 - δ / 2) - Real.sqrt (1 - δ))
      _ ≤ (michaelisConst k₁ km₁ k₂ + e₀) * (δ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left htay_le hsum.le
      _ = (michaelisConst k₁ km₁ k₂ + e₀) * δ ^ 2 / 2 := by ring
  · rw [hcoord1, norm_zero]; positivity

/-- Oblique Goeke--Walcher projection onto `ker A₀ = span {![K_S, e₀]}` along
`im A₀ = span {![1, -1]}` in the partial-equilibrium regime (`k₂ → 0`). -/
def gwPartialEqProj (KS e₀ : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ((x 0 + x 1) / (KS + e₀)) • ![KS, e₀]
  map_add' x y := by
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    · simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul]
      ring
  map_smul' a x := by
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    · simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        RingHom.id_apply]
      ring

/-- Oblique Goeke--Walcher projection onto `ker A₀ = span {![1, 0]}` along
`im A₀ = span {![K_S, -K_M]}` in the quasi-steady-state regime (`e₀ → 0`). -/
def gwQSSProj (KS KM : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![x 0 + (KS / KM) * x 1, 0]
  map_add' x y := by
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Matrix.cons_val_zero]; ring
    · simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero, add_zero]
  map_smul' a x := by
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul,
        mul_zero, RingHom.id_apply]

/-- **Remark 6 (partial-equilibrium Goeke--Walcher reduction, `k₂ → 0`)**:
with `A₀ = mmLinMatrix k₁ km₁ 0 e₀` and perturbation `A₁ = !![0, 0; 0, -k₂]`:
`gwPartialEqProj K_S e₀` is an oblique projection onto `ker A₀` along `im A₀`, its reduced
vector field on `ker A₀` is `-(k₂ e₀ / (K_S + e₀)) • v`, and `(linSlowEigvalApprox / k₂)` and
`linSlowEigvecApprox` converge to `-e₀ / (K_S + e₀)` and `![K_S, e₀]` as `k₂ → 0`. -/
theorem remark6_goekeWalcher_partialEq {k₁ km₁ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 < e₀) :
    let KS := dissociationConst k₁ km₁
    let A₀ := mmLinMatrix k₁ km₁ 0 e₀
    let P := gwPartialEqProj KS e₀
    (∀ x : Fin 2 → ℝ, P (P x) = P x) ∧
      (∀ x : Fin 2 → ℝ, A₀ *ᵥ (P x) = 0) ∧
      (∀ x : Fin 2 → ℝ, ∃ c : ℝ, x - P x = A₀ *ᵥ ![c, 0]) ∧
      (∀ (k₂ : ℝ) (v : Fin 2 → ℝ), A₀ *ᵥ v = 0 →
        P (Matrix.of (fun i j : Fin 2 ↦ match i, j with | 1, 1 => -k₂ | _, _ => 0) *ᵥ v) =
          -(k₂ * e₀ / (KS + e₀)) • v) ∧
      Tendsto (fun k₂ : ℝ ↦ linSlowEigvalApprox k₁ km₁ k₂ e₀ / k₂) (𝓝[>] 0)
        (𝓝 (-(e₀ / (KS + e₀)))) ∧
      Tendsto (fun k₂ : ℝ ↦ linSlowEigvecApprox k₁ km₁ k₂ e₀) (𝓝 0) (𝓝 ![KS, e₀]) := by
  intro KS A₀ P
  have hKS_pos : 0 < KS := dissociationConst_pos hk₁ hkm₁
  have hsum_ne : KS + e₀ ≠ 0 := (add_pos hKS_pos he₀).ne'
  have hkm₁_eq : km₁ = k₁ * KS := by
    dsimp only [KS]; rw [dissociationConst_def]; field_simp [hk₁.ne']
  have hP_proj : ∀ x : Fin 2 → ℝ, P (P x) = P x := fun x ↦ by
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [P, gwPartialEqProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      field_simp [hsum_ne]
    · simp only [P, gwPartialEqProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      field_simp [hsum_ne]
  have hP_ker : ∀ x : Fin 2 → ℝ, A₀ *ᵥ (P x) = 0 := fun x ↦ by
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [A₀, P, gwPartialEqProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Fin.isValue, mmLinMatrix_apply_zero_zero,
        mmLinMatrix_apply_zero_one, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply, smul_eq_mul]
      rw [hkm₁_eq]; ring
    · simp only [A₀, P, gwPartialEqProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Fin.isValue, mmLinMatrix_apply_one_zero,
        mmLinMatrix_apply_one_one, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply, smul_eq_mul, add_zero]
      rw [hkm₁_eq]; ring
  have hP_im : ∀ x : Fin 2 → ℝ, ∃ c : ℝ, x - P x = A₀ *ᵥ ![c, 0] := fun x ↦ by
    refine ⟨-(x 0 - (x 0 + x 1) / (KS + e₀) * KS) / (k₁ * e₀), ?_⟩
    have hke_ne : k₁ * e₀ ≠ 0 := (mul_pos hk₁ he₀).ne'
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [P, A₀, gwPartialEqProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
        Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        mmLinMatrix_apply_zero_zero, mmLinMatrix_apply_zero_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, mul_zero, add_zero]
      field_simp [hke_ne]
    · simp only [P, A₀, gwPartialEqProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
        Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        mmLinMatrix_apply_one_zero, mmLinMatrix_apply_one_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, mul_zero, add_zero]
      field_simp [hke_ne, hsum_ne]; ring
  have h_red : ∀ (k₂ : ℝ) (v : Fin 2 → ℝ), A₀ *ᵥ v = 0 →
      P (Matrix.of (fun i j : Fin 2 ↦ match i, j with | 1, 1 => -k₂ | _, _ => 0) *ᵥ v) =
        -(k₂ * e₀ / (KS + e₀)) • v := fun k₂ v hv ↦ by
    have hv0 : -k₁ * e₀ * v 0 + km₁ * v 1 = 0 := by
      have h := congrFun hv 0
      simpa only [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        mmLinMatrix_apply_zero_zero, mmLinMatrix_apply_zero_one, Pi.zero_apply] using h
    have hv_rel : KS * v 1 = e₀ * v 0 := by
      rw [hkm₁_eq] at hv0
      have hke : k₁ * (KS * v 1 - e₀ * v 0) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hke).resolve_left hk₁.ne')
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [P, gwPartialEqProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, zero_mul, add_zero, zero_add,
        Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
      field_simp [hsum_ne]
      linear_combination -k₂ * hv_rel
    · simp only [P, gwPartialEqProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, zero_mul, add_zero, zero_add,
        Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
      ring
  have ht_lam : Tendsto (fun k₂ : ℝ ↦ linSlowEigvalApprox k₁ km₁ k₂ e₀ / k₂) (𝓝[>] 0)
      (𝓝 (-(e₀ / (KS + e₀)))) := by
    have h_ev : (fun k₂ : ℝ ↦ linSlowEigvalApprox k₁ km₁ k₂ e₀ / k₂) =ᶠ[𝓝[>] 0]
        fun k₂ : ℝ ↦ -(e₀ / (michaelisConst k₁ km₁ k₂ + e₀)) := by
      filter_upwards [self_mem_nhdsWithin] with k₂ (hk₂ : 0 < k₂)
      dsimp only [linSlowEigvalApprox]
      field_simp [hk₂.ne']
    have hcont : ContinuousAt (fun k₂ : ℝ ↦ -(e₀ / (michaelisConst k₁ km₁ k₂ + e₀))) 0 := by
      refine (continuousAt_const.div ?_ ?_).neg
      · rw [funext fun k₂ ↦ michaelisConst_def k₁ km₁ k₂]; fun_prop
      · rw [michaelisConst_def, add_zero, ← dissociationConst_def]
        exact hsum_ne
    have hlim : -(e₀ / (michaelisConst k₁ km₁ 0 + e₀)) = -(e₀ / (KS + e₀)) := by
      change -(e₀ / (michaelisConst k₁ km₁ 0 + e₀)) = -(e₀ / (dissociationConst k₁ km₁ + e₀))
      rw [dissociationConst_def, michaelisConst_def, add_zero]
    rw [← hlim]
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' (EventuallyEq.symm h_ev)
  have ht_vec : Tendsto (fun k₂ : ℝ ↦ linSlowEigvecApprox k₁ km₁ k₂ e₀) (𝓝 0)
      (𝓝 ![KS, e₀]) := by
    refine tendsto_pi_nhds.mpr ?_
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun k₂ : ℝ ↦ michaelisConst k₁ km₁ k₂ -
          vanSlykeCullenConst k₁ k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀)) 0 := by
        refine ContinuousAt.sub ?_ (ContinuousAt.div ?_ ?_ ?_)
        · rw [funext fun k₂ ↦ michaelisConst_def k₁ km₁ k₂]; fun_prop
        · rw [funext fun k₂ ↦ vanSlykeCullenConst_def k₁ k₂]; fun_prop
        · rw [funext fun k₂ ↦ michaelisConst_def k₁ km₁ k₂]; fun_prop
        · rw [michaelisConst_def, add_zero, ← dissociationConst_def]
          exact hsum_ne
      have hval : michaelisConst k₁ km₁ 0 -
          vanSlykeCullenConst k₁ 0 * e₀ / (michaelisConst k₁ km₁ 0 + e₀) = KS := by
        change michaelisConst k₁ km₁ 0 -
            vanSlykeCullenConst k₁ 0 * e₀ / (michaelisConst k₁ km₁ 0 + e₀) =
          dissociationConst k₁ km₁
        rw [michaelisConst_def, vanSlykeCullenConst_def, dissociationConst_def,
          add_zero, zero_div, zero_mul, zero_div, sub_zero]
      change Tendsto (fun k₂ : ℝ ↦ michaelisConst k₁ km₁ k₂ -
        vanSlykeCullenConst k₁ k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀)) (𝓝 0) (𝓝 KS)
      rw [← hval]
      exact hcont.tendsto
    · simpa only [linSlowEigvecApprox, Matrix.cons_val_one, Matrix.cons_val_zero] using
        (tendsto_const_nhds (x := e₀))
  exact ⟨hP_proj, hP_ker, hP_im, h_red, ht_lam, ht_vec⟩

/-- **Remark 6 (quasi-steady-state Goeke--Walcher reduction, `e₀ → 0`)**:
with `A₀ = mmLinMatrix k₁ km₁ k₂ 0` and enzyme perturbation `A₁ = !![-k₁, 0; k₁, 0]`:
`gwQSSProj K_S K_M` is an oblique projection onto `ker A₀` along `im A₀`, its reduced vector
field on `ker A₀` is `-(k₂ / K_M) • v`, and `(linSlowEigvalApprox / e₀)` and
`linSlowEigvecApprox` converge to `-k₂ / K_M` and `![K_M, 0]` as `e₀ → 0`. -/
theorem remark6_goekeWalcher_qss {k₁ km₁ k₂ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) :
    let KS := dissociationConst k₁ km₁
    let KM := michaelisConst k₁ km₁ k₂
    let A₀ := mmLinMatrix k₁ km₁ k₂ 0
    let P := gwQSSProj KS KM
    (∀ x : Fin 2 → ℝ, P (P x) = P x) ∧
      (∀ x : Fin 2 → ℝ, A₀ *ᵥ (P x) = 0) ∧
      (∀ x : Fin 2 → ℝ, ∃ c : ℝ, x - P x = A₀ *ᵥ ![0, c]) ∧
      (∀ v : Fin 2 → ℝ, A₀ *ᵥ v = 0 →
        P (Matrix.of (fun i j : Fin 2 ↦
          match i, j with | 0, 0 => -k₁ | 1, 0 => k₁ | _, _ => 0) *ᵥ v) = -(k₂ / KM) • v) ∧
      Tendsto (fun e₀ : ℝ ↦ linSlowEigvalApprox k₁ km₁ k₂ e₀ / e₀) (𝓝[>] 0)
        (𝓝 (-(k₂ / KM))) ∧
      Tendsto (fun e₀ : ℝ ↦ linSlowEigvecApprox k₁ km₁ k₂ e₀) (𝓝 0) (𝓝 ![KM, 0]) := by
  intro KS KM A₀ P
  have hKM_pos : 0 < KM := michaelisConst_pos_of_nonneg hk₁ hkm₁ hk₂
  have hKM_ne : KM ≠ 0 := hKM_pos.ne'
  have hK_eq : KM - KS = vanSlykeCullenConst k₁ k₂ := (vanSlykeCullenConst_eq_sub k₁ km₁ k₂).symm
  have hP_proj : ∀ x : Fin 2 → ℝ, P (P x) = P x := fun x ↦ by
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    · simp only [P, gwQSSProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, add_zero]
  have hP_ker : ∀ x : Fin 2 → ℝ, A₀ *ᵥ (P x) = 0 := fun x ↦ by
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [A₀, P, gwQSSProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.isValue, mmLinMatrix_apply_zero_zero, mmLinMatrix_apply_zero_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, mul_zero, zero_mul, add_zero]
    · simp only [A₀, P, gwQSSProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.isValue, mmLinMatrix_apply_one_zero, mmLinMatrix_apply_one_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, mul_zero, zero_mul, add_zero]
  have hP_im : ∀ x : Fin 2 → ℝ, ∃ c : ℝ, x - P x = A₀ *ᵥ ![0, c] := fun x ↦ by
    refine ⟨-(x 1) / (km₁ + k₂), ?_⟩
    have hkm_ne : km₁ + k₂ ≠ 0 := (add_pos_of_nonneg_of_pos hkm₁ hk₂).ne'
    have hKS_div : KS / KM = km₁ / (km₁ + k₂) := by
      dsimp only [KS, KM]
      rw [dissociationConst_def, michaelisConst_def]
      field_simp [hk₁.ne']
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [P, A₀, gwQSSProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Fin.isValue, mmLinMatrix_apply_zero_zero,
        mmLinMatrix_apply_zero_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
      rw [hKS_div]; field_simp [hkm_ne]; ring
    · simp only [P, A₀, gwQSSProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Fin.isValue, mmLinMatrix_apply_one_zero,
        mmLinMatrix_apply_one_one, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, zero_add,
        sub_zero]
      field_simp [hkm_ne]
  have h_red : ∀ v : Fin 2 → ℝ, A₀ *ᵥ v = 0 →
      P (Matrix.of (fun i j : Fin 2 ↦
        match i, j with | 0, 0 => -k₁ | 1, 0 => k₁ | _, _ => 0) *ᵥ v) = -(k₂ / KM) • v := by
    intro v hv
    have hv1 : v 1 = 0 := by
      have h := congrFun hv 1
      simp only [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        mmLinMatrix_apply_one_zero, mmLinMatrix_apply_one_one, Pi.zero_apply, mul_zero,
        zero_mul, zero_add] at h
      have hkm_ne : km₁ + k₂ ≠ 0 := (add_pos_of_nonneg_of_pos hkm₁ hk₂).ne'
      exact (mul_eq_zero.mp (neg_eq_zero.mp (by linarith))).resolve_left hkm_ne
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [P, gwQSSProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Pi.smul_apply,
        Matrix.cons_val_zero, smul_eq_mul]
      have hk_id : k₁ * (1 - KS / KM) = k₂ / KM := by
        dsimp only [KS, KM]
        rw [dissociationConst_def, michaelisConst_def]
        field_simp [hk₁.ne', hKM_ne]; ring
      calc (-k₁ * v 0 + 0 * v 1 + KS / KM * (k₁ * v 0 + 0 * v 1))
        _ = -(k₁ * (1 - KS / KM)) * v 0 := by ring
        _ = -(k₂ / KM) * v 0 := by rw [hk_id]
    · simp only [P, gwQSSProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, hv1, mul_zero]
  have ht_lam : Tendsto (fun e₀ : ℝ ↦ linSlowEigvalApprox k₁ km₁ k₂ e₀ / e₀) (𝓝[>] 0)
      (𝓝 (-(k₂ / KM))) := by
    have h_ev : (fun e₀ : ℝ ↦ linSlowEigvalApprox k₁ km₁ k₂ e₀ / e₀) =ᶠ[𝓝[>] 0]
        fun e₀ : ℝ ↦ -(k₂ / (KM + e₀)) := by
      filter_upwards [self_mem_nhdsWithin] with e₀ (he₀ : 0 < e₀)
      dsimp only [linSlowEigvalApprox, KM]
      field_simp [he₀.ne']
    have hcont : ContinuousAt (fun e₀ : ℝ ↦ -(k₂ / (KM + e₀))) 0 := by
      refine (continuousAt_const.div (continuousAt_const.add continuousAt_id) ?_).neg
      change KM + (0 : ℝ) ≠ 0; rw [add_zero]; exact hKM_ne
    have hlim : -(k₂ / (KM + (0 : ℝ))) = -(k₂ / KM) := by rw [add_zero]
    rw [← hlim]
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' (EventuallyEq.symm h_ev)
  have ht_vec : Tendsto (fun e₀ : ℝ ↦ linSlowEigvecApprox k₁ km₁ k₂ e₀) (𝓝 0) (𝓝 ![KM, 0]) := by
    refine tendsto_pi_nhds.mpr ?_
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun e₀ : ℝ ↦
          KM - vanSlykeCullenConst k₁ k₂ * e₀ / (KM + e₀)) 0 := by
        refine continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).div
          (continuousAt_const.add continuousAt_id) ?_)
        change KM + (0 : ℝ) ≠ 0; rw [add_zero]; exact hKM_ne
      simpa only [linSlowEigvecApprox, Matrix.cons_val_zero, mul_zero, zero_div, sub_zero] using
        hcont.tendsto
    · change Tendsto (fun e₀ : ℝ ↦ e₀) (𝓝 0) (𝓝 0)
      exact continuousAt_id.tendsto
  exact ⟨hP_proj, hP_ker, hP_im, h_red, ht_lam, ht_vec⟩

end Proposition3AndRemark6

end Papers.arxiv_2403_05507

end
