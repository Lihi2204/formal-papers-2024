module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushun Zhang, Dmitry Rybin, Zhi-Quan Luo,
   "Finite Horizon Optimization: Framework and Applications", arXiv:2412.21068,
   https://arxiv.org/abs/2412.21068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ChebyshevSmoother
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Approximation.WeightedChebyshev.Alternation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Spectral Eigenvalues and Chebyshev Minimax Polynomial Optimality

Formalization of the spectral eigenvalue functions (`eigPlus`, `eigMinus`, `gammaConst`),
Chebyshev equioscillation (`prop_chebyshev_equi`), minimax polynomial optimality over
unit-normalized degree-`t` residual polynomials and real stepsize factorizations
(`prop_chebyshev_minimax`), de la Vallée-Poussin lower bounds on positive alternating node sets
(`le_sup_of_alternating_nodes`), and exact hyperbolic/radical formulas and rate bounds for
`T_t((κ + 1) / (κ - 1))`.

## Main declarations

- `Papers.«arxiv-2412.21068».eigPlus`, `Papers.«arxiv-2412.21068».eigMinus`,
  `Papers.«arxiv-2412.21068».gammaConst`, and their ordering, Vieta, quotient, and monotonicity
  lemmas (`eigMinus_pos`, `eigMinus_lt_eigPlus`, `eigPlus_add_eigMinus`, `eigPlus_mul_eigMinus`,
  `eigPlus_sub_eigMinus`, `eigMinus_eq_div`, `four_mul_eigPlus_mul_eigMinus_div_sq`,
  `strictMonoOn_eigPlus`, `strictAntiOn_eigMinus`, `eig_spectral_bounds`).
- `Papers.«arxiv-2412.21068».chebExtremum`, `Papers.«arxiv-2412.21068».chebExtremumCos`,
  `Papers.«arxiv-2412.21068».shiftedChebExtremum`,
  `Papers.«arxiv-2412.21068».prop_chebyshev_equi`,
  `Papers.«arxiv-2412.21068».prop_chebyshev_equi_cos`,
  `Papers.«arxiv-2412.21068».chebyshevResidualPoly_eval_shiftedChebExtremum`.
- `Papers.«arxiv-2412.21068».le_sup_of_alternating_nodes`,
  `Papers.«arxiv-2412.21068».chebyshevResidualPoly_gap_lower_bound`,
  `Papers.«arxiv-2412.21068».chebyshevResidualPoly_le_sup_of_eval_zero`,
  `Papers.«arxiv-2412.21068».eq_chebyshevResidualPoly_of_le_at_extrema`,
  `Papers.«arxiv-2412.21068».eq_chebyshevResidualPoly_of_sSup_le`,
  `Papers.«arxiv-2412.21068».stepsizeProdPoly`,
  `Papers.«arxiv-2412.21068».prop_chebyshev_minimax`.
- `Papers.«arxiv-2412.21068».T_eval_add_inv_div_two`,
  `Papers.«arxiv-2412.21068».T_eval_kappa_ratio`,
  `Papers.«arxiv-2412.21068».inv_T_eval_kappa_ratio_le`,
  `Papers.«arxiv-2412.21068».inv_T_eval_kappa_ratio_ge`,
  `Papers.«arxiv-2412.21068».lt_inv_T_eval_kappa_ratio`.

## Source correspondence

- `main.tex`:
  - Eigenvalues and block parameter (`\label{eq_eigen_M}`, `\label{eq_lambda_bi}`,
    `\label{eq_gamma_upper_bound}`): `eigPlus`, `eigMinus`, `gammaConst`.
  - Equioscillation (`\label{prop_chebyshev_equi}`): `chebExtremum`, `chebExtremumCos`,
    `prop_chebyshev_equi`, `prop_chebyshev_equi_cos`.
  - Minimax polynomial (`\label{prop_chebyshev_minimax}`, `\label{eq_chebyshev_minimax}`):
    `shiftedChebExtremum`, `chebyshevResidualPoly_le_sup_of_eval_zero`,
    `le_sup_of_alternating_nodes`, `prop_chebyshev_minimax`.
  - Hyperbolic Chebyshev rate bound (Step 4, `\label{eq_finite_horizon_rate_kappa}`):
    `T_eval_add_inv_div_two`, `T_eval_kappa_ratio`, `inv_T_eval_kappa_ratio_le`,
    `inv_T_eval_kappa_ratio_ge`, `lt_inv_T_eval_kappa_ratio`.
-/

@[expose] public section

namespace Papers.arxiv_2412_21068

open Polynomial Real Set

/-! ### 1. Spectral Eigenvalue and Coupling Constant Functions -/

section SpectralFunctions

/-- Larger nonzero eigenvalue of the primal-dual update matrix block associated with singular
value $\sigma$ and augmented Lagrangian parameter $\beta$:
$\lambda_+(\beta, \sigma) = \frac{1}{2}\bigl(\beta\sigma^2 + \sqrt{\beta^2\sigma^4 -
4\sigma^2}\bigr)$. -/
noncomputable def eigPlus (β σ : ℝ) : ℝ :=
  (β * σ ^ 2 + Real.sqrt (β ^ 2 * σ ^ 4 - 4 * σ ^ 2)) / 2

/-- Definitional expansion of `eigPlus`. -/
theorem eigPlus_def (β σ : ℝ) :
    eigPlus β σ = (β * σ ^ 2 + Real.sqrt (β ^ 2 * σ ^ 4 - 4 * σ ^ 2)) / 2 := rfl

/-- Smaller nonzero eigenvalue of the primal-dual update matrix block associated with singular
value $\sigma$ and augmented Lagrangian parameter $\beta$:
$\lambda_-(\beta, \sigma) = \frac{1}{2}\bigl(\beta\sigma^2 - \sqrt{\beta^2\sigma^4 -
4\sigma^2}\bigr)$. -/
noncomputable def eigMinus (β σ : ℝ) : ℝ :=
  (β * σ ^ 2 - Real.sqrt (β ^ 2 * σ ^ 4 - 4 * σ ^ 2)) / 2

/-- Definitional expansion of `eigMinus`. -/
theorem eigMinus_def (β σ : ℝ) :
    eigMinus β σ = (β * σ ^ 2 - Real.sqrt (β ^ 2 * σ ^ 4 - 4 * σ ^ 2)) / 2 := rfl

/-- Coupling constant bounding the off-diagonal energy ratio in the `2 × 2` block singular value
analysis: $\gamma(\beta, \mu) = \frac{4}{\beta^2 \mu^2 - 4}$. -/
noncomputable def gammaConst (β μ : ℝ) : ℝ :=
  4 / (β ^ 2 * μ ^ 2 - 4)

/-- Definitional expansion of `gammaConst`. -/
theorem gammaConst_def (β μ : ℝ) :
    gammaConst β μ = 4 / (β ^ 2 * μ ^ 2 - 4) := rfl

private lemma disc_nonneg_of_le {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ ≤ β) :
    0 ≤ β ^ 2 * σ ^ 4 - 4 * σ ^ 2 := by
  have h2 : 2 ≤ β * σ := (div_le_iff₀ hσ).mp hβ
  have h4 : 4 ≤ β ^ 2 * σ ^ 2 := by
    have hsq : (2 : ℝ) ^ 2 ≤ (β * σ) ^ 2 := sq_le_sq' (by linarith) h2
    linarith
  have hfact : β ^ 2 * σ ^ 4 - 4 * σ ^ 2 = σ ^ 2 * (β ^ 2 * σ ^ 2 - 4) := by ring
  rw [hfact]
  exact mul_nonneg (sq_nonneg σ) (sub_nonneg.mpr h4)

private lemma disc_pos_of_lt {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ < β) :
    0 < β ^ 2 * σ ^ 4 - 4 * σ ^ 2 := by
  have h2 : 2 < β * σ := (div_lt_iff₀ hσ).mp hβ
  have h4 : 4 < β ^ 2 * σ ^ 2 := by
    have hsq : (2 : ℝ) ^ 2 < (β * σ) ^ 2 := by nlinarith
    linarith
  have hfact : β ^ 2 * σ ^ 4 - 4 * σ ^ 2 = σ ^ 2 * (β ^ 2 * σ ^ 2 - 4) := by ring
  rw [hfact]
  exact mul_pos (sq_pos_of_pos hσ) (sub_pos.mpr h4)

private lemma beta_pos_of_le {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ ≤ β) : 0 < β :=
  lt_of_lt_of_le (div_pos two_pos hσ) hβ

/-- Sum of the two block eigenvalues: $\lambda_+(\beta, \sigma) + \lambda_-(\beta, \sigma) =
\beta \sigma^2$. -/
@[simp, grind =]
theorem eigPlus_add_eigMinus (β σ : ℝ) : eigPlus β σ + eigMinus β σ = β * σ ^ 2 := by
  rw [eigPlus_def, eigMinus_def]
  ring

/-- Difference of the two block eigenvalues:
$\lambda_+(\beta, \sigma) - \lambda_-(\beta, \sigma) = \sqrt{\beta^2\sigma^4 - 4\sigma^2}$. -/
@[simp, grind =]
theorem eigPlus_sub_eigMinus (β σ : ℝ) :
    eigPlus β σ - eigMinus β σ = Real.sqrt (β ^ 2 * σ ^ 4 - 4 * σ ^ 2) := by
  rw [eigPlus_def, eigMinus_def]
  ring

/-- Product of the two block eigenvalues under `0 < σ` and `2 / σ ≤ β`:
$\lambda_+(\beta, \sigma) \lambda_-(\beta, \sigma) = \sigma^2$. -/
theorem eigPlus_mul_eigMinus_of_le {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ ≤ β) :
    eigPlus β σ * eigMinus β σ = σ ^ 2 := by
  have hdisc : 0 ≤ β ^ 2 * σ ^ 4 - 4 * σ ^ 2 := disc_nonneg_of_le hσ hβ
  rw [eigPlus_def, eigMinus_def]
  have hsq : (Real.sqrt (β ^ 2 * σ ^ 4 - 4 * σ ^ 2)) ^ 2 = β ^ 2 * σ ^ 4 - 4 * σ ^ 2 :=
    Real.sq_sqrt hdisc
  calc
    ((β * σ ^ 2 + Real.sqrt (β ^ 2 * σ ^ 4 - 4 * σ ^ 2)) / 2) *
        ((β * σ ^ 2 - Real.sqrt (β ^ 2 * σ ^ 4 - 4 * σ ^ 2)) / 2)
      = ((β * σ ^ 2) ^ 2 - (Real.sqrt (β ^ 2 * σ ^ 4 - 4 * σ ^ 2)) ^ 2) / 4 := by ring
    _ = ((β * σ ^ 2) ^ 2 - (β ^ 2 * σ ^ 4 - 4 * σ ^ 2)) / 4 := by rw [hsq]
    _ = σ ^ 2 := by ring

/-- Product of the two block eigenvalues under `0 < σ` and `2 / σ < β`:
$\lambda_+(\beta, \sigma) \lambda_-(\beta, \sigma) = \sigma^2$. -/
theorem eigPlus_mul_eigMinus {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ < β) :
    eigPlus β σ * eigMinus β σ = σ ^ 2 :=
  eigPlus_mul_eigMinus_of_le hσ hβ.le

/-- Positivity of `eigPlus β σ` for `0 < σ` and `2 / σ ≤ β`. -/
theorem eigPlus_pos_of_le {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ ≤ β) : 0 < eigPlus β σ := by
  have hβpos : 0 < β := beta_pos_of_le hσ hβ
  rw [eigPlus_def]
  have h1 : 0 < β * σ ^ 2 := mul_pos hβpos (sq_pos_of_pos hσ)
  have h2 : 0 ≤ Real.sqrt (β ^ 2 * σ ^ 4 - 4 * σ ^ 2) := Real.sqrt_nonneg _
  linarith

/-- Positivity of `eigPlus β σ` for `0 < σ` and `2 / σ < β`. -/
theorem eigPlus_pos {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ < β) : 0 < eigPlus β σ :=
  eigPlus_pos_of_le hσ hβ.le

/-- Positivity of `eigMinus β σ` for `0 < σ` and `2 / σ ≤ β`. -/
theorem eigMinus_pos_of_le {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ ≤ β) : 0 < eigMinus β σ := by
  have hprod : eigPlus β σ * eigMinus β σ = σ ^ 2 := eigPlus_mul_eigMinus_of_le hσ hβ
  have hplus : 0 < eigPlus β σ := eigPlus_pos_of_le hσ hβ
  have hsq : 0 < σ ^ 2 := sq_pos_of_pos hσ
  nlinarith

/-- Positivity of `eigMinus β σ` for `0 < σ` and `2 / σ < β`. -/
theorem eigMinus_pos {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ < β) : 0 < eigMinus β σ :=
  eigMinus_pos_of_le hσ hβ.le

/-- Non-strict ordering `eigMinus β σ ≤ eigPlus β σ` for all `β, σ : ℝ`. -/
theorem eigMinus_le_eigPlus (β σ : ℝ) : eigMinus β σ ≤ eigPlus β σ := by
  have hsub : eigPlus β σ - eigMinus β σ = Real.sqrt (β ^ 2 * σ ^ 4 - 4 * σ ^ 2) :=
    eigPlus_sub_eigMinus β σ
  have hnn : 0 ≤ Real.sqrt (β ^ 2 * σ ^ 4 - 4 * σ ^ 2) := Real.sqrt_nonneg _
  linarith

/-- Strict ordering `eigMinus β σ < eigPlus β σ` for `0 < σ` and `2 / σ < β`. -/
theorem eigMinus_lt_eigPlus {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ < β) :
    eigMinus β σ < eigPlus β σ := by
  have hsub : eigPlus β σ - eigMinus β σ = Real.sqrt (β ^ 2 * σ ^ 4 - 4 * σ ^ 2) :=
    eigPlus_sub_eigMinus β σ
  have hpos : 0 < Real.sqrt (β ^ 2 * σ ^ 4 - 4 * σ ^ 2) :=
    Real.sqrt_pos.mpr (disc_pos_of_lt hσ hβ)
  linarith

/-- Rationalized representation of the smaller eigenvalue for `0 < σ` and `2 / σ ≤ β`:
$\lambda_-(\beta, \sigma) = \frac{2}{\beta + \sqrt{\beta^2 - 4 / \sigma^2}}$. -/
theorem eigMinus_eq_div_of_le {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ ≤ β) :
    eigMinus β σ = 2 / (β + Real.sqrt (β ^ 2 - 4 / σ ^ 2)) := by
  have hβpos : 0 < β := beta_pos_of_le hσ hβ
  have hdisc : 0 ≤ β ^ 2 * σ ^ 4 - 4 * σ ^ 2 := disc_nonneg_of_le hσ hβ
  have hrad : Real.sqrt (β ^ 2 * σ ^ 4 - 4 * σ ^ 2) =
      σ ^ 2 * Real.sqrt (β ^ 2 - 4 / σ ^ 2) := by
    have heq : β ^ 2 * σ ^ 4 - 4 * σ ^ 2 = (σ ^ 2) ^ 2 * (β ^ 2 - 4 / σ ^ 2) := by
      field_simp [hσ.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg (σ ^ 2)), Real.sqrt_sq (sq_nonneg σ)]
  have hsub_nn : 0 ≤ β ^ 2 - 4 / σ ^ 2 := by
    have h2 : 2 ≤ β * σ := (div_le_iff₀ hσ).mp hβ
    have h4 : 4 ≤ β ^ 2 * σ ^ 2 := by nlinarith
    rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hσ)]
    exact h4
  have hdenom_pos : 0 < β + Real.sqrt (β ^ 2 - 4 / σ ^ 2) := by
    linarith [Real.sqrt_nonneg (β ^ 2 - 4 / σ ^ 2)]
  have hmul : (β - Real.sqrt (β ^ 2 - 4 / σ ^ 2)) * (β + Real.sqrt (β ^ 2 - 4 / σ ^ 2)) =
      4 / σ ^ 2 := by
    calc
      (β - Real.sqrt (β ^ 2 - 4 / σ ^ 2)) * (β + Real.sqrt (β ^ 2 - 4 / σ ^ 2))
        = β ^ 2 - (Real.sqrt (β ^ 2 - 4 / σ ^ 2)) ^ 2 := by ring
      _ = β ^ 2 - (β ^ 2 - 4 / σ ^ 2) := by rw [Real.sq_sqrt hsub_nn]
      _ = 4 / σ ^ 2 := by ring
  rw [eigMinus_def, hrad]
  have hfactor : (β * σ ^ 2 - σ ^ 2 * Real.sqrt (β ^ 2 - 4 / σ ^ 2)) / 2 =
      (σ ^ 2 / 2) * (β - Real.sqrt (β ^ 2 - 4 / σ ^ 2)) := by ring
  rw [hfactor, eq_div_iff hdenom_pos.ne', mul_assoc, hmul]
  field_simp [hσ.ne']
  norm_num

/-- Rationalized representation of the smaller eigenvalue for `0 < σ` and `2 / σ < β`:
$\lambda_-(\beta, \sigma) = \frac{2}{\beta + \sqrt{\beta^2 - 4 / \sigma^2}}$. -/
theorem eigMinus_eq_div {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ < β) :
    eigMinus β σ = 2 / (β + Real.sqrt (β ^ 2 - 4 / σ ^ 2)) :=
  eigMinus_eq_div_of_le hσ hβ.le

/-- Exact algebraic simplification of the block coupling ratio:
$\frac{4 \lambda_+(\beta, \sigma) \lambda_-(\beta, \sigma)}{(\lambda_+(\beta, \sigma) -
\lambda_-(\beta, \sigma))^2} = \frac{4}{\beta^2 \sigma^2 - 4}$. -/
theorem four_mul_eigPlus_mul_eigMinus_div_sq {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / σ < β) :
    4 * eigPlus β σ * eigMinus β σ / (eigPlus β σ - eigMinus β σ) ^ 2 =
      4 / (β ^ 2 * σ ^ 2 - 4) := by
  have hdisc : 0 < β ^ 2 * σ ^ 4 - 4 * σ ^ 2 := disc_pos_of_lt hσ hβ
  have hprod : eigPlus β σ * eigMinus β σ = σ ^ 2 := eigPlus_mul_eigMinus hσ hβ
  have hsub : eigPlus β σ - eigMinus β σ = Real.sqrt (β ^ 2 * σ ^ 4 - 4 * σ ^ 2) :=
    eigPlus_sub_eigMinus β σ
  have h2 : 2 < β * σ := (div_lt_iff₀ hσ).mp hβ
  have hden : β ^ 2 * σ ^ 2 - 4 ≠ 0 := by nlinarith
  rw [mul_assoc, hprod, hsub, Real.sq_sqrt hdisc.le]
  field_simp [hσ.ne', hden]

/-- Exact equality between the block coupling ratio and `gammaConst β σ`. -/
theorem four_mul_eigPlus_mul_eigMinus_div_sq_eq_gammaConst {β σ : ℝ} (hσ : 0 < σ)
    (hβ : 2 / σ < β) :
    4 * eigPlus β σ * eigMinus β σ / (eigPlus β σ - eigMinus β σ) ^ 2 = gammaConst β σ := by
  rw [four_mul_eigPlus_mul_eigMinus_div_sq hσ hβ, gammaConst_def]

/-- Positivity of `gammaConst β μ` when `0 < μ` and `2 / μ < β`. -/
theorem gammaConst_pos {β μ : ℝ} (hμ : 0 < μ) (hβ : 2 / μ < β) : 0 < gammaConst β μ := by
  have h2 : 2 < β * μ := (div_lt_iff₀ hμ).mp hβ
  have hden : 0 < β ^ 2 * μ ^ 2 - 4 := by nlinarith
  rw [gammaConst_def]
  exact div_pos (by norm_num) hden

/-- Strict monotonicity of `σ ↦ eigPlus β σ` on `[μ, ∞)` when `0 < μ` and `2 / μ < β`. -/
theorem strictMonoOn_eigPlus {β μ : ℝ} (hμ : 0 < μ) (hβ : 2 / μ < β) :
    StrictMonoOn (eigPlus β) (Set.Ici μ) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  have hσ₁_pos : 0 < σ₁ := lt_of_lt_of_le hμ hσ₁
  have hσ₂_pos : 0 < σ₂ := lt_trans hσ₁_pos hlt
  have hβ₁ : 2 / σ₁ < β := lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ hσ₁) hβ
  have hβpos : 0 < β := beta_pos_of_le hμ hβ.le
  have hdisc₁ : 0 < β ^ 2 * σ₁ ^ 4 - 4 * σ₁ ^ 2 := disc_pos_of_lt hσ₁_pos hβ₁
  have h2 : 2 < β * σ₁ := (div_lt_iff₀ hσ₁_pos).mp hβ₁
  have h4₁ : 0 < β ^ 2 * σ₁ ^ 2 - 4 := by nlinarith
  have hsq12 : σ₁ ^ 2 < σ₂ ^ 2 := by nlinarith
  have hterm1 : β * σ₁ ^ 2 < β * σ₂ ^ 2 := mul_lt_mul_of_pos_left hsq12 hβpos
  have hdisc_lt : β ^ 2 * σ₁ ^ 4 - 4 * σ₁ ^ 2 < β ^ 2 * σ₂ ^ 4 - 4 * σ₂ ^ 2 := by
    have h4lt : β ^ 2 * σ₁ ^ 2 - 4 < β ^ 2 * σ₂ ^ 2 - 4 := by
      have : 0 < β ^ 2 := sq_pos_of_pos hβpos
      nlinarith
    have heq₁ : β ^ 2 * σ₁ ^ 4 - 4 * σ₁ ^ 2 = σ₁ ^ 2 * (β ^ 2 * σ₁ ^ 2 - 4) := by ring
    have heq₂ : β ^ 2 * σ₂ ^ 4 - 4 * σ₂ ^ 2 = σ₂ ^ 2 * (β ^ 2 * σ₂ ^ 2 - 4) := by ring
    rw [heq₁, heq₂]
    exact mul_lt_mul'' hsq12 h4lt (sq_nonneg σ₁) h4₁.le
  have hsqrt_lt :
      Real.sqrt (β ^ 2 * σ₁ ^ 4 - 4 * σ₁ ^ 2) < Real.sqrt (β ^ 2 * σ₂ ^ 4 - 4 * σ₂ ^ 2) :=
    Real.sqrt_lt_sqrt hdisc₁.le hdisc_lt
  rw [eigPlus_def, eigPlus_def]
  linarith

/-- Strict antitonicity of `σ ↦ eigMinus β σ` on `[μ, ∞)` when `0 < μ` and `2 / μ < β`. -/
theorem strictAntiOn_eigMinus {β μ : ℝ} (hμ : 0 < μ) (hβ : 2 / μ < β) :
    StrictAntiOn (eigMinus β) (Set.Ici μ) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  have hσ₁_pos : 0 < σ₁ := lt_of_lt_of_le hμ hσ₁
  have hσ₂_pos : 0 < σ₂ := lt_trans hσ₁_pos hlt
  have hβ₁ : 2 / σ₁ < β := lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ hσ₁) hβ
  have hβ₂ : 2 / σ₂ < β := lt_trans (div_lt_div_of_pos_left two_pos hσ₁_pos hlt) hβ₁
  have hβpos : 0 < β := beta_pos_of_le hμ hβ.le
  rw [eigMinus_eq_div hσ₁_pos hβ₁, eigMinus_eq_div hσ₂_pos hβ₂]
  have hsq12 : σ₁ ^ 2 < σ₂ ^ 2 := by nlinarith
  have hdiv_lt : 4 / σ₂ ^ 2 < 4 / σ₁ ^ 2 :=
    div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos hσ₁_pos) hsq12
  have hsub₁_pos : 0 < β ^ 2 - 4 / σ₁ ^ 2 := by
    have h2 : 2 < β * σ₁ := (div_lt_iff₀ hσ₁_pos).mp hβ₁
    have h4 : 4 < β ^ 2 * σ₁ ^ 2 := by nlinarith
    rw [sub_pos, div_lt_iff₀ (sq_pos_of_pos hσ₁_pos)]
    exact h4
  have hsqrt_lt : Real.sqrt (β ^ 2 - 4 / σ₁ ^ 2) < Real.sqrt (β ^ 2 - 4 / σ₂ ^ 2) :=
    Real.sqrt_lt_sqrt hsub₁_pos.le (by linarith)
  have hden₁_pos : 0 < β + Real.sqrt (β ^ 2 - 4 / σ₁ ^ 2) :=
    add_pos hβpos (Real.sqrt_pos.mpr hsub₁_pos)
  exact div_lt_div_of_pos_left two_pos hden₁_pos (by linarith)

/-- Lower bound `eigMinus β L ≤ eigMinus β σ` for `σ ∈ [μ, L]` (`0 < μ ≤ L`, `2 / μ < β`). -/
theorem eigMinus_le_of_mem_Icc {β μ L σ : ℝ} (hμ : 0 < μ) (hβ : 2 / μ < β)
    (hσ : σ ∈ Set.Icc μ L) :
    eigMinus β L ≤ eigMinus β σ := by
  have hL : μ ≤ L := le_trans hσ.1 hσ.2
  exact (strictAntiOn_eigMinus hμ hβ).antitoneOn hσ.1 hL hσ.2

/-- Upper bound `eigPlus β σ ≤ eigPlus β L` for `σ ∈ [μ, L]` (`0 < μ ≤ L`, `2 / μ < β`). -/
theorem eigPlus_le_of_mem_Icc {β μ L σ : ℝ} (hμ : 0 < μ) (hβ : 2 / μ < β)
    (hσ : σ ∈ Set.Icc μ L) :
    eigPlus β σ ≤ eigPlus β L := by
  have hL : μ ≤ L := le_trans hσ.1 hσ.2
  exact (strictMonoOn_eigPlus hμ hβ).monotoneOn hσ.1 hL hσ.2

/-- Upper bound on the block coupling ratio `4 / (β^2 σ^2 - 4) ≤ gammaConst β μ` for
`σ ∈ [μ, L]` (`0 < μ`, `2 / μ < β`). -/
theorem div_le_gammaConst_of_mem_Icc {β μ L σ : ℝ} (hμ : 0 < μ) (hβ : 2 / μ < β)
    (hσ : σ ∈ Set.Icc μ L) :
    4 / (β ^ 2 * σ ^ 2 - 4) ≤ gammaConst β μ := by
  have h2 : 2 < β * μ := (div_lt_iff₀ hμ).mp hβ
  have hden_pos : 0 < β ^ 2 * μ ^ 2 - 4 := by nlinarith
  have hden_le : β ^ 2 * μ ^ 2 - 4 ≤ β ^ 2 * σ ^ 2 - 4 := by
    have hβpos : 0 < β := beta_pos_of_le hμ hβ.le
    have hsq : μ ^ 2 ≤ σ ^ 2 := by nlinarith [hσ.1]
    nlinarith [sq_nonneg β]
  rw [gammaConst_def]
  exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le

/-- Spectral bounds corollary for `σ ∈ [μ, L]` under `0 < μ` and `2 / μ < β`:
`eigMinus β L ≤ eigMinus β σ`, `eigPlus β σ ≤ eigPlus β L`, and
`4 / (β ^ 2 * σ ^ 2 - 4) ≤ gammaConst β μ`. -/
theorem eig_spectral_bounds {β μ L σ : ℝ} (hμ : 0 < μ) (hβ : 2 / μ < β)
    (hσ : σ ∈ Set.Icc μ L) :
    eigMinus β L ≤ eigMinus β σ ∧ eigPlus β σ ≤ eigPlus β L ∧
      4 / (β ^ 2 * σ ^ 2 - 4) ≤ gammaConst β μ :=
  ⟨eigMinus_le_of_mem_Icc hμ hβ hσ, eigPlus_le_of_mem_Icc hμ hβ hσ,
    div_le_gammaConst_of_mem_Icc hμ hβ hσ⟩

end SpectralFunctions

/-! ### 2. Chebyshev Equioscillation on `[-1, 1]` and `[a, b]` -/

section Equioscillation

/-- Strictly increasing Chebyshev extremal nodes on `[-1, 1]`:
`x_j = -cos(j π / t)` for `j ∈ Fin (t + 1)`. -/
noncomputable def chebExtremum (t : ℕ) (j : Fin (t + 1)) : ℝ :=
  -Real.cos ((j : ℝ) * Real.pi / (t : ℝ))

/-- Definitional expansion of `chebExtremum`. -/
theorem chebExtremum_def (t : ℕ) (j : Fin (t + 1)) :
    chebExtremum t j = -Real.cos ((j : ℝ) * Real.pi / (t : ℝ)) := rfl

/-- Decreasing Chebyshev extremal nodes on `[-1, 1]`:
`x_k = cos(k π / t)` for `k ∈ Fin (t + 1)`. -/
noncomputable def chebExtremumCos (t : ℕ) (k : Fin (t + 1)) : ℝ :=
  Real.cos ((k : ℝ) * Real.pi / (t : ℝ))

/-- Definitional expansion of `chebExtremumCos`. -/
theorem chebExtremumCos_def (t : ℕ) (k : Fin (t + 1)) :
    chebExtremumCos t k = Real.cos ((k : ℝ) * Real.pi / (t : ℝ)) := rfl

/-- Every node `chebExtremum t j` lies in `[-1, 1]`. -/
theorem chebExtremum_mem_Icc (t : ℕ) (j : Fin (t + 1)) :
    chebExtremum t j ∈ Set.Icc (-1 : ℝ) 1 := by
  have hmem := Real.cos_mem_Icc ((j : ℝ) * Real.pi / (t : ℝ))
  rw [chebExtremum_def, Set.mem_Icc]
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- Every node `chebExtremumCos t k` lies in `[-1, 1]`. -/
theorem chebExtremumCos_mem_Icc (t : ℕ) (k : Fin (t + 1)) :
    chebExtremumCos t k ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- For `1 ≤ t`, `chebExtremum t` is strictly increasing on `Fin (t + 1)`. -/
theorem strictMono_chebExtremum {t : ℕ} (ht : 1 ≤ t) : StrictMono (chebExtremum t) := by
  intro i j hij
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hi_nn : 0 ≤ (i : ℝ) * Real.pi / (t : ℝ) := by positivity
  have hj_le : (j : ℝ) * Real.pi / (t : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ ht_pos]
    have hj_nat : (j : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp j.isLt)
    nlinarith [Real.pi_pos]
  have hθ_lt : (i : ℝ) * Real.pi / (t : ℝ) < (j : ℝ) * Real.pi / (t : ℝ) := by
    apply div_lt_div_of_pos_right _ ht_pos
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_pos
  have hcos : Real.cos ((j : ℝ) * Real.pi / (t : ℝ)) <
      Real.cos ((i : ℝ) * Real.pi / (t : ℝ)) :=
    Real.strictAntiOn_cos ⟨hi_nn, hθ_lt.le.trans hj_le⟩
      ⟨hi_nn.trans hθ_lt.le, hj_le⟩ hθ_lt
  rw [chebExtremum_def, chebExtremum_def]
  linarith

/-- For `1 ≤ t`, `chebExtremumCos t` is strictly decreasing on `Fin (t + 1)`. -/
theorem strictAnti_chebExtremumCos {t : ℕ} (ht : 1 ≤ t) : StrictAnti (chebExtremumCos t) := by
  intro i j hij
  have h := strictMono_chebExtremum ht hij
  rw [chebExtremum_def, chebExtremum_def] at h
  rw [chebExtremumCos_def, chebExtremumCos_def]
  linarith

/-- Evaluation of `T_t` at decreasing cosine nodes:
`(T ℝ t).eval (cos (k * π / t)) = (-1) ^ k` for `1 ≤ t` and every `k : ℕ`. -/
theorem T_eval_cos_nat_mul_pi_div {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    (Polynomial.Chebyshev.T ℝ t).eval (Real.cos ((k : ℝ) * Real.pi / (t : ℝ))) =
      (-1 : ℝ) ^ k := by
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Polynomial.Chebyshev.T_real_cos]
  have hmul : ((t : ℤ) : ℝ) * ((k : ℝ) * Real.pi / (t : ℝ)) = (k : ℝ) * Real.pi := by
    push_cast
    field_simp [ht_ne]
  rw [hmul, Real.cos_nat_mul_pi]

/-- Evaluation of `T_t` at `chebExtremumCos t k`:
`(T ℝ t).eval (chebExtremumCos t k) = (-1) ^ (k : ℕ)` for `1 ≤ t`. -/
@[simp, grind =]
theorem T_eval_chebExtremumCos {t : ℕ} (ht : 1 ≤ t) (k : Fin (t + 1)) :
    (Polynomial.Chebyshev.T ℝ t).eval (chebExtremumCos t k) = (-1 : ℝ) ^ (k : ℕ) :=
  T_eval_cos_nat_mul_pi_div ht k

/-- Evaluation of `T_t` at `chebExtremum t j`:
`(T ℝ t).eval (chebExtremum t j) = (-1) ^ (t - (j : ℕ))` for `1 ≤ t`. -/
@[simp, grind =]
theorem T_eval_chebExtremum {t : ℕ} (ht : 1 ≤ t) (j : Fin (t + 1)) :
    (Polynomial.Chebyshev.T ℝ t).eval (chebExtremum t j) = (-1 : ℝ) ^ (t - (j : ℕ)) := by
  have hj_le : (j : ℕ) ≤ t := Nat.lt_succ_iff.mp j.isLt
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcos : chebExtremum t j = Real.cos (((t - (j : ℕ) : ℕ) : ℝ) * Real.pi / (t : ℝ)) := by
    rw [chebExtremum_def, ← Real.cos_pi_sub]
    congr 1
    rw [Nat.cast_sub hj_le]
    field_simp [ht_ne]
  rw [hcos, T_eval_cos_nat_mul_pi_div ht (t - (j : ℕ))]

/-- Equioscillation of `T_t` at the strictly increasing extremal nodes `chebExtremum t`. -/
theorem prop_chebyshev_equi {t : ℕ} (ht : 1 ≤ t) :
    StrictMono (chebExtremum t) ∧
      (∀ j : Fin (t + 1), chebExtremum t j ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ j : Fin (t + 1),
        (Polynomial.Chebyshev.T ℝ t).eval (chebExtremum t j) = (-1 : ℝ) ^ (t - (j : ℕ))) :=
  ⟨strictMono_chebExtremum ht, chebExtremum_mem_Icc t, T_eval_chebExtremum ht⟩

/-- Equioscillation of `T_t` at the strictly decreasing cosine nodes `chebExtremumCos t`. -/
theorem prop_chebyshev_equi_cos {t : ℕ} (ht : 1 ≤ t) :
    StrictAnti (chebExtremumCos t) ∧
      (∀ k : Fin (t + 1), chebExtremumCos t k ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ k : Fin (t + 1),
        (Polynomial.Chebyshev.T ℝ t).eval (chebExtremumCos t k) = (-1 : ℝ) ^ (k : ℕ)) :=
  ⟨strictAnti_chebExtremumCos ht, chebExtremumCos_mem_Icc t, T_eval_chebExtremumCos ht⟩

/-- Shifted Chebyshev extremal nodes mapped onto `[a, b]`:
$x_j = \frac{b + a}{2} + \frac{b - a}{2} \bigl(-\cos(j\pi/t)\bigr)$ with $x_0 = a$ and
$x_t = b$. -/
noncomputable def shiftedChebExtremum (t : ℕ) (a b : ℝ) (j : Fin (t + 1)) : ℝ :=
  (b + a) / 2 + ((b - a) / 2) * chebExtremum t j

/-- Definitional expansion of `shiftedChebExtremum`. -/
theorem shiftedChebExtremum_def (t : ℕ) (a b : ℝ) (j : Fin (t + 1)) :
    shiftedChebExtremum t a b j = (b + a) / 2 + ((b - a) / 2) * chebExtremum t j := rfl

/-- For `1 ≤ t` and `a < b`, `shiftedChebExtremum t a b` is strictly increasing on
`Fin (t + 1)`. -/
theorem strictMono_shiftedChebExtremum {t : ℕ} (ht : 1 ≤ t) {a b : ℝ} (hab : a < b) :
    StrictMono (shiftedChebExtremum t a b) := by
  intro i j hij
  have hsub : 0 < (b - a) / 2 := by linarith
  have hlt := strictMono_chebExtremum ht hij
  rw [shiftedChebExtremum_def, shiftedChebExtremum_def]
  nlinarith

/-- For `a ≤ b`, every node `shiftedChebExtremum t a b j` belongs to `[a, b]`. -/
theorem shiftedChebExtremum_mem_Icc (t : ℕ) {a b : ℝ} (hab : a ≤ b) (j : Fin (t + 1)) :
    shiftedChebExtremum t a b j ∈ Set.Icc a b := by
  have hmem := chebExtremum_mem_Icc t j
  have hsub : 0 ≤ (b - a) / 2 := by linarith
  rw [shiftedChebExtremum_def, Set.mem_Icc]
  exact ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩

/-- For `0 < a` and `a ≤ b`, every node `shiftedChebExtremum t a b j` is strictly positive. -/
theorem shiftedChebExtremum_pos (t : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (j : Fin (t + 1)) :
    0 < shiftedChebExtremum t a b j :=
  lt_of_lt_of_le ha (shiftedChebExtremum_mem_Icc t hab j).1

/-- Exact evaluation of `chebyshevResidualPoly t a b` at `shiftedChebExtremum t a b j` for
`1 ≤ t` and `a < b`: since `chebyshevAffineMap a b` maps `a ↦ 1` and `b ↦ -1`, the value is
$(-1)^j \cdot T_t\bigl(\frac{b + a}{b - a}\bigr)^{-1}$. -/
theorem chebyshevResidualPoly_eval_shiftedChebExtremum {t : ℕ} (ht : 1 ≤ t) {a b : ℝ}
    (hab : a < b) (j : Fin (t + 1)) :
    (Polynomial.chebyshevResidualPoly t a b).eval (shiftedChebExtremum t a b j) =
      (-1 : ℝ) ^ (j : ℕ) * ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹ := by
  have hsub : b - a ≠ 0 := by linarith
  rw [Polynomial.chebyshevResidualPoly_eval t hab.ne]
  have harg : (b + a - 2 * shiftedChebExtremum t a b j) / (b - a) =
      Real.cos ((j : ℝ) * Real.pi / (t : ℝ)) := by
    rw [shiftedChebExtremum_def, chebExtremum_def]
    field_simp [hsub]
    ring
  rw [harg, T_eval_cos_nat_mul_pi_div ht (j : ℕ), mul_comm]

end Equioscillation

/-! ### 3. De la Vallée-Poussin Lower Bounds and Chebyshev Minimax Optimality -/

section MinimaxOptimality

private lemma eq_zero_of_eval_zero_of_alternating_nonneg {t : ℕ} {r : Polynomial ℝ}
    (hr_deg : r.natDegree ≤ t) (hr_zero : r.eval 0 = 0) {x : Fin (t + 1) → ℝ}
    (hx : StrictMono x) (hx_pos : ∀ j : Fin (t + 1), 0 < x j) {s : ℝ} (hs : s ≠ 0)
    (halt : ∀ j : Fin (t + 1), 0 ≤ s * (-1 : ℝ) ^ (j : ℕ) * r.eval (x j)) :
    r = 0 := by
  by_contra hr_ne
  obtain ⟨q, hq_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hr_zero
  rw [Polynomial.C_0, sub_zero] at hq_eq
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hr_ne
    rw [hq_eq, hq0, mul_zero]
  have hq_deg : q.natDegree < t := by
    have hdeg_mul : r.natDegree = q.natDegree + 1 := by
      rw [hq_eq, Polynomial.natDegree_mul Polynomial.X_ne_zero hq_ne, Polynomial.natDegree_X,
        add_comm]
    omega
  have hq_alt : ∀ j : Fin (t + 1), 0 ≤ s * (-1 : ℝ) ^ (j : ℕ) * q.eval (x j) := by
    intro j
    have hmul : 0 ≤ (s * (-1 : ℝ) ^ (j : ℕ) * q.eval (x j)) * x j := by
      have heq : (s * (-1 : ℝ) ^ (j : ℕ) * q.eval (x j)) * x j =
          s * (-1 : ℝ) ^ (j : ℕ) * r.eval (x j) := by
        rw [hq_eq, Polynomial.eval_mul, Polynomial.eval_X]
        ring
      rw [heq]
      exact halt j
    exact nonneg_of_mul_nonneg_left hmul (hx_pos j)
  exact hq_ne (Polynomial.eq_zero_of_alternating_nonneg hq_deg hx hs hq_alt)

/-- **De la Vallée-Poussin lower bound at positive alternating nodes**:
if `p₀, p : ℝ[X]` satisfy `p₀.natDegree ≤ t`, `p₀.eval 0 = 1`, `p.natDegree ≤ t`,
`p.eval 0 = 1`, and `p₀` alternates with lower amplitude `M` on `t + 1` strictly increasing
positive nodes `0 < x 0 < x 1 < ... < x t` (`M ≤ s * (-1)^j * p₀.eval (x j)` with `s ∈ {-1, 1}`),
then `p` attains at least `M` in absolute value at some node `x j`. -/
theorem le_sup_of_alternating_nodes {t : ℕ} {p₀ p : Polynomial ℝ}
    (hp₀_deg : p₀.natDegree ≤ t) (hp₀_zero : p₀.eval 0 = 1)
    (hp_deg : p.natDegree ≤ t) (hp_zero : p.eval 0 = 1)
    {x : Fin (t + 1) → ℝ} (hx : StrictMono x) (hx_pos : ∀ j : Fin (t + 1), 0 < x j)
    {s M : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ))
    (halt : ∀ j : Fin (t + 1), M ≤ s * (-1 : ℝ) ^ (j : ℕ) * p₀.eval (x j)) :
    ∃ j : Fin (t + 1), M ≤ |p.eval (x j)| := by
  by_contra hlt
  push Not at hlt
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  let r : Polynomial ℝ := p₀ - p
  have hr_zero : r.eval 0 = 0 := by simp [r, hp₀_zero, hp_zero]
  have hr_deg : r.natDegree ≤ t :=
    (Polynomial.natDegree_sub_le p₀ p).trans (max_le hp₀_deg hp_deg)
  have hr_pos : ∀ j : Fin (t + 1), 0 < s * (-1 : ℝ) ^ (j : ℕ) * r.eval (x j) := by
    intro j
    have hp_abs : s * (-1 : ℝ) ^ (j : ℕ) * p.eval (x j) ≤ |p.eval (x j)| := by
      refine (le_abs_self _).trans_eq ?_
      rw [abs_mul, abs_mul, hs_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul]
    have hsub : s * (-1 : ℝ) ^ (j : ℕ) * r.eval (x j) =
        s * (-1 : ℝ) ^ (j : ℕ) * p₀.eval (x j) - s * (-1 : ℝ) ^ (j : ℕ) * p.eval (x j) := by
      simp only [r, Polynomial.eval_sub]
      ring
    linarith [halt j, hlt j]
  have hr0 : r = 0 := eq_zero_of_eval_zero_of_alternating_nonneg hr_deg hr_zero hx hx_pos hs_ne
    (fun j ↦ (hr_pos j).le)
  have h0 := hr_pos 0
  rw [hr0, Polynomial.eval_zero, mul_zero] at h0
  exact lt_irrefl 0 h0

/-- Finset-supremum form of `le_sup_of_alternating_nodes`:
under the same hypotheses, `M ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |p.eval (x j)|)`.
-/
theorem le_finset_sup'_of_alternating_nodes {t : ℕ} {p₀ p : Polynomial ℝ}
    (hp₀_deg : p₀.natDegree ≤ t) (hp₀_zero : p₀.eval 0 = 1)
    (hp_deg : p.natDegree ≤ t) (hp_zero : p.eval 0 = 1)
    {x : Fin (t + 1) → ℝ} (hx : StrictMono x) (hx_pos : ∀ j : Fin (t + 1), 0 < x j)
    {s M : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ))
    (halt : ∀ j : Fin (t + 1), M ≤ s * (-1 : ℝ) ^ (j : ℕ) * p₀.eval (x j)) :
    M ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (t + 1) ↦ |p.eval (x j)|) := by
  obtain ⟨j, hj⟩ := le_sup_of_alternating_nodes hp₀_deg hp₀_zero hp_deg hp_zero hx hx_pos hs halt
  exact hj.trans (Finset.le_sup' (fun k : Fin (t + 1) ↦ |p.eval (x k)|) (Finset.mem_univ j))

/-- Reusable de la Vallée-Poussin gap lower bound specialized to `chebyshevResidualPoly t a b`:
for any `t + 1` strictly increasing positive nodes `x j` on which `chebyshevResidualPoly t a b`
alternates with lower amplitude `M`, every polynomial `p` of degree `≤ t` with `p(0) = 1`
attains at least `M` in magnitude on those nodes. -/
theorem chebyshevResidualPoly_gap_lower_bound {t : ℕ} (ht : 1 ≤ t) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {x : Fin (t + 1) → ℝ} (hx : StrictMono x) (hx_pos : ∀ j : Fin (t + 1), 0 < x j)
    {s M : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ))
    (halt : ∀ j : Fin (t + 1),
      M ≤ s * (-1 : ℝ) ^ (j : ℕ) * (Polynomial.chebyshevResidualPoly t a b).eval (x j))
    {p : Polynomial ℝ} (hp_deg : p.natDegree ≤ t) (hp_zero : p.eval 0 = 1) :
    ∃ j : Fin (t + 1), M ≤ |p.eval (x j)| :=
  le_sup_of_alternating_nodes
    (Polynomial.natDegree_chebyshevResidualPoly ht ha hab).le
    (Polynomial.chebyshevResidualPoly_eval_zero ht ha hab)
    hp_deg hp_zero hx hx_pos hs halt

/-- Gap lower bound when `chebyshevResidualPoly t a b` satisfies strict alternation
`0 < s * (-1)^j * eval (x j)` on `t + 1` positive nodes: the minimum signed amplitude is a lower
bound on `max_j |p(x_j)|` for every competing residual polynomial `p`. -/
theorem chebyshevResidualPoly_inf_le_sup_of_alternating {t : ℕ} (ht : 1 ≤ t) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {x : Fin (t + 1) → ℝ} (hx : StrictMono x)
    (hx_pos : ∀ j : Fin (t + 1), 0 < x j) {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ))
    {p : Polynomial ℝ} (hp_deg : p.natDegree ≤ t) (hp_zero : p.eval 0 = 1) :
    Finset.univ.inf' Finset.univ_nonempty
      (fun j : Fin (t + 1) ↦
        s * (-1 : ℝ) ^ (j : ℕ) * (Polynomial.chebyshevResidualPoly t a b).eval (x j)) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (t + 1) ↦ |p.eval (x j)|) := by
  refine le_finset_sup'_of_alternating_nodes
    (Polynomial.natDegree_chebyshevResidualPoly ht ha hab).le
    (Polynomial.chebyshevResidualPoly_eval_zero ht ha hab)
    hp_deg hp_zero hx hx_pos hs (fun j ↦ ?_)
  exact Finset.inf'_le
    (fun k : Fin (t + 1) ↦
      s * (-1 : ℝ) ^ (k : ℕ) * (Polynomial.chebyshevResidualPoly t a b).eval (x k))
    (Finset.mem_univ j)

/-- Existence of a Chebyshev extremal node `shiftedChebExtremum t a b j` at which any polynomial
`p` with `p.natDegree ≤ t` and `p.eval 0 = 1` satisfies
`T_t((b + a) / (b - a))⁻¹ ≤ |p.eval (shiftedChebExtremum t a b j)|`. -/
theorem exists_shiftedChebExtremum_le_abs_eval {t : ℕ} (ht : 1 ≤ t) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {p : Polynomial ℝ} (hp_deg : p.natDegree ≤ t) (hp_zero : p.eval 0 = 1) :
    ∃ j : Fin (t + 1),
      ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹ ≤
        |p.eval (shiftedChebExtremum t a b j)| := by
  refine chebyshevResidualPoly_gap_lower_bound ht ha hab
    (strictMono_shiftedChebExtremum ht hab)
    (fun j ↦ shiftedChebExtremum_pos t ha hab.le j)
    (s := (1 : ℝ)) (Or.inr rfl) (fun j ↦ ?_) hp_deg hp_zero
  rw [chebyshevResidualPoly_eval_shiftedChebExtremum ht hab j]
  have hsq : ((-1 : ℝ) ^ (j : ℕ)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have heq : 1 * (-1 : ℝ) ^ (j : ℕ) *
      ((-1 : ℝ) ^ (j : ℕ) * ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹) =
      ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹ := by
    calc
      1 * (-1 : ℝ) ^ (j : ℕ) *
          ((-1 : ℝ) ^ (j : ℕ) * ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹)
        = ((-1 : ℝ) ^ (j : ℕ)) ^ 2 *
            ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹ := by ring
      _ = ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹ := by
          rw [hsq, one_mul]
  exact heq.ge

/-- Minimax pointwise lower bound on `[a, b]`: for `1 ≤ t`, `0 < a < b`, and any polynomial `p`
with `p.natDegree ≤ t` and `p.eval 0 = 1`, there exists `x ∈ [a, b]` with
`T_t((b + a) / (b - a))⁻¹ ≤ |p.eval x|`. -/
theorem chebyshevResidualPoly_le_sup_of_eval_zero {t : ℕ} (ht : 1 ≤ t) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {p : Polynomial ℝ} (hp_deg : p.natDegree ≤ t) (hp_zero : p.eval 0 = 1) :
    ∃ x ∈ Set.Icc a b,
      ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹ ≤ |p.eval x| := by
  obtain ⟨j, hj⟩ := exists_shiftedChebExtremum_le_abs_eval ht ha hab hp_deg hp_zero
  exact ⟨shiftedChebExtremum t a b j, shiftedChebExtremum_mem_Icc t hab.le j, hj⟩

private lemma bddAbove_abs_eval_image (p : Polynomial ℝ) (a b : ℝ) :
    BddAbove ((fun x : ℝ ↦ |p.eval x|) '' Set.Icc a b) :=
  (isCompact_Icc.image_of_continuousOn p.continuousOn.abs).bddAbove

/-- Supremum lower bound on `[a, b]`: for `1 ≤ t`, `0 < a < b`, and any polynomial `p` with
`p.natDegree ≤ t` and `p.eval 0 = 1`,
`T_t((b + a) / (b - a))⁻¹ ≤ sSup ((fun x ↦ |p.eval x|) '' Set.Icc a b)`. -/
theorem inv_T_eval_ratio_le_sSup_abs_eval {t : ℕ} (ht : 1 ≤ t) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {p : Polynomial ℝ} (hp_deg : p.natDegree ≤ t) (hp_zero : p.eval 0 = 1) :
    ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹ ≤
      sSup ((fun x : ℝ ↦ |p.eval x|) '' Set.Icc a b) := by
  obtain ⟨x, hx, hle⟩ := chebyshevResidualPoly_le_sup_of_eval_zero ht ha hab hp_deg hp_zero
  exact hle.trans (le_csSup (bddAbove_abs_eval_image p a b) ⟨x, hx, rfl⟩)

/-- Exact supremum value of `|chebyshevResidualPoly t a b|` on `[a, b]`:
`sSup ((fun x ↦ |(chebyshevResidualPoly t a b).eval x|) '' Set.Icc a b) =
T_t((b + a) / (b - a))⁻¹`. -/
theorem sSup_abs_eval_chebyshevResidualPoly_eq {t : ℕ} (ht : 1 ≤ t) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    sSup ((fun x : ℝ ↦ |(Polynomial.chebyshevResidualPoly t a b).eval x|) '' Set.Icc a b) =
      ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨|(Polynomial.chebyshevResidualPoly t a b).eval a|, a,
        ⟨le_rfl, hab.le⟩, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Polynomial.abs_eval_chebyshevResidualPoly_le ht ha hab hx
  · exact inv_T_eval_ratio_le_sSup_abs_eval ht ha hab
      (Polynomial.natDegree_chebyshevResidualPoly ht ha hab).le
      (Polynomial.chebyshevResidualPoly_eval_zero ht ha hab)

/-- Uniqueness of the Chebyshev minimax polynomial on `[a, b]`: if `p` satisfies
`p.natDegree ≤ t`, `p.eval 0 = 1`, and `|p.eval x| ≤ T_t((b + a) / (b - a))⁻¹` at every
extremal node `shiftedChebExtremum t a b j`, then `p = chebyshevResidualPoly t a b`. -/
theorem eq_chebyshevResidualPoly_of_le_at_extrema {t : ℕ} (ht : 1 ≤ t) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {p : Polynomial ℝ} (hp_deg : p.natDegree ≤ t) (hp_zero : p.eval 0 = 1)
    (hle : ∀ j : Fin (t + 1),
      |p.eval (shiftedChebExtremum t a b j)| ≤
        ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹) :
    p = Polynomial.chebyshevResidualPoly t a b := by
  let x : Fin (t + 1) → ℝ := shiftedChebExtremum t a b
  have hx : StrictMono x := strictMono_shiftedChebExtremum ht hab
  have hx_pos : ∀ j : Fin (t + 1), 0 < x j := fun j ↦ shiftedChebExtremum_pos t ha hab.le j
  let r : Polynomial ℝ := Polynomial.chebyshevResidualPoly t a b - p
  have hr_zero : r.eval 0 = 0 := by
    simp [r, Polynomial.chebyshevResidualPoly_eval_zero ht ha hab, hp_zero]
  have hr_deg : r.natDegree ≤ t :=
    (Polynomial.natDegree_sub_le _ p).trans
      (max_le (Polynomial.natDegree_chebyshevResidualPoly ht ha hab).le hp_deg)
  have hr_alt : ∀ j : Fin (t + 1), 0 ≤ (1 : ℝ) * (-1 : ℝ) ^ (j : ℕ) * r.eval (x j) := by
    intro j
    have hcheb := chebyshevResidualPoly_eval_shiftedChebExtremum ht hab j
    have hpow2 : (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (j : ℕ) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hp_bound : (-1 : ℝ) ^ (j : ℕ) * p.eval (x j) ≤
        ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹ :=
      (le_abs_self _).trans (by
        simpa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using hle j)
    have hsub : (1 : ℝ) * (-1 : ℝ) ^ (j : ℕ) * r.eval (x j) =
        ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹ -
          (-1 : ℝ) ^ (j : ℕ) * p.eval (x j) := by
      simp only [r, Polynomial.eval_sub, x, hcheb]
      calc
        1 * (-1 : ℝ) ^ (j : ℕ) *
            ((-1 : ℝ) ^ (j : ℕ) * ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹ -
              p.eval (shiftedChebExtremum t a b j))
          = ((-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (j : ℕ)) *
              ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹ -
              (-1 : ℝ) ^ (j : ℕ) * p.eval (shiftedChebExtremum t a b j) := by ring
        _ = ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹ -
              (-1 : ℝ) ^ (j : ℕ) * p.eval (shiftedChebExtremum t a b j) := by
            rw [hpow2, one_mul]
    linarith
  have hr0 : r = 0 :=
    eq_zero_of_eval_zero_of_alternating_nonneg hr_deg hr_zero hx hx_pos one_ne_zero hr_alt
  exact (sub_eq_zero.mp hr0).symm

/-- Uniqueness of the Chebyshev minimax polynomial on `[a, b]` from the uniform bound
`sSup ((fun x ↦ |p.eval x|) '' Set.Icc a b) ≤ T_t((b + a) / (b - a))⁻¹`. -/
theorem eq_chebyshevResidualPoly_of_sSup_le {t : ℕ} (ht : 1 ≤ t) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {p : Polynomial ℝ} (hp_deg : p.natDegree ≤ t) (hp_zero : p.eval 0 = 1)
    (hle : sSup ((fun x : ℝ ↦ |p.eval x|) '' Set.Icc a b) ≤
      ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹) :
    p = Polynomial.chebyshevResidualPoly t a b := by
  refine eq_chebyshevResidualPoly_of_le_at_extrema ht ha hab hp_deg hp_zero fun j ↦ ?_
  have hmem : |p.eval (shiftedChebExtremum t a b j)| ∈
      (fun x : ℝ ↦ |p.eval x|) '' Set.Icc a b :=
    ⟨shiftedChebExtremum t a b j, shiftedChebExtremum_mem_Icc t hab.le j, rfl⟩
  exact (le_csSup (bddAbove_abs_eval_image p a b) hmem).trans hle

/-- Membership equivalence in `Polynomial.residualPolySet ℝ t` in terms of `natDegree ≤ t` and
`p.eval 0 = 1`. -/
theorem mem_residualPolySet_iff_natDegree {t : ℕ} {p : Polynomial ℝ} :
    p ∈ Polynomial.residualPolySet ℝ t ↔ p.natDegree ≤ t ∧ p.eval 0 = 1 := by
  rw [Polynomial.mem_residualPolySet_iff, Polynomial.mem_degreeLE]
  constructor
  · rintro ⟨hdeg, hzero⟩
    exact ⟨Polynomial.natDegree_le_of_degree_le hdeg, hzero⟩
  · rintro ⟨hdeg, hzero⟩
    exact ⟨Polynomial.degree_le_of_natDegree_le hdeg, hzero⟩

/-- Residual polynomial factored over `t` real stepsizes `η : Fin t → ℝ`:
$f_t(\lambda) = \prod_{k=0}^{t-1} (1 - \eta_k \lambda)$. -/
noncomputable def stepsizeProdPoly (t : ℕ) (η : Fin t → ℝ) : Polynomial ℝ :=
  ∏ k : Fin t, (1 - Polynomial.C (η k) * Polynomial.X)

/-- Definitional expansion of `stepsizeProdPoly`. -/
theorem stepsizeProdPoly_def (t : ℕ) (η : Fin t → ℝ) :
    stepsizeProdPoly t η = ∏ k : Fin t, (1 - Polynomial.C (η k) * Polynomial.X) := rfl

/-- Pointwise evaluation formula for `stepsizeProdPoly`. -/
@[simp, grind =]
theorem stepsizeProdPoly_eval (t : ℕ) (η : Fin t → ℝ) (x : ℝ) :
    (stepsizeProdPoly t η).eval x = ∏ k : Fin t, (1 - η k * x) := by
  rw [stepsizeProdPoly_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp

/-- Normalization at the origin: `(stepsizeProdPoly t η).eval 0 = 1`. -/
@[grind =]
theorem stepsizeProdPoly_eval_zero (t : ℕ) (η : Fin t → ℝ) :
    (stepsizeProdPoly t η).eval 0 = 1 := by
  simp

/-- Degree bound for `stepsizeProdPoly`: `(stepsizeProdPoly t η).natDegree ≤ t`. -/
theorem natDegree_stepsizeProdPoly_le (t : ℕ) (η : Fin t → ℝ) :
    (stepsizeProdPoly t η).natDegree ≤ t := by
  rw [stepsizeProdPoly_def]
  calc
    (∏ k : Fin t, (1 - Polynomial.C (η k) * Polynomial.X)).natDegree
      ≤ ∑ k : Fin t, (1 - Polynomial.C (η k) * Polynomial.X).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _k : Fin t, 1 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    _ = t := by simp

/-- Every real-stepsize product polynomial belongs to `Polynomial.residualPolySet ℝ t`. -/
theorem stepsizeProdPoly_mem_residualPolySet (t : ℕ) (η : Fin t → ℝ) :
    stepsizeProdPoly t η ∈ Polynomial.residualPolySet ℝ t :=
  mem_residualPolySet_iff_natDegree.mpr
    ⟨natDegree_stepsizeProdPoly_le t η, stepsizeProdPoly_eval_zero t η⟩

/-- Exact real-stepsize factorization of `chebyshevResidualPoly t a b` over `Fin t` using
`Polynomial.chebyshevWeight t a b`. -/
theorem chebyshevResidualPoly_eq_stepsizeProdPoly {t : ℕ} (ht : 1 ≤ t) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    Polynomial.chebyshevResidualPoly t a b =
      stepsizeProdPoly t (fun k : Fin t ↦ Polynomial.chebyshevWeight t a b (k : ℕ)) := by
  rw [Polynomial.chebyshevResidualPoly_eq_prod ht ha hab, stepsizeProdPoly_def,
    Fin.prod_univ_eq_prod_range (fun k ↦ 1 - Polynomial.C (Polynomial.chebyshevWeight t a b k) *
      Polynomial.X) t]

/-- Lower bound for any real stepsize schedule `η : Fin t → ℝ` on `[a, b]`:
`T_t((b + a) / (b - a))⁻¹ ≤ sSup ((fun x ↦ |∏ k, (1 - η k * x)|) '' Set.Icc a b)`. -/
theorem inv_T_eval_ratio_le_sSup_stepsizeProd {t : ℕ} (ht : 1 ≤ t) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (η : Fin t → ℝ) :
    ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹ ≤
      sSup ((fun x : ℝ ↦ |∏ k : Fin t, (1 - η k * x)|) '' Set.Icc a b) := by
  have h := inv_T_eval_ratio_le_sSup_abs_eval ht ha hab (natDegree_stepsizeProdPoly_le t η)
    (stepsizeProdPoly_eval_zero t η)
  simpa only [stepsizeProdPoly_eval] using h

/-- **Minimax optimality of the shifted Chebyshev residual polynomial**:
for `1 ≤ t` and `0 < a < b`,
1. `chebyshevResidualPoly t a b ∈ residualPolySet ℝ t` achieves supremum norm
   `T_t((b + a) / (b - a))⁻¹` on `[a, b]`,
2. every `p ∈ residualPolySet ℝ t` has supremum norm at least `T_t((b + a) / (b - a))⁻¹`, with
   equality only for `p = chebyshevResidualPoly t a b`,
3. the infimum over `residualPolySet ℝ t` equals `T_t((b + a) / (b - a))⁻¹`, and
4. the infimum over real stepsize schedules `η : Fin t → ℝ` equals the polynomial infimum and is
   attained by the reciprocal Chebyshev root weights `chebyshevWeight t a b`. -/
theorem prop_chebyshev_minimax {t : ℕ} (ht : 1 ≤ t) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let M_c : ℝ := ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹
    let polySup : Polynomial ℝ → ℝ := fun p ↦ sSup ((fun x : ℝ ↦ |p.eval x|) '' Set.Icc a b)
    let stepSup : (Fin t → ℝ) → ℝ :=
      fun η ↦ sSup ((fun x : ℝ ↦ |∏ k : Fin t, (1 - η k * x)|) '' Set.Icc a b)
    Polynomial.chebyshevResidualPoly t a b ∈ Polynomial.residualPolySet ℝ t ∧
    polySup (Polynomial.chebyshevResidualPoly t a b) = M_c ∧
    (∀ p ∈ Polynomial.residualPolySet ℝ t, M_c ≤ polySup p) ∧
    (∀ p ∈ Polynomial.residualPolySet ℝ t,
      polySup p = M_c → p = Polynomial.chebyshevResidualPoly t a b) ∧
    sInf (polySup '' Polynomial.residualPolySet ℝ t) = M_c ∧
    (⨅ η : Fin t → ℝ, stepSup η) = sInf (polySup '' Polynomial.residualPolySet ℝ t) ∧
    stepSup (fun k : Fin t ↦ Polynomial.chebyshevWeight t a b (k : ℕ)) = M_c := by
  dsimp only
  set M_c : ℝ := ((Polynomial.Chebyshev.T ℝ t).eval ((b + a) / (b - a)))⁻¹
  let polySup : Polynomial ℝ → ℝ := fun p ↦ sSup ((fun x : ℝ ↦ |p.eval x|) '' Set.Icc a b)
  let stepSup : (Fin t → ℝ) → ℝ :=
    fun η ↦ sSup ((fun x : ℝ ↦ |∏ k : Fin t, (1 - η k * x)|) '' Set.Icc a b)
  have hmem : Polynomial.chebyshevResidualPoly t a b ∈ Polynomial.residualPolySet ℝ t :=
    Polynomial.chebyshevResidualPoly_mem_residualPolySet ht ha hab
  have hval : polySup (Polynomial.chebyshevResidualPoly t a b) = M_c :=
    sSup_abs_eval_chebyshevResidualPoly_eq ht ha hab
  have hmin : ∀ p ∈ Polynomial.residualPolySet ℝ t, M_c ≤ polySup p := fun p hp ↦ by
    obtain ⟨hp_deg, hp_zero⟩ := mem_residualPolySet_iff_natDegree.mp hp
    exact inv_T_eval_ratio_le_sSup_abs_eval ht ha hab hp_deg hp_zero
  have huniq : ∀ p ∈ Polynomial.residualPolySet ℝ t,
      polySup p = M_c → p = Polynomial.chebyshevResidualPoly t a b := fun p hp hpeq ↦ by
    obtain ⟨hp_deg, hp_zero⟩ := mem_residualPolySet_iff_natDegree.mp hp
    exact eq_chebyshevResidualPoly_of_sSup_le ht ha hab hp_deg hp_zero hpeq.le
  have hsInf : sInf (polySup '' Polynomial.residualPolySet ℝ t) = M_c := by
    refine le_antisymm ?_ ?_
    · have hbdd : BddBelow (polySup '' Polynomial.residualPolySet ℝ t) := by
        refine ⟨M_c, ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        exact hmin p hp
      exact csInf_le hbdd ⟨Polynomial.chebyshevResidualPoly t a b, hmem, hval⟩
    · refine le_csInf ⟨polySup (Polynomial.chebyshevResidualPoly t a b),
          Polynomial.chebyshevResidualPoly t a b, hmem, rfl⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hmin p hp
  let ηStar : Fin t → ℝ := fun k ↦ Polynomial.chebyshevWeight t a b (k : ℕ)
  have hηStar : stepSup ηStar = M_c := by
    have heq : stepSup ηStar = polySup (stepsizeProdPoly t ηStar) := by
      simp only [stepSup, polySup, stepsizeProdPoly_eval]
    rw [heq, ← chebyshevResidualPoly_eq_stepsizeProdPoly ht ha hab]
    exact hval
  have hiInf : (⨅ η : Fin t → ℝ, stepSup η) = M_c := by
    refine le_antisymm ?_ ?_
    · have hbdd : BddBelow (Set.range stepSup) := by
        refine ⟨M_c, ?_⟩
        rintro _ ⟨η, rfl⟩
        exact inv_T_eval_ratio_le_sSup_stepsizeProd ht ha hab η
      exact (ciInf_le hbdd ηStar).trans hηStar.le
    · exact le_ciInf fun η ↦ inv_T_eval_ratio_le_sSup_stepsizeProd ht ha hab η
  exact ⟨hmem, hval, hmin, huniq, hsInf, hiInf.trans hsInf.symm, hηStar⟩

end MinimaxOptimality

/-! ### 4. Hyperbolic Chebyshev Formula and Rate Bounds -/

section HyperbolicBounds

/-- Exact hyperbolic/Laurent identity for Chebyshev polynomials of the first kind: for `u ≠ 0`,
`T_t((u + u⁻¹) / 2) = (u^t + (u⁻¹)^t) / 2`. -/
theorem T_eval_add_inv_div_two (t : ℕ) {u : ℝ} (hu : u ≠ 0) :
    (Polynomial.Chebyshev.T ℝ t).eval ((u + u⁻¹) / 2) = (u ^ t + (u⁻¹) ^ t) / 2 := by
  induction t using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hT : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.T ℝ (k : ℤ) := by
      simp [Nat.cast_add]
    rw [hT, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, ih0, ih1]
    have h1 : u * (u⁻¹) ^ (k + 1) = (u⁻¹) ^ k := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
    have h2 : u⁻¹ * u ^ (k + 1) = u ^ k := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hu, one_mul]
    calc
      2 * ((u + u⁻¹) / 2) * ((u ^ (k + 1) + (u⁻¹) ^ (k + 1)) / 2) - (u ^ k + (u⁻¹) ^ k) / 2
        = (u ^ (k + 2) + u * (u⁻¹) ^ (k + 1) + u⁻¹ * u ^ (k + 1) + (u⁻¹) ^ (k + 2) -
            u ^ k - (u⁻¹) ^ k) / 2 := by ring
      _ = (u ^ (k + 2) + (u⁻¹) ^ (k + 2)) / 2 := by rw [h1, h2]; ring

private lemma kappa_u_spec {κ : ℝ} (hκ : 1 < κ) :
    let u : ℝ := (Real.sqrt κ + 1) / (Real.sqrt κ - 1)
    1 < u ∧ u⁻¹ = (Real.sqrt κ - 1) / (Real.sqrt κ + 1) ∧
    1 - 2 / (Real.sqrt κ + 1) = u⁻¹ ∧ (u + u⁻¹) / 2 = (κ + 1) / (κ - 1) := by
  have hκ_pos : 0 < κ := lt_trans zero_lt_one hκ
  have hsqrt_gt : 1 < Real.sqrt κ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hκ
  have hsub_pos : 0 < Real.sqrt κ - 1 := sub_pos.mpr hsqrt_gt
  have hadd_pos : 0 < Real.sqrt κ + 1 := by linarith
  let u : ℝ := (Real.sqrt κ + 1) / (Real.sqrt κ - 1)
  have hu_gt_one : 1 < u := (one_lt_div hsub_pos).mpr (by linarith)
  have hu_inv : u⁻¹ = (Real.sqrt κ - 1) / (Real.sqrt κ + 1) := by
    simp only [u, inv_div]
  have hrate : 1 - 2 / (Real.sqrt κ + 1) = u⁻¹ := by
    rw [hu_inv]
    field_simp [hadd_pos.ne']
    ring
  have harg : (u + u⁻¹) / 2 = (κ + 1) / (κ - 1) := by
    rw [hu_inv]
    dsimp only [u]
    have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ_pos.le
    have hκsub : κ - 1 ≠ 0 := by linarith
    field_simp [hsub_pos.ne', hadd_pos.ne', hκsub]
    calc
      ((Real.sqrt κ + 1) ^ 2 + (Real.sqrt κ - 1) ^ 2) * (κ - 1)
        = 2 * (Real.sqrt κ ^ 2 + 1) * (κ - 1) := by ring
      _ = 2 * (κ + 1) * (Real.sqrt κ ^ 2 - 1) := by rw [hsq]
      _ = (Real.sqrt κ + 1) * (Real.sqrt κ - 1) * 2 * (κ + 1) := by ring
  exact ⟨hu_gt_one, hu_inv, hrate, harg⟩

/-- Exact radical formula for `T_t((κ + 1) / (κ - 1))` when `1 < κ`:
$T_t\bigl(\frac{\kappa + 1}{\kappa - 1}\bigr) = \frac{1}{2}\left[\left(\frac{\sqrt{\kappa} +
1}{\sqrt{\kappa} - 1}\right)^t + \left(\frac{\sqrt{\kappa} - 1}{\sqrt{\kappa} +
1}\right)^t\right]$. -/
theorem T_eval_kappa_ratio (t : ℕ) {κ : ℝ} (hκ : 1 < κ) :
    (Polynomial.Chebyshev.T ℝ t).eval ((κ + 1) / (κ - 1)) =
      (((Real.sqrt κ + 1) / (Real.sqrt κ - 1)) ^ t +
        ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ t) / 2 := by
  obtain ⟨hu_gt_one, hu_inv, _, harg⟩ := kappa_u_spec hκ
  have hu_ne : ((Real.sqrt κ + 1) / (Real.sqrt κ - 1)) ≠ 0 :=
    (lt_trans zero_lt_one hu_gt_one).ne'
  rw [← harg, T_eval_add_inv_div_two t hu_ne, hu_inv]

private lemma inv_T_eval_kappa_eq (t : ℕ) {κ : ℝ} (hκ : 1 < κ) :
    let u : ℝ := (Real.sqrt κ + 1) / (Real.sqrt κ - 1)
    ((Polynomial.Chebyshev.T ℝ t).eval ((κ + 1) / (κ - 1)))⁻¹ = ((u ^ t + (u⁻¹) ^ t) / 2)⁻¹ ∧
    1 - 2 / (Real.sqrt κ + 1) = u⁻¹ ∧
    1 < u := by
  obtain ⟨hu_gt_one, hu_inv, hrate, _⟩ := kappa_u_spec hκ
  refine ⟨?_, hrate, hu_gt_one⟩
  rw [T_eval_kappa_ratio t hκ, hu_inv]

/-- Exponential upper bound on the inverse Chebyshev factor for `1 < κ`:
$T_t\bigl(\frac{\kappa + 1}{\kappa - 1}\bigr)^{-1} \le 2\left(1 - \frac{2}{\sqrt{\kappa} +
1}\right)^t$. -/
theorem inv_T_eval_kappa_ratio_le (t : ℕ) {κ : ℝ} (hκ : 1 < κ) :
    ((Polynomial.Chebyshev.T ℝ t).eval ((κ + 1) / (κ - 1)))⁻¹ ≤
      2 * (1 - 2 / (Real.sqrt κ + 1)) ^ t := by
  obtain ⟨hTeq, hrate, hu_gt⟩ := inv_T_eval_kappa_eq t hκ
  have hu_pos : 0 < (Real.sqrt κ + 1) / (Real.sqrt κ - 1) := lt_trans zero_lt_one hu_gt
  rw [hTeq, hrate]
  set u : ℝ := (Real.sqrt κ + 1) / (Real.sqrt κ - 1)
  have hhalf_pos : 0 < u ^ t / 2 := half_pos (pow_pos hu_pos t)
  have hle : u ^ t / 2 ≤ (u ^ t + (u⁻¹) ^ t) / 2 := by
    have hinv_nn : 0 ≤ (u⁻¹) ^ t := pow_nonneg (inv_nonneg.mpr hu_pos.le) t
    linarith
  have hrhs : (u ^ t / 2)⁻¹ = 2 * (u⁻¹) ^ t := by
    rw [inv_div, div_eq_mul_inv, inv_pow, mul_comm]
  exact (inv_anti₀ hhalf_pos hle).trans_eq hrhs

/-- Lower bound on the inverse Chebyshev factor for `1 < κ`:
$\left(1 - \frac{2}{\sqrt{\kappa} + 1}\right)^t \le T_t\bigl(\frac{\kappa + 1}{\kappa -
1}\bigr)^{-1}$. -/
theorem inv_T_eval_kappa_ratio_ge (t : ℕ) {κ : ℝ} (hκ : 1 < κ) :
    (1 - 2 / (Real.sqrt κ + 1)) ^ t ≤
      ((Polynomial.Chebyshev.T ℝ t).eval ((κ + 1) / (κ - 1)))⁻¹ := by
  obtain ⟨hTeq, hrate, hu_gt⟩ := inv_T_eval_kappa_eq t hκ
  have hu_pos : 0 < (Real.sqrt κ + 1) / (Real.sqrt κ - 1) := lt_trans zero_lt_one hu_gt
  rw [hTeq, hrate]
  set u : ℝ := (Real.sqrt κ + 1) / (Real.sqrt κ - 1)
  have hpow_le : (u⁻¹) ^ t ≤ u ^ t :=
    (pow_le_one₀ (inv_nonneg.mpr hu_pos.le) (inv_le_one_of_one_le₀ hu_gt.le)).trans
      (one_le_pow₀ hu_gt.le)
  have hsum_pos : 0 < (u ^ t + (u⁻¹) ^ t) / 2 :=
    half_pos (add_pos (pow_pos hu_pos t) (pow_pos (inv_pos.mpr hu_pos) t))
  have hinv := inv_anti₀ hsum_pos (show (u ^ t + (u⁻¹) ^ t) / 2 ≤ u ^ t by linarith)
  rwa [← inv_pow] at hinv

/-- Strict lower bound on the inverse Chebyshev factor for `1 ≤ t` and `1 < κ`:
$\left(1 - \frac{2}{\sqrt{\kappa} + 1}\right)^t < T_t\bigl(\frac{\kappa + 1}{\kappa -
1}\bigr)^{-1}$. -/
theorem lt_inv_T_eval_kappa_ratio {t : ℕ} (ht : 1 ≤ t) {κ : ℝ} (hκ : 1 < κ) :
    (1 - 2 / (Real.sqrt κ + 1)) ^ t <
      ((Polynomial.Chebyshev.T ℝ t).eval ((κ + 1) / (κ - 1)))⁻¹ := by
  obtain ⟨hTeq, hrate, hu_gt⟩ := inv_T_eval_kappa_eq t hκ
  have hu_pos : 0 < (Real.sqrt κ + 1) / (Real.sqrt κ - 1) := lt_trans zero_lt_one hu_gt
  rw [hTeq, hrate]
  set u : ℝ := (Real.sqrt κ + 1) / (Real.sqrt κ - 1)
  have hpow_lt_one : (u⁻¹) ^ t < 1 :=
    pow_lt_one₀ (inv_nonneg.mpr hu_pos.le) (inv_lt_one_of_one_lt₀ hu_gt) (by omega)
  have hone_lt_pow : 1 < u ^ t := one_lt_pow₀ hu_gt (by omega)
  have hsum_pos : 0 < (u ^ t + (u⁻¹) ^ t) / 2 :=
    half_pos (add_pos (pow_pos hu_pos t) (pow_pos (inv_pos.mpr hu_pos) t))
  have hinv := inv_strictAnti₀ hsum_pos (show (u ^ t + (u⁻¹) ^ t) / 2 < u ^ t by linarith)
  rwa [← inv_pow] at hinv

/-- Exponential convergence bound for `chebyshevResidualPoly t a b` on `[a, b]` in terms of the
condition number `κ = b / a`:
$|(r_t)(\mu)| \le 2\left(1 - \frac{2}{\sqrt{b/a} + 1}\right)^t$ for all $\mu \in [a, b]$. -/
theorem abs_eval_chebyshevResidualPoly_le_kappa {t : ℕ} (ht : 1 ≤ t) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {μ : ℝ} (hμ : μ ∈ Set.Icc a b) :
    |(Polynomial.chebyshevResidualPoly t a b).eval μ| ≤
      2 * (1 - 2 / (Real.sqrt (b / a) + 1)) ^ t := by
  have hκ : 1 < b / a := (one_lt_div ha).mpr hab
  have hratio : (b + a) / (b - a) = (b / a + 1) / (b / a - 1) := by
    field_simp [ha.ne']
  have h1 := Polynomial.abs_eval_chebyshevResidualPoly_le ht ha hab hμ
  rw [hratio] at h1
  exact h1.trans (inv_T_eval_kappa_ratio_le t hκ)

end HyperbolicBounds

end Papers.arxiv_2412_21068
