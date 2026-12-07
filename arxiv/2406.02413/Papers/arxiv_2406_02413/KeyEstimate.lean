module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "Variance-Reduced Fast
   Krasnoselkii-Mann Methods for Finite-Sum Root-Finding Problems", arXiv:2406.02413 (v4),
   https://arxiv.org/abs/2406.02413. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02413.Defs

import Mathlib.MeasureTheory.Function.Holder

/-!
# Lyapunov Functions and One-Iteration Descent Estimate for `(VFKM)`

This module defines the convergence constants, inertial/stepsize schedules, and one-iteration
Lyapunov functions $\mathcal{Q}_k$, $\mathcal{L}_k$, and $\mathcal{E}_k$ for `(VFKM)`, proving
`le:bound_Qk`, `le:bound_Lk`, and `le:AVFR4NE_key_estimate` together with its sublinear-schedule
specialization.

## Main declarations

- Constants and schedules (`eq:AVFR4NE_constants`, `eq:AVFR4NE_para_update2`):
  `betaBarSublinear`, `lambdaSublinear`, `psiSublinear`, `sublinearC0`, `sublinearC1`,
  `sublinearC2`, `sublinearC3`, `sublinearTheta`, `sublinearGamma`, `sublinearEta`, `sublinearT`,
  `lambdaSublinearK`.
- Lyapunov functions and one-iteration descent (`le:bound_Qk`, `le:bound_Lk`,
  `le:AVFR4NE_key_estimate`): `qkLyap`, `lkLyap`, `ecLyap`, `le_bound_Qk`, `le_bound_Lk`,
  `weighted_delta_condExp_le`, `scaled_delta_telescope_ae`, `le_AVFR4NE_key_estimate`,
  `ecLyap_ae_descent`.

## Source correspondence

- `AVFR4NE_MOR2025_R2.tex` (`arXiv:2406.02413v4`), `le:AVFR4NE_key_estimate`,
  `eq:AVFR4NE_constants`, `eq:AVFR4NE_para_update2`, `le:bound_Qk`, and `le:bound_Lk`.

## Formalization notes

- `betaBarSublinear` uses the un-capped threshold $\rho / ([\rho + (r+1)(\Theta + \hat{\Theta})]L)$,
  omitting the $\frac{1}{(r+1)L}$ branch from $\bar{\beta} := \min\{\cdot, \frac{1}{(r+1)L}\}$ in
  `eq:AVFR4NE_constants` of `arXiv:2406.02413v4`. Since `le_AVFR4NE_auxiliary_lemma2` in
  `SublinearRate.lean` proves the $Z_k$ bound unconditionally for all $0 < \beta \le L^{-1}$, this
  strictly strengthens `th_AVFR4NE_convergence`, `th_AVFR4NE_as_convergence`, and
  `th_AVFR4NI_convergence_*` relative to `v4`'s $\min$-capped $\bar{\beta}$ and enables
  `co_SAGA_complexity` at the boundary $b = 4 n^{2/3}$ where $\beta = \frac{1}{4L}$.
-/

namespace Papers.arxiv_2406_02413

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

public section

/-! ### Constants and Parameter Schedules (`eq:AVFR4NE_constants`, `eq:AVFR4NE_para_update2`) -/

/-- Un-capped upper stepsize threshold $\rho / ([\rho + (r + 1)(\Theta + \hat{\Theta})] L)$ for
sublinear convergence of `(VFKM)`. Relative to `eq:AVFR4NE_constants` in `arXiv:2406.02413v4`
($\bar{\beta} := \min\{\rho / ([\rho + (r + 1)(\Theta + \hat{\Theta})] L),\, 1 / ((r + 1) L)\}$),
this omits the $1 / ((r + 1) L)$ cap, strictly strengthening the resulting convergence theorems and
allowing $\beta = 1 / (4 L)$ at the $b = 4 n^{2/3}$ boundary of `co:SAGA_complexity`. -/
noncomputable def betaBarSublinear (r rho theta thetaHat L : ℝ) : ℝ :=
  rho / ((rho + (r + 1) * (theta + thetaHat)) * L)

theorem betaBarSublinear_def (r rho theta thetaHat L : ℝ) :
    betaBarSublinear r rho theta thetaHat L =
      rho / ((rho + (r + 1) * (theta + thetaHat)) * L) := by rfl

/-- Uniform descent coefficient $\Lambda$ (`eq:AVFR4NE_constants`) for `k ≥ 1`. -/
noncomputable def lambdaSublinear (r rho theta thetaHat L beta : ℝ) : ℝ :=
  4 * beta * (rho - (rho + (r + 1) * (theta + thetaHat)) * L * beta) / (L * rho * (r + 1))

theorem lambdaSublinear_def (r rho theta thetaHat L beta : ℝ) :
    lambdaSublinear r rho theta thetaHat L beta =
      4 * beta * (rho - (rho + (r + 1) * (theta + thetaHat)) * L * beta) /
        (L * rho * (r + 1)) := by rfl

/-- Auxiliary constant $\psi$ (`eq:AVFR4NE_constants`). -/
noncomputable def psiSublinear (r rho theta thetaHat L beta : ℝ) : ℝ :=
  4 * beta ^ 2 * (theta + thetaHat) / (rho * lambdaSublinear r rho theta thetaHat L beta)

theorem psiSublinear_def (r rho theta thetaHat L beta : ℝ) :
    psiSublinear r rho theta thetaHat L beta =
      4 * beta ^ 2 * (theta + thetaHat) /
        (rho * lambdaSublinear r rho theta thetaHat L beta) := by rfl

/-- Constant $C_0$ (`eq:AVFR4NE_constants`) bounding $\mathcal{E}_0$. -/
noncomputable def sublinearC0 (r L beta : ℝ) : ℝ :=
  r * (1 + 3 * r + 8 * r * L ^ 2 * beta ^ 2)

theorem sublinearC0_def (r L beta : ℝ) :
    sublinearC0 r L beta = r * (1 + 3 * r + 8 * r * L ^ 2 * beta ^ 2) := by rfl

/-- Constant $C_1$ (`eq:AVFR4NE_constants`) bounding $\mathbb{E}[W_k]$. -/
noncomputable def sublinearC1 (r rho theta thetaHat L beta : ℝ) : ℝ :=
  4 * r ^ 2 * (r - 1) * L ^ 2 * beta ^ 2 / (r + 2) +
    (2 / r + psiSublinear r rho theta thetaHat L beta) * sublinearC0 r L beta

theorem sublinearC1_def (r rho theta thetaHat L beta : ℝ) :
    sublinearC1 r rho theta thetaHat L beta =
      4 * r ^ 2 * (r - 1) * L ^ 2 * beta ^ 2 / (r + 2) +
        (2 / r + psiSublinear r rho theta thetaHat L beta) * sublinearC0 r L beta := by rfl

/-- Constant $C_2$ (`eq:AVFR4NE_constants`) bounding $\mathbb{E}[Z_k]$ and
$\mathbb{E}[\|x^{k+1} - x^k\|^2]$. -/
noncomputable def sublinearC2 (r rho theta thetaHat L beta : ℝ) : ℝ :=
  4 * r ^ 2 * L ^ 2 * beta ^ 2 +
    (psiSublinear r rho theta thetaHat L beta + 2 * (r + 2) ^ 2 / r) * sublinearC0 r L beta +
    4 * (r + 2) ^ 2 * sublinearC1 r rho theta thetaHat L beta / (r * (r - 2))

theorem sublinearC2_def (r rho theta thetaHat L beta : ℝ) :
    sublinearC2 r rho theta thetaHat L beta =
      4 * r ^ 2 * L ^ 2 * beta ^ 2 +
        (psiSublinear r rho theta thetaHat L beta + 2 * (r + 2) ^ 2 / r) * sublinearC0 r L beta +
        4 * (r + 2) ^ 2 * sublinearC1 r rho theta thetaHat L beta / (r * (r - 2)) := by rfl

/-- Constant $C_3$ (`eq:AVFR4NE_constants`) bounding $\mathbb{E}[\|G x^k\|^2]$. -/
noncomputable def sublinearC3 (r rho theta thetaHat L beta : ℝ) : ℝ :=
  (r + 2) ^ 2 *
    (sublinearC1 r rho theta thetaHat L beta + sublinearC2 r rho theta thetaHat L beta) /
    (2 * r ^ 2)

theorem sublinearC3_def (r rho theta thetaHat L beta : ℝ) :
    sublinearC3 r rho theta thetaHat L beta =
      (r + 2) ^ 2 *
        (sublinearC1 r rho theta thetaHat L beta + sublinearC2 r rho theta thetaHat L beta) /
        (2 * r ^ 2) := by rfl

/-- Inertial momentum schedule $\theta_k = \frac{k}{k + r + 2}$ (`eq:AVFR4NE_para_update2`). -/
noncomputable def sublinearTheta (r : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) / ((k : ℝ) + r + 2)

theorem sublinearTheta_def (r : ℝ) :
    sublinearTheta r = fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + r + 2) := by rfl

@[simp]
theorem sublinearTheta_apply (r : ℝ) (k : ℕ) :
    sublinearTheta r k = (k : ℝ) / ((k : ℝ) + r + 2) := by rfl

/-- Correction schedule $\gamma_k = \frac{k}{k + r}$ (`eq:AVFR4NE_para_update2`). -/
noncomputable def sublinearGamma (r : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) / ((k : ℝ) + r)

theorem sublinearGamma_def (r : ℝ) :
    sublinearGamma r = fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + r) := by rfl

@[simp]
theorem sublinearGamma_apply (r : ℝ) (k : ℕ) :
    sublinearGamma r k = (k : ℝ) / ((k : ℝ) + r) := by rfl

/-- Stepsize schedule $\eta_k = \frac{2\beta(k + r)}{k + r + 2}$ (`eq:AVFR4NE_para_update2`). -/
noncomputable def sublinearEta (r beta : ℝ) (k : ℕ) : ℝ :=
  2 * beta * ((k : ℝ) + r) / ((k : ℝ) + r + 2)

theorem sublinearEta_def (r beta : ℝ) :
    sublinearEta r beta = fun k : ℕ ↦ 2 * beta * ((k : ℝ) + r) / ((k : ℝ) + r + 2) := by rfl

@[simp]
theorem sublinearEta_apply (r beta : ℝ) (k : ℕ) :
    sublinearEta r beta k = 2 * beta * ((k : ℝ) + r) / ((k : ℝ) + r + 2) := by rfl

/-- Linear weight schedule $t_k = k + r + 1$ (`μ = 1`) in `th:AVFR4NE_convergence`. -/
noncomputable def sublinearT (r : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) + r + 1

theorem sublinearT_def (r : ℝ) :
    sublinearT r = fun k : ℕ ↦ (k : ℝ) + r + 1 := by rfl

@[simp]
theorem sublinearT_apply (r : ℝ) (k : ℕ) :
    sublinearT r k = (k : ℝ) + r + 1 := by rfl

/-- Iteration-dependent coefficient $\Lambda_k$ in `le:AVFR4NE_key_estimate`. -/
noncomputable def lambdaSublinearK (r rho theta thetaHat L beta : ℝ)
    (t : ℕ → ℝ) (mu : ℝ) (k : ℕ) : ℝ :=
  4 * beta * ((t k - r - mu) / (t k - mu) * (L⁻¹ - beta) - beta * (theta + thetaHat) / rho)

theorem lambdaSublinearK_def (r rho theta thetaHat L beta : ℝ) (t : ℕ → ℝ) (mu : ℝ) :
    lambdaSublinearK r rho theta thetaHat L beta t mu =
      fun k ↦ 4 * beta *
        ((t k - r - mu) / (t k - mu) * (L⁻¹ - beta) - beta * (theta + thetaHat) / rho) := by rfl

@[simp]
theorem lambdaSublinearK_apply (r rho theta thetaHat L beta : ℝ) (t : ℕ → ℝ) (mu : ℝ)
    (k : ℕ) :
    lambdaSublinearK r rho theta thetaHat L beta t mu k =
      4 * beta *
        ((t k - r - mu) / (t k - mu) * (L⁻¹ - beta) - beta * (theta + thetaHat) / rho) := by rfl

section ConstantBounds

theorem betaBarSublinear_pos {r rho theta thetaHat L : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (hth : 0 < theta) (htH : 0 ≤ thetaHat) (hL : 0 < L) :
    0 < betaBarSublinear r rho theta thetaHat L := by rw [betaBarSublinear_def]; positivity

theorem betaBarSublinear_lt_inv_L {r rho theta thetaHat L : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (hth : 0 < theta) (htH : 0 ≤ thetaHat) (hL : 0 < L) :
    betaBarSublinear r rho theta thetaHat L < L⁻¹ := by
  rw [betaBarSublinear_def]
  have h1 : 0 < rho + (r + 1) * (theta + thetaHat) := by positivity
  have h2 : 0 < (r + 1) * (theta + thetaHat) := by positivity
  rw [div_lt_iff₀ (mul_pos h1 hL), inv_mul_eq_div, lt_div_iff₀ hL]; nlinarith

theorem lambdaSublinear_pos {r rho theta thetaHat L beta : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (hth : 0 < theta) (htH : 0 ≤ thetaHat) (hL : 0 < L)
    (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L) :
    0 < lambdaSublinear r rho theta thetaHat L beta := by
  rw [lambdaSublinear_def, betaBarSublinear_def] at *
  have h1 : 0 < rho + (r + 1) * (theta + thetaHat) := by positivity
  have hmul : beta * ((rho + (r + 1) * (theta + thetaHat)) * L) < rho :=
    (lt_div_iff₀ (mul_pos h1 hL)).mp hβ_lt
  have hnum : 0 < rho - (rho + (r + 1) * (theta + thetaHat)) * L * beta := by linarith
  positivity

theorem psiSublinear_pos {r rho theta thetaHat L beta : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (hth : 0 < theta) (htH : 0 ≤ thetaHat) (hL : 0 < L)
    (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L) :
    0 < psiSublinear r rho theta thetaHat L beta := by
  rw [psiSublinear_def]
  have hlam := lambdaSublinear_pos hr hrho hth htH hL hβ_pos hβ_lt; positivity

theorem psiSublinear_nonneg {r rho theta thetaHat L beta : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (hth : 0 < theta) (htH : 0 ≤ thetaHat) (hL : 0 < L)
    (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L) :
    0 ≤ psiSublinear r rho theta thetaHat L beta :=
  (psiSublinear_pos hr hrho hth htH hL hβ_pos hβ_lt).le

theorem sublinearC0_pos {r L beta : ℝ} (hr : 0 < r) : 0 < sublinearC0 r L beta := by
  rw [sublinearC0_def]; positivity

theorem sublinearC1_pos {r rho theta thetaHat L beta : ℝ}
    (hr : 1 < r) (hrho : 0 < rho) (hth : 0 < theta) (htH : 0 ≤ thetaHat) (hL : 0 < L)
    (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L) :
    0 < sublinearC1 r rho theta thetaHat L beta := by
  rw [sublinearC1_def]
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hpsi := psiSublinear_pos hr0 hrho hth htH hL hβ_pos hβ_lt
  have hc0 := sublinearC0_pos (L := L) (beta := beta) hr0; positivity

theorem sublinearC2_pos {r rho theta thetaHat L beta : ℝ}
    (hr : 2 < r) (hrho : 0 < rho) (hth : 0 < theta) (htH : 0 ≤ thetaHat) (hL : 0 < L)
    (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L) :
    0 < sublinearC2 r rho theta thetaHat L beta := by
  rw [sublinearC2_def]
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r - 2 := by linarith
  have hpsi := psiSublinear_pos hr0 hrho hth htH hL hβ_pos hβ_lt
  have hc0 := sublinearC0_pos (L := L) (beta := beta) hr0
  have hc1 := sublinearC1_pos (by linarith) hrho hth htH hL hβ_pos hβ_lt; positivity

theorem sublinearC3_pos {r rho theta thetaHat L beta : ℝ}
    (hr : 2 < r) (hrho : 0 < rho) (hth : 0 < theta) (htH : 0 ≤ thetaHat) (hL : 0 < L)
    (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L) :
    0 < sublinearC3 r rho theta thetaHat L beta := by
  rw [sublinearC3_def]
  have hr0 : 0 < r := by linarith
  have hc1 := sublinearC1_pos (by linarith) hrho hth htH hL hβ_pos hβ_lt
  have hc2 := sublinearC2_pos hr hrho hth htH hL hβ_pos hβ_lt; positivity

theorem sublinearC3_nonneg {r rho theta thetaHat L beta : ℝ}
    (hr : 2 < r) (hrho : 0 < rho) (hth : 0 < theta) (htH : 0 ≤ thetaHat) (hL : 0 < L)
    (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L) :
    0 ≤ sublinearC3 r rho theta thetaHat L beta :=
  (sublinearC3_pos hr hrho hth htH hL hβ_pos hβ_lt).le

theorem sublinearGamma_ne_one {r : ℝ} (hr : 0 < r) (k : ℕ) : sublinearGamma r k ≠ 1 := by
  rw [sublinearGamma_apply]; intro h
  have := (div_eq_one_iff_eq (by positivity : (k : ℝ) + r ≠ 0)).mp h; linarith

theorem one_sub_sublinearGamma {r : ℝ} (hr : 0 < r) (k : ℕ) :
    1 - sublinearGamma r k = r / ((k : ℝ) + r) := by
  rw [sublinearGamma_apply]; field_simp [show (k : ℝ) + r ≠ 0 by positivity]; ring

theorem sublinearTheta_eq_param (r : ℝ) (k : ℕ) :
    sublinearTheta r k = (sublinearT r k - r - 1) / sublinearT r (k + 1) := by
  simp only [sublinearTheta_apply, sublinearT_apply, Nat.cast_add, Nat.cast_one]; ring_nf

theorem sublinearGamma_eq_param (r : ℝ) (k : ℕ) :
    sublinearGamma r k = (sublinearT r k - r - 1) / (sublinearT r k - 1) := by
  simp only [sublinearGamma_apply, sublinearT_apply]; ring_nf

theorem sublinearEta_eq_param (r beta : ℝ) (k : ℕ) :
    sublinearEta r beta k = 2 * beta * (sublinearT r k - 1) / sublinearT r (k + 1) := by
  simp only [sublinearEta_apply, sublinearT_apply, Nat.cast_add, Nat.cast_one]; ring_nf

theorem sublinearEta_ge {r beta : ℝ} (hr : 0 < r) (hβ : 0 < beta) (k : ℕ) :
    2 * beta * r / (r + 2) ≤ sublinearEta r beta k := by
  rw [sublinearEta_apply, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem lambdaSublinear_le_lambdaSublinearK {r rho theta thetaHat L beta : ℝ}
    (hr : 0 < r) (hrho : 0 < rho) (hth : 0 < theta) (htH : 0 ≤ thetaHat) (hL : 0 < L)
    (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L)
    {k : ℕ} (hk : 1 ≤ k) :
    lambdaSublinear r rho theta thetaHat L beta ≤
      lambdaSublinearK r rho theta thetaHat L beta (sublinearT r) 1 k := by
  have hL_sub : 0 ≤ L⁻¹ - beta := by
    linarith [hβ_lt.trans (betaBarSublinear_lt_inv_L hr hrho hth htH hL)]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr1 : 0 < r + 1 := by positivity
  have hfrac : 1 / (r + 1) ≤ ((k : ℝ) + r + 1 - r - 1) / ((k : ℝ) + r + 1 - 1) := by
    have heq : ((k : ℝ) + r + 1 - r - 1) / ((k : ℝ) + r + 1 - 1) = (k : ℝ) / ((k : ℝ) + r) := by
      ring_nf
    rw [heq, div_le_div_iff₀ hr1 (by positivity)]; nlinarith
  have hmul := mul_le_mul_of_nonneg_right hfrac hL_sub
  rw [lambdaSublinearK_apply, sublinearT_apply, lambdaSublinear_def]
  have hid :
      4 * beta * (1 / (r + 1) * (L⁻¹ - beta) - beta * (theta + thetaHat) / rho) =
        4 * beta * (rho - (rho + (r + 1) * (theta + thetaHat)) * L * beta) /
          (L * rho * (r + 1)) := by field_simp [hL.ne', hrho.ne', hr1.ne']; ring
  rw [← hid]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end ConstantBounds

/-! ### Lyapunov Functions and One-Iteration Descent (`le:bound_Qk`, `le:bound_Lk`,
`le:AVFR4NE_key_estimate`) -/

/-- Quadratic Lyapunov component $\mathcal{Q}_k$ (`eq:AVFR4NE_lm2_proof1`). -/
noncomputable def qkLyap {E Ω : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (r mu : ℝ) (t : ℕ → ℝ) (x : ℕ → Ω → E) (xStar : E) (k : ℕ) (ω : Ω) : ℝ :=
  ‖r • (x k ω - xStar) + t (k + 1) • (x (k + 1) ω - x k ω)‖ ^ 2 +
    mu * r * ‖x k ω - xStar‖ ^ 2

theorem qkLyap_def {E Ω : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (r mu : ℝ) (t : ℕ → ℝ) (x : ℕ → Ω → E) (xStar : E) (k : ℕ) :
    qkLyap r mu t x xStar k = fun ω ↦
      ‖r • (x k ω - xStar) + t (k + 1) • (x (k + 1) ω - x k ω)‖ ^ 2 +
        mu * r * ‖x k ω - xStar‖ ^ 2 := by rfl

@[simp]
theorem qkLyap_apply {E Ω : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (r mu : ℝ) (t : ℕ → ℝ) (x : ℕ → Ω → E) (xStar : E) (k : ℕ) (ω : Ω) :
    qkLyap r mu t x xStar k ω =
      ‖r • (x k ω - xStar) + t (k + 1) • (x (k + 1) ω - x k ω)‖ ^ 2 +
        mu * r * ‖x k ω - xStar‖ ^ 2 := by rfl

/-- Deterministic-part Lyapunov function $\mathcal{L}_k$ (`eq:AVFR4NE_lm2_proof1`). -/
noncomputable def lkLyap {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (G : Fin n → E → E) (beta r mu : ℝ) (t : ℕ → ℝ) (x : ℕ → Ω → E)
    (xStar : E) (k : ℕ) (ω : Ω) : ℝ :=
  4 * r * beta * (t k - mu) *
      (⟪finiteSumOp G (x k ω), x k ω - xStar⟫_ℝ - beta * ‖finiteSumOp G (x k ω)‖ ^ 2) +
    qkLyap r mu t x xStar k ω

theorem lkLyap_def {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (G : Fin n → E → E) (beta r mu : ℝ) (t : ℕ → ℝ) (x : ℕ → Ω → E)
    (xStar : E) (k : ℕ) :
    lkLyap G beta r mu t x xStar k = fun ω ↦
      4 * r * beta * (t k - mu) *
          (⟪finiteSumOp G (x k ω), x k ω - xStar⟫_ℝ - beta * ‖finiteSumOp G (x k ω)‖ ^ 2) +
        qkLyap r mu t x xStar k ω := by rfl

@[simp]
theorem lkLyap_apply {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (G : Fin n → E → E) (beta r mu : ℝ) (t : ℕ → ℝ) (x : ℕ → Ω → E)
    (xStar : E) (k : ℕ) (ω : Ω) :
    lkLyap G beta r mu t x xStar k ω =
      4 * r * beta * (t k - mu) *
          (⟪finiteSumOp G (x k ω), x k ω - xStar⟫_ℝ - beta * ‖finiteSumOp G (x k ω)‖ ^ 2) +
        qkLyap r mu t x xStar k ω := by rfl

/-- Full stochastic Lyapunov function $\mathcal{E}_k$ (`eq:AVFR4NE_Lfunc`). -/
noncomputable def ecLyap {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (G : Fin n → E → E) (beta r mu : ℝ) (t : ℕ → ℝ) (rho thetaHat : ℝ)
    (delta : ℕ → Ω → ℝ) (x : ℕ → Ω → E) (xStar : E) (k : ℕ) (ω : Ω) : ℝ :=
  lkLyap G beta r mu t x xStar k ω +
    4 * beta ^ 2 * thetaHat * (t k - mu) ^ 2 / rho * stepDiffAvgSq G (fun m ↦ x m ω) k +
    4 * beta ^ 2 * (1 - rho) * (t k - mu) ^ 2 / rho * delta k ω

theorem ecLyap_def {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (G : Fin n → E → E) (beta r mu : ℝ) (t : ℕ → ℝ) (rho thetaHat : ℝ)
    (delta : ℕ → Ω → ℝ) (x : ℕ → Ω → E) (xStar : E) (k : ℕ) :
    ecLyap G beta r mu t rho thetaHat delta x xStar k = fun ω ↦
      lkLyap G beta r mu t x xStar k ω +
        4 * beta ^ 2 * thetaHat * (t k - mu) ^ 2 / rho * stepDiffAvgSq G (fun m ↦ x m ω) k +
        4 * beta ^ 2 * (1 - rho) * (t k - mu) ^ 2 / rho * delta k ω := by rfl

@[simp]
theorem ecLyap_apply {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (G : Fin n → E → E) (beta r mu : ℝ) (t : ℕ → ℝ) (rho thetaHat : ℝ)
    (delta : ℕ → Ω → ℝ) (x : ℕ → Ω → E) (xStar : E) (k : ℕ) (ω : Ω) :
    ecLyap G beta r mu t rho thetaHat delta x xStar k ω =
      lkLyap G beta r mu t x xStar k ω +
        4 * beta ^ 2 * thetaHat * (t k - mu) ^ 2 / rho * stepDiffAvgSq G (fun m ↦ x m ω) k +
        4 * beta ^ 2 * (1 - rho) * (t k - mu) ^ 2 / rho * delta k ω := by rfl

section LyapunovProperties

variable {E Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_sub_beta_norm_sq_nonneg {n : ℕ} (hn : 0 < n) {L beta : ℝ}
    {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) {xStar : E}
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G)) (hβ : beta ≤ L⁻¹) (y : E) :
    0 ≤ ⟪finiteSumOp G y, y - xStar⟫_ℝ - beta * ‖finiteSumOp G y‖ ^ 2 := by
  have hco := hG.isCocoercive_finiteSumOp hn y xStar
  rw [MonotoneEquation.mem_zeroSet_iff.mp hxStar, sub_zero] at hco
  linarith [mul_nonneg (sub_nonneg.mpr hβ) (sq_nonneg ‖finiteSumOp G y‖)]

theorem qkLyap_nonneg {r mu : ℝ} (hmur : 0 ≤ mu * r) (t : ℕ → ℝ) (x : ℕ → Ω → E)
    (xStar : E) (k : ℕ) (ω : Ω) : 0 ≤ qkLyap r mu t x xStar k ω := by
  rw [qkLyap_apply]; positivity

theorem lkLyap_ge_mul_norm_sq {n : ℕ} (hn : 0 < n) {L beta r mu : ℝ}
    {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) {xStar : E}
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G)) (hr : 0 ≤ r)
    (hβ0 : 0 ≤ beta) (hβ_le : beta ≤ L⁻¹) {t : ℕ → ℝ} (ht : ∀ m, mu ≤ t m)
    (x : ℕ → Ω → E) (k : ℕ) (ω : Ω) :
    mu * r * ‖x k ω - xStar‖ ^ 2 ≤ lkLyap G beta r mu t x xStar k ω := by
  rw [lkLyap_apply, qkLyap_apply]
  have h1 := inner_sub_beta_norm_sq_nonneg hn hG hxStar hβ_le (x k ω)
  have ht0 : 0 ≤ t k - mu := sub_nonneg.mpr (ht k)
  have hterm : 0 ≤ 4 * r * beta * (t k - mu) *
      (⟪finiteSumOp G (x k ω), x k ω - xStar⟫_ℝ - beta * ‖finiteSumOp G (x k ω)‖ ^ 2) := by
    positivity
  linarith [sq_nonneg ‖r • (x k ω - xStar) + t (k + 1) • (x (k + 1) ω - x k ω)‖]

theorem lkLyap_nonneg {n : ℕ} (hn : 0 < n) {L beta r mu : ℝ}
    {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) {xStar : E}
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G)) (hr : 0 ≤ r) (hmu : 0 ≤ mu)
    (hβ0 : 0 ≤ beta) (hβ_le : beta ≤ L⁻¹) {t : ℕ → ℝ} (ht : ∀ m, mu ≤ t m)
    (x : ℕ → Ω → E) (k : ℕ) (ω : Ω) : 0 ≤ lkLyap G beta r mu t x xStar k ω :=
  (by positivity : 0 ≤ mu * r * ‖x k ω - xStar‖ ^ 2).trans
    (lkLyap_ge_mul_norm_sq hn hG hxStar hr hβ0 hβ_le ht x k ω)

theorem ecLyap_ae_ge_mul_norm_sq [CompleteSpace E] {n : ℕ} (hn : 0 < n) {L beta r mu : ℝ}
    {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) {xStar : E}
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G)) (hr : 0 ≤ r)
    (hβ0 : 0 ≤ beta) (hβ_le : beta ≤ L⁻¹) {t : ℕ → ℝ} (ht : ∀ m, mu ≤ t m)
    {γ : ℕ → ℝ} {x sTilde : ℕ → Ω → E} {rho theta thetaHat : ℝ} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta) (k : ℕ) :
    (fun ω ↦ mu * r * ‖x k ω - xStar‖ ^ 2) ≤ᵐ[μ]
      ecLyap G beta r mu t rho thetaHat delta x xStar k := by
  filter_upwards [hVR.nonneg_delta k] with ω hΔ
  rw [ecLyap_apply]
  have hlk := lkLyap_ge_mul_norm_sq hn hG hxStar hr hβ0 hβ_le ht x k ω
  have hUk := stepDiffAvgSq_nonneg G (fun m ↦ x m ω) k
  have hrho := hVR.rho_pos
  have h1rho : 0 ≤ 1 - rho := sub_nonneg.mpr hVR.rho_le_one
  have htH := hVR.thetaHat_nonneg
  have hΔ0 : 0 ≤ delta k ω := hΔ
  have ht1 : 0 ≤ 4 * beta ^ 2 * thetaHat * (t k - mu) ^ 2 / rho *
      stepDiffAvgSq G (fun m ↦ x m ω) k := by positivity
  have ht2 : 0 ≤ 4 * beta ^ 2 * (1 - rho) * (t k - mu) ^ 2 / rho * delta k ω := by positivity
  linarith

theorem ecLyap_ae_nonneg [CompleteSpace E] {n : ℕ} (hn : 0 < n) {L beta r mu : ℝ}
    {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) {xStar : E}
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G)) (hr : 0 ≤ r) (hmu : 0 ≤ mu)
    (hβ0 : 0 ≤ beta) (hβ_le : beta ≤ L⁻¹) {t : ℕ → ℝ} (ht : ∀ m, mu ≤ t m)
    {γ : ℕ → ℝ} {x sTilde : ℕ → Ω → E} {rho theta thetaHat : ℝ} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta) (k : ℕ) :
    0 ≤ᵐ[μ] ecLyap G beta r mu t rho thetaHat delta x xStar k := by
  filter_upwards [ecLyap_ae_ge_mul_norm_sq hn hG hxStar hr hβ0 hβ_le ht hVR k] with ω hω
  exact (by positivity : 0 ≤ mu * r * ‖x k ω - xStar‖ ^ 2).trans hω

theorem stronglyMeasurable_qkLyap (r mu : ℝ) (t : ℕ → ℝ) {x : ℕ → Ω → E}
    (hx : ∀ m, StronglyMeasurable[ℱ m] (x m)) (xStar : E) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (qkLyap r mu t x xStar k) := by
  simp only [qkLyap_def]
  have hxk := (hx k).mono (ℱ.mono (Nat.le_succ k))
  have hsub := hxk.sub (stronglyMeasurable_const (b := xStar))
  exact (((hsub.const_smul r).add (((hx (k + 1)).sub hxk).const_smul (t (k + 1)))).norm.pow 2).add
    ((hsub.norm.pow 2).const_mul (mu * r))

theorem integrable_qkLyap [IsFiniteMeasure μ] (r mu : ℝ) (t : ℕ → ℝ) {x : ℕ → Ω → E}
    (hx : ∀ m, MemLp (x m) 2 μ) (xStar : E) (k : ℕ) :
    Integrable (qkLyap r mu t x xStar k) μ := by
  simp only [qkLyap_def]
  have h1 : MemLp (fun ω ↦ x k ω - xStar) 2 μ := (hx k).sub (memLp_const xStar)
  have hlin := (h1.const_smul r).add (((hx (k + 1)).sub (hx k)).const_smul (t (k + 1)))
  exact (hlin.integrable_norm_pow (by norm_num)).add
    ((h1.integrable_norm_pow (by norm_num)).const_mul (mu * r))

theorem stronglyMeasurable_lkLyap {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (beta r mu : ℝ) (t : ℕ → ℝ) {x : ℕ → Ω → E}
    (hx : ∀ m, StronglyMeasurable[ℱ m] (x m)) (xStar : E) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (lkLyap G beta r mu t x xStar k) := by
  simp only [lkLyap_def]
  have hxk := (hx k).mono (ℱ.mono (Nat.le_succ k))
  have hGxk := hG.stronglyMeasurable_finiteSumOp hxk
  have hterm := ((hGxk.inner (hxk.sub (stronglyMeasurable_const (b := xStar)))).sub
    ((hGxk.norm.pow 2).const_mul beta)).const_mul (4 * r * beta * (t k - mu))
  exact hterm.add (stronglyMeasurable_qkLyap r mu t hx xStar k)

theorem integrable_lkLyap [IsFiniteMeasure μ] {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (beta r mu : ℝ) (t : ℕ → ℝ) {x : ℕ → Ω → E}
    (hx : ∀ m, MemLp (x m) 2 μ) (xStar : E) (k : ℕ) :
    Integrable (lkLyap G beta r mu t x xStar k) μ := by
  simp only [lkLyap_def]
  have hterm := ((hG.integrable_inner_zero (hx k) xStar).sub
    (((hG.memLp_finiteSumOp (hx k)).integrable_norm_pow (by norm_num)).const_mul beta)).const_mul
    (4 * r * beta * (t k - mu))
  exact hterm.add (integrable_qkLyap r mu t hx xStar k)

theorem stronglyMeasurable_ecLyap [CompleteSpace E] {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (beta r mu : ℝ) (t : ℕ → ℝ)
    {γ : ℕ → ℝ} {x sTilde : ℕ → Ω → E} {rho theta thetaHat : ℝ} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta)
    (xStar : E) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (ecLyap G beta r mu t rho thetaHat delta x xStar k) := by
  simp only [ecLyap_def]
  have hUk := (stronglyMeasurable_stepDiffAvgSq hG hVR.adapted_x k).mono (ℱ.mono (Nat.le_succ k))
  exact ((stronglyMeasurable_lkLyap hG beta r mu t hVR.adapted_x xStar k).add
    (hUk.const_mul _)).add ((hVR.adapted_delta k).const_mul _)

theorem integrable_ecLyap [CompleteSpace E] [IsFiniteMeasure μ] {n : ℕ} {L : ℝ}
    {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) (beta r mu : ℝ) (t : ℕ → ℝ)
    {γ : ℕ → ℝ} {x sTilde : ℕ → Ω → E} {rho theta thetaHat : ℝ} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta)
    (xStar : E) (k : ℕ) :
    Integrable (ecLyap G beta r mu t rho thetaHat delta x xStar k) μ := by
  simp only [ecLyap_def]
  exact ((integrable_lkLyap hG beta r mu t hVR.memLp_x xStar k).add
    ((hVR.integrable_stepDiffAvgSq hG k).const_mul _)).add ((hVR.integrable_delta k).const_mul _)

end LyapunovProperties

section OneIterationAnalysis

private theorem xPrev_of_pos {α : Type*} (x : ℕ → α) {k : ℕ} (hk : 1 ≤ k) :
    xPrev x k = x (k - 1) := by
  cases k with
  | zero => omega
  | succ m => simp

private theorem condExp_sTilde_eq_of_unbiased
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} {L : ℝ} {G : Fin n → E → E} (hG : IsAveragedCocoercive L G)
    {γ : ℕ → ℝ} {x sTilde : ℕ → Ω → E}
    (hx_adp : ∀ m, StronglyMeasurable[ℱ m] (x m))
    (hx_L2 : ∀ m, MemLp (x m) 2 μ) (hs_L2 : ∀ m, MemLp (sTilde m) 2 μ)
    (hunbiased : ∀ k ≥ 1,
      μ[(fun ω ↦ sTilde k ω - exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k) | ℱ k] =ᵐ[μ] 0)
    {k : ℕ} (hk : 1 ≤ k) :
    μ[sTilde k | ℱ k] =ᵐ[μ] fun ω ↦ exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k := by
  let S : Ω → E := fun ω ↦ exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k
  have hS_int : Integrable S μ := (memLp_exactSOp hG γ hx_L2 k).integrable one_le_two
  have hs_int : Integrable (sTilde k) μ := (hs_L2 k).integrable one_le_two
  have hcond_S : μ[S | ℱ k] = S :=
    condExp_of_stronglyMeasurable (ℱ.le k) (stronglyMeasurable_exactSOp hG γ hx_adp k) hS_int
  have hcond_sub : μ[sTilde k | ℱ k] =ᵐ[μ] μ[S | ℱ k] + μ[sTilde k - S | ℱ k] := by
    have hadd : sTilde k = S + (sTilde k - S) := by ext ω; simp
    conv_lhs => rw [hadd]
    exact condExp_add hS_int (hs_int.sub hS_int) (ℱ k)
  filter_upwards [hcond_sub, hunbiased k hk] with ω h1 h2
  simp only [Pi.add_apply, Pi.zero_apply, hcond_S] at h1 h2
  have h2' : μ[sTilde k - S | ℱ k] ω = 0 := h2
  rw [h1, h2', add_zero]

private theorem qkLyap_pointwise_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z dx g1 g0 : E) {r mu tk tk1 θk γk ηk beta : ℝ}
    (h1 : tk - r - tk1 * θk - mu = 0) (h2 : (1 - γk) * tk1 * θk - r * γk = 0)
    (h3 : 2 * beta * (tk - mu) = ηk * tk1) :
    ‖r • (z - dx) + tk • dx‖ ^ 2 + mu * r * ‖z - dx‖ ^ 2 -
      (‖r • z + (tk1 * θk) • dx‖ ^ 2 + mu * r * ‖z‖ ^ 2 -
        2 * (ηk * tk1) * ⟪g1 - γk • g0, r • z + (tk1 * θk) • dx⟫_ℝ +
        (ηk * tk1) ^ 2 * ‖g1 - γk • g0‖ ^ 2) =
      ((tk - r) ^ 2 - tk1 ^ 2 * θk ^ 2 + mu * r) * ‖dx‖ ^ 2 +
        2 * r * ηk * tk1 * (⟪g1, z⟫_ℝ - beta * ‖g1‖ ^ 2) -
        2 * r * γk * ηk * tk1 * (⟪g0, z - dx⟫_ℝ - beta * ‖g0‖ ^ 2) +
        2 * ηk * tk1 ^ 2 * θk * ⟪g1 - g0, dx⟫_ℝ -
        γk * ηk ^ 2 * tk1 ^ 2 * ‖g1 - g0‖ ^ 2 := by
  have hrew : r • (z - dx) + tk • dx = r • z + (tk - r) • dx := by
    rw [smul_sub, sub_smul]; abel
  have h4 : (1 - γk) * ηk * tk1 = 2 * r * beta := by
    have hgr : (1 - γk) * (tk - mu) = r := by linear_combination (1 - γk) * h1 + h2
    linear_combination -(1 - γk) * h3 + 2 * beta * hgr
  rw [hrew]
  simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm dx z]
  linear_combination
    2 * r * ⟪dx, z⟫_ℝ * h1 + 2 * ηk * tk1 * ⟪g0, dx⟫_ℝ * h2 -
    (‖g1‖ ^ 2 - γk * ‖g0‖ ^ 2) * ηk * tk1 * h4

/-- One-step identity for $\mathcal{Q}_{k-1} - \mathbb{E}[\mathcal{Q}_k \mid \mathcal{F}_k]$
(`le:bound_Qk`, `eq:AVROG_descent2`). -/
theorem le_bound_Qk
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} {L : ℝ} {G : Fin n → E → E} (hG : IsAveragedCocoercive L G)
    (xStar : E) {θ γ η t : ℕ → ℝ} {r mu beta : ℝ} {x sTilde : ℕ → Ω → E}
    (hVFKM : IsVFKM (finiteSumOp G) θ γ η ℱ x sTilde)
    (hx_L2 : ∀ m, MemLp (x m) 2 μ) (hs_L2 : ∀ m, MemLp (sTilde m) 2 μ)
    (hunbiased : ∀ k ≥ 1,
      μ[(fun ω ↦ sTilde k ω - exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k) | ℱ k] =ᵐ[μ] 0)
    {k : ℕ} (hk : 1 ≤ k)
    (h1 : t k - r - t (k + 1) * θ k - mu = 0)
    (h2 : (1 - γ k) * t (k + 1) * θ k - r * γ k = 0)
    (h3 : 2 * beta * (t k - mu) = η k * t (k + 1)) :
    (fun ω ↦ qkLyap r mu t x xStar (k - 1) ω - μ[qkLyap r mu t x xStar k | ℱ k] ω) =ᵐ[μ]
      fun ω ↦
        ((t k - r) ^ 2 - (t (k + 1)) ^ 2 * (θ k) ^ 2 + mu * r) * ‖x k ω - x (k - 1) ω‖ ^ 2 -
        (η k) ^ 2 * (t (k + 1)) ^ 2 *
          μ[(fun ω' ↦ ‖sTilde k ω' - exactSOp (finiteSumOp G) γ (fun m ↦ x m ω') k‖ ^ 2) |
            ℱ k] ω +
        2 * r * η k * t (k + 1) *
          (⟪finiteSumOp G (x k ω), x k ω - xStar⟫_ℝ - beta * ‖finiteSumOp G (x k ω)‖ ^ 2) -
        2 * r * γ k * η k * t (k + 1) *
          (⟪finiteSumOp G (x (k - 1) ω), x (k - 1) ω - xStar⟫_ℝ -
            beta * ‖finiteSumOp G (x (k - 1) ω)‖ ^ 2) +
        2 * η k * (t (k + 1)) ^ 2 * θ k *
          ⟪finiteSumOp G (x k ω) - finiteSumOp G (x (k - 1) ω), x k ω - x (k - 1) ω⟫_ℝ -
        γ k * (η k) ^ 2 * (t (k + 1)) ^ 2 *
          ‖finiteSumOp G (x k ω) - finiteSumOp G (x (k - 1) ω)‖ ^ 2 := by
  let b : Ω → E := fun ω ↦ r • (x k ω - xStar) + (t (k + 1) * θ k) • (x k ω - x (k - 1) ω)
  let c : ℝ := η k * t (k + 1)
  let f1 : Ω → ℝ := fun ω ↦ ‖b ω‖ ^ 2 + mu * r * ‖x k ω - xStar‖ ^ 2
  let f2 : Ω → ℝ := fun ω ↦ ⟪sTilde k ω, b ω⟫_ℝ
  let f3 : Ω → ℝ := fun ω ↦ ‖sTilde k ω‖ ^ 2
  have hxk_m := hVFKM.adapted_x k
  have hsub_m := hxk_m.sub (stronglyMeasurable_const (b := xStar))
  have hb_m : StronglyMeasurable[ℱ k] b :=
    (hsub_m.const_smul r).add
      ((hxk_m.sub ((hVFKM.adapted_x (k - 1)).mono (ℱ.mono (Nat.sub_le k 1)))).const_smul _)
  have hb_L2 : MemLp b 2 μ :=
    (((hx_L2 k).sub (memLp_const xStar)).const_smul r).add
      (((hx_L2 k).sub (hx_L2 (k - 1))).const_smul _)
  have hf1_m : StronglyMeasurable[ℱ k] f1 :=
    (hb_m.norm.pow 2).add ((hsub_m.norm.pow 2).const_mul (mu * r))
  have hf1_int : Integrable f1 μ :=
    (hb_L2.integrable_norm_pow (by norm_num)).add
      ((((hx_L2 k).sub (memLp_const xStar)).integrable_norm_pow (by norm_num)).const_mul (mu * r))
  have hf2_int : Integrable f2 μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hs_L2 k) hb_L2)
  have hf3_int : Integrable f3 μ := (hs_L2 k).integrable_norm_pow (by norm_num)
  have hqk_eq : qkLyap r mu t x xStar k = f1 - (2 * c) • f2 + (c ^ 2) • f3 := by
    ext ω
    have hstep : x (k + 1) ω - x k ω = θ k • (x k ω - x (k - 1) ω) - η k • sTilde k ω := by
      simpa [xPrev_of_pos x hk] using hVFKM.step_sub k ω
    have hvec : r • (x k ω - xStar) + t (k + 1) • (x (k + 1) ω - x k ω) = b ω - c • sTilde k ω := by
      rw [hstep, smul_sub (t (k + 1)), smul_smul, smul_smul,
        show t (k + 1) * η k = c by simp [c, mul_comm]]
      dsimp only [b]; abel
    simp only [qkLyap_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      f1, f2, f3, hvec, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [real_inner_smul_right, real_inner_comm]; ring
  have hcond_split : μ[qkLyap r mu t x xStar k | ℱ k] =ᵐ[μ]
      μ[f1 | ℱ k] - (2 * c) • μ[f2 | ℱ k] + (c ^ 2) • μ[f3 | ℱ k] := by
    rw [hqk_eq]
    filter_upwards [condExp_add (hf1_int.sub (hf2_int.smul (2 * c))) (hf3_int.smul (c ^ 2)) (ℱ k),
      condExp_sub hf1_int (hf2_int.smul (2 * c)) (ℱ k),
      condExp_smul (μ := μ) (2 * c) f2 (ℱ k), condExp_smul (μ := μ) (c ^ 2) f3 (ℱ k)]
      with ω ha hs hm2 hm3
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at ha hs hm2 hm3 ⊢
    rw [ha, hs, hm2, hm3]
  have hcond_f1 : μ[f1 | ℱ k] = f1 := condExp_of_stronglyMeasurable (ℱ.le k) hf1_m hf1_int
  have hcond_f2 : μ[f2 | ℱ k] =ᵐ[μ]
      fun ω ↦ ⟪exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k, b ω⟫_ℝ := by
    have hpull : μ[f2 | ℱ k] =ᵐ[μ] fun ω ↦ ⟪μ[sTilde k | ℱ k] ω, b ω⟫_ℝ :=
      condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) hb_m hf2_int
        ((hs_L2 k).integrable one_le_two)
    filter_upwards [hpull,
      condExp_sTilde_eq_of_unbiased hG hVFKM.adapted_x hx_L2 hs_L2 hunbiased hk] with ω h1ω h2ω
    rw [h1ω, h2ω]
  have hcond_f3 : μ[f3 | ℱ k] =ᵐ[μ]
      (fun ω ↦ ‖exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k‖ ^ 2) +
        μ[(fun ω ↦ ‖sTilde k ω - exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k‖ ^ 2) | ℱ k] :=
    condExp_norm_add_sq_ae_eq_of_condExp_zero (stronglyMeasurable_exactSOp hG γ hVFKM.adapted_x k)
      (memLp_exactSOp hG γ hx_L2 k) ((hs_L2 k).sub (memLp_exactSOp hG γ hx_L2 k))
      (hunbiased k hk) (Filter.Eventually.of_forall fun ω ↦ by simp)
  filter_upwards [hcond_split, hcond_f2, hcond_f3] with ω hsp hf2ω hf3ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcond_f1] at hsp hf2ω hf3ω
  rw [hsp, hf2ω, hf3ω]
  have hsub_eq : x (k - 1) ω - xStar = (x k ω - xStar) - (x k ω - x (k - 1) ω) := by abel
  have hqk_prev : qkLyap r mu t x xStar (k - 1) ω =
      ‖r • ((x k ω - xStar) - (x k ω - x (k - 1) ω)) + t k • (x k ω - x (k - 1) ω)‖ ^ 2 +
        mu * r * ‖(x k ω - xStar) - (x k ω - x (k - 1) ω)‖ ^ 2 := by
    simp only [qkLyap_apply, Nat.sub_add_cancel hk, hsub_eq]
  have hS_eq : exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k =
      finiteSumOp G (x k ω) - γ k • finiteSumOp G (x (k - 1) ω) := by
    rw [exactSOp_apply, xPrev_of_pos (fun m ↦ x m ω) hk]
  have hid := qkLyap_pointwise_identity (x k ω - xStar) (x k ω - x (k - 1) ω)
    (finiteSumOp G (x k ω)) (finiteSumOp G (x (k - 1) ω)) h1 h2 h3
  rw [hqk_prev, hS_eq, hsub_eq]
  dsimp only [f1, b, c] at *
  linarith [hid]

/-- Deterministic-part one-step inequality for $\mathcal{L}_{k-1} - \mathbb{E}[\mathcal{L}_k
\mid \mathcal{F}_k]$ (`le:bound_Lk`, `eq:AVFR4NE_lm2_proof4`). -/
theorem le_bound_Lk
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} (hn : 0 < n) {L : ℝ} {G : Fin n → E → E} (hG : IsAveragedCocoercive L G)
    (xStar : E) {θ γ η t : ℕ → ℝ} {r mu beta : ℝ}
    (hr : 0 < r) (hmu : 0 < mu) (hβ0 : 0 ≤ beta) (ht : ∀ m, r + mu ≤ t m)
    (hθ : ∀ m, θ m = (t m - r - mu) / t (m + 1))
    (hγ : ∀ m, γ m = (t m - r - mu) / (t m - mu))
    (hη : ∀ m, η m = 2 * beta * (t m - mu) / t (m + 1))
    {x sTilde : ℕ → Ω → E}
    (hVFKM : IsVFKM (finiteSumOp G) θ γ η ℱ x sTilde)
    (hx_L2 : ∀ m, MemLp (x m) 2 μ) (hs_L2 : ∀ m, MemLp (sTilde m) 2 μ)
    (hunbiased : ∀ k ≥ 1,
      μ[(fun ω ↦ sTilde k ω - exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k) | ℱ k] =ᵐ[μ] 0)
    {k : ℕ} (hk : 1 ≤ k) :
    (fun ω ↦
        mu * (2 * t k - r - mu) * ‖x k ω - x (k - 1) ω‖ ^ 2 -
        4 * beta ^ 2 * (t k - mu) ^ 2 *
          μ[(fun ω' ↦ ‖sTilde k ω' - exactSOp (finiteSumOp G) γ (fun m ↦ x m ω') k‖ ^ 2) |
            ℱ k] ω +
        4 * r * beta * (t (k - 1) - t k + r) *
          (⟪finiteSumOp G (x (k - 1) ω), x (k - 1) ω - xStar⟫_ℝ -
            beta * ‖finiteSumOp G (x (k - 1) ω)‖ ^ 2) +
        4 * beta * (t k - mu) * (t k - r - mu) * (L⁻¹ - beta) *
          stepDiffAvgSq G (fun m ↦ x m ω) k) ≤ᵐ[μ]
      fun ω ↦ lkLyap G beta r mu t x xStar (k - 1) ω -
        μ[lkLyap G beta r mu t x xStar k | ℱ k] ω := by
  have htm : t k - mu ≠ 0 := by linarith [ht k]
  have htk1 : t (k + 1) ≠ 0 := by linarith [ht (k + 1)]
  have h1 : t k - r - t (k + 1) * θ k - mu = 0 := by rw [hθ k]; field_simp [htk1]; ring
  have h2 : (1 - γ k) * t (k + 1) * θ k - r * γ k = 0 := by
    rw [hθ k, hγ k]; field_simp [htk1, htm]; ring
  have h3 : 2 * beta * (t k - mu) = η k * t (k + 1) := by rw [hη k]; field_simp [htk1]
  let gterm : Ω → ℝ := fun ω ↦
    4 * r * beta * (t k - mu) *
      (⟪finiteSumOp G (x k ω), x k ω - xStar⟫_ℝ - beta * ‖finiteSumOp G (x k ω)‖ ^ 2)
  have hGxk_m := hG.stronglyMeasurable_finiteSumOp (hVFKM.adapted_x k)
  have hg_m : StronglyMeasurable[ℱ k] gterm :=
    ((hGxk_m.inner ((hVFKM.adapted_x k).sub stronglyMeasurable_const)).sub
      ((hGxk_m.norm.pow 2).const_mul beta)).const_mul _
  have hg_int : Integrable gterm μ :=
    ((hG.integrable_inner_zero (hx_L2 k) xStar).sub
      (((hG.memLp_finiteSumOp (hx_L2 k)).integrable_norm_pow (by norm_num)).const_mul
        beta)).const_mul _
  have hlk_split : μ[lkLyap G beta r mu t x xStar k | ℱ k] =ᵐ[μ]
      μ[gterm | ℱ k] + μ[qkLyap r mu t x xStar k | ℱ k] := by
    have heq : lkLyap G beta r mu t x xStar k = gterm + qkLyap r mu t x xStar k := by
      ext ω; simp [lkLyap_apply, gterm]
    rw [heq]; exact condExp_add hg_int (integrable_qkLyap r mu t hx_L2 xStar k) (ℱ k)
  have hcond_g : μ[gterm | ℱ k] = gterm := condExp_of_stronglyMeasurable (ℱ.le k) hg_m hg_int
  filter_upwards [hlk_split, le_bound_Qk hG xStar hVFKM hx_L2 hs_L2 hunbiased hk h1 h2 h3]
    with ω hlkω hQkω
  simp only [Pi.add_apply, hcond_g] at hlkω
  have hc1 : (t k - r) ^ 2 - (t (k + 1)) ^ 2 * (θ k) ^ 2 + mu * r = mu * (2 * t k - r - mu) := by
    rw [hθ k]; field_simp [htk1]; ring
  have hc2 : (η k) ^ 2 * (t (k + 1)) ^ 2 = 4 * beta ^ 2 * (t k - mu) ^ 2 := by
    rw [hη k]; field_simp [htk1]; ring
  have hc3 : 2 * r * η k * t (k + 1) = 4 * r * beta * (t k - mu) := by
    rw [hη k]; field_simp [htk1]; ring
  have hc4 : 2 * r * γ k * η k * t (k + 1) = 4 * r * beta * (t k - r - mu) := by
    rw [hγ k, hη k]; field_simp [htk1, htm]; ring
  have hc5 : 2 * η k * (t (k + 1)) ^ 2 * θ k = 4 * beta * (t k - mu) * (t k - r - mu) := by
    rw [hη k, hθ k]; field_simp [htk1]; ring
  have hc6 : γ k * (η k) ^ 2 * (t (k + 1)) ^ 2 = 4 * beta ^ 2 * (t k - mu) * (t k - r - mu) := by
    rw [hγ k, hη k]; field_simp [htk1, htm]; ring
  have hco := stepDiffAvgSq_le_of_isAveragedCocoercive hn hG (fun m ↦ x m ω) k
  have hnorm_le := norm_finiteSumOp_sub_sq_le_stepDiffAvgSq hn G (fun m ↦ x m ω) k
  rw [xPrev_of_pos (fun m ↦ x m ω) hk] at hco hnorm_le
  have hsc : 0 ≤ 4 * beta * (t k - mu) * (t k - r - mu) := by
    have htm0 : 0 ≤ t k - mu := by linarith [ht k]
    have htrm0 : 0 ≤ t k - r - mu := by linarith [ht k]
    positivity
  have hco' := mul_le_mul_of_nonneg_left hco hsc
  have hnorm' := mul_le_mul_of_nonneg_left hnorm_le (mul_nonneg hsc hβ0)
  rw [hc1, hc2, hc3, hc4, hc5, hc6] at hQkω
  rw [hlkω, lkLyap_apply]; dsimp only [gterm] at *
  linear_combination hco' + hnorm' - hQkω

/-- Weighted conditional variance recursion `(t k - μ)^2 * μ[Δ_k | ℱ_k] ≤ᵐ[μ] ...` derived from
`IsVarianceReducedEstimator.rec_le` whenever `γ m = (t m - r - μ) / (t m - μ)`. -/
theorem weighted_delta_condExp_le
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {n : ℕ} {G : Fin n → E → E} {γ t : ℕ → ℝ} {r mu rho theta thetaHat : ℝ}
    (hr : 0 < r) (ht : ∀ m, r + mu ≤ t m) (hγ : ∀ m, γ m = (t m - r - mu) / (t m - mu))
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta)
    {k : ℕ} (hk : 1 ≤ k) :
    (fun ω ↦ (t k - mu) ^ 2 * μ[delta k | ℱ k] ω) ≤ᵐ[μ] fun ω ↦
      (1 - rho) * (t (k - 1) - mu) ^ 2 * delta (k - 1) ω +
      theta * (t k - mu) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k +
      thetaHat * (t (k - 1) - mu) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) (k - 1) := by
  have htm : ∀ m, t m - mu ≠ 0 := fun m ↦ by linarith [ht m]
  have h1γ : ∀ m, 1 - γ m = r / (t m - mu) := fun m ↦ by rw [hγ m]; field_simp [htm m]; ring
  filter_upwards [hVR.rec_le k hk] with ω hrecω
  simp only [Pi.smul_apply, smul_eq_mul, h1γ k, h1γ (k - 1)] at hrecω
  have hmul := mul_le_mul_of_nonneg_left hrecω (sq_nonneg r)
  have hl : r ^ 2 * (((r / (t k - mu)) ^ 2)⁻¹ * μ[delta k | ℱ k] ω) =
      (t k - mu) ^ 2 * μ[delta k | ℱ k] ω := by field_simp [hr.ne', htm k]
  have hr_eq : r ^ 2 * ((1 - rho) / (r / (t (k - 1) - mu)) ^ 2 * delta (k - 1) ω +
      theta / (r / (t k - mu)) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k +
      thetaHat / (r / (t (k - 1) - mu)) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) (k - 1)) =
      (1 - rho) * (t (k - 1) - mu) ^ 2 * delta (k - 1) ω +
      theta * (t k - mu) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k +
      thetaHat * (t (k - 1) - mu) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) (k - 1) := by
    field_simp [hr.ne', htm k, htm (k - 1)]
  linarith

/-- Scaled telescoping form of `weighted_delta_condExp_le` used in `le:AVFR4NE_key_estimate`,
`le:AVFR4NE_key_bound_of_Wk`, and `le:AVFR4NE_auxiliary_lemma2`. -/
theorem scaled_delta_telescope_ae
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {n : ℕ} {G : Fin n → E → E} {γ t : ℕ → ℝ} {r mu beta rho theta thetaHat : ℝ}
    (hr : 0 < r) (ht : ∀ m, r + mu ≤ t m) (hγ : ∀ m, γ m = (t m - r - mu) / (t m - mu))
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta)
    {k : ℕ} (hk : 1 ≤ k) :
    (fun ω ↦ 4 * beta ^ 2 * (t k - mu) ^ 2 * μ[delta k | ℱ k] ω +
        4 * beta ^ 2 * (1 - rho) * (t k - mu) ^ 2 / rho * μ[delta k | ℱ k] ω +
        4 * beta ^ 2 * thetaHat * (t k - mu) ^ 2 / rho * stepDiffAvgSq G (fun m ↦ x m ω) k) ≤ᵐ[μ]
      fun ω ↦ 4 * beta ^ 2 * (1 - rho) * (t (k - 1) - mu) ^ 2 / rho * delta (k - 1) ω +
        4 * beta ^ 2 * thetaHat * (t (k - 1) - mu) ^ 2 / rho *
          stepDiffAvgSq G (fun m ↦ x m ω) (k - 1) +
        4 * beta ^ 2 * (theta + thetaHat) * (t k - mu) ^ 2 / rho *
          stepDiffAvgSq G (fun m ↦ x m ω) k := by
  have hrho : 0 < rho := hVR.rho_pos
  filter_upwards [weighted_delta_condExp_le hr ht hγ hVR hk] with ω hΔ
  have hmul := mul_le_mul_of_nonneg_left hΔ (by positivity : 0 ≤ 4 * beta ^ 2 / rho)
  have hl : 4 * beta ^ 2 * (t k - mu) ^ 2 * μ[delta k | ℱ k] ω +
      4 * beta ^ 2 * (1 - rho) * (t k - mu) ^ 2 / rho * μ[delta k | ℱ k] ω =
      (4 * beta ^ 2 / rho) * ((t k - mu) ^ 2 * μ[delta k | ℱ k] ω) := by
    field_simp [hrho.ne']; ring
  have hr_eq : (4 * beta ^ 2 / rho) *
      ((1 - rho) * (t (k - 1) - mu) ^ 2 * delta (k - 1) ω +
        theta * (t k - mu) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k +
        thetaHat * (t (k - 1) - mu) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) (k - 1)) =
      4 * beta ^ 2 * (1 - rho) * (t (k - 1) - mu) ^ 2 / rho * delta (k - 1) ω +
      4 * beta ^ 2 * thetaHat * (t (k - 1) - mu) ^ 2 / rho *
        stepDiffAvgSq G (fun m ↦ x m ω) (k - 1) +
      4 * beta ^ 2 * (theta + thetaHat) * (t k - mu) ^ 2 / rho *
        stepDiffAvgSq G (fun m ↦ x m ω) k -
      4 * beta ^ 2 * thetaHat * (t k - mu) ^ 2 / rho *
        stepDiffAvgSq G (fun m ↦ x m ω) k := by field_simp [hrho.ne']; ring
  linarith

/-- Key one-iteration descent estimate for $\mathcal{E}_k$ (`le:AVFR4NE_key_estimate`,
`eq:AVFR4NE_key_estimate1`). -/
theorem le_AVFR4NE_key_estimate
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} (hn : 0 < n) {L : ℝ} {G : Fin n → E → E} (hG : IsAveragedCocoercive L G)
    (xStar : E) {θ γ η t : ℕ → ℝ} {r mu beta rho thetaHat : ℝ}
    (hr : 0 < r) (hmu : 0 < mu) (hβ0 : 0 ≤ beta) (ht : ∀ m, r + mu ≤ t m)
    (hθ : ∀ m, θ m = (t m - r - mu) / t (m + 1))
    (hγ : ∀ m, γ m = (t m - r - mu) / (t m - mu))
    (hη : ∀ m, η m = 2 * beta * (t m - mu) / t (m + 1))
    {x sTilde : ℕ → Ω → E} {theta : ℝ} {delta : ℕ → Ω → ℝ}
    (hVFKM : IsVFKM (finiteSumOp G) θ γ η ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta)
    {k : ℕ} (hk : 1 ≤ k) :
    (fun ω ↦
        lambdaSublinearK r rho theta thetaHat L beta t mu k * (t k - mu) ^ 2 *
          stepDiffAvgSq G (fun m ↦ x m ω) k +
        mu * (2 * t k - r - mu) * ‖x k ω - x (k - 1) ω‖ ^ 2 +
        4 * r * beta * (t (k - 1) - t k + r) *
          (⟪finiteSumOp G (x (k - 1) ω), x (k - 1) ω - xStar⟫_ℝ -
            beta * ‖finiteSumOp G (x (k - 1) ω)‖ ^ 2)) ≤ᵐ[μ]
      fun ω ↦ ecLyap G beta r mu t rho thetaHat delta x xStar (k - 1) ω -
        μ[ecLyap G beta r mu t rho thetaHat delta x xStar k | ℱ k] ω := by
  let cU : ℝ := 4 * beta ^ 2 * thetaHat * (t k - mu) ^ 2 / rho
  let cΔ : ℝ := 4 * beta ^ 2 * (1 - rho) * (t k - mu) ^ 2 / rho
  have hUk_int := hVR.integrable_stepDiffAvgSq hG k
  have hlk_int := integrable_lkLyap hG beta r mu t hVR.memLp_x xStar k
  have hec_split : μ[ecLyap G beta r mu t rho thetaHat delta x xStar k | ℱ k] =ᵐ[μ]
      μ[lkLyap G beta r mu t x xStar k | ℱ k] +
        cU • μ[(fun ω ↦ stepDiffAvgSq G (fun m ↦ x m ω) k) | ℱ k] + cΔ • μ[delta k | ℱ k] := by
    have heq : ecLyap G beta r mu t rho thetaHat delta x xStar k =
        lkLyap G beta r mu t x xStar k +
          cU • (fun ω ↦ stepDiffAvgSq G (fun m ↦ x m ω) k) + cΔ • delta k := by
      ext ω; simp [ecLyap_apply, cU, cΔ]
    rw [heq]
    filter_upwards [condExp_add (hlk_int.add (hUk_int.smul cU)) ((hVR.integrable_delta k).smul cΔ)
      (ℱ k), condExp_add hlk_int (hUk_int.smul cU) (ℱ k),
      condExp_smul (μ := μ) cU (fun ω ↦ stepDiffAvgSq G (fun m ↦ x m ω) k) (ℱ k),
      condExp_smul (μ := μ) cΔ (delta k) (ℱ k)] with ω h1ω h2ω hs1ω hs2ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1ω h2ω hs1ω hs2ω ⊢
    rw [h1ω, h2ω, hs1ω, hs2ω]
  have hcond_Uk : μ[(fun ω ↦ stepDiffAvgSq G (fun m ↦ x m ω) k) | ℱ k] =
      fun ω ↦ stepDiffAvgSq G (fun m ↦ x m ω) k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (stronglyMeasurable_stepDiffAvgSq hG hVR.adapted_x k)
      hUk_int
  have hlam_eq : lambdaSublinearK r rho theta thetaHat L beta t mu k * (t k - mu) ^ 2 =
      4 * beta * (t k - mu) * (t k - r - mu) * (L⁻¹ - beta) -
        4 * beta ^ 2 * (theta + thetaHat) * (t k - mu) ^ 2 / rho := by
    rw [lambdaSublinearK_apply]
    field_simp [show t k - mu ≠ 0 by linarith [ht k], hVR.rho_pos.ne']
  filter_upwards [le_bound_Lk hn hG xStar hr hmu hβ0 ht hθ hγ hη hVFKM hVR.memLp_x
      hVR.memLp_sTilde hVR.unbiased hk, hVR.var_le k hk,
      scaled_delta_telescope_ae (beta := beta) hr ht hγ hVR hk, hec_split]
    with ω hLkω hvarω hΔω hecω
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcond_Uk] at hecω
  have he2 := mul_le_mul_of_nonneg_left hvarω (by positivity : 0 ≤ 4 * beta ^ 2 * (t k - mu) ^ 2)
  rw [hecω, ecLyap_apply, hlam_eq]
  dsimp only [cU, cΔ] at *
  linear_combination hLkω + he2 + hΔω

/-- Specialization of `le_AVFR4NE_key_estimate` to the sublinear schedule `t = sublinearT r` and
`mu = 1`, giving the almost-sure conditional descent inequality for `ecLyap`. -/
theorem ecLyap_ae_descent
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} (hn : 0 < n) {L : ℝ} {G : Fin n → E → E} (hG : IsAveragedCocoercive L G)
    {xStar : E} (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G))
    {r beta rho theta thetaHat : ℝ} (hr : 2 < r) (hβ_pos : 0 < beta)
    (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L)
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (sublinearGamma r) ℱ μ x sTilde
      rho theta thetaHat delta)
    {k : ℕ} (hk : 1 ≤ k) :
    μ[ecLyap G beta r 1 (sublinearT r) rho thetaHat delta x xStar k | ℱ k] ≤ᵐ[μ]
      fun ω ↦ ecLyap G beta r 1 (sublinearT r) rho thetaHat delta x xStar (k - 1) ω -
        lambdaSublinear r rho theta thetaHat L beta * ((k : ℝ) + r) ^ 2 *
          stepDiffAvgSq G (fun m ↦ x m ω) k -
        (2 * (k : ℝ) + r + 1) * ‖x k ω - x (k - 1) ω‖ ^ 2 := by
  have hr0 : 0 < r := by linarith
  have ht : ∀ m, r + 1 ≤ sublinearT r m := fun m ↦ by
    rw [sublinearT_apply]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hβ_inv : beta ≤ L⁻¹ :=
    (hβ_lt.trans (betaBarSublinear_lt_inv_L hr0 hVR.rho_pos hVR.theta_pos hVR.thetaHat_nonneg
      hG.pos)).le
  have hlam_le := lambdaSublinear_le_lambdaSublinearK hr0 hVR.rho_pos hVR.theta_pos
    hVR.thetaHat_nonneg hG.pos hβ_pos hβ_lt hk
  filter_upwards [le_AVFR4NE_key_estimate hn hG xStar hr0 one_pos hβ_pos.le ht
      (sublinearTheta_eq_param r) (sublinearGamma_eq_param r) (sublinearEta_eq_param r beta)
      hVFKM hVR hk] with ω hω
  have htm_eq : sublinearT r k - 1 = (k : ℝ) + r := by rw [sublinearT_apply]; ring
  have h2t_eq : 1 * (2 * sublinearT r k - r - 1) = 2 * (k : ℝ) + r + 1 := by
    rw [sublinearT_apply]; ring
  have htdiff : sublinearT r (k - 1) - sublinearT r k + r = r - 1 := by
    rw [sublinearT_apply, sublinearT_apply, Nat.cast_sub hk, Nat.cast_one]; ring
  have hinner := inner_sub_beta_norm_sq_nonneg hn hG hxStar hβ_inv (x (k - 1) ω)
  have hgrad : 0 ≤ 4 * r * beta * (sublinearT r (k - 1) - sublinearT r k + r) *
      (⟪finiteSumOp G (x (k - 1) ω), x (k - 1) ω - xStar⟫_ℝ -
        beta * ‖finiteSumOp G (x (k - 1) ω)‖ ^ 2) := by
    rw [htdiff]; have hr1 : 0 ≤ r - 1 := by linarith
    exact mul_nonneg (by positivity) hinner
  have hlam_mul :
      lambdaSublinear r rho theta thetaHat L beta * ((k : ℝ) + r) ^ 2 *
          stepDiffAvgSq G (fun m ↦ x m ω) k ≤
        lambdaSublinearK r rho theta thetaHat L beta (sublinearT r) 1 k *
          (sublinearT r k - 1) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k := by
    rw [htm_eq]
    linarith [mul_le_mul_of_nonneg_right hlam_le
      (mul_nonneg (sq_nonneg ((k : ℝ) + r)) (stepDiffAvgSq_nonneg G (fun m ↦ x m ω) k))]
  linear_combination hω + hlam_mul + hgrad - ‖x k ω - x (k - 1) ω‖ ^ 2 * h2t_eq

end OneIterationAnalysis

end

end Papers.arxiv_2406_02413
