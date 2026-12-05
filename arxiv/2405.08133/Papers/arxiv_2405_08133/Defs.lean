module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Tristan Larson,
   "Asymptotics of bivariate algebraico-logarithmic generating functions", arXiv:2405.08133,
   https://arxiv.org/abs/2405.08133. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.AlgebraicSingularity
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Complex.PowerSeries.Polydisc

/-!
# Definitions and Setup for Bivariate Algebraico-Logarithmic Asymptotics

Core definitions, hypothesis structures, bivariate Cauchy integral representations, and
holomorphic branch logarithms for bivariate generating functions of the form
`H(x, y) ^ (-α) * (log (H(x, y))) ^ β`, formalized from `arXiv:2405.08133` under standard Lean
axioms.

## Main declarations

- `partialX`, `partialY`, `partialXX`, `partialXY`, `partialYY`: first and second complex partial
  derivatives of `H : ℂ → ℂ → ℂ`.
- `chi1`, `chi2`, `saddleM`, `changeVarX`, `tildeH`: critical-point expansion constants, quadratic
  coordinate change `u = x + χ₁(y - q) + χ₂(y - q)²`, and transformed denominator `H̃(u, v)`.
- `errCoeff`, `errCoeffDivGamma`: logarithmic-series expansion coefficients `mathcal{E}_j` and
  their `1 / Γ(α)`-normalized counterparts (well-defined at `α = 0`).
- `correctionK`, `correctionL`, `correctionN`: product-integral correction factors `K`, `L`, `N`.
- `SmoothMinimalCritical`: bundled hypotheses for a smooth, strictly minimal critical point
  `(p, q)` of `H` in direction `lam` on `Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂`.
- `bivarCoeff`, `bivarTorusIntegral`, `bivarCoeff_eq_bivarTorusIntegral`, `hasSum_bivarCoeff`:
  bivariate Taylor coefficients and polydisc Cauchy torus integral identity.
- `branchLogH`, `logHIntegrand`, `mainTerm`: radial holomorphic branch of `log (H(x, y))` on
  `Metric.ball 0 p ×ˢ Metric.ball 0 q`, the analytic integrand, and the leading asymptotic term.

## Source correspondence

- `\label{thm:logH}` (`FPSAC-Logarithmic-arXiv.tex`): `SmoothMinimalCritical`, `chi1`, `chi2`,
  `saddleM`, `errCoeff`, `errCoeffDivGamma`, `mainTerm`.
- Step 1 & `\label{sec:ProductIntegrand}`: `changeVarX`, `tildeH`, `correctionK`, `correctionL`,
  `correctionN`.
- `\label{eq:Cauchy}`: `bivarCoeff`, `bivarTorusIntegral`, `bivarCoeff_eq_bivarTorusIntegral`,
  `branchLogH`, `logHIntegrand`.
- `\label{lem:uInt}`: `errCoeff`, `errCoeffDivGamma`.

## Formalization Notes

- In `\label{thm:logH}`, requiring `H` to have non-negative Taylor coefficients at `(0, 0)` while
  `H(p, q) = 0` for `p, q > 0` and `H_x(p, q) ≠ 0` is contradictory on a polydisc containing
  `(p, q)`; `SmoothMinimalCritical` replaces that condition by real-valuedness on real points,
  `0 < (H 0 0).re`, and strict minimality on `Metric.closedBall 0 p ×ˢ Metric.closedBall 0 q`.
- In `\label{lem:uInt}`, the display for `\mathcal{E}_j` omits the exponent `^k` on the
  logarithm factor; `errCoeff` includes `(Complex.log ...) ^ k` matching `\label{thm:logH}`.
-/

public section

namespace Papers.arxiv_2405_08133

open Complex Filter MeasureTheory Metric Set Topology
open scoped Nat

/-! ### Partial derivatives -/

/-- First partial derivative of `H : ℂ → ℂ → ℂ` in its first argument at `(x, y)`. -/
noncomputable def partialX (H : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  deriv (fun z ↦ H z y) x

/-- Unfolding formula for `partialX`. -/
theorem partialX_def :
    partialX = fun (H : ℂ → ℂ → ℂ) (x y : ℂ) ↦ deriv (fun z ↦ H z y) x := by rfl

@[simp]
theorem partialX_apply (H : ℂ → ℂ → ℂ) (x y : ℂ) :
    partialX H x y = deriv (fun z ↦ H z y) x := by rfl

/-- First partial derivative of `H : ℂ → ℂ → ℂ` in its second argument at `(x, y)`. -/
noncomputable def partialY (H : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  deriv (fun w ↦ H x w) y

/-- Unfolding formula for `partialY`. -/
theorem partialY_def :
    partialY = fun (H : ℂ → ℂ → ℂ) (x y : ℂ) ↦ deriv (fun w ↦ H x w) y := by rfl

@[simp]
theorem partialY_apply (H : ℂ → ℂ → ℂ) (x y : ℂ) :
    partialY H x y = deriv (fun w ↦ H x w) y := by rfl

/-- Second partial derivative of `H : ℂ → ℂ → ℂ` in its first argument twice at `(x, y)`. -/
noncomputable def partialXX (H : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  deriv (fun z ↦ partialX H z y) x

/-- Unfolding formula for `partialXX`. -/
theorem partialXX_def :
    partialXX = fun (H : ℂ → ℂ → ℂ) (x y : ℂ) ↦ deriv (fun z ↦ partialX H z y) x := by rfl

@[simp]
theorem partialXX_apply (H : ℂ → ℂ → ℂ) (x y : ℂ) :
    partialXX H x y = deriv (fun z ↦ partialX H z y) x := by rfl

/-- Mixed second partial derivative `∂_y ∂_x H(x, y)`. -/
noncomputable def partialXY (H : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  deriv (fun w ↦ partialX H x w) y

/-- Unfolding formula for `partialXY`. -/
theorem partialXY_def :
    partialXY = fun (H : ℂ → ℂ → ℂ) (x y : ℂ) ↦ deriv (fun w ↦ partialX H x w) y := by rfl

@[simp]
theorem partialXY_apply (H : ℂ → ℂ → ℂ) (x y : ℂ) :
    partialXY H x y = deriv (fun w ↦ partialX H x w) y := by rfl

/-- Second partial derivative of `H : ℂ → ℂ → ℂ` in its second argument twice at `(x, y)`. -/
noncomputable def partialYY (H : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  deriv (fun w ↦ partialY H x w) y

/-- Unfolding formula for `partialYY`. -/
theorem partialYY_def :
    partialYY = fun (H : ℂ → ℂ → ℂ) (x y : ℂ) ↦ deriv (fun w ↦ partialY H x w) y := by rfl

@[simp]
theorem partialYY_apply (H : ℂ → ℂ → ℂ) (x y : ℂ) :
    partialYY H x y = deriv (fun w ↦ partialY H x w) y := by rfl

/-! ### Critical-point constants, coordinate change, and error coefficients -/

/-- First-order critical-point slope `χ₁ = H_y(p, q) / H_x(p, q)`. -/
noncomputable def chi1 (H : ℂ → ℂ → ℂ) (p q : ℂ) : ℂ :=
  partialY H p q / partialX H p q

/-- Unfolding formula for `chi1`. -/
theorem chi1_def :
    chi1 = fun (H : ℂ → ℂ → ℂ) (p q : ℂ) ↦ partialY H p q / partialX H p q := by rfl

@[simp]
theorem chi1_apply (H : ℂ → ℂ → ℂ) (p q : ℂ) :
    chi1 H p q = partialY H p q / partialX H p q := by rfl

/-- Second-order critical-point curvature parameter `χ₂`. -/
noncomputable def chi2 (H : ℂ → ℂ → ℂ) (p q : ℂ) : ℂ :=
  (1 / (2 * partialX H p q)) *
    ((chi1 H p q) ^ 2 * partialXX H p q - 2 * chi1 H p q * partialXY H p q + partialYY H p q)

/-- Unfolding formula for `chi2`. -/
theorem chi2_def :
    chi2 = fun (H : ℂ → ℂ → ℂ) (p q : ℂ) ↦
      (1 / (2 * partialX H p q)) *
        ((chi1 H p q) ^ 2 * partialXX H p q -
          2 * chi1 H p q * partialXY H p q + partialYY H p q) := by rfl

@[simp]
theorem chi2_apply (H : ℂ → ℂ → ℂ) (p q : ℂ) :
    chi2 H p q =
      (1 / (2 * partialX H p q)) *
        ((chi1 H p q) ^ 2 * partialXX H p q -
          2 * chi1 H p q * partialXY H p q + partialYY H p q) := by rfl

/-- Saddle-point phase constant `M = -2 χ₂ / p - χ₁² / p² - 1 / (λ q²)`. -/
noncomputable def saddleM (H : ℂ → ℂ → ℂ) (p q lam : ℂ) : ℂ :=
  -(2 * chi2 H p q / p) - (chi1 H p q) ^ 2 / p ^ 2 - 1 / (lam * q ^ 2)

/-- Unfolding formula for `saddleM`. -/
theorem saddleM_def :
    saddleM = fun (H : ℂ → ℂ → ℂ) (p q lam : ℂ) ↦
      -(2 * chi2 H p q / p) - (chi1 H p q) ^ 2 / p ^ 2 - 1 / (lam * q ^ 2) := by rfl

@[simp]
theorem saddleM_apply (H : ℂ → ℂ → ℂ) (p q lam : ℂ) :
    saddleM H p q lam =
      -(2 * chi2 H p q / p) - (chi1 H p q) ^ 2 / p ^ 2 - 1 / (lam * q ^ 2) := by rfl

/-- Inverse quadratic coordinate change `x(u, v) = u - χ₁(v - q) - χ₂(v - q)²`. -/
noncomputable def changeVarX (H : ℂ → ℂ → ℂ) (p q u v : ℂ) : ℂ :=
  u - chi1 H p q * (v - q) - chi2 H p q * (v - q) ^ 2

/-- Unfolding formula for `changeVarX`. -/
theorem changeVarX_def :
    changeVarX = fun (H : ℂ → ℂ → ℂ) (p q u v : ℂ) ↦
      u - chi1 H p q * (v - q) - chi2 H p q * (v - q) ^ 2 := by rfl

@[simp]
theorem changeVarX_apply (H : ℂ → ℂ → ℂ) (p q u v : ℂ) :
    changeVarX H p q u v = u - chi1 H p q * (v - q) - chi2 H p q * (v - q) ^ 2 := by rfl

/-- At `(p, q)`, `changeVarX` evaluates to `p`. -/
theorem changeVarX_self (H : ℂ → ℂ → ℂ) (p q : ℂ) : changeVarX H p q p q = p := by
  simp

/-- Transformed analytic function `H̃(u, v) = H(x(u, v), v)` in `(u, v)` coordinates. -/
noncomputable def tildeH (H : ℂ → ℂ → ℂ) (p q u v : ℂ) : ℂ :=
  H (changeVarX H p q u v) v

/-- Unfolding formula for `tildeH`. -/
theorem tildeH_def :
    tildeH = fun (H : ℂ → ℂ → ℂ) (p q u v : ℂ) ↦ H (changeVarX H p q u v) v := by rfl

@[simp]
theorem tildeH_apply (H : ℂ → ℂ → ℂ) (p q u v : ℂ) :
    tildeH H p q u v = H (changeVarX H p q u v) v := by rfl

/-- At `(p, q)`, `tildeH` evaluates to `H p q`. -/
theorem tildeH_self (H : ℂ → ℂ → ℂ) (p q : ℂ) : tildeH H p q p q = H p q := by
  simp

/-- Logarithmic-series expansion coefficient `\mathcal{E}_j` in the asymptotic expansion. -/
noncomputable def errCoeff (H : ℂ → ℂ → ℂ) (p q α : ℂ) (β j : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (j + 1),
    (β.choose j : ℂ) * (j.choose k : ℂ) *
      (Complex.log (-1 / (p * partialX H p q))) ^ k *
      Complex.Gamma α * iteratedDeriv (j - k) (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α

/-- Unfolding formula for `errCoeff`. -/
theorem errCoeff_def :
    errCoeff = fun (H : ℂ → ℂ → ℂ) (p q α : ℂ) (β j : ℕ) ↦
      ∑ k ∈ Finset.range (j + 1),
        (β.choose j : ℂ) * (j.choose k : ℂ) *
          (Complex.log (-1 / (p * partialX H p q))) ^ k *
          Complex.Gamma α * iteratedDeriv (j - k) (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α := by rfl

@[simp]
theorem errCoeff_apply (H : ℂ → ℂ → ℂ) (p q α : ℂ) (β j : ℕ) :
    errCoeff H p q α β j =
      ∑ k ∈ Finset.range (j + 1),
        (β.choose j : ℂ) * (j.choose k : ℂ) *
          (Complex.log (-1 / (p * partialX H p q))) ^ k *
          Complex.Gamma α * iteratedDeriv (j - k) (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α := by rfl

/-- `1 / Γ(α)`-normalized logarithmic-series expansion coefficient, well-defined at `α = 0`. -/
noncomputable def errCoeffDivGamma (H : ℂ → ℂ → ℂ) (p q α : ℂ) (β j : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (j + 1),
    (β.choose j : ℂ) * (j.choose k : ℂ) *
      (Complex.log (-1 / (p * partialX H p q))) ^ k *
      iteratedDeriv (j - k) (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α

/-- Unfolding formula for `errCoeffDivGamma`. -/
theorem errCoeffDivGamma_def :
    errCoeffDivGamma = fun (H : ℂ → ℂ → ℂ) (p q α : ℂ) (β j : ℕ) ↦
      ∑ k ∈ Finset.range (j + 1),
        (β.choose j : ℂ) * (j.choose k : ℂ) *
          (Complex.log (-1 / (p * partialX H p q))) ^ k *
          iteratedDeriv (j - k) (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α := by rfl

@[simp]
theorem errCoeffDivGamma_apply (H : ℂ → ℂ → ℂ) (p q α : ℂ) (β j : ℕ) :
    errCoeffDivGamma H p q α β j =
      ∑ k ∈ Finset.range (j + 1),
        (β.choose j : ℂ) * (j.choose k : ℂ) *
          (Complex.log (-1 / (p * partialX H p q))) ^ k *
          iteratedDeriv (j - k) (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α := by rfl

/-- Factorization `errCoeff = Γ(α) * errCoeffDivGamma`. -/
theorem errCoeff_eq_gamma_mul_errCoeffDivGamma
    (H : ℂ → ℂ → ℂ) (p q α : ℂ) (β j : ℕ) :
    errCoeff H p q α β j = Complex.Gamma α * errCoeffDivGamma H p q α β j := by
  simp only [errCoeff_apply, errCoeffDivGamma_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Zeroth normalized error coefficient equals `(Complex.Gamma α)⁻¹`. -/
theorem errCoeffDivGamma_zero (H : ℂ → ℂ → ℂ) (p q α : ℂ) (β : ℕ) :
    errCoeffDivGamma H p q α β 0 = (Complex.Gamma α)⁻¹ := by
  simp [errCoeffDivGamma_apply]

/-- Zeroth error coefficient equals `1` whenever `Complex.Gamma α ≠ 0`. -/
theorem errCoeff_zero (H : ℂ → ℂ → ℂ) (p q : ℂ) {α : ℂ} (hα : Complex.Gamma α ≠ 0) (β : ℕ) :
    errCoeff H p q α β 0 = 1 := by
  rw [errCoeff_eq_gamma_mul_errCoeffDivGamma, errCoeffDivGamma_zero, mul_inv_cancel₀ hα]

/-! ### Product-integral correction factors -/

/-- Monomial-weight correction factor `K(u, v)` in the product-integral approximation. -/
noncomputable def correctionK (H : ℂ → ℂ → ℂ) (p q u v : ℂ) (r : ℕ) : ℂ :=
  ((1 - (chi1 H p q * (v - q) + chi2 H p q * (v - q) ^ 2) / u) /
    (1 - (chi1 H p q * (v - q) + chi2 H p q * (v - q) ^ 2) / p)) ^ (-((r : ℤ) + 1))

/-- Unfolding formula for `correctionK`. -/
theorem correctionK_def :
    correctionK = fun (H : ℂ → ℂ → ℂ) (p q u v : ℂ) (r : ℕ) ↦
      ((1 - (chi1 H p q * (v - q) + chi2 H p q * (v - q) ^ 2) / u) /
        (1 - (chi1 H p q * (v - q) + chi2 H p q * (v - q) ^ 2) / p)) ^ (-((r : ℤ) + 1)) := by rfl

@[simp]
theorem correctionK_apply (H : ℂ → ℂ → ℂ) (p q u v : ℂ) (r : ℕ) :
    correctionK H p q u v r =
      ((1 - (chi1 H p q * (v - q) + chi2 H p q * (v - q) ^ 2) / u) /
        (1 - (chi1 H p q * (v - q) + chi2 H p q * (v - q) ^ 2) / p)) ^ (-((r : ℤ) + 1)) := by rfl

/-- Power-factor correction `L(u, v) = (H̃(u, v) / (H_x(p, q) (u - p))) ^ (-α)`. -/
noncomputable def correctionL (H : ℂ → ℂ → ℂ) (p q u v α : ℂ) : ℂ :=
  (tildeH H p q u v / (partialX H p q * (u - p))) ^ (-α)

/-- Unfolding formula for `correctionL`. -/
theorem correctionL_def :
    correctionL = fun (H : ℂ → ℂ → ℂ) (p q u v α : ℂ) ↦
      (tildeH H p q u v / (partialX H p q * (u - p))) ^ (-α) := by rfl

@[simp]
theorem correctionL_apply (H : ℂ → ℂ → ℂ) (p q u v α : ℂ) :
    correctionL H p q u v α = (tildeH H p q u v / (partialX H p q * (u - p))) ^ (-α) := by rfl

/-- Logarithmic correction factor `N(u, v) = (log H̃(u, v) / log (H_x(p, q) (u - p))) ^ β`. -/
noncomputable def correctionN (H : ℂ → ℂ → ℂ) (p q u v : ℂ) (β : ℕ) : ℂ :=
  (Complex.log (tildeH H p q u v) / Complex.log (partialX H p q * (u - p))) ^ β

/-- Unfolding formula for `correctionN`. -/
theorem correctionN_def :
    correctionN = fun (H : ℂ → ℂ → ℂ) (p q u v : ℂ) (β : ℕ) ↦
      (Complex.log (tildeH H p q u v) / Complex.log (partialX H p q * (u - p))) ^ β := by rfl

@[simp]
theorem correctionN_apply (H : ℂ → ℂ → ℂ) (p q u v : ℂ) (β : ℕ) :
    correctionN H p q u v β =
      (Complex.log (tildeH H p q u v) / Complex.log (partialX H p q * (u - p))) ^ β := by rfl

/-! ### Smooth minimal critical point hypotheses -/

/-- Hypotheses characterizing a single smooth, strictly minimal critical point `(p, q)` of an
analytic function `H : ℂ → ℂ → ℂ` on `Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂` in direction `lam`. -/
structure SmoothMinimalCritical (H : ℂ → ℂ → ℂ) (p q lam R₁ R₂ : ℝ) : Prop where
  /-- Critical radius `p` is positive. -/
  p_pos : 0 < p
  /-- Critical radius `p` lies strictly inside the first domain radius `R₁`. -/
  p_lt : p < R₁
  /-- Critical radius `q` is positive. -/
  q_pos : 0 < q
  /-- Critical radius `q` lies strictly inside the second domain radius `R₂`. -/
  q_lt : q < R₂
  /-- Direction slope `lam` is positive. -/
  lam_pos : 0 < lam
  /-- `H` is jointly complex-analytic on the polydisc `Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂`. -/
  analyticOn : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ H z.1 z.2) (Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂)
  /-- `H` takes real values on real points in the polydisc. -/
  realOn : ∀ x y : ℝ, |x| < R₁ → |y| < R₂ → (H (x : ℂ) (y : ℂ)).im = 0
  /-- `H(0, 0)` has strictly positive real part. -/
  H_zero_zero_pos : 0 < (H 0 0).re
  /-- `(p, q)` lies on the singular variety `H(x, y) = 0`. -/
  H_crit_zero : H (p : ℂ) (q : ℂ) = 0
  /-- `(p, q)` is the unique zero of `H` in the closed polydisc
  `Metric.closedBall 0 p ×ˢ Metric.closedBall 0 q`. -/
  strictly_minimal : ∀ x y : ℂ, ‖x‖ ≤ p → ‖y‖ ≤ q → H x y = 0 → x = p ∧ y = q
  /-- Smoothness condition `H_x(p, q) ≠ 0`. -/
  partialX_ne_zero : partialX H p q ≠ 0
  /-- Critical-point direction equation `p H_x(p, q) = λ q H_y(p, q)`. -/
  crit_eq : (p : ℂ) * partialX H p q = (lam : ℂ) * q * partialY H p q
  /-- Non-degeneracy of the saddle-point phase constant `M`. -/
  saddleM_ne_zero : saddleM H p q lam ≠ 0

namespace SmoothMinimalCritical

variable {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ : ℝ}

/-- The first domain radius `R₁` is positive. -/
theorem R₁_pos (h : SmoothMinimalCritical H p q lam R₁ R₂) : 0 < R₁ :=
  h.p_pos.trans h.p_lt

/-- The second domain radius `R₂` is positive. -/
theorem R₂_pos (h : SmoothMinimalCritical H p q lam R₁ R₂) : 0 < R₂ :=
  h.q_pos.trans h.q_lt

/-- `H(0, 0)` has zero imaginary part. -/
theorem H_zero_zero_im (h : SmoothMinimalCritical H p q lam R₁ R₂) : (H 0 0).im = 0 := by
  simpa using h.realOn 0 0 (by simpa using h.R₁_pos) (by simpa using h.R₂_pos)

/-- `H(0, 0)` is nonzero. -/
theorem H_zero_zero_ne_zero (h : SmoothMinimalCritical H p q lam R₁ R₂) : H 0 0 ≠ 0 :=
  fun h0 ↦ absurd (by simp [h0]) h.H_zero_zero_pos.ne'

/-- `H(0, 0)` equals the real coercion of its real part. -/
theorem H_zero_zero_eq_ofReal (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    H 0 0 = ((H 0 0).re : ℂ) :=
  Complex.ext rfl h.H_zero_zero_im

/-- `H` is nonzero throughout `Metric.ball 0 p ×ˢ Metric.ball 0 q`. -/
theorem H_ne_zero_of_mem_ball (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {x y : ℂ} (hx : x ∈ Metric.ball 0 p) (hy : y ∈ Metric.ball 0 q) : H x y ≠ 0 := by
  intro hzero
  rw [Metric.mem_ball, dist_zero_right] at hx hy
  have hpx := (h.strictly_minimal x y hx.le hy.le hzero).1
  rw [hpx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.p_pos] at hx
  exact hx.false

/-- `H` is nonzero on `(Metric.closedBall 0 p ×ˢ Metric.closedBall 0 q) \ {(p, q)}`. -/
theorem H_ne_zero_of_mem_closedBall (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {x y : ℂ} (hx : x ∈ Metric.closedBall 0 p) (hy : y ∈ Metric.closedBall 0 q)
    (hne : (x, y) ≠ ((p : ℂ), (q : ℂ))) : H x y ≠ 0 := by
  intro hzero
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  have ⟨hpx, hqy⟩ := h.strictly_minimal x y hx hy hzero
  exact hne (Prod.ext hpx hqy)

/-- `partialY H p q` is nonzero. -/
theorem partialY_ne_zero (h : SmoothMinimalCritical H p q lam R₁ R₂) : partialY H p q ≠ 0 := by
  intro hy0
  have h0 : (p : ℂ) * partialX H p q = 0 := by rw [h.crit_eq, hy0, mul_zero]
  rcases mul_eq_zero.mp h0 with hp0 | hx0
  · exact h.p_pos.ne' (Complex.ofReal_eq_zero.mp hp0)
  · exact h.partialX_ne_zero hx0

/-- Critical-point ratio identity `χ₁ = p / (λ q)`. -/
theorem chi1_eq (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    chi1 H p q = (p : ℂ) / ((lam : ℂ) * (q : ℂ)) := by
  rw [chi1_apply, div_eq_div_iff h.partialX_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr h.lam_pos.ne')
      (Complex.ofReal_ne_zero.mpr h.q_pos.ne'))]
  rw [h.crit_eq]; ring

/-- `chi1 H p q` is nonzero. -/
theorem chi1_ne_zero (h : SmoothMinimalCritical H p q lam R₁ R₂) : chi1 H p q ≠ 0 := by
  rw [h.chi1_eq]
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr h.p_pos.ne')
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr h.lam_pos.ne')
      (Complex.ofReal_ne_zero.mpr h.q_pos.ne'))

private theorem partialX_eq_fderiv {x y : ℂ}
    (hH : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ H z.1 z.2) (x, y)) :
    partialX H x y = fderiv ℂ (fun z : ℂ × ℂ ↦ H z.1 z.2) (x, y) (1, 0) := by
  have hd := (hH.differentiableAt.hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).hasDerivAt
  simpa [partialX_apply, Function.comp_def] using hd.deriv

private theorem partialY_eq_fderiv {x y : ℂ}
    (hH : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ H z.1 z.2) (x, y)) :
    partialY H x y = fderiv ℂ (fun z : ℂ × ℂ ↦ H z.1 z.2) (x, y) (0, 1) := by
  have hd := (hH.differentiableAt.hasFDerivAt.comp y
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))).hasDerivAt
  simpa [partialY_apply, Function.comp_def] using hd.deriv

/-- `partialX H` is jointly analytic on `Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂`. -/
theorem analyticOn_partialX (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ partialX H z.1 z.2)
      (Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂) := by
  intro z hz
  refine (((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).analyticAt _).comp
    (h.analyticOn.fderiv z hz)).congr ?_
  filter_upwards [(Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hz] with w hw
  exact (partialX_eq_fderiv (h.analyticOn w hw)).symm

/-- `partialY H` is jointly analytic on `Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂`. -/
theorem analyticOn_partialY (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ partialY H z.1 z.2)
      (Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂) := by
  intro z hz
  refine (((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp
    (h.analyticOn.fderiv z hz)).congr ?_
  filter_upwards [(Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hz] with w hw
  exact (partialY_eq_fderiv (h.analyticOn w hw)).symm

private theorem deriv_im_zero_of_real {f : ℂ → ℂ} {x R : ℝ} (hx : |x| < R)
    (hf : DifferentiableAt ℂ f (x : ℂ)) (hreal : ∀ t : ℝ, |t| < R → (f (t : ℂ)).im = 0) :
    (deriv f (x : ℂ)).im = 0 := by
  have hc : HasDerivAt (fun t : ℝ ↦ f (t : ℂ)) (deriv f (x : ℂ)) x := by
    simpa using hf.hasDerivAt.comp_ofReal
  have hd : HasDerivAt (fun t : ℝ ↦ (f (t : ℂ)).im) ((deriv f (x : ℂ)).im) x := by
    simpa [Function.comp_def, Complex.imCLM_apply] using
      (Complex.imCLM.hasFDerivAt (x := f (x : ℂ))).comp_hasDerivAt x hc
  have hev : (fun t : ℝ ↦ (f (t : ℂ)).im) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hx)] with t ht
    exact hreal t (abs_lt.mpr ht)
  exact hd.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev)

private theorem p_abs_lt (h : SmoothMinimalCritical H p q lam R₁ R₂) : |p| < R₁ := by
  simpa [abs_of_pos h.p_pos] using h.p_lt

private theorem q_abs_lt (h : SmoothMinimalCritical H p q lam R₁ R₂) : |q| < R₂ := by
  simpa [abs_of_pos h.q_pos] using h.q_lt

private theorem pq_mem_ball (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    ((p : ℂ), (q : ℂ)) ∈ Metric.ball (0 : ℂ) R₁ ×ˢ Metric.ball (0 : ℂ) R₂ := by
  simp [h.p_abs_lt, h.q_abs_lt]

private theorem ofReal_re_of_im_zero {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext rfl hz

/-- `partialX H x y` is real on real points in `Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂`. -/
theorem partialX_im (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {x y : ℝ} (hx : |x| < R₁) (hy : |y| < R₂) : (partialX H x y).im = 0 := by
  have hmem : ((x : ℂ), (y : ℂ)) ∈ Metric.ball (0 : ℂ) R₁ ×ˢ Metric.ball (0 : ℂ) R₂ := by
    simp [hx, hy]
  exact deriv_im_zero_of_real hx (((h.analyticOn _ hmem).comp₂
    analyticAt_id analyticAt_const).differentiableAt) fun _ ht ↦ h.realOn _ y ht hy

/-- `partialY H x y` is real on real points in `Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂`. -/
theorem partialY_im (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {x y : ℝ} (hx : |x| < R₁) (hy : |y| < R₂) : (partialY H x y).im = 0 := by
  have hmem : ((x : ℂ), (y : ℂ)) ∈ Metric.ball (0 : ℂ) R₁ ×ˢ Metric.ball (0 : ℂ) R₂ := by
    simp [hx, hy]
  exact deriv_im_zero_of_real hy (((h.analyticOn _ hmem).comp₂
    analyticAt_const analyticAt_id).differentiableAt) fun _ ht ↦ h.realOn x _ hx ht

/-- `partialXX H p q` has zero imaginary part. -/
theorem partialXX_im (h : SmoothMinimalCritical H p q lam R₁ R₂) : (partialXX H p q).im = 0 :=
  deriv_im_zero_of_real h.p_abs_lt (((h.analyticOn_partialX _ h.pq_mem_ball).comp₂
    analyticAt_id analyticAt_const).differentiableAt) fun _ ht ↦ h.partialX_im ht h.q_abs_lt

/-- `partialXY H p q` has zero imaginary part. -/
theorem partialXY_im (h : SmoothMinimalCritical H p q lam R₁ R₂) : (partialXY H p q).im = 0 :=
  deriv_im_zero_of_real h.q_abs_lt (((h.analyticOn_partialX _ h.pq_mem_ball).comp₂
    analyticAt_const analyticAt_id).differentiableAt) fun _ ht ↦ h.partialX_im h.p_abs_lt ht

/-- `partialYY H p q` has zero imaginary part. -/
theorem partialYY_im (h : SmoothMinimalCritical H p q lam R₁ R₂) : (partialYY H p q).im = 0 :=
  deriv_im_zero_of_real h.q_abs_lt (((h.analyticOn_partialY _ h.pq_mem_ball).comp₂
    analyticAt_const analyticAt_id).differentiableAt) fun _ ht ↦ h.partialY_im h.p_abs_lt ht

/-- `chi1 H p q` has zero imaginary part. -/
theorem chi1_im (h : SmoothMinimalCritical H p q lam R₁ R₂) : (chi1 H p q).im = 0 := by
  rw [h.chi1_eq, show ((lam : ℂ) * (q : ℂ)) = ((lam * q : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_div, Complex.ofReal_im]

/-- `chi2 H p q` has zero imaginary part. -/
theorem chi2_im (h : SmoothMinimalCritical H p q lam R₁ R₂) : (chi2 H p q).im = 0 := by
  rw [chi2_apply, ofReal_re_of_im_zero (h.partialX_im h.p_abs_lt h.q_abs_lt),
    ofReal_re_of_im_zero h.chi1_im, ofReal_re_of_im_zero h.partialXX_im,
    ofReal_re_of_im_zero h.partialXY_im, ofReal_re_of_im_zero h.partialYY_im]
  norm_cast

/-- `saddleM H p q lam` has zero imaginary part. -/
theorem saddleM_im (h : SmoothMinimalCritical H p q lam R₁ R₂) : (saddleM H p q lam).im = 0 := by
  rw [saddleM_apply, ofReal_re_of_im_zero h.chi1_im, ofReal_re_of_im_zero h.chi2_im]
  norm_cast

end SmoothMinimalCritical

/-! ### Bivariate Taylor coefficients, torus Cauchy integrals, and holomorphic branch log -/

/-- Bivariate Taylor coefficient `[x^r y^s] f(x, y)` via iterated derivatives at `(0, 0)`. -/
noncomputable def bivarCoeff (f : ℂ → ℂ → ℂ) (r s : ℕ) : ℂ :=
  iteratedDeriv r (fun x ↦ iteratedDeriv s (fun y ↦ f x y) 0) 0 / ((r ! : ℂ) * (s ! : ℂ))

/-- Unfolding formula for `bivarCoeff`. -/
theorem bivarCoeff_def :
    bivarCoeff = fun (f : ℂ → ℂ → ℂ) (r s : ℕ) ↦
      iteratedDeriv r (fun x ↦ iteratedDeriv s (fun y ↦ f x y) 0) 0 /
        ((r ! : ℂ) * (s ! : ℂ)) := by rfl

@[simp]
theorem bivarCoeff_apply (f : ℂ → ℂ → ℂ) (r s : ℕ) :
    bivarCoeff f r s =
      iteratedDeriv r (fun x ↦ iteratedDeriv s (fun y ↦ f x y) 0) 0 /
        ((r ! : ℂ) * (s ! : ℂ)) := by rfl

/-- Bivariate Cauchy torus integral
`(-1 / (4 π²)) ∯_{T(0, ![r₁, r₂])} f(z₀, z₁) z₀^{-r-1} z₁^{-s-1}`. -/
noncomputable def bivarTorusIntegral (f : ℂ → ℂ → ℂ) (r₁ r₂ : ℝ) (r s : ℕ) : ℂ :=
  (-1 / (4 * (Real.pi : ℂ) ^ 2)) *
    ∯ z in T(0, ![r₁, r₂]), f (z 0) (z 1) * (z 0) ^ (-((r : ℤ) + 1)) * (z 1) ^ (-((s : ℤ) + 1))

/-- Unfolding formula for `bivarTorusIntegral`. -/
theorem bivarTorusIntegral_def :
    bivarTorusIntegral = fun (f : ℂ → ℂ → ℂ) (r₁ r₂ : ℝ) (r s : ℕ) ↦
      (-1 / (4 * (Real.pi : ℂ) ^ 2)) *
        ∯ z in T(0, ![r₁, r₂]),
          f (z 0) (z 1) * (z 0) ^ (-((r : ℤ) + 1)) * (z 1) ^ (-((s : ℤ) + 1)) := by rfl

@[simp]
theorem bivarTorusIntegral_apply (f : ℂ → ℂ → ℂ) (r₁ r₂ : ℝ) (r s : ℕ) :
    bivarTorusIntegral f r₁ r₂ r s =
      (-1 / (4 * (Real.pi : ℂ) ^ 2)) *
        ∯ z in T(0, ![r₁, r₂]),
          f (z 0) (z 1) * (z 0) ^ (-((r : ℤ) + 1)) * (z 1) ^ (-((s : ℤ) + 1)) := by rfl

/-- **Bivariate Cauchy integral formula**: for `f` analytic on `ball 0 R₁ ×ˢ ball 0 R₂` and
`0 < r₁ < R₁`, `0 < r₂ < R₂`, `bivarCoeff f r s = bivarTorusIntegral f r₁ r₂ r s`. -/
theorem bivarCoeff_eq_bivarTorusIntegral {f : ℂ → ℂ → ℂ} {r₁ r₂ R₁ R₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁_lt : r₁ < R₁) (hr₂ : 0 < r₂) (hr₂_lt : r₂ < R₂)
    (hf : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ f z.1 z.2) (Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂))
    (r s : ℕ) :
    bivarCoeff f r s = bivarTorusIntegral f r₁ r₂ r s := by
  let g : (Fin 2 → ℂ) → ℂ := fun z ↦
    f (z 0) (z 1) * (z 0) ^ (-((r : ℤ) + 1)) * (z 1) ^ (-((s : ℤ) + 1))
  have hmem_sp₁ : ∀ {x : ℂ}, x ∈ Metric.sphere (0 : ℂ) r₁ → x ∈ Metric.ball (0 : ℂ) R₁ :=
    fun hx ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hx
      rw [Metric.mem_ball, dist_zero_right, hx]; exact hr₁_lt
  have hmem_sp₂ : ∀ {y : ℂ}, y ∈ Metric.sphere (0 : ℂ) r₂ → y ∈ Metric.ball (0 : ℂ) R₂ :=
    fun hy ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hy
      rw [Metric.mem_ball, dist_zero_right, hy]; exact hr₂_lt
  have hg_int : TorusIntegrable g 0 ![r₁, r₂] := by
    have htmap := TauCeti.continuous_torusMap (0 : Fin 2 → ℂ) ![r₁, r₂]
    have hmap : Continuous (fun θ : Fin 2 → ℝ ↦
        (torusMap 0 ![r₁, r₂] θ 0, torusMap 0 ![r₁, r₂] θ 1)) :=
      ((continuous_apply 0).comp htmap).prodMk ((continuous_apply 1).comp htmap)
    have hf_cont : Continuous (fun θ : Fin 2 → ℝ ↦
        f (torusMap 0 ![r₁, r₂] θ 0) (torusMap 0 ![r₁, r₂] θ 1)) := by
      refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
      have hsp := TauCeti.torusMap_mem_pi_sphere (c := (0 : Fin 2 → ℂ)) (R := ![r₁, r₂])
        (fun i ↦ by fin_cases i <;> [exact hr₁.le; exact hr₂.le]) θ
      exact (hf _ ⟨hmem_sp₁ (by simpa using hsp 0 trivial),
        hmem_sp₂ (by simpa using hsp 1 trivial)⟩).continuousAt.comp_of_eq hmap.continuousAt rfl
    have hz_ne : ∀ (i : Fin 2) (hi : 0 < ![r₁, r₂] i) (θ : Fin 2 → ℝ),
        torusMap 0 ![r₁, r₂] θ i ≠ 0 := fun i hi θ ↦ by
      have hnorm := TauCeti.norm_torusMap_apply_sub_center (c := (0 : Fin 2 → ℂ))
        (R := ![r₁, r₂]) θ i hi.le
      rw [Pi.zero_apply, sub_zero] at hnorm
      exact norm_ne_zero_iff.mp (hnorm ▸ hi.ne')
    exact ((hf_cont.mul (((continuous_apply 0).comp htmap).zpow₀ (-((r : ℤ) + 1))
      fun θ ↦ Or.inl (hz_ne 0 hr₁ θ))).mul
      (((continuous_apply 1).comp htmap).zpow₀ (-((s : ℤ) + 1))
        fun θ ↦ Or.inl (hz_ne 1 hr₂ θ))).integrableOn_Icc
  have htorus : (∯ z in T(0, ![r₁, r₂]), g z) =
      ∮ x in C(0, r₁), ∮ y in C(0, r₂),
        f x y * x ^ (-((r : ℤ) + 1)) * y ^ (-((s : ℤ) + 1)) := by
    rw [torusIntegral_succ hg_int]
    refine circleIntegral.integral_congr hr₁.le fun x _ ↦ ?_
    rw [torusIntegral_dim1]; simp [g]
  have hinner : ∀ x ∈ Metric.ball (0 : ℂ) R₁,
      (∮ y in C(0, r₂), (1 / (y - 0) ^ (s + 1)) • f x y) =
        (2 * (Real.pi : ℂ) * Complex.I / (s ! : ℂ)) * iteratedDeriv s (fun y ↦ f x y) 0 :=
    fun x hx ↦ by
      have hdiff : DifferentiableOn ℂ (fun y ↦ f x y) (Metric.closedBall 0 r₂) := fun y hy ↦
        ((hf (x, y) ⟨hx, Metric.closedBall_subset_ball hr₂_lt hy⟩).comp₂
          analyticAt_const analyticAt_id).differentiableAt.differentiableWithinAt
      simpa [smul_eq_mul] using hdiff.circleIntegral_one_div_sub_center_pow_smul hr₂ s
  have houter_eq : (∮ x in C(0, r₁), ∮ y in C(0, r₂),
      f x y * x ^ (-((r : ℤ) + 1)) * y ^ (-((s : ℤ) + 1))) =
      (2 * (Real.pi : ℂ) * Complex.I / (s ! : ℂ)) *
        ∮ x in C(0, r₁), (1 / (x - 0) ^ (r + 1)) • iteratedDeriv s (fun y ↦ f x y) 0 := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hr₁.le fun x hx ↦ ?_
    have hxi : ∮ y in C(0, r₂), f x y * x ^ (-((r : ℤ) + 1)) * y ^ (-((s : ℤ) + 1)) =
        x ^ (-((r : ℤ) + 1)) * ∮ y in C(0, r₂), (1 / (y - 0) ^ (s + 1)) • f x y := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hr₂.le fun y _ ↦ ?_
      rw [smul_eq_mul, sub_zero, one_div, ← zpow_natCast, ← zpow_neg]; push_cast; ring
    rw [hxi, hinner x (hmem_sp₁ hx), smul_eq_mul, sub_zero, one_div, ← zpow_natCast, ← zpow_neg]
    push_cast; ring
  have hderiv_an : AnalyticOnNhd ℂ (fun x ↦ iteratedDeriv s (fun y ↦ f x y) 0)
      (Metric.ball 0 R₁) := by
    have hker_an : AnalyticOnNhd ℂ
        (fun p : ℂ × ℂ ↦ (1 / (p.2 - 0) ^ (s + 1)) • f p.1 p.2)
        (Metric.ball 0 R₁ ×ˢ Metric.sphere (0 : ℂ) |r₂|) := fun p hp ↦ by
      have hp₂_sp : ‖p.2‖ = r₂ := by
        simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hr₂] using hp.2
      have hp₂_ne : p.2 ≠ 0 := norm_ne_zero_iff.mp (hp₂_sp ▸ hr₂.ne')
      have hp₂_ball : p.2 ∈ Metric.ball (0 : ℂ) R₂ := by
        rw [Metric.mem_ball, dist_zero_right, hp₂_sp]; exact hr₂_lt
      have hden_at : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ (q.2 - 0) ^ (s + 1)) p :=
        (analyticAt_snd.sub analyticAt_const).pow (s + 1)
      have hden_ne : (p.2 - 0) ^ (s + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hp₂_ne)
      have hker : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ ((q.2 - 0) ^ (s + 1))⁻¹ * f q.1 q.2) p :=
        (hden_at.inv hden_ne).mul (hf p ⟨hp.1, hp₂_ball⟩)
      simpa [smul_eq_mul, one_div] using hker
    have hcirc_an := TauCeti.analyticOnNhd_circleIntegral hker_an
    have hscaled_an : AnalyticOnNhd ℂ
        (fun x ↦ ((s ! : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
          ∮ y in C(0, r₂), (1 / (y - 0) ^ (s + 1)) • f x y) (Metric.ball 0 R₁) :=
      fun x hx ↦ analyticAt_const.mul (hcirc_an x hx)
    refine fun x hx ↦ (hscaled_an x hx).congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with w hw
    rw [hinner w hw]
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hs_ne : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
    field_simp [h2pi, hs_ne]
  have hdiff_x : DifferentiableOn ℂ (fun x ↦ iteratedDeriv s (fun y ↦ f x y) 0)
      (Metric.closedBall 0 r₁) := fun x hx ↦
    (hderiv_an x
      (Metric.closedBall_subset_ball hr₁_lt hx)).differentiableAt.differentiableWithinAt
  have houter := hdiff_x.circleIntegral_one_div_sub_center_pow_smul hr₁ r
  rw [bivarTorusIntegral_apply, show (∯ z in T(0, ![r₁, r₂]),
      f (z 0) (z 1) * (z 0) ^ (-((r : ℤ) + 1)) * (z 1) ^ (-((s : ℤ) + 1))) =
      ∯ z in T(0, ![r₁, r₂]), g z from rfl,
    htorus, houter_eq, houter, smul_eq_mul, bivarCoeff_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr_ne : (r ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hs_ne : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
  field_simp [hpi, hr_ne, hs_ne]
  rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring

/-- **Bivariate power series expansion**: for `f` analytic on `ball 0 R₁ ×ˢ ball 0 R₂`, the
Taylor series with coefficients `bivarCoeff f m.1 m.2` sums unconditionally to `f x y` on
`ball 0 R₁ ×ˢ ball 0 R₂`. -/
theorem hasSum_bivarCoeff {f : ℂ → ℂ → ℂ} {R₁ R₂ : ℝ}
    (hf : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ f z.1 z.2) (Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂))
    {x y : ℂ} (hx : x ∈ Metric.ball 0 R₁) (hy : y ∈ Metric.ball 0 R₂) :
    HasSum (fun m : ℕ × ℕ ↦ bivarCoeff f m.1 m.2 * x ^ m.1 * y ^ m.2) (f x y) := by
  rw [Metric.mem_ball, dist_zero_right] at hx hy
  let r₁ : ℝ := (‖x‖ + R₁) / 2
  let r₂ : ℝ := (‖y‖ + R₂) / 2
  have hx_lt : ‖x‖ < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < R₁ := by dsimp [r₁]; linarith
  have hr₁_pos : 0 < r₁ := (norm_nonneg x).trans_lt hx_lt
  have hy_lt : ‖y‖ < r₂ := by dsimp [r₂]; linarith
  have hr₂_lt : r₂ < R₂ := by dsimp [r₂]; linarith
  have hr₂_pos : 0 < r₂ := (norm_nonneg y).trans_lt hy_lt
  let F : (Fin 2 → ℂ) → ℂ := fun z ↦ f (z 0) (z 1)
  have hmem_ball : ∀ z ∈ univ.pi (fun i ↦ Metric.closedBall (0 : ℂ) (![r₁, r₂] i)),
      z 0 ∈ Metric.ball (0 : ℂ) R₁ ∧ z 1 ∈ Metric.ball (0 : ℂ) R₂ := fun z hz ↦
    ⟨Metric.closedBall_subset_ball hr₁_lt (by simpa using hz 0 trivial),
      Metric.closedBall_subset_ball hr₂_lt (by simpa using hz 1 trivial)⟩
  have hF_an : AnalyticOnNhd ℂ F (univ.pi fun i ↦ Metric.closedBall 0 (![r₁, r₂] i)) :=
    fun z hz ↦ (hf _ (hmem_ball z hz)).comp
      (((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).prod
        (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ)).analyticAt z)
  have hF_sep : ∀ z ∈ univ.pi (fun i ↦ Metric.closedBall (0 : ℂ) (![r₁, r₂] i)), ∀ i,
      z i ∈ Metric.ball 0 (![r₁, r₂] i) →
        DifferentiableAt ℂ (fun t ↦ F (Function.update z i t)) (z i) := fun z hz i _ ↦ by
    have hzb := hmem_ball z hz
    fin_cases i <;> dsimp
    · rw [show (fun t ↦ F (Function.update z 0 t)) = fun t ↦ f t (z 1) by funext t; simp [F]]
      exact ((hf _ hzb).comp₂ analyticAt_id analyticAt_const).differentiableAt
    · rw [show (fun t ↦ F (Function.update z 1 t)) = fun t ↦ f (z 0) t by funext t; simp [F]]
      exact ((hf _ hzb).comp₂ analyticAt_const analyticAt_id).differentiableAt
  have hsum_fin := ContinuousOn.hasSum_torusIntegral_cauchyCoeff (f := F) (c := 0) (w := ![x, y])
    (R := ![r₁, r₂]) hF_an.continuousOn hF_sep
    (fun i ↦ by fin_cases i <;> [simpa using hx_lt; simpa using hy_lt])
  have heq_sum : (fun α : Fin 2 → ℕ ↦ (∏ i, ![x, y] i ^ α i) •
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ 2 •
        ∯ z in T(0, ![r₁, r₂]), (∏ i, (z i - (0 : Fin 2 → ℂ) i) ^ (α i + 1))⁻¹ • F z)) =
      fun α : Fin 2 → ℕ ↦ bivarCoeff f (α 0) (α 1) * x ^ α 0 * y ^ α 1 := by
    funext α
    have hcoeff : ((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ 2 •
        ∯ z in T(0, ![r₁, r₂]), (∏ i, (z i - (0 : Fin 2 → ℂ) i) ^ (α i + 1))⁻¹ • F z) =
        bivarTorusIntegral f r₁ r₂ (α 0) (α 1) := by
      rw [bivarTorusIntegral_apply, smul_eq_mul]
      have hscale : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ 2 = -1 / (4 * (Real.pi : ℂ) ^ 2) := by
        have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        field_simp [h2pi]; rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
      rw [hscale]; congr 2; funext z
      rw [Fin.prod_univ_two, smul_eq_mul]
      simp only [F, Pi.zero_apply, sub_zero, mul_inv, ← zpow_natCast, ← zpow_neg]
      push_cast; ring
    rw [hcoeff, ← bivarCoeff_eq_bivarTorusIntegral hr₁_pos hr₁_lt hr₂_pos hr₂_lt hf,
      Fin.prod_univ_two, smul_eq_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [heq_sum, show F (0 + ![x, y]) = f x y by simp [F]] at hsum_fin
  let e : (Fin 2 → ℕ) ≃ ℕ × ℕ :=
    { toFun := fun α ↦ (α 0, α 1)
      invFun := fun m ↦ ![m.1, m.2]
      left_inv := fun α ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun m ↦ by ext <;> rfl }
  exact (e.hasSum_iff (f := fun m : ℕ × ℕ ↦ bivarCoeff f m.1 m.2 * x ^ m.1 * y ^ m.2)).mp hsum_fin

/-- Radial holomorphic logarithm of `H` normalized by `log (H(0, 0))` at the origin. -/
noncomputable def branchLogH (H : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  Complex.holomorphicLogOnBall (fun z ↦ H (z * x) (z * y)) (Complex.log (H 0 0)) 1

/-- Unfolding formula for `branchLogH`. -/
theorem branchLogH_def :
    branchLogH = fun (H : ℂ → ℂ → ℂ) (x y : ℂ) ↦
      Complex.holomorphicLogOnBall (fun z ↦ H (z * x) (z * y)) (Complex.log (H 0 0)) 1 := by rfl

@[simp]
theorem branchLogH_apply (H : ℂ → ℂ → ℂ) (x y : ℂ) :
    branchLogH H x y =
      Complex.holomorphicLogOnBall (fun z ↦ H (z * x) (z * y)) (Complex.log (H 0 0)) 1 := by rfl

/-- At `(0, 0)`, `branchLogH` evaluates to `Complex.log (H 0 0)`. -/
theorem branchLogH_zero_zero (H : ℂ → ℂ → ℂ) : branchLogH H 0 0 = Complex.log (H 0 0) := by
  simp [branchLogH_apply, Complex.holomorphicLogOnBall_def]

namespace SmoothMinimalCritical

variable {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ : ℝ}

private theorem mul_one_add_div_lt {a p : ℝ} (ha : 0 ≤ a) (hap : a < p) :
    (1 + (p - a) / (2 * p)) * a < p := by
  have hp : 0 < p := ha.trans_lt hap
  have hdiv : a / (2 * p) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (mul_pos two_pos hp) two_pos]; linarith
  have h1 : (p - a) / (2 * p) * a = (p - a) * (a / (2 * p)) := by ring
  have h2 : (p - a) * (a / (2 * p)) ≤ (p - a) * (1 / 2) :=
    mul_le_mul_of_nonneg_left hdiv (sub_nonneg.mpr hap.le)
  linarith

private theorem ofReal_mul_mem_ball {t r : ℝ} {z : ℂ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hz : z ∈ Metric.ball (0 : ℂ) r) : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) r := by
  rw [Metric.mem_ball, dist_zero_right] at hz ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans_lt hz

/-- `exp (branchLogH H x y) = H x y` on `Metric.ball 0 p ×ˢ Metric.ball 0 q`. -/
theorem exp_branchLogH (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {x y : ℂ} (hx : x ∈ Metric.ball 0 p) (hy : y ∈ Metric.ball 0 q) :
    Complex.exp (branchLogH H x y) = H x y := by
  rw [Metric.mem_ball, dist_zero_right] at hx hy
  let δ : ℝ := 1 + min ((p - ‖x‖) / (2 * p)) ((q - ‖y‖) / (2 * q))
  have hδ1 : 1 < δ := by
    dsimp [δ]
    linarith [lt_min (div_pos (sub_pos.mpr hx) (mul_pos two_pos h.p_pos))
      (div_pos (sub_pos.mpr hy) (mul_pos two_pos h.q_pos))]
  have hδx : δ * ‖x‖ < p := by
    have hle : δ ≤ 1 + (p - ‖x‖) / (2 * p) := by
      dsimp [δ]; linarith [min_le_left ((p - ‖x‖) / (2 * p)) ((q - ‖y‖) / (2 * q))]
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg x)).trans_lt
      (mul_one_add_div_lt (norm_nonneg x) hx)
  have hδy : δ * ‖y‖ < q := by
    have hle : δ ≤ 1 + (q - ‖y‖) / (2 * q) := by
      dsimp [δ]; linarith [min_le_right ((p - ‖x‖) / (2 * p)) ((q - ‖y‖) / (2 * q))]
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg y)).trans_lt
      (mul_one_add_div_lt (norm_nonneg y) hy)
  have hmem : ∀ w ∈ Metric.ball (0 : ℂ) δ,
      w * x ∈ Metric.ball 0 p ∧ w * y ∈ Metric.ball 0 q := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    refine ⟨?_, ?_⟩ <;> rw [Metric.mem_ball, dist_zero_right, norm_mul]
    · exact (mul_le_mul_of_nonneg_right hw.le (norm_nonneg x)).trans_lt hδx
    · exact (mul_le_mul_of_nonneg_right hw.le (norm_nonneg y)).trans_lt hδy
  have hQ_diff : DifferentiableOn ℂ (fun w ↦ H (w * x) (w * y)) (Metric.ball 0 δ) := fun w hw ↦ by
    have hw' := hmem w hw
    have hball : (w * x, w * y) ∈ Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂ :=
      ⟨Metric.ball_subset_ball h.p_lt.le hw'.1, Metric.ball_subset_ball h.q_lt.le hw'.2⟩
    have hcomp : AnalyticAt ℂ (fun z : ℂ ↦ (z * x, z * y)) w :=
      (analyticAt_id.mul analyticAt_const).prod (analyticAt_id.mul analyticAt_const)
    exact ((h.analyticOn _ hball).comp_of_eq hcomp rfl).differentiableAt.differentiableWithinAt
  have hQ_ne : ∀ w ∈ Metric.ball (0 : ℂ) δ, H (w * x) (w * y) ≠ 0 := fun w hw ↦
    h.H_ne_zero_of_mem_ball (hmem w hw).1 (hmem w hw).2
  have hL0 : Complex.exp (Complex.log (H 0 0)) = H (0 * x) (0 * y) := by
    simpa using Complex.exp_log h.H_zero_zero_ne_zero
  have hexp := Complex.exp_holomorphicLogOnBall hQ_diff hQ_ne hL0
    (by rw [Metric.mem_ball, dist_zero_right, norm_one]; exact hδ1)
  simp only [one_mul] at hexp
  simpa [branchLogH_apply] using hexp

/-- Joint analyticity of `branchLogH H` on `Metric.ball 0 p ×ˢ Metric.ball 0 q`. -/
theorem analyticOnNhd_branchLogH (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ branchLogH H z.1 z.2)
      (Metric.ball 0 p ×ˢ Metric.ball 0 q) := by
  let U : Set (ℂ × ℂ) := Metric.ball 0 p ×ˢ Metric.ball 0 q
  have hU_open : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  let L : ℂ × ℂ → ℂ := fun z ↦ branchLogH H z.1 z.2
  have hU_sub : U ⊆ Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂ :=
    Set.prod_mono (Metric.ball_subset_ball h.p_lt.le) (Metric.ball_subset_ball h.q_lt.le)
  have hL_cont : ContinuousOn L U := by
    have hfderiv_cont : ContinuousOn (fderiv ℂ (fun z : ℂ × ℂ ↦ H z.1 z.2)) U := fun z hz ↦
      (h.analyticOn.fderiv z (hU_sub hz)).continuousAt.continuousWithinAt
    rw [continuousOn_iff_continuous_domRestrict]
    let proj := Set.projIcc (0 : ℝ) 1 zero_le_one
    let F : U → ℝ → ℂ := fun z t ↦
      fderiv ℂ (fun w : ℂ × ℂ ↦ H w.1 w.2)
        (((proj t : ℝ) : ℂ) * z.1.1, ((proj t : ℝ) : ℂ) * z.1.2) z.1 /
        H (((proj t : ℝ) : ℂ) * z.1.1) (((proj t : ℝ) : ℂ) * z.1.2)
    have hF_mem : ∀ q : U × ℝ,
        (((proj q.2 : ℝ) : ℂ) * q.1.1.1, ((proj q.2 : ℝ) : ℂ) * q.1.1.2) ∈ U := fun q ↦
      ⟨ofReal_mul_mem_ball (proj q.2).2.1 (proj q.2).2.2 q.1.2.1,
        ofReal_mul_mem_ball (proj q.2).2.1 (proj q.2).2.2 q.1.2.2⟩
    have hF_cont : Continuous F.uncurry := by
      have hproj : Continuous (fun q : U × ℝ ↦ ((proj q.2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
      have hmap : Continuous (fun q : U × ℝ ↦
          (((proj q.2 : ℝ) : ℂ) * q.1.1.1, ((proj q.2 : ℝ) : ℂ) * q.1.1.2)) :=
        (hproj.mul (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
          (hproj.mul (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
      have htop := (hfderiv_cont.comp_continuous hmap hF_mem).clm_apply
        (continuous_subtype_val.comp continuous_fst)
      have hbot := (h.analyticOn.mono hU_sub).continuousOn.comp_continuous hmap hF_mem
      exact htop.div hbot fun q ↦ h.H_ne_zero_of_mem_ball (hF_mem q).1 (hF_mem q).2
    have hint_cont : Continuous (fun z : U ↦ Complex.log (H 0 0) + ∫ t in (0 : ℝ)..1, F z t) :=
      continuous_const.add
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont 0 1)
    refine hint_cont.congr fun z ↦ ?_
    dsimp only [Set.domRestrict_apply, L, branchLogH_apply, Complex.holomorphicLogOnBall_def]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht_mem : ((t : ℂ) * z.1.1, (t : ℂ) * z.1.2) ∈ U :=
      ⟨ofReal_mul_mem_ball ht.1 ht.2 z.2.1, ofReal_mul_mem_ball ht.1 ht.2 z.2.2⟩
    have hder : deriv (fun w : ℂ ↦ H (w * z.1.1) (w * z.1.2)) (t : ℂ) =
        fderiv ℂ (fun w : ℂ × ℂ ↦ H w.1 w.2) ((t : ℂ) * z.1.1, (t : ℂ) * z.1.2) z.1 := by
      have hline : HasDerivAt (fun w : ℂ ↦ (w * z.1.1, w * z.1.2)) z.1 (t : ℂ) := by
        simpa using (((hasDerivAt_id (t : ℂ)).mul_const z.1.1).hasFDerivAt.prodMk
          ((hasDerivAt_id (t : ℂ)).mul_const z.1.2).hasFDerivAt).hasDerivAt
      exact ((h.analyticOn _ (hU_sub ht_mem)).differentiableAt.hasFDerivAt.comp_hasDerivAt
        (t : ℂ) hline).deriv
    simp only [F, proj, Set.projIcc_of_mem zero_le_one ht, mul_one, one_mul, hder]
  rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
  have hstrip : ∀ᶠ z in 𝓝 (x₀, y₀), |(L z - L (x₀, y₀)).im| < Real.pi :=
    ((continuous_abs.comp Complex.continuous_im).continuousAt.comp
      ((hL_cont.continuousAt (hU_open.mem_nhds ⟨hx₀, hy₀⟩)).sub continuousAt_const))
      (Iio_mem_nhds (by simpa [L] using Real.pi_pos))
  have hev_eq : L =ᶠ[𝓝 (x₀, y₀)]
      fun z ↦ L (x₀, y₀) + Complex.log (H z.1 z.2 / H x₀ y₀) := by
    filter_upwards [hstrip, hU_open.mem_nhds ⟨hx₀, hy₀⟩] with z hz_im ⟨hzx, hzy⟩
    have h_abs := abs_lt.mp hz_im
    have hexp_sub : Complex.exp (L z - L (x₀, y₀)) = H z.1 z.2 / H x₀ y₀ := by
      rw [Complex.exp_sub, h.exp_branchLogH hzx hzy, h.exp_branchLogH hx₀ hy₀]
    rw [← hexp_sub, Complex.log_exp h_abs.1 h_abs.2.le]; ring
  have hdiv_slit : H x₀ y₀ / H x₀ y₀ ∈ Complex.slitPlane := by
    rw [div_self (h.H_ne_zero_of_mem_ball hx₀ hy₀)]; exact Complex.one_mem_slitPlane
  exact (analyticAt_const.add (((h.analyticOn (x₀, y₀) (hU_sub ⟨hx₀, hy₀⟩)).div analyticAt_const
    (h.H_ne_zero_of_mem_ball hx₀ hy₀)).clog hdiv_slit)).congr hev_eq.symm

/-- Near `(0, 0)`, `branchLogH H x y` coincides with the principal logarithm
`Complex.log (H x y)`. -/
theorem branchLogH_eq_log_eventually (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    ∀ᶠ z : ℂ × ℂ in 𝓝 (0, 0), branchLogH H z.1 z.2 = Complex.log (H z.1 z.2) := by
  have hmem : ((0 : ℂ), (0 : ℂ)) ∈ Metric.ball (0 : ℂ) p ×ˢ Metric.ball (0 : ℂ) q :=
    ⟨Metric.mem_ball_self h.p_pos, Metric.mem_ball_self h.q_pos⟩
  have hcont : ContinuousAt (fun z : ℂ × ℂ ↦ branchLogH H z.1 z.2) (0, 0) :=
    (h.analyticOnNhd_branchLogH _ hmem).continuousAt
  have hstrip : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, 0), |(branchLogH H z.1 z.2).im| < Real.pi := by
    have him0 : |(branchLogH H 0 0).im| < Real.pi := by
      rw [branchLogH_zero_zero, h.H_zero_zero_eq_ofReal,
        ← Complex.ofReal_log h.H_zero_zero_pos.le, Complex.ofReal_im, abs_zero]
      exact Real.pi_pos
    exact (continuous_abs.comp Complex.continuous_im).continuousAt.comp hcont
      (Iio_mem_nhds him0)
  filter_upwards [hstrip, (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hmem]
    with z hz_im ⟨hx, hy⟩
  have h_abs := abs_lt.mp hz_im
  rw [← h.exp_branchLogH hx hy, Complex.log_exp h_abs.1 h_abs.2.le]

end SmoothMinimalCritical

/-- Analytic integrand `H(x, y)^{-α} (log H(x, y))^β` defined via the radial holomorphic branch
`branchLogH`. -/
noncomputable def logHIntegrand (H : ℂ → ℂ → ℂ) (α : ℂ) (β : ℕ) (x y : ℂ) : ℂ :=
  Complex.exp (-α * branchLogH H x y) * (branchLogH H x y) ^ β

/-- Unfolding formula for `logHIntegrand`. -/
theorem logHIntegrand_def :
    logHIntegrand = fun (H : ℂ → ℂ → ℂ) (α : ℂ) (β : ℕ) (x y : ℂ) ↦
      Complex.exp (-α * branchLogH H x y) * (branchLogH H x y) ^ β := by rfl

@[simp]
theorem logHIntegrand_apply (H : ℂ → ℂ → ℂ) (α : ℂ) (β : ℕ) (x y : ℂ) :
    logHIntegrand H α β x y =
      Complex.exp (-α * branchLogH H x y) * (branchLogH H x y) ^ β := by rfl

/-- Joint analyticity of `logHIntegrand H α β` on `Metric.ball 0 p ×ˢ Metric.ball 0 q`. -/
theorem SmoothMinimalCritical.analyticOnNhd_logHIntegrand
    {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ : ℝ} (h : SmoothMinimalCritical H p q lam R₁ R₂)
    (α : ℂ) (β : ℕ) :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ logHIntegrand H α β z.1 z.2)
      (Metric.ball 0 p ×ˢ Metric.ball 0 q) := by
  intro z hz
  have hL := h.analyticOnNhd_branchLogH z hz
  exact ((analyticAt_const.mul hL).cexp).mul (hL.pow β)

/-- Leading asymptotic prefactor of `[x^r y^s] H(x, y)^{-α} log^β(H(x, y))`. -/
noncomputable def mainTerm (H : ℂ → ℂ → ℂ) (p q lam α : ℂ) (β r s : ℕ) : ℂ :=
  (-1 : ℂ) ^ β * (-p * partialX H p q) ^ (-α) * (r : ℂ) ^ (α - 1) /
      (Complex.Gamma α * Complex.sqrt (-2 * (Real.pi : ℂ) * q ^ 2 * saddleM H p q lam * r)) *
    p ^ (-(r : ℤ)) * q ^ (-(s : ℤ)) * (Real.log (r : ℝ) : ℂ) ^ β

/-- Unfolding formula for `mainTerm`. -/
theorem mainTerm_def :
    mainTerm = fun (H : ℂ → ℂ → ℂ) (p q lam α : ℂ) (β r s : ℕ) ↦
      (-1 : ℂ) ^ β * (-p * partialX H p q) ^ (-α) * (r : ℂ) ^ (α - 1) /
          (Complex.Gamma α *
            Complex.sqrt (-2 * (Real.pi : ℂ) * q ^ 2 * saddleM H p q lam * r)) *
        p ^ (-(r : ℤ)) * q ^ (-(s : ℤ)) * (Real.log (r : ℝ) : ℂ) ^ β := by rfl

@[simp]
theorem mainTerm_apply (H : ℂ → ℂ → ℂ) (p q lam α : ℂ) (β r s : ℕ) :
    mainTerm H p q lam α β r s =
      (-1 : ℂ) ^ β * (-p * partialX H p q) ^ (-α) * (r : ℂ) ^ (α - 1) /
          (Complex.Gamma α *
            Complex.sqrt (-2 * (Real.pi : ℂ) * q ^ 2 * saddleM H p q lam * r)) *
        p ^ (-(r : ℤ)) * q ^ (-(s : ℤ)) * (Real.log (r : ℝ) : ℂ) ^ β := by rfl

end Papers.arxiv_2405_08133
