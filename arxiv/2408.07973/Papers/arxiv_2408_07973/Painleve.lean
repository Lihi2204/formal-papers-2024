module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willy Hereman, Ünal Göktaş, "Using
   Symmetries to Investigate the Complete Integrability, Solitary Wave Solutions and Solitons of
   the Gardner Equation", arXiv:2408.07973 (v1), https://arxiv.org/abs/2408.07973v1, DOI:
   https://doi.org/10.3390/mca29050091. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2408_07973.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Painlevé Analysis of the Gardner Equation

This module formalizes Section 3 of Hereman and Göktaş (*Using Symmetries to Investigate the
Complete Integrability, Solitary Wave Solutions and Solitons of the Gardner Equation*,
`arXiv:2408.07973v1`), proving that the Gardner equation passes the Kruskal–Weiss–Tabor–Carnevale
Painlevé test.

## Main declarations

- Step 1 (Leading-order balance): `painleve_leading_exponent_iff`,
  `painleve_leading_exponent_minimal`, `laurentCoeffNeg4`, `laurentCoeffNeg4_eq_zero_iff`,
  `painleve_u0_real_iff`, `painleve_u0_real_no_solution_of_pos`, `painleve_u0_complex_iff`.
- Step 2 (Resonances): `resonanceDomCoeff`, `resonanceDomCoeff_eq_factor`,
  `resonance_roots_iff`, `resonance_roots_int_iff`.
- Step 3 (Truncated Laurent expansion & compatibility conditions):
  `laurentCoeffNeg3`, `laurentCoeffNeg2`, `laurentCoeffNeg1`, `laurentCoeffZero`,
  `laurentCoeffNeg3_eq_neg_paper`, `laurentCoeffNeg3_eq_zero_iff`,
  `laurentCoeffNeg2_eq_neg_paper`, `laurentCoeffNeg2_eq_zero_iff`, `painleve_u2_real_eq`,
  `laurentCoeffNeg1_vanishes`, `laurentCoeffZero_indep_u4`, `laurentCoeffZero_vanishes`.
- Smooth analytic bridge: `truncatedLaurent`, `gardnerResidual_truncatedLaurent`,
  `painleveU0`, `painleveU1`, `painleveU2`, `painleve_test_passes_smooth` (showing that all five
  Laurent coefficients from $g^{-4}$ through $g^0$ of `gardnerResidual` vanish identically on
  smooth non-characteristic manifolds $g$ for arbitrary smooth resonance functions $u_3, u_4$),
  and `painleve_test_passes_smooth_witness`.
- Source discrepancy witnesses: `errata_painleve_u1_same_sign_counterexample` and
  `errata_painleve_truncated_backlund_counterexample`.

## Source correspondence

- `arXiv:2408.07973v1`, Section 3: Step 1 (`\ref{gardnerlaurentu0real}`,
  `\ref{gardnerlaurentu0imaginary}`), Step 2 (`\ref{gardnerresonances}`), Step 3
  (`\ref{gardnerlaurentseriestruncated}`, `\ref{gardnerlaurentu1}`, `\ref{gardnerlaurentu2}`,
  `\ref{gardnerresonance3}`, `\ref{gardnerresonance4}`), and the truncated auto-Bäcklund remark
  (`\ref{gardnertruncatedlaurentseries}`).

## Formalization notes

- In `\ref{gardnerlaurentu1}`, the sign before $\tfrac{1}{2}\sqrt{-6/\beta}\,(g_{xx}/g_x)$ must be
  opposite ($\mp$) to the sign ($\pm$) chosen for $u_0$ in `\ref{gardnerlaurentu0real}`
  (`errata_painleve_u1_same_sign_counterexample`).
- Equations `\ref{gardnerresonance3}` and `\ref{gardnerresonance4}` are the $g^{-3}$ and $g^{-2}$
  equations determining $u_1$ and $u_2$ (orders $k = 1, 2$); the true resonance compatibility
  conditions at $r = 3$ and $r = 4$ arise at orders $g^{-1}$ (`laurentCoeffNeg1`) and $g^0$
  (`laurentCoeffZero`), both of which vanish identically.
- The remark after `\ref{gardnertruncatedlaurentseries}` asserting that the truncated Laurent
  ansatz solves the Gardner equation for an *arbitrary* $g(x, t)$ when $u_1$ is a solution does
  not hold without additional PDE constraints on $g$
  (`errata_painleve_truncated_backlund_counterexample`).
-/

public section

namespace Papers.arxiv_2408_07973

open scoped Topology

/-! ### 1. Step 1: Leading-order balance and branches -/

section Step1

/-- Exponent balance between the cubic nonlinear term $\beta u^2 u_x$ (order $3\sigma - 1$) and
the dispersive term $u_{3x}$ (order $\sigma - 3$) forces the leading Laurent exponent
$\sigma = -1$. -/
theorem painleve_leading_exponent_iff (σ : ℤ) :
    3 * σ - 1 = σ - 3 ↔ σ = -1 := by omega

/-- At $\sigma = -1$, the balanced order $-4$ is strictly minimal compared to the quadratic term
($2\sigma - 1 = -3$) and the time-derivative term ($\sigma - 1 = -2$). -/
theorem painleve_leading_exponent_minimal :
    3 * (-1 : ℤ) - 1 = -4 ∧ (-1 : ℤ) - 3 = -4 ∧
      (-4 : ℤ) < 2 * (-1 : ℤ) - 1 ∧ (-4 : ℤ) < (-1 : ℤ) - 1 := by omega

/-- Leading Laurent coefficient at order $g^{-4}$ in the Gardner residual
$u_t + \alpha u u_x + \beta u^2 u_x + u_{3x}$ for $u = u_0 g^{-1} + \dots$. -/
def laurentCoeffNeg4 {R : Type*} [CommRing R] (β g_x u₀ : R) : R :=
  -u₀ * g_x * (β * u₀ ^ 2 + 6 * g_x ^ 2)

/-- Definitional characterization of `laurentCoeffNeg4`. -/
lemma laurentCoeffNeg4_def {R : Type*} [CommRing R] (β g_x u₀ : R) :
    laurentCoeffNeg4 β g_x u₀ = -u₀ * g_x * (β * u₀ ^ 2 + 6 * g_x ^ 2) := by rfl

/-- For non-characteristic $g_x \ne 0$ and nonvanishing leading coefficient $u_0 \ne 0$, the
$g^{-4}$ equation is equivalent to $\beta u_0^2 + 6 g_x^2 = 0$. -/
theorem laurentCoeffNeg4_eq_zero_iff {K : Type*} [Field K] {β g_x u₀ : K}
    (hg : g_x ≠ 0) (hu₀ : u₀ ≠ 0) :
    laurentCoeffNeg4 β g_x u₀ = 0 ↔ β * u₀ ^ 2 + 6 * g_x ^ 2 = 0 := by
  rw [laurentCoeffNeg4_def, mul_eq_zero, or_iff_right (mul_ne_zero (neg_ne_zero.mpr hu₀) hg)]

/-- Real leading-order branches: for $\beta < 0$, $\beta u_0^2 + 6 g_x^2 = 0$ holds if and only if
$u_0 = \pm \sqrt{-6 / \beta}\, g_x$. -/
theorem painleve_u0_real_iff {β g_x u₀ : ℝ} (hβ : β < 0) :
    β * u₀ ^ 2 + 6 * g_x ^ 2 = 0 ↔
      u₀ = Real.sqrt (-6 / β) * g_x ∨ u₀ = -Real.sqrt (-6 / β) * g_x := by
  have hβne : β ≠ 0 := hβ.ne
  have hsq : Real.sqrt (-6 / β) ^ 2 = -6 / β :=
    Real.sq_sqrt (div_nonneg_of_nonpos (by norm_num) hβ.le)
  have heq : β * u₀ ^ 2 + 6 * g_x ^ 2 = 0 ↔ u₀ ^ 2 = (Real.sqrt (-6 / β) * g_x) ^ 2 := by
    rw [mul_pow, hsq]
    constructor
    · intro h
      have h1 : β * u₀ ^ 2 = -6 * g_x ^ 2 := by linarith
      field_simp [hβne]; linarith
    · intro h
      have h1 : β * u₀ ^ 2 = β * (-6 / β * g_x ^ 2) := congr_arg (β * ·) h
      have h2 : β * (-6 / β * g_x ^ 2) = -6 * g_x ^ 2 := by field_simp [hβne]
      linarith
  rw [heq, sq_eq_sq_iff_eq_or_eq_neg, neg_mul]

/-- For $\beta > 0$ and non-characteristic $g_x \ne 0$, the leading-order equation
$\beta u_0^2 + 6 g_x^2 = 0$ has no real solution. -/
theorem painleve_u0_real_no_solution_of_pos {β g_x u₀ : ℝ} (hβ : 0 < β) (hg : g_x ≠ 0) :
    β * u₀ ^ 2 + 6 * g_x ^ 2 ≠ 0 := by
  have h1 : 0 ≤ β * u₀ ^ 2 := mul_nonneg hβ.le (sq_nonneg u₀)
  have h2 : 0 < 6 * g_x ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hg)
  linarith

/-- Complex leading-order branches: for real $\beta > 0$, $\beta u_0^2 + 6 g_x^2 = 0$ over
$\mathbb{C}$ holds if and only if $u_0 = \pm i \sqrt{6 / \beta}\, g_x$. -/
theorem painleve_u0_complex_iff {β : ℝ} (hβ : 0 < β) (g_x u₀ : ℂ) :
    (β : ℂ) * u₀ ^ 2 + 6 * g_x ^ 2 = 0 ↔
      u₀ = Complex.I * (Real.sqrt (6 / β) : ℂ) * g_x ∨
        u₀ = -(Complex.I * (Real.sqrt (6 / β) : ℂ) * g_x) := by
  have hβne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hsq : ((Real.sqrt (6 / β) : ℝ) : ℂ) ^ 2 = (6 : ℂ) / (β : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg (by norm_num) hβ.le),
      Complex.ofReal_div, Complex.ofReal_ofNat]
  have heq : (β : ℂ) * u₀ ^ 2 + 6 * g_x ^ 2 = 0 ↔
      u₀ ^ 2 = (Complex.I * (Real.sqrt (6 / β) : ℂ) * g_x) ^ 2 := by
    have hrhs : (Complex.I * (Real.sqrt (6 / β) : ℂ) * g_x) ^ 2 =
        -((6 : ℂ) / (β : ℂ)) * g_x ^ 2 := by
      calc (Complex.I * (Real.sqrt (6 / β) : ℂ) * g_x) ^ 2
          = Complex.I ^ 2 * ((Real.sqrt (6 / β) : ℂ) ^ 2) * g_x ^ 2 := by ring
        _ = -((6 : ℂ) / (β : ℂ)) * g_x ^ 2 := by rw [Complex.I_sq, hsq]; ring
    rw [hrhs]
    constructor
    · intro h; field_simp [hβne]; linear_combination h
    · intro h
      have h1 : (β : ℂ) * u₀ ^ 2 = (β : ℂ) * (-((6 : ℂ) / (β : ℂ)) * g_x ^ 2) :=
        congr_arg ((β : ℂ) * ·) h
      have h2 : (β : ℂ) * (-((6 : ℂ) / (β : ℂ)) * g_x ^ 2) = -(6 * g_x ^ 2) := by
        field_simp [hβne]
      linear_combination h1 + h2
  rw [heq, sq_eq_sq_iff_eq_or_eq_neg]

end Step1

/-! ### 2. Step 2: Resonances -/

section Step2

/-- Dominant linearized coefficient of $g^{r - 4}$ obtained by substituting
$u = u_0 g^{-1} + u_r g^{r - 1}$ into $\beta u^2 u_x + u_{3x}$ and extracting the part linear
in $u_r$. -/
def resonanceDomCoeff {R : Type*} [CommRing R] (β g_x u₀ u_r r : R) : R :=
  (β * u₀ ^ 2 * (r - 1) * g_x + 2 * β * u₀ ^ 2 * (-g_x) +
    (r - 1) * (r - 2) * (r - 3) * g_x ^ 3) * u_r

/-- Definitional characterization of `resonanceDomCoeff`. -/
lemma resonanceDomCoeff_def {R : Type*} [CommRing R] (β g_x u₀ u_r r : R) :
    resonanceDomCoeff β g_x u₀ u_r r =
      (β * u₀ ^ 2 * (r - 1) * g_x + 2 * β * u₀ ^ 2 * (-g_x) +
        (r - 1) * (r - 2) * (r - 3) * g_x ^ 3) * u_r := by
  rfl

/-- Factorization of the resonance coefficient: whenever $\beta u_0^2 + 6 g_x^2 = 0$, the dominant
coefficient linear in $u_r$ factors as $(r - 4)(r - 3)(r + 1) u_r g_x^3$. -/
theorem resonanceDomCoeff_eq_factor {R : Type*} [CommRing R] {β g_x u₀ : R}
    (h0 : β * u₀ ^ 2 + 6 * g_x ^ 2 = 0) (u_r r : R) :
    resonanceDomCoeff β g_x u₀ u_r r = (r - 4) * (r - 3) * (r + 1) * u_r * g_x ^ 3 := by
  rw [resonanceDomCoeff_def]
  linear_combination ((r - 3) * g_x * u_r) * h0

/-- For non-characteristic $g_x \ne 0$ and $u_r \ne 0$, the resonance characteristic equation
vanishes if and only if $r \in \{-1, 3, 4\}$. -/
theorem resonance_roots_iff {K : Type*} [Field K] {β g_x u₀ u_r : K}
    (h0 : β * u₀ ^ 2 + 6 * g_x ^ 2 = 0) (hg : g_x ≠ 0) (hur : u_r ≠ 0) (r : K) :
    resonanceDomCoeff β g_x u₀ u_r r = 0 ↔ r = -1 ∨ r = 3 ∨ r = 4 := by
  rw [resonanceDomCoeff_eq_factor h0]
  have hne : u_r * g_x ^ 3 ≠ 0 := mul_ne_zero hur (pow_ne_zero 3 hg)
  have hre : (r - 4) * (r - 3) * (r + 1) * u_r * g_x ^ 3 =
      ((r - 4) * (r - 3) * (r + 1)) * (u_r * g_x ^ 3) := by ring
  rw [hre, mul_eq_zero, or_iff_left hne]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

/-- Integer specialization of the resonance characteristic roots: $r \in \{-1, 3, 4\}$. -/
theorem resonance_roots_int_iff {K : Type*} [Field K] [CharZero K] {β g_x u₀ u_r : K}
    (h0 : β * u₀ ^ 2 + 6 * g_x ^ 2 = 0) (hg : g_x ≠ 0) (hur : u_r ≠ 0) (r : ℤ) :
    resonanceDomCoeff β g_x u₀ u_r (r : K) = 0 ↔ r = -1 ∨ r = 3 ∨ r = 4 := by
  rw [resonance_roots_iff h0 hg hur]
  norm_cast

end Step2

/-! ### 3. Step 3: Truncated Laurent coefficients and compatibility conditions -/

section Step3Algebra

/-- Coefficient of $g^{-3}$ in the Gardner residual of the truncated Laurent series
$u = u_0 g^{-1} + u_1 + u_2 g + u_3 g^2 + u_4 g^3$. -/
def laurentCoeffNeg3 {R : Type*} [CommRing R] (α β g_x g_xx u₀ u₀_x u₁ : R) : R :=
  -α * g_x * u₀ ^ 2 - 2 * β * g_x * u₀ ^ 2 * u₁ + β * u₀ ^ 2 * u₀_x +
    6 * g_x * g_xx * u₀ + 6 * g_x ^ 2 * u₀_x

/-- Definitional characterization of `laurentCoeffNeg3`. -/
lemma laurentCoeffNeg3_def {R : Type*} [CommRing R] (α β g_x g_xx u₀ u₀_x u₁ : R) :
    laurentCoeffNeg3 α β g_x g_xx u₀ u₀_x u₁ =
      -α * g_x * u₀ ^ 2 - 2 * β * g_x * u₀ ^ 2 * u₁ + β * u₀ ^ 2 * u₀_x +
        6 * g_x * g_xx * u₀ + 6 * g_x ^ 2 * u₀_x := by rfl

/-- Factored negative-sign identity for `laurentCoeffNeg3` (the order-$g^{-3}$ coefficient
determining $u_1$). -/
theorem laurentCoeffNeg3_eq_neg_paper {R : Type*} [CommRing R]
    (α β g_x g_xx u₀ u₀_x u₁ : R) :
    laurentCoeffNeg3 α β g_x g_xx u₀ u₀_x u₁ =
      -((u₀ ^ 2 * (α + 2 * β * u₁) - 6 * (u₀_x * g_x + u₀ * g_xx)) * g_x -
        β * u₀ ^ 2 * u₀_x) := by
  rw [laurentCoeffNeg3_def]; ring

/-- Unique determination of $u_1$ from the $g^{-3}$ equation: when $\beta c^2 = -6$, $g_x \ne 0$,
and $u_0 = c g_x$ with $(u_0)_x = c g_{xx}$, `laurentCoeffNeg3 = 0` holds if and only if
$u_1 = -\alpha / (2\beta) - (c/2)(g_{xx}/g_x)$ (note the opposite sign $-c/2$ relative to
$u_0 = c g_x$). -/
theorem laurentCoeffNeg3_eq_zero_iff {K : Type*} [Field K] [CharZero K]
    {α β c g_x g_xx u₁ : K} (hβc : β * c ^ 2 = -6) (hg : g_x ≠ 0) :
    laurentCoeffNeg3 α β g_x g_xx (c * g_x) (c * g_xx) u₁ = 0 ↔
      u₁ = -α / (2 * β) - (c / 2) * (g_xx / g_x) := by
  have hc : c ≠ 0 := fun h0 ↦ by rw [h0] at hβc; norm_num at hβc
  have hβ : β = -6 / c ^ 2 := by field_simp [hc]; linear_combination hβc
  rw [laurentCoeffNeg3_def, hβ]
  constructor
  · intro h
    field_simp [hc] at h
    field_simp [hc, hg]
    have h1 : 12 * g_x ^ 3 * u₁ = α * c ^ 2 * g_x ^ 3 - 6 * c * g_x ^ 2 * g_xx := by
      linear_combination h
    exact mul_left_cancel₀ (pow_ne_zero 2 hg) (by linear_combination h1)
  · intro h; rw [h]; field_simp [hc, hg]; ring

/-- Coefficient of $g^{-2}$ in the Gardner residual of the truncated Laurent series
$u = u_0 g^{-1} + u_1 + u_2 g + u_3 g^2 + u_4 g^3$. -/
def laurentCoeffNeg2 {R : Type*} [CommRing R]
    (α β g_t g_x g_xx g_3x u₀ u₀_x u₀_xx u₁ u₁_x u₂ : R) : R :=
  -α * g_x * u₀ * u₁ + α * u₀ * u₀_x - β * g_x * u₀ * u₁ ^ 2 - β * g_x * u₀ ^ 2 * u₂ +
    2 * β * u₀ * u₀_x * u₁ + β * u₀ ^ 2 * u₁_x - g_3x * u₀ - g_t * u₀ -
    3 * g_x * u₀_xx - 3 * g_xx * u₀_x

/-- Definitional characterization of `laurentCoeffNeg2`. -/
lemma laurentCoeffNeg2_def {R : Type*} [CommRing R]
    (α β g_t g_x g_xx g_3x u₀ u₀_x u₀_xx u₁ u₁_x u₂ : R) :
    laurentCoeffNeg2 α β g_t g_x g_xx g_3x u₀ u₀_x u₀_xx u₁ u₁_x u₂ =
      -α * g_x * u₀ * u₁ + α * u₀ * u₀_x - β * g_x * u₀ * u₁ ^ 2 - β * g_x * u₀ ^ 2 * u₂ +
        2 * β * u₀ * u₀_x * u₁ + β * u₀ ^ 2 * u₁_x - g_3x * u₀ - g_t * u₀ -
        3 * g_x * u₀_xx - 3 * g_xx * u₀_x := by rfl

/-- Factored negative-sign identity for `laurentCoeffNeg2` (the order-$g^{-2}$ coefficient
determining $u_2$). -/
theorem laurentCoeffNeg2_eq_neg_paper {R : Type*} [CommRing R]
    (α β g_t g_x g_xx g_3x u₀ u₀_x u₀_xx u₁ u₁_x u₂ : R) :
    laurentCoeffNeg2 α β g_t g_x g_xx g_3x u₀ u₀_x u₀_xx u₁ u₁_x u₂ =
      -((u₀ * u₁ * (α + β * u₁) + β * u₀ ^ 2 * u₂ + 3 * u₀_xx) * g_x +
        u₀ * g_t - u₀ * u₀_x * (α + 2 * β * u₁) - β * u₀ ^ 2 * u₁_x +
        3 * u₀_x * g_xx + u₀ * g_3x) := by
  rw [laurentCoeffNeg2_def]; ring

/-- Unique determination of $u_2$ from the $g^{-2}$ equation: substituting $u_0$, $u_1$, and
their $x$-derivatives yields a unique formula for $u_2$ in terms of the jet of $g$. -/
theorem laurentCoeffNeg2_eq_zero_iff {K : Type*} [Field K] [CharZero K]
    {α β c g_t g_x g_xx g_3x u₂ : K} (hβc : β * c ^ 2 = -6) (hg : g_x ≠ 0) :
    let u₁ : K := -α / (2 * β) - (c / 2) * (g_xx / g_x)
    let u₁_x : K := -(c / 2) * ((g_3x * g_x - g_xx ^ 2) / g_x ^ 2)
    laurentCoeffNeg2 α β g_t g_x g_xx g_3x (c * g_x) (c * g_xx) (c * g_3x) u₁ u₁_x u₂ = 0 ↔
      u₂ = -(c ^ 3 / 144) *
        (4 * β * g_x * g_t - α ^ 2 * g_x ^ 2 - 6 * β * g_xx ^ 2 + 4 * β * g_x * g_3x) /
        g_x ^ 3 := by
  have hc : c ≠ 0 := fun h0 ↦ by rw [h0] at hβc; norm_num at hβc
  have hβ : β = -6 / c ^ 2 := by field_simp [hc]; linear_combination hβc
  dsimp only; rw [laurentCoeffNeg2_def, hβ]
  constructor
  · intro h; field_simp [hc, hg] at h ⊢; linear_combination h
  · intro h; rw [h]; field_simp [hc, hg]; ring

/-- Real-branch reformulation of $u_2$: for $\beta < 0$ and $c = s \sqrt{-6 / \beta}$ with
$s^2 = 1$, the unified formula for $u_2$ equals the explicit square-root expression with the
*same* sign $s$ as $u_0$. -/
theorem painleve_u2_real_eq {α β g_t g_x g_xx g_3x s : ℝ} (hβ : β < 0) (hs : s ^ 2 = 1)
    (hg : g_x ≠ 0) :
    let c : ℝ := s * Real.sqrt (-6 / β);
    -(c ^ 3 / 144) *
        (4 * β * g_x * g_t - α ^ 2 * g_x ^ 2 - 6 * β * g_xx ^ 2 + 4 * β * g_x * g_3x) /
        g_x ^ 3 =
      s * (4 * β * g_x * g_t - α ^ 2 * g_x ^ 2 - 6 * β * g_xx ^ 2 + 4 * β * g_x * g_3x) /
        (4 * β * Real.sqrt (-6 * β) * g_x ^ 3) := by
  intro c
  have hβne : β ≠ 0 := hβ.ne
  have hpos1 : 0 < -6 / β := div_pos_of_neg_of_neg (by norm_num) hβ
  have hpos2 : 0 < -6 * β := mul_pos_of_neg_of_neg (by norm_num) hβ
  have hsq1 : Real.sqrt (-6 / β) ^ 2 = -6 / β := Real.sq_sqrt hpos1.le
  have hsqrt_ne : Real.sqrt (-6 * β) ≠ 0 := (Real.sqrt_pos.mpr hpos2).ne'
  have hprod : Real.sqrt (-6 / β) * Real.sqrt (-6 * β) = 6 := by
    have hmul : -6 / β * (-6 * β) = (6 : ℝ) ^ 2 := by field_simp [hβne]
    rw [← Real.sqrt_mul hpos1.le, hmul, Real.sqrt_sq (by norm_num)]
  have hc3 : c ^ 3 = s * (-6 / β) * Real.sqrt (-6 / β) := by
    calc c ^ 3 = (s ^ 2 * Real.sqrt (-6 / β) ^ 2) * (s * Real.sqrt (-6 / β)) := by
          dsimp only [c]; ring
      _ = s * (-6 / β) * Real.sqrt (-6 / β) := by rw [hs, hsq1]; ring
  rw [hc3, div_eq_div_iff (pow_ne_zero 3 hg)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hβne) hsqrt_ne) (pow_ne_zero 3 hg))]
  calc -(s * (-6 / β) * Real.sqrt (-6 / β) / 144) *
        (4 * β * g_x * g_t - α ^ 2 * g_x ^ 2 - 6 * β * g_xx ^ 2 + 4 * β * g_x * g_3x) *
        (4 * β * Real.sqrt (-6 * β) * g_x ^ 3)
      = -s * ((-6 / β * β) * (Real.sqrt (-6 / β) * Real.sqrt (-6 * β))) / 36 *
          (4 * β * g_x * g_t - α ^ 2 * g_x ^ 2 - 6 * β * g_xx ^ 2 + 4 * β * g_x * g_3x) *
          g_x ^ 3 := by ring
    _ = s * (4 * β * g_x * g_t - α ^ 2 * g_x ^ 2 - 6 * β * g_xx ^ 2 + 4 * β * g_x * g_3x) *
          g_x ^ 3 := by rw [div_mul_cancel₀ (-6) hβne, hprod]; ring

/-- Coefficient of $g^{-1}$ in the Gardner residual of the truncated Laurent series (the true
resonance $r = 3$ compatibility condition). Note that it is structurally independent of $u_3$
and $u_4$. -/
def laurentCoeffNeg1 {R : Type*} [CommRing R]
    (α β u₀ u₀_t u₀_x u₀_3x u₁ u₁_x u₂ u₂_x : R) : R :=
  u₀_t + α * (u₀ * u₁_x + u₀_x * u₁) +
    β * (2 * u₀ * u₀_x * u₂ + 2 * u₀ * u₁ * u₁_x + u₀ ^ 2 * u₂_x + u₀_x * u₁ ^ 2) + u₀_3x

/-- Definitional characterization of `laurentCoeffNeg1`. -/
lemma laurentCoeffNeg1_def {R : Type*} [CommRing R]
    (α β u₀ u₀_t u₀_x u₀_3x u₁ u₁_x u₂ u₂_x : R) :
    laurentCoeffNeg1 α β u₀ u₀_t u₀_x u₀_3x u₁ u₁_x u₂ u₂_x =
      u₀_t + α * (u₀ * u₁_x + u₀_x * u₁) +
        β * (2 * u₀ * u₀_x * u₂ + 2 * u₀ * u₁ * u₁_x + u₀ ^ 2 * u₂_x + u₀_x * u₁ ^ 2) +
        u₀_3x := by rfl

/-- **True resonance $r = 3$ compatibility theorem (order $g^{-1}$)**: substituting $u_0, u_1, u_2$
and their derivatives makes `laurentCoeffNeg1` vanish identically for any non-characteristic jet
of $g$ (leaving $u_3$ completely arbitrary). -/
theorem laurentCoeffNeg1_vanishes {K : Type*} [Field K] [CharZero K]
    {α β c g_t g_xt g_x g_2x g_3x g_4x : K} (hβc : β * c ^ 2 = -6) (hg : g_x ≠ 0) :
    let u₀ : K := c * g_x; let u₀_t : K := c * g_xt
    let u₀_x : K := c * g_2x; let u₀_3x : K := c * g_4x
    let u₁ : K := -α / (2 * β) - (c / 2) * (g_2x / g_x)
    let u₁_x : K := -(c / 2) * ((g_3x * g_x - g_2x ^ 2) / g_x ^ 2)
    let N : K := 4 * β * g_x * g_t - α ^ 2 * g_x ^ 2 - 6 * β * g_2x ^ 2 + 4 * β * g_x * g_3x
    let N_x : K := 4 * β * (g_2x * g_t + g_x * g_xt) - 2 * α ^ 2 * g_x * g_2x -
      12 * β * g_2x * g_3x + 4 * β * (g_2x * g_3x + g_x * g_4x)
    let u₂ : K := -(c ^ 3 / 144) * N / g_x ^ 3
    let u₂_x : K := -(c ^ 3 / 144) * (N_x * g_x - 3 * N * g_2x) / g_x ^ 4
    laurentCoeffNeg1 α β u₀ u₀_t u₀_x u₀_3x u₁ u₁_x u₂ u₂_x = 0 := by
  have hc : c ≠ 0 := fun h0 ↦ by rw [h0] at hβc; norm_num at hβc
  have hβ : β = -6 / c ^ 2 := by field_simp [hc]; linear_combination hβc
  dsimp only; rw [laurentCoeffNeg1_def, hβ]; field_simp [hc, hg]; ring

/-- Coefficient of $g^0$ in the Gardner residual of the truncated Laurent series (the true
resonance $r = 4$ compatibility condition). -/
def laurentCoeffZero {R : Type*} [CommRing R]
    (α β g_t g_x g_xx g_3x u₀ u₀_x u₁ u₁_t u₁_x u₁_3x u₂ u₂_x u₂_xx u₃ u₃_x u₄ : R) : R :=
  u₁_t + u₁_3x + g_t * u₂ + g_3x * u₂ + 3 * g_xx * u₂_x + 3 * g_x * u₂_xx +
    α * (g_x * u₀ * u₃ + g_x * u₁ * u₂ + u₀ * u₂_x + u₀_x * u₂ + u₁ * u₁_x) +
    β * (2 * g_x * u₀ * u₁ * u₃ + g_x * u₀ * u₂ ^ 2 + g_x * u₀ ^ 2 * u₄ + g_x * u₁ ^ 2 * u₂ +
      2 * u₀ * u₀_x * u₃ + 2 * u₀ * u₁ * u₂_x + 2 * u₀ * u₁_x * u₂ + u₀ ^ 2 * u₃_x +
      2 * u₀_x * u₁ * u₂ + u₁ ^ 2 * u₁_x) +
    6 * g_x * g_xx * u₃ + 6 * g_x ^ 2 * u₃_x + 6 * g_x ^ 3 * u₄

/-- Definitional characterization of `laurentCoeffZero`. -/
lemma laurentCoeffZero_def {R : Type*} [CommRing R]
    (α β g_t g_x g_xx g_3x u₀ u₀_x u₁ u₁_t u₁_x u₁_3x u₂ u₂_x u₂_xx u₃ u₃_x u₄ : R) :
    laurentCoeffZero α β g_t g_x g_xx g_3x u₀ u₀_x u₁ u₁_t u₁_x u₁_3x u₂ u₂_x u₂_xx u₃ u₃_x u₄ =
      u₁_t + u₁_3x + g_t * u₂ + g_3x * u₂ + 3 * g_xx * u₂_x + 3 * g_x * u₂_xx +
        α * (g_x * u₀ * u₃ + g_x * u₁ * u₂ + u₀ * u₂_x + u₀_x * u₂ + u₁ * u₁_x) +
        β * (2 * g_x * u₀ * u₁ * u₃ + g_x * u₀ * u₂ ^ 2 + g_x * u₀ ^ 2 * u₄ + g_x * u₁ ^ 2 * u₂ +
          2 * u₀ * u₀_x * u₃ + 2 * u₀ * u₁ * u₂_x + 2 * u₀ * u₁_x * u₂ + u₀ ^ 2 * u₃_x +
          2 * u₀_x * u₁ * u₂ + u₁ ^ 2 * u₁_x) +
        6 * g_x * g_xx * u₃ + 6 * g_x ^ 2 * u₃_x + 6 * g_x ^ 3 * u₄ := by rfl

/-- Once the leading-order relation $\beta u_0^2 + 6 g_x^2 = 0$ holds, `laurentCoeffZero` is
completely independent of $u_4$. -/
theorem laurentCoeffZero_indep_u4 {R : Type*} [CommRing R]
    {α β g_t g_x g_xx g_3x u₀ u₀_x u₁ u₁_t u₁_x u₁_3x u₂ u₂_x u₂_xx u₃ u₃_x : R}
    (h0 : β * u₀ ^ 2 + 6 * g_x ^ 2 = 0) (u₄ u₄' : R) :
    laurentCoeffZero α β g_t g_x g_xx g_3x u₀ u₀_x u₁ u₁_t u₁_x u₁_3x u₂ u₂_x u₂_xx u₃ u₃_x u₄ =
      laurentCoeffZero α β g_t g_x g_xx g_3x u₀ u₀_x u₁ u₁_t u₁_x u₁_3x
        u₂ u₂_x u₂_xx u₃ u₃_x u₄' := by
  rw [laurentCoeffZero_def, laurentCoeffZero_def]
  linear_combination (g_x * (u₄ - u₄')) * h0

/-- **True resonance $r = 4$ compatibility theorem (order $g^0$)**: substituting $u_0, u_1, u_2$
and their derivatives makes `laurentCoeffZero` vanish identically for any non-characteristic jet
of $g$ and *arbitrary* $u_3, (u_3)_x, u_4$. -/
theorem laurentCoeffZero_vanishes {K : Type*} [Field K] [CharZero K]
    {α β c g_t g_xt g_2xt g_x g_2x g_3x g_4x g_5x u₃ u₃_x u₄ : K}
    (hβc : β * c ^ 2 = -6) (hg : g_x ≠ 0) :
    let u₀ : K := c * g_x; let u₀_x : K := c * g_2x
    let u₁ : K := -α / (2 * β) - (c / 2) * (g_2x / g_x)
    let u₁_t : K := -(c / 2) * ((g_2xt * g_x - g_2x * g_xt) / g_x ^ 2)
    let u₁_x : K := -(c / 2) * ((g_3x * g_x - g_2x ^ 2) / g_x ^ 2)
    let u₁_3x : K := -(c / 2) *
      (g_5x * g_x ^ 3 - 4 * g_4x * g_2x * g_x ^ 2 - 3 * g_3x ^ 2 * g_x ^ 2 +
        12 * g_3x * g_2x ^ 2 * g_x - 6 * g_2x ^ 4) / g_x ^ 4
    let N : K := 4 * β * g_x * g_t - α ^ 2 * g_x ^ 2 - 6 * β * g_2x ^ 2 + 4 * β * g_x * g_3x
    let N_x : K := 4 * β * (g_2x * g_t + g_x * g_xt) - 2 * α ^ 2 * g_x * g_2x -
      12 * β * g_2x * g_3x + 4 * β * (g_2x * g_3x + g_x * g_4x)
    let N_xx : K := 4 * β * (g_3x * g_t + 2 * g_2x * g_xt + g_x * g_2xt) -
      2 * α ^ 2 * (g_2x ^ 2 + g_x * g_3x) - 12 * β * (g_3x ^ 2 + g_2x * g_4x) +
      4 * β * (g_3x ^ 2 + 2 * g_2x * g_4x + g_x * g_5x)
    let u₂ : K := -(c ^ 3 / 144) * N / g_x ^ 3
    let u₂_x : K := -(c ^ 3 / 144) * (N_x * g_x - 3 * N * g_2x) / g_x ^ 4
    let u₂_xx : K := -(c ^ 3 / 144) *
      (N_xx * g_x ^ 2 - 6 * N_x * g_x * g_2x - 3 * N * g_3x * g_x + 12 * N * g_2x ^ 2) / g_x ^ 5
    laurentCoeffZero α β g_t g_x g_2x g_3x u₀ u₀_x u₁ u₁_t u₁_x u₁_3x
      u₂ u₂_x u₂_xx u₃ u₃_x u₄ = 0 := by
  have hc : c ≠ 0 := fun h0 ↦ by rw [h0] at hβc; norm_num at hβc
  have hβ : β = -6 / c ^ 2 := by field_simp [hc]; linear_combination hβc
  dsimp only; rw [laurentCoeffZero_def, hβ]; field_simp [hc, hg]; ring

end Step3Algebra

/-! ### 4. Smooth analytic bridge for the truncated Laurent series -/

section SmoothBridge

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Truncated Laurent ansatz $u(t, x) = u_0 g^{-1} + u_1 + u_2 g + u_3 g^2 + u_4 g^3$. -/
noncomputable def truncatedLaurent (g u₀ u₁ u₂ u₃ u₄ : ℝ → ℝ → 𝕜) (t x : ℝ) : 𝕜 :=
  u₀ t x * (g t x) ^ (-1 : ℤ) + u₁ t x + u₂ t x * g t x +
    u₃ t x * g t x ^ 2 + u₄ t x * g t x ^ 3

/-- Definitional characterization of `truncatedLaurent`. -/
lemma truncatedLaurent_def (g u₀ u₁ u₂ u₃ u₄ : ℝ → ℝ → 𝕜) (t x : ℝ) :
    truncatedLaurent g u₀ u₁ u₂ u₃ u₄ t x =
      u₀ t x * (g t x) ^ (-1 : ℤ) + u₁ t x + u₂ t x * g t x +
        u₃ t x * g t x ^ 2 + u₄ t x * g t x ^ 3 := by rfl

section Analytic

variable [NormedAlgebra ℝ 𝕜]

private lemma hasDerivAt_zpow_comp {g : ℝ → 𝕜} {g' : 𝕜} {x : ℝ}
    (hg : HasDerivAt g g' x) (hg0 : g x ≠ 0) (k : ℤ) :
    HasDerivAt (fun y ↦ (g y) ^ k) ((k : 𝕜) * g x ^ (k - 1) * g') x := by
  have h1 := (hasDerivAt_zpow k (g x) (Or.inl hg0)).hasFDerivAt.restrictScalars ℝ
  have h2 := h1.comp_hasDerivAt x hg
  simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm,
    mul_left_comm, mul_assoc] using h2

private lemma contDiffAt_iteratedDeriv_nat {f : ℝ → 𝕜} {n : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) {k : ℕ} (hk : k ≤ n) :
    ContDiffAt ℝ (n - k : ℕ) (iteratedDeriv k f) x := by
  induction k generalizing f n with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [iteratedDeriv_succ']
      rw [show (n + 1 - (k + 1) : ℕ) = n - k by omega]
      apply ih _ (by omega)
      rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt] at hf
      obtain ⟨f', ⟨u, hu, hfd⟩, hcdf'⟩ := hf
      have heq : deriv f =ᶠ[𝓝 x] fun y ↦ f' y 1 := by
        filter_upwards [hu] with y hy
        exact (hfd y hy).hasDerivAt.deriv
      exact ((hcdf'.clm_apply contDiffAt_const).congr_of_eventuallyEq heq).of_le
        (by exact_mod_cast Nat.le_refl n)

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {f : ℝ → 𝕜} {n : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) {k : ℕ} (hk : k + 1 ≤ n) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((contDiffAt_iteratedDeriv_nat hf (by omega)).differentiableAt
    (by norm_cast; omega)).hasDerivAt

private lemma hasDerivAt_of_contDiffAt {f : ℝ → 𝕜} {n : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 1 ≤ n) : HasDerivAt f (deriv f x) x := by
  simpa [iteratedDeriv_zero, iteratedDeriv_one] using
    hasDerivAt_iteratedDeriv_of_contDiffAt hf (k := 0) hn

private lemma hasDerivAt_mul_zpow {f g : ℝ → 𝕜} {f' g' : 𝕜} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hg0 : g x ≠ 0) (k : ℤ) :
    HasDerivAt (fun y ↦ f y * g y ^ k)
      (f' * g x ^ k + (k : 𝕜) * f x * g' * g x ^ (k - 1)) x := by
  convert hf.mul (hasDerivAt_zpow_comp hg hg0 k) using 1; ring

private lemma deriv_mul_zpow_eventually {f g : ℝ → 𝕜} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x) (hg0 : g x ≠ 0) (k : ℤ) :
    deriv (fun y ↦ f y * g y ^ k) =ᶠ[𝓝 x]
      fun y ↦ deriv f y * g y ^ k + (k : 𝕜) * f y * deriv g y * g y ^ (k - 1) := by
  filter_upwards [hf.eventually (by decide), hg.eventually (by decide),
    hg.continuousAt.eventually_ne hg0] with y hfy hgy hny
  exact (hasDerivAt_mul_zpow (hasDerivAt_of_contDiffAt hfy (by norm_num))
    (hasDerivAt_of_contDiffAt hgy (by norm_num)) hny k).deriv

private lemma iteratedDeriv_two_mul_zpow_eventually {f g : ℝ → 𝕜} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x) (hg0 : g x ≠ 0) (k : ℤ) :
    iteratedDeriv 2 (fun y ↦ f y * g y ^ k) =ᶠ[𝓝 x]
      fun y ↦ iteratedDeriv 2 f y * g y ^ k +
        2 * (k : 𝕜) * deriv f y * deriv g y * g y ^ (k - 1) +
        (k : 𝕜) * f y * iteratedDeriv 2 g y * g y ^ (k - 1) +
        (k : 𝕜) * ((k : 𝕜) - 1) * f y * deriv g y ^ 2 * g y ^ (k - 2) := by
  filter_upwards [hf.eventually (by decide), hg.eventually (by decide),
    hg.continuousAt.eventually_ne hg0,
    (deriv_mul_zpow_eventually hf hg hg0 k).eventually_nhds] with y hfy hgy hny hloc
  have hloc' : deriv (fun z ↦ f z * g z ^ k) =ᶠ[𝓝 y]
      fun z ↦ deriv f z * g z ^ k + (k : 𝕜) * f z * deriv g z * g z ^ (k - 1) := hloc
  rw [iteratedDeriv_succ, iteratedDeriv_one, hloc'.deriv_eq]
  have hf0 := hasDerivAt_of_contDiffAt hfy (by norm_num)
  have hf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f y) y := by
    simpa [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_contDiffAt hfy (k := 1) (by norm_num)
  have hg0' := hasDerivAt_of_contDiffAt hgy (by norm_num)
  have hg1 : HasDerivAt (deriv g) (iteratedDeriv 2 g y) y := by
    simpa [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_contDiffAt hgy (k := 1) (by norm_num)
  have hsum : HasDerivAt (fun z ↦ deriv f z * g z ^ k +
        (k : 𝕜) * f z * deriv g z * g z ^ (k - 1)) _ y :=
    (hasDerivAt_mul_zpow hf1 hg0' hny k).add
      (hasDerivAt_mul_zpow ((hf0.const_mul (k : 𝕜)).mul hg1) hg0' hny (k - 1))
  rw [hsum.deriv, show k - 1 - 1 = k - 2 by omega]
  simp only [Pi.mul_apply]; push_cast; ring

private lemma iteratedDeriv_three_mul_zpow {f g : ℝ → 𝕜} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x) (hg0 : g x ≠ 0) (k : ℤ) :
    iteratedDeriv 3 (fun y ↦ f y * g y ^ k) x =
      iteratedDeriv 3 f x * g x ^ k +
        3 * (k : 𝕜) * iteratedDeriv 2 f x * deriv g x * g x ^ (k - 1) +
        3 * (k : 𝕜) * deriv f x * iteratedDeriv 2 g x * g x ^ (k - 1) +
        3 * (k : 𝕜) * ((k : 𝕜) - 1) * deriv f x * deriv g x ^ 2 * g x ^ (k - 2) +
        (k : 𝕜) * f x * iteratedDeriv 3 g x * g x ^ (k - 1) +
        3 * (k : 𝕜) * ((k : 𝕜) - 1) * f x * deriv g x * iteratedDeriv 2 g x * g x ^ (k - 2) +
        (k : 𝕜) * ((k : 𝕜) - 1) * ((k : 𝕜) - 2) * f x * deriv g x ^ 3 * g x ^ (k - 3) := by
  rw [iteratedDeriv_succ, (iteratedDeriv_two_mul_zpow_eventually hf hg hg0 k).deriv_eq]
  have hf0 := hasDerivAt_of_contDiffAt hf (by norm_num)
  have hf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    simpa [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_contDiffAt hf (k := 1) (by norm_num)
  have hf2 := hasDerivAt_iteratedDeriv_of_contDiffAt hf (k := 2) (by norm_num)
  have hg0' := hasDerivAt_of_contDiffAt hg (by norm_num)
  have hg1 : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
    simpa [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_contDiffAt hg (k := 1) (by norm_num)
  have hg2 := hasDerivAt_iteratedDeriv_of_contDiffAt hg (k := 2) (by norm_num)
  have hsum : HasDerivAt (fun y ↦ iteratedDeriv 2 f y * g y ^ k +
        2 * (k : 𝕜) * deriv f y * deriv g y * g y ^ (k - 1) +
        (k : 𝕜) * f y * iteratedDeriv 2 g y * g y ^ (k - 1) +
        (k : 𝕜) * ((k : 𝕜) - 1) * f y * deriv g y ^ 2 * g y ^ (k - 2)) _ x :=
    (((hasDerivAt_mul_zpow hf2 hg0' hg0 k).add
      (hasDerivAt_mul_zpow ((hf1.const_mul (2 * (k : 𝕜))).mul hg1) hg0' hg0 (k - 1))).add
      (hasDerivAt_mul_zpow ((hf0.const_mul (k : 𝕜)).mul hg2) hg0' hg0 (k - 1))).add
      (hasDerivAt_mul_zpow
        ((hf0.const_mul ((k : 𝕜) * ((k : 𝕜) - 1))).mul (hg1.pow 2)) hg0' hg0 (k - 2))
  rw [hsum.deriv, show k - 1 - 1 = k - 2 by omega, show k - 2 - 1 = k - 3 by omega]
  simp only [Pi.mul_apply, Pi.pow_apply]
  push_cast; ring

private lemma contDiffAt_mul_zpow {f g : ℝ → 𝕜} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x) (hg0 : g x ≠ 0) (k : ℤ) :
    ContDiffAt ℝ 3 (fun y ↦ f y * g y ^ k) x := by
  refine hf.mul ?_
  cases k with
  | ofNat n => simpa [zpow_natCast] using hg.pow n
  | negSucc n => simpa [zpow_negSucc, inv_pow] using (hg.inv hg0).pow (n + 1)

/-- Analytic Laurent expansion of the Gardner residual on genuine smooth functions: for smooth
$g, u_0, \dots, u_4$ with $g(t, x) \ne 0$, `gardnerResidual` of `truncatedLaurent` expands into
the exact five Laurent coefficients `laurentCoeffNeg4` through `laurentCoeffZero` plus an
$O(g)$ remainder. -/
theorem gardnerResidual_truncatedLaurent (α β : 𝕜)
    {g u₀ u₁ u₂ u₃ u₄ : ℝ → ℝ → 𝕜} {t x : ℝ}
    (hgt : DifferentiableAt ℝ (fun s ↦ g s x) t)
    (hu0t : DifferentiableAt ℝ (fun s ↦ u₀ s x) t)
    (hu1t : DifferentiableAt ℝ (fun s ↦ u₁ s x) t)
    (hu2t : DifferentiableAt ℝ (fun s ↦ u₂ s x) t)
    (hu3t : DifferentiableAt ℝ (fun s ↦ u₃ s x) t)
    (hu4t : DifferentiableAt ℝ (fun s ↦ u₄ s x) t)
    (hgx : ContDiffAt ℝ 3 (g t) x) (hu0x : ContDiffAt ℝ 3 (u₀ t) x)
    (hu1x : ContDiffAt ℝ 3 (u₁ t) x) (hu2x : ContDiffAt ℝ 3 (u₂ t) x)
    (hu3x : ContDiffAt ℝ 3 (u₃ t) x) (hu4x : ContDiffAt ℝ 3 (u₄ t) x)
    (hg0 : g t x ≠ 0) :
    ∃ R : 𝕜, gardnerResidual α β (truncatedLaurent g u₀ u₁ u₂ u₃ u₄) t x =
      laurentCoeffNeg4 β (deriv (g t) x) (u₀ t x) * (g t x) ^ (-4 : ℤ) +
      laurentCoeffNeg3 α β (deriv (g t) x) (iteratedDeriv 2 (g t) x)
        (u₀ t x) (deriv (u₀ t) x) (u₁ t x) * (g t x) ^ (-3 : ℤ) +
      laurentCoeffNeg2 α β (deriv (fun s ↦ g s x) t) (deriv (g t) x)
        (iteratedDeriv 2 (g t) x) (iteratedDeriv 3 (g t) x)
        (u₀ t x) (deriv (u₀ t) x) (iteratedDeriv 2 (u₀ t) x)
        (u₁ t x) (deriv (u₁ t) x) (u₂ t x) * (g t x) ^ (-2 : ℤ) +
      laurentCoeffNeg1 α β (u₀ t x) (deriv (fun s ↦ u₀ s x) t) (deriv (u₀ t) x)
        (iteratedDeriv 3 (u₀ t) x) (u₁ t x) (deriv (u₁ t) x)
        (u₂ t x) (deriv (u₂ t) x) * (g t x) ^ (-1 : ℤ) +
      laurentCoeffZero α β (deriv (fun s ↦ g s x) t) (deriv (g t) x)
        (iteratedDeriv 2 (g t) x) (iteratedDeriv 3 (g t) x)
        (u₀ t x) (deriv (u₀ t) x)
        (u₁ t x) (deriv (fun s ↦ u₁ s x) t) (deriv (u₁ t) x) (iteratedDeriv 3 (u₁ t) x)
        (u₂ t x) (deriv (u₂ t) x) (iteratedDeriv 2 (u₂ t) x)
        (u₃ t x) (deriv (u₃ t) x) (u₄ t x) +
      g t x * R := by
  have hdt : deriv (fun s ↦ truncatedLaurent g u₀ u₁ u₂ u₃ u₄ s x) t =
      (deriv (fun s ↦ u₀ s x) t * (g t x) ^ (-1 : ℤ) +
          (-1 : 𝕜) * u₀ t x * deriv (fun s ↦ g s x) t * (g t x) ^ (-2 : ℤ)) +
        deriv (fun s ↦ u₁ s x) t +
        (deriv (fun s ↦ u₂ s x) t * g t x + u₂ t x * deriv (fun s ↦ g s x) t) +
        (deriv (fun s ↦ u₃ s x) t * g t x ^ 2 +
          2 * u₃ t x * deriv (fun s ↦ g s x) t * g t x) +
        (deriv (fun s ↦ u₄ s x) t * g t x ^ 3 +
          3 * u₄ t x * deriv (fun s ↦ g s x) t * g t x ^ 2) := by
    have ht0 := hasDerivAt_mul_zpow hu0t.hasDerivAt hgt.hasDerivAt hg0 (-1)
    have hsum : HasDerivAt (fun s ↦ u₀ s x * (g s x) ^ (-1 : ℤ) + u₁ s x + u₂ s x * g s x +
        u₃ s x * g s x ^ 2 + u₄ s x * g s x ^ 3) _ t :=
      (((ht0.add hu1t.hasDerivAt).add (hu2t.hasDerivAt.mul hgt.hasDerivAt)).add
        (hu3t.hasDerivAt.mul (hgt.hasDerivAt.pow 2))).add
        (hu4t.hasDerivAt.mul (hgt.hasDerivAt.pow 3))
    have hfun : (fun s ↦ truncatedLaurent g u₀ u₁ u₂ u₃ u₄ s x) =
        fun s ↦ u₀ s x * (g s x) ^ (-1 : ℤ) + u₁ s x + u₂ s x * g s x +
          u₃ s x * g s x ^ 2 + u₄ s x * g s x ^ 3 :=
      funext fun s ↦ truncatedLaurent_def g u₀ u₁ u₂ u₃ u₄ s x
    rw [hfun, hsum.deriv]; simp only [Pi.pow_apply]; push_cast; ring
  have hdx : deriv (truncatedLaurent g u₀ u₁ u₂ u₃ u₄ t) x =
      (deriv (u₀ t) x * (g t x) ^ (-1 : ℤ) +
          (-1 : 𝕜) * u₀ t x * deriv (g t) x * (g t x) ^ (-2 : ℤ)) +
        deriv (u₁ t) x +
        (deriv (u₂ t) x * g t x + u₂ t x * deriv (g t) x) +
        (deriv (u₃ t) x * g t x ^ 2 + 2 * u₃ t x * deriv (g t) x * g t x) +
        (deriv (u₄ t) x * g t x ^ 3 + 3 * u₄ t x * deriv (g t) x * g t x ^ 2) := by
    have hdg := hasDerivAt_of_contDiffAt hgx (by norm_num)
    have hx0 := hasDerivAt_mul_zpow (hasDerivAt_of_contDiffAt hu0x (by norm_num)) hdg hg0 (-1)
    have hsum : HasDerivAt (fun y ↦ u₀ t y * (g t y) ^ (-1 : ℤ) + u₁ t y + u₂ t y * g t y +
        u₃ t y * g t y ^ 2 + u₄ t y * g t y ^ 3) _ x :=
      (((hx0.add (hasDerivAt_of_contDiffAt hu1x (by norm_num))).add
        ((hasDerivAt_of_contDiffAt hu2x (by norm_num)).mul hdg)).add
        ((hasDerivAt_of_contDiffAt hu3x (by norm_num)).mul (hdg.pow 2))).add
        ((hasDerivAt_of_contDiffAt hu4x (by norm_num)).mul (hdg.pow 3))
    have hfun : truncatedLaurent g u₀ u₁ u₂ u₃ u₄ t =
        fun y ↦ u₀ t y * (g t y) ^ (-1 : ℤ) + u₁ t y + u₂ t y * g t y +
          u₃ t y * g t y ^ 2 + u₄ t y * g t y ^ 3 :=
      funext fun y ↦ truncatedLaurent_def g u₀ u₁ u₂ u₃ u₄ t y
    rw [hfun, hsum.deriv]; simp only [Pi.pow_apply]; push_cast; ring
  have hd3x : iteratedDeriv 3 (truncatedLaurent g u₀ u₁ u₂ u₃ u₄ t) x =
      iteratedDeriv 3 (fun y ↦ u₀ t y * (g t y) ^ (-1 : ℤ)) x + iteratedDeriv 3 (u₁ t) x +
        iteratedDeriv 3 (fun y ↦ u₂ t y * (g t y) ^ (1 : ℤ)) x +
        iteratedDeriv 3 (fun y ↦ u₃ t y * (g t y) ^ (2 : ℤ)) x +
        iteratedDeriv 3 (fun y ↦ u₄ t y * (g t y) ^ (3 : ℤ)) x := by
    let F₀ : ℝ → 𝕜 := fun y ↦ u₀ t y * (g t y) ^ (-1 : ℤ)
    let F₂ : ℝ → 𝕜 := fun y ↦ u₂ t y * (g t y) ^ (1 : ℤ)
    let F₃ : ℝ → 𝕜 := fun y ↦ u₃ t y * (g t y) ^ (2 : ℤ)
    let F₄ : ℝ → 𝕜 := fun y ↦ u₄ t y * (g t y) ^ (3 : ℤ)
    have hfun : truncatedLaurent g u₀ u₁ u₂ u₃ u₄ t = (((F₀ + u₁ t) + F₂) + F₃) + F₄ := by
      funext y; rw [truncatedLaurent_def]; simp [F₀, F₂, F₃, F₄, zpow_ofNat]
    have hc0 : ContDiffAt ℝ 3 F₀ x := contDiffAt_mul_zpow hu0x hgx hg0 (-1)
    have hc2 : ContDiffAt ℝ 3 F₂ x := contDiffAt_mul_zpow hu2x hgx hg0 1
    have hc3 : ContDiffAt ℝ 3 F₃ x := contDiffAt_mul_zpow hu3x hgx hg0 2
    have hc4 : ContDiffAt ℝ 3 F₄ x := contDiffAt_mul_zpow hu4x hgx hg0 3
    have hc01 : ContDiffAt ℝ 3 (F₀ + u₁ t) x := hc0.add hu1x
    have hc012 : ContDiffAt ℝ 3 ((F₀ + u₁ t) + F₂) x := hc01.add hc2
    have hc0123 : ContDiffAt ℝ 3 (((F₀ + u₁ t) + F₂) + F₃) x := hc012.add hc3
    rw [hfun, iteratedDeriv_add hc0123 hc4, iteratedDeriv_add hc012 hc3,
      iteratedDeriv_add hc01 hc2, iteratedDeriv_add hc0 hu1x]
  rw [iteratedDeriv_three_mul_zpow hu0x hgx hg0 (-1),
    iteratedDeriv_three_mul_zpow hu2x hgx hg0 1,
    iteratedDeriv_three_mul_zpow hu3x hgx hg0 2,
    iteratedDeriv_three_mul_zpow hu4x hgx hg0 3] at hd3x
  rw [gardnerResidual_def, truncatedLaurent_def, hdt, hdx, hd3x]
  simp only [show (-1 : ℤ) - 1 = -2 by omega, show (-1 : ℤ) - 2 = -3 by omega,
    show (-1 : ℤ) - 3 = -4 by omega, show (1 : ℤ) - 1 = 0 by omega,
    show (1 : ℤ) - 2 = -1 by omega, show (1 : ℤ) - 3 = -2 by omega,
    show (2 : ℤ) - 1 = 1 by omega, show (2 : ℤ) - 2 = 0 by omega,
    show (2 : ℤ) - 3 = -1 by omega, show (3 : ℤ) - 1 = 2 by omega,
    show (3 : ℤ) - 2 = 1 by omega, show (3 : ℤ) - 3 = 0 by omega,
    zpow_neg, zpow_ofNat, ← inv_pow, pow_one, pow_zero]
  push_cast
  generalize hg_eq : g t x = G
  have hG0 : G ≠ 0 := hg_eq ▸ hg0
  have hz1 : G⁻¹ * G = 1 := inv_mul_cancel₀ hG0
  have hz2 : G⁻¹ ^ 2 * G ^ 2 = 1 := by rw [← mul_pow, hz1, one_pow]
  have hz3 : G⁻¹ ^ 3 * G ^ 3 = 1 := by rw [← mul_pow, hz1, one_pow]
  have hz4 : G⁻¹ ^ 4 * G ^ 4 = 1 := by rw [← mul_pow, hz1, one_pow]
  generalize deriv (fun s ↦ g s x) t = gt, deriv (g t) x = gx,
    iteratedDeriv 2 (g t) x = g2x, iteratedDeriv 3 (g t) x = g3x,
    u₀ t x = u0, deriv (fun s ↦ u₀ s x) t = u0t, deriv (u₀ t) x = u0x,
    iteratedDeriv 2 (u₀ t) x = u02x, iteratedDeriv 3 (u₀ t) x = u03x,
    u₁ t x = u1, deriv (fun s ↦ u₁ s x) t = u1t, deriv (u₁ t) x = u1x,
    iteratedDeriv 3 (u₁ t) x = u13x,
    u₂ t x = u2, deriv (fun s ↦ u₂ s x) t = u2t, deriv (u₂ t) x = u2x,
    iteratedDeriv 2 (u₂ t) x = u22x, iteratedDeriv 3 (u₂ t) x = u23x,
    u₃ t x = u3, deriv (fun s ↦ u₃ s x) t = u3t, deriv (u₃ t) x = u3x,
    iteratedDeriv 2 (u₃ t) x = u32x, iteratedDeriv 3 (u₃ t) x = u33x,
    u₄ t x = u4, deriv (fun s ↦ u₄ s x) t = u4t, deriv (u₄ t) x = u4x,
    iteratedDeriv 2 (u₄ t) x = u42x, iteratedDeriv 3 (u₄ t) x = u43x
  let P₁ : 𝕜 := u0 + u1 * G + u2 * G ^ 2 + u3 * G ^ 3 + u4 * G ^ 4
  let P₂ : 𝕜 := -u0 * gx + u0x * G + (u1x + u2 * gx) * G ^ 2 + (u2x + 2 * u3 * gx) * G ^ 3 +
    (u3x + 3 * u4 * gx) * G ^ 4
  have hU : (u0 * G⁻¹ + u1 + u2 * G + u3 * G ^ 2 + u4 * G ^ 3) * G = P₁ := by
    dsimp only [P₁]; linear_combination u0 * hz1
  have hUx : ((u0x * G⁻¹ + -1 * u0 * gx * G⁻¹ ^ 2) + u1x + (u2x * G + u2 * gx) +
        (u3x * G ^ 2 + 2 * u3 * gx * G) + (u4x * G ^ 3 + 3 * u4 * gx * G ^ 2)) * G ^ 2 =
      P₂ + G ^ 5 * u4x := by
    dsimp only [P₂]; linear_combination (u0x * G) * hz1 + (-1 * u0 * gx) * hz2
  obtain ⟨Ra, hRa⟩ : ∃ Ra : 𝕜,
      α * (u0 * G⁻¹ + u1 + u2 * G + u3 * G ^ 2 + u4 * G ^ 3) *
        ((u0x * G⁻¹ + -1 * u0 * gx * G⁻¹ ^ 2) + u1x + (u2x * G + u2 * gx) +
          (u3x * G ^ 2 + 2 * u3 * gx * G) + (u4x * G ^ 3 + 3 * u4 * gx * G ^ 2)) * G ^ 4 =
      G * (-α * gx * u0 ^ 2) + G ^ 2 * (-α * gx * u0 * u1 + α * u0 * u0x) +
        G ^ 3 * (α * (u0 * u1x + u0x * u1)) +
        G ^ 4 * (α * (gx * u0 * u3 + gx * u1 * u2 + u0 * u2x + u0x * u2 + u1 * u1x)) +
        G ^ 5 * Ra := by
    let p₁ : 𝕜 := u0 + u1 * G + u2 * G ^ 2 + u3 * G ^ 3
    let p₂ : 𝕜 := -u0 * gx + u0x * G + (u1x + u2 * gx) * G ^ 2 + (u2x + 2 * u3 * gx) * G ^ 3
    refine ⟨α * (p₁ * (u3x + 3 * u4 * gx) + u4 * p₂ + G ^ 4 * u4 * (u3x + 3 * u4 * gx) +
      (u1 * (u2x + 2 * u3 * gx) + u2 * (u1x + u2 * gx) + u3 * u0x) +
      G * (u2 * (u2x + 2 * u3 * gx) + u3 * (u1x + u2 * gx)) +
      G ^ 2 * (u3 * (u2x + 2 * u3 * gx)) + P₁ * u4x * G), ?_⟩
    calc _ = α * ((u0 * G⁻¹ + u1 + u2 * G + u3 * G ^ 2 + u4 * G ^ 3) * G) *
          (((u0x * G⁻¹ + -1 * u0 * gx * G⁻¹ ^ 2) + u1x + (u2x * G + u2 * gx) +
            (u3x * G ^ 2 + 2 * u3 * gx * G) + (u4x * G ^ 3 + 3 * u4 * gx * G ^ 2)) * G ^ 2) *
          G := by ring
      _ = α * P₁ * (P₂ + G ^ 5 * u4x) * G := by rw [hU, hUx]
      _ = _ := by dsimp only [P₁, P₂, p₁, p₂]; ring
  let q₁ : 𝕜 := 2 * u0 * u1
  let q₂ : 𝕜 := 2 * u0 * u2 + u1 ^ 2
  let q₃ : 𝕜 := 2 * u0 * u3 + 2 * u1 * u2
  let q₄ : 𝕜 := 2 * u0 * u4 + 2 * u1 * u3 + u2 ^ 2
  let Rsq : 𝕜 := (2 * u1 * u4 + 2 * u2 * u3) + (2 * u2 * u4 + u3 ^ 2) * G +
    2 * u3 * u4 * G ^ 2 + u4 ^ 2 * G ^ 3
  have hP1_sq : P₁ ^ 2 = u0 ^ 2 + q₁ * G + q₂ * G ^ 2 + q₃ * G ^ 3 + q₄ * G ^ 4 + G ^ 5 * Rsq := by
    dsimp only [P₁, q₁, q₂, q₃, q₄, Rsq]; ring
  let b₀ : 𝕜 := -u0 * gx
  let b₁ : 𝕜 := u0x
  let b₂ : 𝕜 := u1x + u2 * gx
  let b₃ : 𝕜 := u2x + 2 * u3 * gx
  let b₄ : 𝕜 := u3x + 3 * u4 * gx
  obtain ⟨Rb, hRb⟩ : ∃ Rb : 𝕜,
      β * (u0 * G⁻¹ + u1 + u2 * G + u3 * G ^ 2 + u4 * G ^ 3) ^ 2 *
        ((u0x * G⁻¹ + -1 * u0 * gx * G⁻¹ ^ 2) + u1x + (u2x * G + u2 * gx) +
          (u3x * G ^ 2 + 2 * u3 * gx * G) + (u4x * G ^ 3 + 3 * u4 * gx * G ^ 2)) * G ^ 4 =
      (-β * u0 ^ 3 * gx) +
        G * (-2 * β * gx * u0 ^ 2 * u1 + β * u0 ^ 2 * u0x) +
        G ^ 2 * (-β * gx * u0 * u1 ^ 2 - β * gx * u0 ^ 2 * u2 +
          2 * β * u0 * u0x * u1 + β * u0 ^ 2 * u1x) +
        G ^ 3 * (β * (2 * u0 * u0x * u2 + 2 * u0 * u1 * u1x + u0 ^ 2 * u2x + u0x * u1 ^ 2)) +
        G ^ 4 * (β * (2 * gx * u0 * u1 * u3 + gx * u0 * u2 ^ 2 + gx * u0 ^ 2 * u4 +
          gx * u1 ^ 2 * u2 + 2 * u0 * u0x * u3 + 2 * u0 * u1 * u2x + 2 * u0 * u1x * u2 +
          u0 ^ 2 * u3x + 2 * u0x * u1 * u2 + u1 ^ 2 * u1x)) +
        G ^ 5 * Rb := by
    refine ⟨β * (Rsq * P₂ + (q₁ * b₄ + q₂ * b₃ + q₃ * b₂ + q₄ * b₁) +
      G * (q₂ * b₄ + q₃ * b₃ + q₄ * b₂) + G ^ 2 * (q₃ * b₄ + q₄ * b₃) +
      G ^ 3 * (q₄ * b₄) + P₁ ^ 2 * u4x), ?_⟩
    calc _ = β * ((u0 * G⁻¹ + u1 + u2 * G + u3 * G ^ 2 + u4 * G ^ 3) * G) ^ 2 *
          (((u0x * G⁻¹ + -1 * u0 * gx * G⁻¹ ^ 2) + u1x + (u2x * G + u2 * gx) +
            (u3x * G ^ 2 + 2 * u3 * gx * G) + (u4x * G ^ 3 + 3 * u4 * gx * G ^ 2)) * G ^ 2) := by
          ring
      _ = β * P₁ ^ 2 * (P₂ + G ^ 5 * u4x) := by rw [hU, hUx]
      _ = β * (u0 ^ 2 + q₁ * G + q₂ * G ^ 2 + q₃ * G ^ 3 + q₄ * G ^ 4 + G ^ 5 * Rsq) * P₂ +
          G ^ 5 * (β * P₁ ^ 2 * u4x) := by rw [hP1_sq]; ring
      _ = _ := by dsimp only [P₂, q₁, q₂, q₃, q₄, b₀, b₁, b₂, b₃, b₄]; ring
  let Rlin : 𝕜 := (u2t + u23x + 2 * u3 * gt + 2 * u3 * g3x + 6 * u3x * g2x + 6 * u32x * gx +
      18 * u4 * gx * g2x + 18 * u4x * gx ^ 2) +
    G * (u3t + u33x + 3 * u4 * gt + 3 * u4 * g3x + 9 * u4x * g2x + 9 * u42x * gx) +
    G ^ 2 * (u4t + u43x)
  refine ⟨Rlin + Ra + Rb, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 4 hG0)
  have hRhs :
      (laurentCoeffNeg4 β gx u0 * G⁻¹ ^ 4 +
        laurentCoeffNeg3 α β gx g2x u0 u0x u1 * G⁻¹ ^ 3 +
        laurentCoeffNeg2 α β gt gx g2x g3x u0 u0x u02x u1 u1x u2 * G⁻¹ ^ 2 +
        laurentCoeffNeg1 α β u0 u0t u0x u03x u1 u1x u2 u2x * G⁻¹ +
        laurentCoeffZero α β gt gx g2x g3x u0 u0x u1 u1t u1x u13x u2 u2x u22x u3 u3x u4 +
        G * (Rlin + Ra + Rb)) * G ^ 4 =
      laurentCoeffNeg4 β gx u0 +
        laurentCoeffNeg3 α β gx g2x u0 u0x u1 * G +
        laurentCoeffNeg2 α β gt gx g2x g3x u0 u0x u02x u1 u1x u2 * G ^ 2 +
        laurentCoeffNeg1 α β u0 u0t u0x u03x u1 u1x u2 u2x * G ^ 3 +
        laurentCoeffZero α β gt gx g2x g3x u0 u0x u1 u1t u1x u13x u2 u2x u22x u3 u3x u4 * G ^ 4 +
        G ^ 5 * (Rlin + Ra + Rb) := by
    linear_combination
      laurentCoeffNeg4 β gx u0 * hz4 +
      (laurentCoeffNeg3 α β gx g2x u0 u0x u1 * G) * hz3 +
      (laurentCoeffNeg2 α β gt gx g2x g3x u0 u0x u02x u1 u1x u2 * G ^ 2) * hz2 +
      (laurentCoeffNeg1 α β u0 u0t u0x u03x u1 u1x u2 u2x * G ^ 3) * hz1
  rw [hRhs, laurentCoeffNeg4_def, laurentCoeffNeg3_def, laurentCoeffNeg2_def,
    laurentCoeffNeg1_def, laurentCoeffZero_def]
  linear_combination hRa + hRb +
    ((u0t + u03x) * G ^ 3) * hz1 +
    ((-u0 * gt - 3 * u02x * gx - 3 * u0x * g2x - u0 * g3x) * G ^ 2) * hz2 +
    ((6 * u0x * gx ^ 2 + 6 * u0 * gx * g2x) * G) * hz3 +
    (-6 * u0 * gx ^ 3) * hz4

/-- Leading Painlevé coefficient function $u_0(t, x) = c g_x(t, x)$. -/
noncomputable def painleveU0 (c : 𝕜) (g : ℝ → ℝ → 𝕜) (t x : ℝ) : 𝕜 := c * deriv (g t) x

/-- Definitional characterization of `painleveU0`. -/
lemma painleveU0_def (c : 𝕜) (g : ℝ → ℝ → 𝕜) (t x : ℝ) :
    painleveU0 c g t x = c * deriv (g t) x := by rfl

/-- Second Painlevé coefficient function
$u_1(t, x) = -\alpha / (2\beta) - (c / 2) (g_{xx}(t, x) / g_x(t, x))$. -/
noncomputable def painleveU1 (α β c : 𝕜) (g : ℝ → ℝ → 𝕜) (t x : ℝ) : 𝕜 :=
  -α / (2 * β) - (c / 2) * (iteratedDeriv 2 (g t) x / deriv (g t) x)

/-- Definitional characterization of `painleveU1`. -/
lemma painleveU1_def (α β c : 𝕜) (g : ℝ → ℝ → 𝕜) (t x : ℝ) :
    painleveU1 α β c g t x =
      -α / (2 * β) - (c / 2) * (iteratedDeriv 2 (g t) x / deriv (g t) x) := by rfl

/-- Third Painlevé coefficient function $u_2(t, x)$ uniquely determined at order $g^{-2}$. -/
noncomputable def painleveU2 (α β c : 𝕜) (g : ℝ → ℝ → 𝕜) (t x : ℝ) : 𝕜 :=
  -(c ^ 3 / 144) *
    (4 * β * deriv (g t) x * deriv (fun s ↦ g s x) t - α ^ 2 * deriv (g t) x ^ 2 -
      6 * β * iteratedDeriv 2 (g t) x ^ 2 + 4 * β * deriv (g t) x * iteratedDeriv 3 (g t) x) /
    deriv (g t) x ^ 3

/-- Definitional characterization of `painleveU2`. -/
lemma painleveU2_def (α β c : 𝕜) (g : ℝ → ℝ → 𝕜) (t x : ℝ) :
    painleveU2 α β c g t x =
      -(c ^ 3 / 144) *
        (4 * β * deriv (g t) x * deriv (fun s ↦ g s x) t - α ^ 2 * deriv (g t) x ^ 2 -
          6 * β * iteratedDeriv 2 (g t) x ^ 2 + 4 * β * deriv (g t) x * iteratedDeriv 3 (g t) x) /
        deriv (g t) x ^ 3 := by rfl

end Analytic

section SmoothTest

variable [NormedAlgebra ℝ 𝕜]

private lemma iteratedDeriv_comp_iteratedDeriv (f : ℝ → 𝕜) (m n : ℕ) :
    iteratedDeriv m (iteratedDeriv n f) = iteratedDeriv (m + n) f := by
  induction m with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, ← iteratedDeriv_succ]

private lemma hasDerivAt_uncurry_x {f : ℝ → ℝ → 𝕜}
    (hf : ContDiff ℝ ⊤ (Function.uncurry f)) (t x : ℝ) :
    HasDerivAt (f t) (fderiv ℝ (Function.uncurry f) (t, x) (0, 1)) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact ((hf.differentiable (by norm_num) (t, x)).hasFDerivAt).comp_hasDerivAt x hd

private lemma hasDerivAt_uncurry_t {f : ℝ → ℝ → 𝕜}
    (hf : ContDiff ℝ ⊤ (Function.uncurry f)) (t x : ℝ) :
    HasDerivAt (fun s ↦ f s x) (fderiv ℝ (Function.uncurry f) (t, x) (1, 0)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hf.differentiable (by norm_num) (t, x)).hasFDerivAt).comp_hasDerivAt t hd

private lemma contDiff_uncurry_iteratedDeriv {g : ℝ → ℝ → 𝕜}
    (hg : ContDiff ℝ ⊤ (Function.uncurry g)) (n : ℕ) :
    ContDiff ℝ ⊤ (Function.uncurry fun t x ↦ iteratedDeriv n (g t) x) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hg
  | succ n ih =>
    have hfun : (Function.uncurry fun t x ↦ iteratedDeriv (n + 1) (g t) x) =
        fun p : ℝ × ℝ ↦
          fderiv ℝ (Function.uncurry fun t x ↦ iteratedDeriv n (g t) x) p (0, 1) := by
      funext ⟨t, x⟩
      rw [Function.uncurry_apply_pair, iteratedDeriv_succ]
      exact (hasDerivAt_uncurry_x ih t x).deriv
    rw [hfun]
    exact (ih.fderiv_right (m := ⊤) (by norm_num)).clm_apply contDiff_const

private lemma contDiff_uncurry_deriv_t {g : ℝ → ℝ → 𝕜}
    (hg : ContDiff ℝ ⊤ (Function.uncurry g)) :
    ContDiff ℝ ⊤ (Function.uncurry fun t x ↦ deriv (fun s ↦ g s x) t) := by
  have hfun : (Function.uncurry fun t x ↦ deriv (fun s ↦ g s x) t) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry g) p (1, 0) := by
    funext ⟨t, x⟩
    rw [Function.uncurry_apply_pair]
    exact (hasDerivAt_uncurry_t hg t x).deriv
  rw [hfun]
  exact (hg.fderiv_right (m := ⊤) (by norm_num)).clm_apply contDiff_const

private lemma hasDerivAt_iteratedDeriv_t_smooth {g : ℝ → ℝ → 𝕜}
    (hg : ContDiff ℝ ⊤ (Function.uncurry g)) (k : ℕ) (t x : ℝ) :
    HasDerivAt (fun s ↦ iteratedDeriv k (g s) x)
      (iteratedDeriv k (fun y ↦ deriv (fun s ↦ g s y) t) x) t := by
  induction k generalizing t x with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact ((hg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) t).hasDerivAt
  | succ m ih =>
    have hcd_m := contDiff_uncurry_iteratedDeriv hg m
    have hcd_fd := hcd_m.fderiv_right (m := ⊤) (by norm_num)
    have hschwarz :
        fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ
          (Function.uncurry fun τ z ↦ iteratedDeriv m (g τ) z) p (0, 1)) (t, x) (1, 0) =
        fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ
          (Function.uncurry fun τ z ↦ iteratedDeriv m (g τ) z) p (1, 0)) (t, x) (0, 1) := by
      have hsym := hcd_m.contDiffAt.isSymmSndFDerivAt (by norm_num) (x := (t, x))
      have hfd := (hcd_fd.differentiable (by norm_num) (t, x)).hasFDerivAt
      have hl := ((ContinuousLinearMap.apply ℝ 𝕜 ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
        (t, x) hfd).fderiv
      have hr := ((ContinuousLinearMap.apply ℝ 𝕜 ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
        (t, x) hfd).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ 𝕜 ((0 : ℝ), (1 : ℝ))) ∘
          fderiv ℝ (Function.uncurry fun τ z ↦ iteratedDeriv m (g τ) z)) (t, x) (1, 0) =
        fderiv ℝ ((ContinuousLinearMap.apply ℝ 𝕜 ((1 : ℝ), (0 : ℝ))) ∘
          fderiv ℝ (Function.uncurry fun τ z ↦ iteratedDeriv m (g τ) z)) (t, x) (0, 1)
      rw [hl, hr]
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using
        (hsym (0, 1) (1, 0)).symm
    have hl_eq :
        HasDerivAt (fun s ↦ iteratedDeriv (m + 1) (g s) x)
          (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ
            (Function.uncurry fun τ z ↦ iteratedDeriv m (g τ) z) p (0, 1)) (t, x) (1, 0)) t := by
      have hfun : (fun s ↦ iteratedDeriv (m + 1) (g s) x) =
          fun s ↦ fderiv ℝ (Function.uncurry fun τ z ↦ iteratedDeriv m (g τ) z) (s, x) (0, 1) := by
        funext s; rw [iteratedDeriv_succ]; exact (hasDerivAt_uncurry_x hcd_m s x).deriv
      have hcd0 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
          fderiv ℝ (Function.uncurry fun τ z ↦ iteratedDeriv m (g τ) z) p (0, 1)) :=
        hcd_fd.clm_apply contDiff_const
      have hdt : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      rw [hfun]
      exact ((hcd0.differentiable (by norm_num) (t, x)).hasFDerivAt).comp_hasDerivAt t hdt
    have hr_eq :
        fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ
          (Function.uncurry fun τ z ↦ iteratedDeriv m (g τ) z) p (1, 0)) (t, x) (0, 1) =
        iteratedDeriv (m + 1) (fun y ↦ deriv (fun s ↦ g s y) t) x := by
      have hfun : (fun z ↦ fderiv ℝ (Function.uncurry fun τ w ↦ iteratedDeriv m (g τ) w)
            (t, z) (1, 0)) =
          fun z ↦ iteratedDeriv m (fun w ↦ deriv (fun s ↦ g s w) t) z := by
        funext z; exact (hasDerivAt_uncurry_t hcd_m t z).unique (ih t z)
      have hcd1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
          fderiv ℝ (Function.uncurry fun τ z ↦ iteratedDeriv m (g τ) z) p (1, 0)) :=
        hcd_fd.clm_apply contDiff_const
      have hdx : HasDerivAt (fun z : ℝ ↦ (t, z)) (0, 1) x :=
        (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
      have hd : HasDerivAt (fun z ↦ iteratedDeriv m (fun w ↦ deriv (fun s ↦ g s w) t) z)
          (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ
            (Function.uncurry fun τ z ↦ iteratedDeriv m (g τ) z) p (1, 0)) (t, x) (0, 1)) x := by
        rw [← hfun]
        exact ((hcd1.differentiable (by norm_num) (t, x)).hasFDerivAt).comp_hasDerivAt x hdx
      rw [iteratedDeriv_succ]; exact hd.deriv.symm
    rwa [hschwarz, hr_eq] at hl_eq

/-- **Smooth Painlevé test theorem for the Gardner equation**: for any jointly smooth
non-characteristic manifold $g$ ($g_x(t, x) \ne 0$, $g(t, x) \ne 0$), any branch parameter $c$
with $\beta c^2 = -6$, and *arbitrary* jointly smooth resonance functions $u_3, u_4$, the
truncated Laurent expansion with $u_0, u_1, u_2$ given by `painleveU0`, `painleveU1`, `painleveU2`
eliminates all five Laurent coefficients from $g^{-4}$ through $g^0$ identically, leaving only an
$O(g)$ remainder. -/
theorem painleve_test_passes_smooth {α β c : 𝕜} (hβc : β * c ^ 2 = -6)
    {g u₃ u₄ : ℝ → ℝ → 𝕜}
    (hg : ContDiff ℝ ⊤ (Function.uncurry g))
    (hu3 : ContDiff ℝ ⊤ (Function.uncurry u₃))
    (hu4 : ContDiff ℝ ⊤ (Function.uncurry u₄))
    {t x : ℝ} (hg0 : g t x ≠ 0) (hgx0 : deriv (g t) x ≠ 0) :
    let u₀ := painleveU0 c g
    let u₁ := painleveU1 α β c g
    let u₂ := painleveU2 α β c g
    ∃ R : 𝕜, gardnerResidual α β (truncatedLaurent g u₀ u₁ u₂ u₃ u₄) t x = g t x * R := by
  intro u₀ u₁ u₂
  have hgx_cd : ∀ n : ℕ, ContDiff ℝ ⊤ (iteratedDeriv n (g t)) := fun n ↦
    (contDiff_uncurry_iteratedDeriv hg n).comp (contDiff_const.prodMk contDiff_id)
  have hgt_cd : ContDiff ℝ ⊤ (fun y ↦ deriv (fun s ↦ g s y) t) :=
    (contDiff_uncurry_deriv_t hg).comp (contDiff_const.prodMk contDiff_id)
  have hgx1_cd : ContDiff ℝ ⊤ (deriv (g t)) := by simpa [iteratedDeriv_one] using hgx_cd 1
  have hgt_diff : DifferentiableAt ℝ (fun s ↦ g s x) t :=
    ((hg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) t)
  have hgx_t : HasDerivAt (fun s ↦ deriv (g s) x)
      (deriv (fun y ↦ deriv (fun s ↦ g s y) t) x) t := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_t_smooth hg 1 t x
  have hg2x_t : HasDerivAt (fun s ↦ iteratedDeriv 2 (g s) x)
      (iteratedDeriv 2 (fun y ↦ deriv (fun s ↦ g s y) t) x) t :=
    hasDerivAt_iteratedDeriv_t_smooth hg 2 t x
  have hg3x_t : DifferentiableAt ℝ (fun s ↦ iteratedDeriv 3 (g s) x) t :=
    (hasDerivAt_iteratedDeriv_t_smooth hg 3 t x).differentiableAt
  have hgtt_diff : DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ g τ x) s) t :=
    (((contDiff_uncurry_deriv_t hg).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by norm_num) t)
  have hu0_t : HasDerivAt (fun s ↦ u₀ s x)
      (c * deriv (fun y ↦ deriv (fun s ↦ g s y) t) x) t := by
    simpa [u₀, painleveU0_def] using hgx_t.const_mul c
  have hu1_t : HasDerivAt (fun s ↦ u₁ s x)
      (-(c / 2) * ((iteratedDeriv 2 (fun y ↦ deriv (fun s ↦ g s y) t) x * deriv (g t) x -
        iteratedDeriv 2 (g t) x * deriv (fun y ↦ deriv (fun s ↦ g s y) t) x) /
        deriv (g t) x ^ 2)) t := by
    have hq := hasDerivAt_mul_zpow hg2x_t hgx_t hgx0 (-1)
    have hq' : HasDerivAt (fun s ↦ iteratedDeriv 2 (g s) x / deriv (g s) x)
        ((iteratedDeriv 2 (fun y ↦ deriv (fun s ↦ g s y) t) x * deriv (g t) x -
          iteratedDeriv 2 (g t) x * deriv (fun y ↦ deriv (fun s ↦ g s y) t) x) /
          deriv (g t) x ^ 2) t := by
      have hfun : (fun s ↦ iteratedDeriv 2 (g s) x / deriv (g s) x) =
          fun s ↦ iteratedDeriv 2 (g s) x * (deriv (g s) x) ^ (-1 : ℤ) := by
        funext s; simp [div_eq_mul_inv]
      rw [hfun]
      convert hq using 1
      simp only [show (-1 : ℤ) - 1 = -2 by omega, zpow_neg, zpow_ofNat]
      push_cast; field_simp [hgx0]; ring
    have hsub := (hasDerivAt_const t (-α / (2 * β))).sub (hq'.const_mul (c / 2))
    have hfun : (fun s ↦ u₁ s x) =
        (fun _ ↦ -α / (2 * β)) - fun s ↦ (c / 2) * (iteratedDeriv 2 (g s) x / deriv (g s) x) :=
      funext fun s ↦ painleveU1_def α β c g s x
    rw [hfun]
    convert hsub using 1
    ring
  have hu2_t : DifferentiableAt ℝ (fun s ↦ u₂ s x) t := by
    have hfun : (fun s ↦ u₂ s x) =
        fun s ↦ -(c ^ 3 / 144) *
          (4 * β * deriv (g s) x * deriv (fun τ ↦ g τ x) s -
            α ^ 2 * deriv (g s) x ^ 2 -
            6 * β * iteratedDeriv 2 (g s) x ^ 2 +
            4 * β * deriv (g s) x * iteratedDeriv 3 (g s) x) /
          deriv (g s) x ^ 3 :=
      funext fun s ↦ painleveU2_def α β c g s x
    rw [hfun]
    have hnum : DifferentiableAt ℝ (fun s ↦
        4 * β * deriv (g s) x * deriv (fun τ ↦ g τ x) s -
          α ^ 2 * deriv (g s) x ^ 2 -
          6 * β * iteratedDeriv 2 (g s) x ^ 2 +
          4 * β * deriv (g s) x * iteratedDeriv 3 (g s) x) t :=
      ((((hgx_t.differentiableAt.const_mul (4 * β)).mul hgtt_diff).sub
        ((hgx_t.differentiableAt.pow 2).const_mul (α ^ 2))).sub
        ((hg2x_t.differentiableAt.pow 2).const_mul (6 * β))).add
        ((hgx_t.differentiableAt.const_mul (4 * β)).mul hg3x_t)
    exact (hnum.const_mul _).div (hgx_t.differentiableAt.pow 3) (pow_ne_zero 3 hgx0)
  have hu3_t : DifferentiableAt ℝ (fun s ↦ u₃ s x) t :=
    (hu3.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) t
  have hu4_t : DifferentiableAt ℝ (fun s ↦ u₄ s x) t :=
    (hu4.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) t
  have hgx3 : ContDiffAt ℝ 3 (g t) x := (hgx_cd 0).contDiffAt.of_le le_top
  have hu0_cd : ContDiffAt ℝ 3 (u₀ t) x := by
    have hfun : u₀ t = fun y ↦ c * deriv (g t) y := funext fun y ↦ painleveU0_def c g t y
    rw [hfun]; exact contDiffAt_const.mul (hgx1_cd.contDiffAt.of_le le_top)
  have hu1_cd : ContDiffAt ℝ 3 (u₁ t) x := by
    have hfun : u₁ t = fun y ↦ -α / (2 * β) -
        (c / 2) * (iteratedDeriv 2 (g t) y * (deriv (g t) y) ^ (-1 : ℤ)) := by
      funext y; dsimp only [u₁, painleveU1]; simp only [div_eq_mul_inv, zpow_neg_one]
    rw [hfun]
    exact contDiffAt_const.sub (contDiffAt_const.mul
      (contDiffAt_mul_zpow ((hgx_cd 2).contDiffAt.of_le le_top)
        (hgx1_cd.contDiffAt.of_le le_top) hgx0 (-1)))
  let Nfun : ℝ → 𝕜 := fun y ↦
    4 * β * deriv (g t) y * deriv (fun s ↦ g s y) t -
      α ^ 2 * deriv (g t) y ^ 2 -
      6 * β * iteratedDeriv 2 (g t) y ^ 2 +
      4 * β * deriv (g t) y * iteratedDeriv 3 (g t) y
  have hN_cd : ContDiff ℝ ⊤ Nfun :=
    ((((contDiff_const.mul hgx1_cd).mul hgt_cd).sub
      (contDiff_const.mul (hgx1_cd.pow 2))).sub
      (contDiff_const.mul ((hgx_cd 2).pow 2))).add
      ((contDiff_const.mul hgx1_cd).mul (hgx_cd 3))
  have hu2_cd : ContDiffAt ℝ 3 (u₂ t) x := by
    have hfun : u₂ t = fun y ↦ (-(c ^ 3 / 144) * Nfun y) * (deriv (g t) y) ^ (-3 : ℤ) := by
      funext y
      dsimp only [u₂, painleveU2, Nfun]
      simp only [div_eq_mul_inv, zpow_neg, zpow_ofNat]
    rw [hfun]
    exact contDiffAt_mul_zpow (contDiffAt_const.mul (hN_cd.contDiffAt.of_le le_top))
      (hgx1_cd.contDiffAt.of_le le_top) hgx0 (-3)
  have hu3_cd : ContDiffAt ℝ 3 (u₃ t) x :=
    (hu3.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le le_top
  have hu4_cd : ContDiffAt ℝ 3 (u₄ t) x :=
    (hu4.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le le_top
  have hu0_iter : ∀ k : ℕ, iteratedDeriv k (u₀ t) x = c * iteratedDeriv (k + 1) (g t) x := by
    intro k
    have hfun : u₀ t = c • iteratedDeriv 1 (g t) := by
      funext y; dsimp only [u₀, painleveU0]
      rw [iteratedDeriv_one, Pi.smul_apply, smul_eq_mul]
    rw [hfun, iteratedDeriv_const_smul_field, iteratedDeriv_comp_iteratedDeriv, smul_eq_mul]
  have hu0_x : deriv (u₀ t) x = c * iteratedDeriv 2 (g t) x := by
    simpa [iteratedDeriv_one] using hu0_iter 1
  have hu0_2x : iteratedDeriv 2 (u₀ t) x = c * iteratedDeriv 3 (g t) x := hu0_iter 2
  have hu0_3x : iteratedDeriv 3 (u₀ t) x = c * iteratedDeriv 4 (g t) x := hu0_iter 3
  have hgx_iter : ∀ k : ℕ, iteratedDeriv k (deriv (g t)) x = iteratedDeriv (k + 1) (g t) x :=
    fun k ↦ by rw [← iteratedDeriv_one (f := g t), iteratedDeriv_comp_iteratedDeriv]
  have hg2x_iter : ∀ k : ℕ,
      iteratedDeriv k (iteratedDeriv 2 (g t)) x = iteratedDeriv (k + 2) (g t) x :=
    fun k ↦ by rw [iteratedDeriv_comp_iteratedDeriv]
  have hu1_x : deriv (u₁ t) x =
      -(c / 2) * ((iteratedDeriv 3 (g t) x * deriv (g t) x -
        iteratedDeriv 2 (g t) x ^ 2) / deriv (g t) x ^ 2) := by
    have hfun : u₁ t = (fun _ ↦ -α / (2 * β)) -
        fun y ↦ (c / 2) * (iteratedDeriv 2 (g t) y * (deriv (g t) y) ^ (-1 : ℤ)) := by
      funext y; dsimp only [u₁, painleveU1, Pi.sub_apply]
      simp only [div_eq_mul_inv, zpow_neg_one]
    have hq := (deriv_mul_zpow_eventually ((hgx_cd 2).contDiffAt.of_le le_top)
      (hgx1_cd.contDiffAt.of_le le_top) hgx0 (-1)).self_of_nhds
    have hcdq : DifferentiableAt ℝ (fun y ↦ iteratedDeriv 2 (g t) y * (deriv (g t) y) ^ (-1 : ℤ))
        x :=
      (contDiffAt_mul_zpow ((hgx_cd 2).contDiffAt.of_le le_top)
        (hgx1_cd.contDiffAt.of_le le_top) hgx0 (-1)).differentiableAt (by norm_num)
    have hsub : HasDerivAt ((fun _ ↦ -α / (2 * β)) -
        fun y ↦ (c / 2) * (iteratedDeriv 2 (g t) y * (deriv (g t) y) ^ (-1 : ℤ)))
        (0 - c / 2 * deriv (fun y ↦ iteratedDeriv 2 (g t) y * (deriv (g t) y) ^ (-1 : ℤ)) x) x :=
      (hasDerivAt_const x (-α / (2 * β))).sub (hcdq.hasDerivAt.const_mul (c / 2))
    rw [hfun, hsub.deriv, hq]
    dsimp only
    have hd1 : deriv (iteratedDeriv 2 (g t)) x = iteratedDeriv 3 (g t) x := by
      simpa [iteratedDeriv_one] using hg2x_iter 1
    have hd2 : deriv (deriv (g t)) x = iteratedDeriv 2 (g t) x := by
      simpa [iteratedDeriv_one] using hgx_iter 1
    rw [hd1, hd2]
    simp only [show (-1 : ℤ) - 1 = -2 by omega, zpow_neg, zpow_ofNat]
    push_cast; field_simp [hgx0]; ring
  have hu1_3x : iteratedDeriv 3 (u₁ t) x =
      -(c / 2) *
        (iteratedDeriv 5 (g t) x * deriv (g t) x ^ 3 -
          4 * iteratedDeriv 4 (g t) x * iteratedDeriv 2 (g t) x * deriv (g t) x ^ 2 -
          3 * iteratedDeriv 3 (g t) x ^ 2 * deriv (g t) x ^ 2 +
          12 * iteratedDeriv 3 (g t) x * iteratedDeriv 2 (g t) x ^ 2 * deriv (g t) x -
          6 * iteratedDeriv 2 (g t) x ^ 4) / deriv (g t) x ^ 4 := by
    have hfun : u₁ t = (fun _ ↦ -α / (2 * β)) +
        fun y ↦ (-(c / 2)) • (iteratedDeriv 2 (g t) y * (deriv (g t) y) ^ (-1 : ℤ)) := by
      funext y
      dsimp only [u₁, painleveU1, Pi.add_apply]
      simp only [smul_eq_mul, div_eq_mul_inv, zpow_neg_one]
      ring
    have hc_q := contDiffAt_mul_zpow ((hgx_cd 2).contDiffAt.of_le le_top)
      (hgx1_cd.contDiffAt.of_le le_top) hgx0 (-1)
    rw [hfun, iteratedDeriv_add contDiffAt_const (hc_q.const_smul (-(c / 2))),
      show iteratedDeriv 3 (fun _ : ℝ ↦ -α / (2 * β)) x = 0 by simp [iteratedDeriv_const],
      zero_add]
    change iteratedDeriv 3 ((-(c / 2)) • fun y ↦
      iteratedDeriv 2 (g t) y * (deriv (g t) y) ^ (-1 : ℤ)) x = _
    rw [iteratedDeriv_const_smul_field, smul_eq_mul,
      iteratedDeriv_three_mul_zpow ((hgx_cd 2).contDiffAt.of_le le_top)
        (hgx1_cd.contDiffAt.of_le le_top) hgx0 (-1)]
    have h21 : deriv (iteratedDeriv 2 (g t)) x = iteratedDeriv 3 (g t) x := by
      simpa [iteratedDeriv_one] using hg2x_iter 1
    have h22 : iteratedDeriv 2 (iteratedDeriv 2 (g t)) x = iteratedDeriv 4 (g t) x := hg2x_iter 2
    have h23 : iteratedDeriv 3 (iteratedDeriv 2 (g t)) x = iteratedDeriv 5 (g t) x := hg2x_iter 3
    have h11 : deriv (deriv (g t)) x = iteratedDeriv 2 (g t) x := by
      simpa [iteratedDeriv_one] using hgx_iter 1
    have h12 : iteratedDeriv 2 (deriv (g t)) x = iteratedDeriv 3 (g t) x := hgx_iter 2
    have h13 : iteratedDeriv 3 (deriv (g t)) x = iteratedDeriv 4 (g t) x := hgx_iter 3
    rw [h21, h22, h23, h11, h12, h13]
    simp only [show (-1 : ℤ) - 1 = -2 by omega, show (-1 : ℤ) - 2 = -3 by omega,
      show (-1 : ℤ) - 3 = -4 by omega, zpow_neg, zpow_ofNat]
    push_cast; field_simp [hgx0]; ring
  have hg_hd : ∀ (k : ℕ) (y : ℝ),
      HasDerivAt (iteratedDeriv k (g t)) (iteratedDeriv (k + 1) (g t) y) y := by
    intro k y
    have hcd : ContDiffAt ℝ (k + 1 : ℕ) (g t) y := (hgx_cd 0).contDiffAt.of_le le_top
    exact hasDerivAt_iteratedDeriv_of_contDiffAt hcd le_rfl
  have hgx_hd : ∀ y : ℝ, HasDerivAt (deriv (g t)) (iteratedDeriv 2 (g t) y) y := fun y ↦ by
    simpa [iteratedDeriv_one] using hg_hd 1 y
  have hN_deriv_ev : deriv Nfun =ᶠ[𝓝 x] fun y ↦
      4 * β * (iteratedDeriv 2 (g t) y * deriv (fun s ↦ g s y) t +
        deriv (g t) y * deriv (fun z ↦ deriv (fun s ↦ g s z) t) y) -
      2 * α ^ 2 * deriv (g t) y * iteratedDeriv 2 (g t) y -
      12 * β * iteratedDeriv 2 (g t) y * iteratedDeriv 3 (g t) y +
      4 * β * (iteratedDeriv 2 (g t) y * iteratedDeriv 3 (g t) y +
        deriv (g t) y * iteratedDeriv 4 (g t) y) := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have hgt1 : HasDerivAt (fun z ↦ deriv (fun s ↦ g s z) t)
        (deriv (fun z ↦ deriv (fun s ↦ g s z) t) y) y :=
      (hgt_cd.differentiable (by norm_num) y).hasDerivAt
    have hd : HasDerivAt Nfun _ y :=
      (((((hgx_hd y).const_mul (4 * β)).mul hgt1).sub
        (((hgx_hd y).pow 2).const_mul (α ^ 2))).sub
        (((hg_hd 2 y).pow 2).const_mul (6 * β))).add
        (((hgx_hd y).const_mul (4 * β)).mul (hg_hd 3 y))
    rw [hd.deriv]; ring
  have hN_x : deriv Nfun x =
      4 * β * (iteratedDeriv 2 (g t) x * deriv (fun s ↦ g s x) t +
        deriv (g t) x * deriv (fun z ↦ deriv (fun s ↦ g s z) t) x) -
      2 * α ^ 2 * deriv (g t) x * iteratedDeriv 2 (g t) x -
      12 * β * iteratedDeriv 2 (g t) x * iteratedDeriv 3 (g t) x +
      4 * β * (iteratedDeriv 2 (g t) x * iteratedDeriv 3 (g t) x +
        deriv (g t) x * iteratedDeriv 4 (g t) x) :=
    hN_deriv_ev.self_of_nhds
  have hN_xx : iteratedDeriv 2 Nfun x =
      4 * β * (iteratedDeriv 3 (g t) x * deriv (fun s ↦ g s x) t +
        2 * iteratedDeriv 2 (g t) x * deriv (fun z ↦ deriv (fun s ↦ g s z) t) x +
        deriv (g t) x * iteratedDeriv 2 (fun z ↦ deriv (fun s ↦ g s z) t) x) -
      2 * α ^ 2 * (iteratedDeriv 2 (g t) x ^ 2 + deriv (g t) x * iteratedDeriv 3 (g t) x) -
      12 * β * (iteratedDeriv 3 (g t) x ^ 2 +
        iteratedDeriv 2 (g t) x * iteratedDeriv 4 (g t) x) +
      4 * β * (iteratedDeriv 3 (g t) x ^ 2 +
        2 * iteratedDeriv 2 (g t) x * iteratedDeriv 4 (g t) x +
        deriv (g t) x * iteratedDeriv 5 (g t) x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hN_deriv_ev.deriv_eq]
    have hgt1 : HasDerivAt (fun z ↦ deriv (fun s ↦ g s z) t)
        (deriv (fun z ↦ deriv (fun s ↦ g s z) t) x) x :=
      (hgt_cd.differentiable (by norm_num) x).hasDerivAt
    have hgt2 : HasDerivAt (deriv (fun z ↦ deriv (fun s ↦ g s z) t))
        (iteratedDeriv 2 (fun z ↦ deriv (fun s ↦ g s z) t) x) x := by
      simpa [iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv_of_contDiffAt (hgt_cd.contDiffAt.of_le le_top)
          (k := 1) (n := 3) (by norm_num)
    have hcomb : HasDerivAt (fun y ↦
        4 * β * (iteratedDeriv 2 (g t) y * deriv (fun s ↦ g s y) t +
          deriv (g t) y * deriv (fun z ↦ deriv (fun s ↦ g s z) t) y) -
        2 * α ^ 2 * deriv (g t) y * iteratedDeriv 2 (g t) y -
        12 * β * iteratedDeriv 2 (g t) y * iteratedDeriv 3 (g t) y +
        4 * β * (iteratedDeriv 2 (g t) y * iteratedDeriv 3 (g t) y +
          deriv (g t) y * iteratedDeriv 4 (g t) y)) _ x :=
      ((((((hg_hd 2 x).mul hgt1).add ((hgx_hd x).mul hgt2)).const_mul (4 * β)).sub
        (((hgx_hd x).const_mul (2 * α ^ 2)).mul (hg_hd 2 x))).sub
        (((hg_hd 2 x).const_mul (12 * β)).mul (hg_hd 3 x))).add
        ((((hg_hd 2 x).mul (hg_hd 3 x)).add ((hgx_hd x).mul (hg_hd 4 x))).const_mul (4 * β))
    rw [hcomb.deriv]; ring
  have hfun_u2 : u₂ t = (-(c ^ 3 / 144)) • fun y ↦ Nfun y * (deriv (g t) y) ^ (-3 : ℤ) := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul]
    dsimp only [u₂, painleveU2, Nfun]
    simp only [div_eq_mul_inv, zpow_neg, zpow_ofNat]
    ring
  have hu2_x : deriv (u₂ t) x =
      -(c ^ 3 / 144) * (deriv Nfun x * deriv (g t) x - 3 * Nfun x * iteratedDeriv 2 (g t) x) /
        deriv (g t) x ^ 4 := by
    have hq := (deriv_mul_zpow_eventually (hN_cd.contDiffAt.of_le le_top)
      (hgx1_cd.contDiffAt.of_le le_top) hgx0 (-3)).self_of_nhds
    have hcdq : DifferentiableAt ℝ (fun y ↦ Nfun y * (deriv (g t) y) ^ (-3 : ℤ)) x :=
      (contDiffAt_mul_zpow (hN_cd.contDiffAt.of_le le_top)
        (hgx1_cd.contDiffAt.of_le le_top) hgx0 (-3)).differentiableAt (by norm_num)
    have hsm : HasDerivAt ((-(c ^ 3 / 144)) • fun y ↦ Nfun y * (deriv (g t) y) ^ (-3 : ℤ))
        (-(c ^ 3 / 144) • deriv (fun y ↦ Nfun y * (deriv (g t) y) ^ (-3 : ℤ)) x) x :=
      hcdq.hasDerivAt.const_smul (-(c ^ 3 / 144))
    rw [hfun_u2, hsm.deriv, hq, smul_eq_mul]
    dsimp only
    have hd1 : deriv (deriv (g t)) x = iteratedDeriv 2 (g t) x := by
      simpa [iteratedDeriv_one] using hgx_iter 1
    rw [hd1]
    simp only [show (-3 : ℤ) - 1 = -4 by omega, zpow_neg, zpow_ofNat]
    push_cast; field_simp [hgx0]; ring
  have hu2_xx : iteratedDeriv 2 (u₂ t) x =
      -(c ^ 3 / 144) *
        (iteratedDeriv 2 Nfun x * deriv (g t) x ^ 2 -
          6 * deriv Nfun x * deriv (g t) x * iteratedDeriv 2 (g t) x -
          3 * Nfun x * iteratedDeriv 3 (g t) x * deriv (g t) x +
          12 * Nfun x * iteratedDeriv 2 (g t) x ^ 2) /
        deriv (g t) x ^ 5 := by
    have hq := (iteratedDeriv_two_mul_zpow_eventually (hN_cd.contDiffAt.of_le le_top)
      (hgx1_cd.contDiffAt.of_le le_top) hgx0 (-3)).self_of_nhds
    rw [hfun_u2, iteratedDeriv_const_smul_field, hq, smul_eq_mul]
    dsimp only
    have hd1 : deriv (deriv (g t)) x = iteratedDeriv 2 (g t) x := by
      simpa [iteratedDeriv_one] using hgx_iter 1
    have hd2 : iteratedDeriv 2 (deriv (g t)) x = iteratedDeriv 3 (g t) x := hgx_iter 2
    rw [hd1, hd2]
    simp only [show (-3 : ℤ) - 1 = -4 by omega, show (-3 : ℤ) - 2 = -5 by omega,
      zpow_neg, zpow_ofNat]
    push_cast; field_simp [hgx0]; ring
  have hchar : CharZero 𝕜 :=
    ⟨fun m n h ↦ Nat.cast_injective (R := ℝ) ((algebraMap ℝ 𝕜).injective (by simpa using h))⟩
  obtain ⟨R, hR⟩ := gardnerResidual_truncatedLaurent α β hgt_diff hu0_t.differentiableAt
    hu1_t.differentiableAt hu2_t hu3_t hu4_t hgx3 hu0_cd hu1_cd hu2_cd hu3_cd hu4_cd hg0
  have hu0_val : u₀ t x = c * deriv (g t) x := painleveU0_def c g t x
  have hu1_val : u₁ t x = -α / (2 * β) - (c / 2) * (iteratedDeriv 2 (g t) x / deriv (g t) x) :=
    painleveU1_def α β c g t x
  have hu2_val : u₂ t x = -(c ^ 3 / 144) * Nfun x / deriv (g t) x ^ 3 :=
    painleveU2_def α β c g t x
  have hc4 : laurentCoeffNeg4 β (deriv (g t) x) (u₀ t x) = 0 := by
    rw [laurentCoeffNeg4_def, hu0_val]
    linear_combination -(c * deriv (g t) x ^ 4) * hβc
  have hc3 : laurentCoeffNeg3 α β (deriv (g t) x) (iteratedDeriv 2 (g t) x)
      (u₀ t x) (deriv (u₀ t) x) (u₁ t x) = 0 := by
    rw [hu0_val, hu0_x, hu1_val]
    exact (laurentCoeffNeg3_eq_zero_iff hβc hgx0).mpr rfl
  have hc2 : laurentCoeffNeg2 α β (deriv (fun s ↦ g s x) t) (deriv (g t) x)
      (iteratedDeriv 2 (g t) x) (iteratedDeriv 3 (g t) x)
      (u₀ t x) (deriv (u₀ t) x) (iteratedDeriv 2 (u₀ t) x)
      (u₁ t x) (deriv (u₁ t) x) (u₂ t x) = 0 := by
    rw [hu0_val, hu0_x, hu0_2x, hu1_val, hu1_x, hu2_val]
    exact (laurentCoeffNeg2_eq_zero_iff hβc hgx0).mpr rfl
  have hc1 : laurentCoeffNeg1 α β (u₀ t x) (deriv (fun s ↦ u₀ s x) t) (deriv (u₀ t) x)
      (iteratedDeriv 3 (u₀ t) x) (u₁ t x) (deriv (u₁ t) x) (u₂ t x) (deriv (u₂ t) x) = 0 := by
    rw [hu0_val, hu0_t.deriv, hu0_x, hu0_3x, hu1_val, hu1_x, hu2_x, hu2_val, hN_x]
    exact laurentCoeffNeg1_vanishes hβc hgx0
  have hc0 : laurentCoeffZero α β (deriv (fun s ↦ g s x) t) (deriv (g t) x)
      (iteratedDeriv 2 (g t) x) (iteratedDeriv 3 (g t) x)
      (u₀ t x) (deriv (u₀ t) x)
      (u₁ t x) (deriv (fun s ↦ u₁ s x) t) (deriv (u₁ t) x) (iteratedDeriv 3 (u₁ t) x)
      (u₂ t x) (deriv (u₂ t) x) (iteratedDeriv 2 (u₂ t) x)
      (u₃ t x) (deriv (u₃ t) x) (u₄ t x) = 0 := by
    rw [hu0_val, hu0_x, hu1_val, hu1_t.deriv, hu1_x, hu1_3x, hu2_x, hu2_xx, hu2_val, hN_x, hN_xx]
    exact laurentCoeffZero_vanishes hβc hgx0
  refine ⟨R, ?_⟩
  rw [hR, hc4, hc3, hc2, hc1, hc0]
  simp

/-- Non-vacuity witness for `painleve_test_passes_smooth`: for $\alpha = 1, \beta = -6, c = 1$,
the smooth non-characteristic manifold $g(t, x) = e^x - 1$ (vanishing on $x = 0$ with
$g_x = e^x \ne 0$) and nonzero resonance functions $u_3 \equiv 1, u_4 \equiv 2$ satisfy all
hypotheses of `painleve_test_passes_smooth` at every point $(t, x)$ with $x \ne 0$. -/
theorem painleve_test_passes_smooth_witness :
    let g : ℝ → ℝ → ℝ := fun _ x ↦ Real.exp x - 1
    let u₃ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let u₄ : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    ContDiff ℝ ⊤ (Function.uncurry g) ∧ (∀ t : ℝ, g t 0 = 0) ∧
      (∀ t x : ℝ, deriv (g t) x ≠ 0) ∧ u₃ 0 0 ≠ 0 ∧ u₄ 0 0 ≠ 0 ∧
      (∀ (t x : ℝ), x ≠ 0 → ∃ R : ℝ,
        gardnerResidual 1 (-6) (truncatedLaurent g (painleveU0 1 g)
          (painleveU1 1 (-6) 1 g) (painleveU2 1 (-6) 1 g) u₃ u₄) t x = g t x * R) := by
  intro g u₃ u₄
  have hg : ContDiff ℝ ⊤ (Function.uncurry g) :=
    (Real.contDiff_exp.comp contDiff_snd).sub contDiff_const
  have hgx : ∀ t x : ℝ, deriv (g t) x ≠ 0 := fun _ x ↦ by
    rw [((Real.hasDerivAt_exp x).sub_const 1).deriv]; exact Real.exp_ne_zero x
  refine ⟨hg, fun _ ↦ by simp [g], hgx, one_ne_zero, two_ne_zero, fun t x hx ↦
    painleve_test_passes_smooth (by norm_num : (-6 : ℝ) * 1 ^ 2 = -6) hg contDiff_const
      contDiff_const (sub_ne_zero.mpr (by rw [← Real.exp_zero]; exact Real.exp_injective.ne hx))
      (hgx t x)⟩

end SmoothTest

end SmoothBridge

/-! ### 5. Source discrepancy counterexamples (Section 3) -/

section SourceDiscrepancies

/-- **Counterexample showing the same-sign `±` choice in $u_1$ fails the $g^{-3}$ balance**:
for nonzero Gardner parameters $\alpha = 1$, $\beta = -6 < 0$, and the smooth non-characteristic
manifold $g(t, x) = e^x$ ($g_x = e^x \ne 0$), taking the positive leading branch
$u_0 = +\sqrt{-6/\beta}\,g_x = e^x$ together with the same-sign choice
$u_1 = -\alpha/(2\beta) + \tfrac{1}{2}\sqrt{-6/\beta}\,(g_{xx}/g_x) = \tfrac{7}{12}$ fails the
$g^{-3}$ balance equation, yielding $12 e^{3x} \ne 0$ (whereas the opposite sign
$u_1 = -\tfrac{5}{12}$ makes it vanish). -/
theorem errata_painleve_u1_same_sign_counterexample :
    let α : ℝ := 1
    let β : ℝ := -6
    let g : ℝ → ℝ → ℝ := fun _ x ↦ Real.exp x
    let u₀ : ℝ → ℝ → ℝ := fun t x ↦ Real.sqrt (-6 / β) * deriv (g t) x
    let u₁_same : ℝ → ℝ → ℝ := fun t x ↦
      -α / (2 * β) + (1 / 2) * Real.sqrt (-6 / β) * (iteratedDeriv 2 (g t) x / deriv (g t) x)
    let u₁_opp : ℝ → ℝ → ℝ := fun t x ↦
      -α / (2 * β) - (1 / 2) * Real.sqrt (-6 / β) * (iteratedDeriv 2 (g t) x / deriv (g t) x)
    ContDiff ℝ ⊤ (Function.uncurry g) ∧
      (∀ t x, deriv (g t) x ≠ 0) ∧
      (∀ t x, laurentCoeffNeg4 β (deriv (g t) x) (u₀ t x) = 0) ∧
      (∀ t x, laurentCoeffNeg3 α β (deriv (g t) x) (iteratedDeriv 2 (g t) x)
        (u₀ t x) (deriv (u₀ t) x) (u₁_same t x) = 12 * Real.exp x ^ 3) ∧
      (∀ t x, laurentCoeffNeg3 α β (deriv (g t) x) (iteratedDeriv 2 (g t) x)
        (u₀ t x) (deriv (u₀ t) x) (u₁_same t x) ≠ 0) ∧
      (∀ t x, laurentCoeffNeg3 α β (deriv (g t) x) (iteratedDeriv 2 (g t) x)
        (u₀ t x) (deriv (u₀ t) x) (u₁_opp t x) = 0) := by
  dsimp only
  have hsqrt : Real.sqrt (-6 / (-6 : ℝ)) = 1 := by norm_num
  have hg1 : ∀ (t x : ℝ), deriv (fun y ↦ Real.exp y) x = Real.exp x :=
    fun _ x ↦ (Real.hasDerivAt_exp x).deriv
  have hg2 : ∀ (t x : ℝ), iteratedDeriv 2 (fun y ↦ Real.exp y) x = Real.exp x := by
    intro _ x; rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp]
  have hu0_eq : ∀ (t : ℝ), (fun x ↦ Real.sqrt (-6 / (-6 : ℝ)) * deriv (fun y ↦ Real.exp y) x) =
      Real.exp := fun _ ↦ funext fun x ↦ by rw [hsqrt, one_mul, hg1 0 x]
  have hsame : ∀ t x : ℝ,
      laurentCoeffNeg3 1 (-6) (deriv (fun y ↦ Real.exp y) x)
        (iteratedDeriv 2 (fun y ↦ Real.exp y) x)
        (Real.sqrt (-6 / (-6 : ℝ)) * deriv (fun y ↦ Real.exp y) x)
        (deriv (fun y ↦ Real.sqrt (-6 / (-6 : ℝ)) * deriv (fun z ↦ Real.exp z) y) x)
        (-1 / (2 * -6) + 1 / 2 * Real.sqrt (-6 / (-6 : ℝ)) *
          (iteratedDeriv 2 (fun y ↦ Real.exp y) x / deriv (fun y ↦ Real.exp y) x)) =
      12 * Real.exp x ^ 3 := fun t x ↦ by
    rw [laurentCoeffNeg3_def, hu0_eq t, Real.deriv_exp, hg2 t x, hsqrt,
      div_self (Real.exp_ne_zero x)]; ring
  refine ⟨Real.contDiff_exp.comp contDiff_snd,
    fun t x ↦ by rw [hg1 t x]; exact Real.exp_ne_zero x,
    fun t x ↦ by rw [laurentCoeffNeg4_def, hsqrt, hg1 t x]; ring, hsame,
    fun t x ↦ by
      rw [hsame t x]; exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (Real.exp_ne_zero x)),
    fun t x ↦ by
      rw [laurentCoeffNeg3_def, hu0_eq t, Real.deriv_exp, hg2 t x, hsqrt,
        div_self (Real.exp_ne_zero x)]; ring⟩

/-- **Counterexample showing the truncated Laurent auto-Bäcklund ansatz fails for arbitrary $g$**:
with $\beta = 6 > 0$ and the exact Gardner solution $u_1 \equiv 0$:
1. For $\alpha = 6$ and the smooth non-characteristic function $g(t, x) = x$, the truncated
   Laurent ansatz $u(t, x) = s i \sqrt{6/\beta}\,(g_x / g) + u_1 = s i / x$ ($s^2 = 1$) fails
   the Gardner equation at $(0, 1)$, giving `gardnerResidual 6 6 u 0 1 = 6 ≠ 0`.
2. For $\alpha = 0$ and the smooth non-characteristic function $g(t, x) = x + t$, the same
   ansatz $u(t, x) = s i / (x + t)$ ($s^2 = 1$) fails the mKdV equation at $(0, 1)$, giving
   `gardnerResidual 0 6 u 0 1 = -(s * I) ≠ 0`. -/
theorem errata_painleve_truncated_backlund_counterexample (s : ℂ) (hs : s ^ 2 = 1) :
    let u₁ : ℝ → ℝ → ℂ := fun _ _ ↦ 0
    let g₁ : ℝ → ℝ → ℂ := fun _ x ↦ (x : ℂ)
    let uA : ℝ → ℝ → ℂ := fun t x ↦
      s * Complex.I * (Real.sqrt (6 / 6) : ℂ) * (deriv (g₁ t) x / g₁ t x) + u₁ t x
    let g₂ : ℝ → ℝ → ℂ := fun t x ↦ ((x + t : ℝ) : ℂ)
    let uB : ℝ → ℝ → ℂ := fun t x ↦
      s * Complex.I * (Real.sqrt (6 / 6) : ℂ) * (deriv (g₂ t) x / g₂ t x) + u₁ t x
    IsGardnerSolution (6 : ℂ) 6 u₁ ∧
      (∀ t x, deriv (g₁ t) x = 1) ∧
      gardnerResidual (6 : ℂ) 6 uA 0 1 = 6 ∧
      ¬ IsGardnerSolutionAt (6 : ℂ) 6 uA 0 1 ∧
      IsGardnerSolution (0 : ℂ) 6 u₁ ∧
      (∀ t x, deriv (g₂ t) x = 1) ∧
      gardnerResidual (0 : ℂ) 6 uB 0 1 = -(s * Complex.I) ∧
      ¬ IsGardnerSolutionAt (0 : ℂ) 6 uB 0 1 := by
  dsimp only
  have hsqrt : (Real.sqrt (6 / 6) : ℂ) = 1 := by norm_num
  have hofR : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := fun x ↦ by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)
    change HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (Complex.ofRealCLM 1) x at h; simpa using h
  have hg1_deriv : ∀ (t x : ℝ), deriv (fun y : ℝ ↦ (y : ℂ)) x = 1 := fun _ x ↦ (hofR x).deriv
  have hg2_deriv : ∀ (t x : ℝ), deriv (fun y : ℝ ↦ ((y + t : ℝ) : ℂ)) x = 1 := fun t x ↦ by
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).add_const t)
    change HasDerivAt (fun y : ℝ ↦ ((y + t : ℝ) : ℂ)) _ x at h2; simpa using h2.deriv
  have hinv_d : ∀ (c : ℂ),
      deriv (fun y : ℝ ↦ c * (y : ℂ) ^ (-1 : ℤ)) 1 = -c ∧
      iteratedDeriv 3 (fun y : ℝ ↦ c * (y : ℂ) ^ (-1 : ℤ)) 1 = -6 * c := fun c ↦ by
    have hy1 : ((1 : ℝ) : ℂ) ≠ 0 := by norm_num
    have hcd_c : ContDiffAt ℝ 3 (fun _ : ℝ ↦ c) 1 := contDiffAt_const
    have hcd_y : ContDiffAt ℝ 3 (fun y : ℝ ↦ (y : ℂ)) 1 :=
      Complex.ofRealCLM.contDiff.contDiffAt
    refine ⟨by
        rw [(hasDerivAt_mul_zpow (hasDerivAt_const (1 : ℝ) c) (hofR 1) hy1 (-1)).deriv]; simp,
      ?_⟩
    rw [iteratedDeriv_three_mul_zpow hcd_c hcd_y hy1 (-1)]
    have hd2_fun : iteratedDeriv 2 (fun y : ℝ ↦ (y : ℂ)) = fun _ ↦ (0 : ℂ) := funext fun y ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun z : ℝ ↦ (z : ℂ)) = fun _ ↦ (1 : ℂ) from funext (hg1_deriv 0)]; simp
    have hd3 : iteratedDeriv 3 (fun y : ℝ ↦ (y : ℂ)) 1 = 0 := by
      rw [iteratedDeriv_succ, hd2_fun]; simp
    rw [hg1_deriv 0 1, show iteratedDeriv 2 (fun y : ℝ ↦ (y : ℂ)) 1 = 0 by rw [hd2_fun],
      hd3, deriv_const]
    simp [iteratedDeriv_const]; norm_num
  have hsi : (s * Complex.I) ^ 2 = -1 := by rw [mul_pow, hs, Complex.I_sq]; ring
  have hsi3 : (s * Complex.I) ^ 3 = -(s * Complex.I) := by linear_combination (s * Complex.I) * hsi
  have huA_eq : (fun t x : ℝ ↦ s * Complex.I * (Real.sqrt (6 / 6) : ℂ) *
        (deriv (fun y : ℝ ↦ (y : ℂ)) x / (x : ℂ)) + 0) =
      fun _ x : ℝ ↦ (s * Complex.I) * (x : ℂ) ^ (-1 : ℤ) := funext fun t ↦ funext fun x ↦ by
    rw [hsqrt, hg1_deriv t x, mul_one, add_zero, one_div, zpow_neg_one]
  have hresA : gardnerResidual (6 : ℂ) 6
      (fun t x ↦ s * Complex.I * (Real.sqrt (6 / 6) : ℂ) *
        (deriv (fun y : ℝ ↦ (y : ℂ)) x / (x : ℂ)) + 0) 0 1 = 6 := by
    rw [huA_eq, gardnerResidual_def]
    obtain ⟨hd1, hd3⟩ := hinv_d (s * Complex.I)
    rw [deriv_const, hd1, hd3]; simp only [Complex.ofReal_one, one_zpow, mul_one]
    linear_combination -6 * hsi - 6 * hsi3
  have huB_eq : (fun t x : ℝ ↦ s * Complex.I * (Real.sqrt (6 / 6) : ℂ) *
        (deriv (fun y : ℝ ↦ ((y + t : ℝ) : ℂ)) x / ((x + t : ℝ) : ℂ)) + 0) =
      fun t x : ℝ ↦ (s * Complex.I) * ((x + t : ℝ) : ℂ) ^ (-1 : ℤ) :=
    funext fun t ↦ funext fun x ↦ by
      rw [hsqrt, hg2_deriv t x, mul_one, add_zero, one_div, zpow_neg_one]
  have hresB : gardnerResidual (0 : ℂ) 6
      (fun t x ↦ s * Complex.I * (Real.sqrt (6 / 6) : ℂ) *
        (deriv (fun y : ℝ ↦ ((y + t : ℝ) : ℂ)) x / ((x + t : ℝ) : ℂ)) + 0) 0 1 =
      -(s * Complex.I) := by
    rw [huB_eq, gardnerResidual_def]
    have ht0 : deriv (fun τ : ℝ ↦ (s * Complex.I) * (((1 : ℝ) + τ : ℝ) : ℂ) ^ (-1 : ℤ)) 0 =
        -(s * Complex.I) := by
      have harg0 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).const_add 1)
      change HasDerivAt (fun τ : ℝ ↦ (((1 : ℝ) + τ : ℝ) : ℂ)) _ 0 at harg0
      have harg : HasDerivAt (fun τ : ℝ ↦ (((1 : ℝ) + τ : ℝ) : ℂ)) 1 0 := by simpa using harg0
      have hd := hasDerivAt_mul_zpow (hasDerivAt_const (0 : ℝ) (s * Complex.I)) harg
        (by norm_num) (-1)
      rw [hd.deriv]; simp
    have hslice : (fun y : ℝ ↦ (s * Complex.I) * (((y + 0 : ℝ) : ℂ) ^ (-1 : ℤ))) =
        fun y : ℝ ↦ (s * Complex.I) * (y : ℂ) ^ (-1 : ℤ) := funext fun y ↦ by simp
    obtain ⟨hd1, hd3⟩ := hinv_d (s * Complex.I)
    rw [ht0, hslice, hd1, hd3, show (((1 + (0 : ℝ) : ℝ) : ℂ)) ^ (-1 : ℤ) = 1 by norm_num, mul_one]
    linear_combination -6 * hsi3
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; norm_num at hs
  refine ⟨isGardnerSolution_const 6 6 0, hg1_deriv, hresA,
    fun h ↦ by have h0 := (isGardnerSolutionAt_iff.mp h).2.2; rw [hresA] at h0; norm_num at h0,
    isGardnerSolution_const 0 6 0, hg2_deriv, hresB, fun h ↦ by
      have h0 := (isGardnerSolutionAt_iff.mp h).2.2; rw [hresB] at h0
      exact neg_ne_zero.mpr (mul_ne_zero hs_ne Complex.I_ne_zero) h0⟩

end SourceDiscrepancies

end Papers.arxiv_2408_07973
