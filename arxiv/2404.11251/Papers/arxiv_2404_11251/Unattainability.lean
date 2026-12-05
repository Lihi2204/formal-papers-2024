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

public import PaperLib.Analysis.ODE.ConstantCoeffODE.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2404_11251.Dispersion
public import Papers.arxiv_2404_11251.Model
public import Papers.arxiv_2404_11251.TravelingWave

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unattainability of the Minimum Speed When $\Gamma_2(0) = 0$ (`arXiv:2404.11251`)

This module formalizes in Lean with standard axioms the unattainability of the linearized minimum
travelling wave speed $c_{\min} = 1 / \sqrt{1 + \gamma_1}$ when $\Gamma_2(0) = 0$, together with
the exact classification of decaying solutions of the linearized system, the subcritical obstruction
for $c \le c_{\min}$, the sharp contrast when $\gamma_2 > 0$, and the nonlinear leading-front
linearization consistency and $c = 0$ obstruction.

## Main declarations

* `Papers.arxiv_2404_11251.linearDecayRate`, `Papers.arxiv_2404_11251.linearPosRoot`:
  characteristic roots $-\lambda(c)$ and $r_+(c)$ of $r^2 + c r - \gamma_1 = 0$, with Vieta
  identities, polynomial factorizations over $\mathbb{R}$ and $\mathbb{C}$, and exact sign
  equivalences relating $c \lambda(c) - 1$ to $c - c_{\min}$.
* `Papers.arxiv_2404_11251.isLinearTW_gamma2_zero_decaying_iff_of_ne`,
  `Papers.arxiv_2404_11251.isLinearTW_gamma2_zero_decaying_iff_at_minSpeed`,
  `Papers.arxiv_2404_11251.isLinearTW_gamma2_zero_decaying_iff_of_neg`,
  `Papers.arxiv_2404_11251.isLinearTW_gamma2_zero_decaying_iff_zero_speed`: complete
  classifications of all decaying solutions `(U₁, U₂)` of `IsLinearTW γ₁ 0 c` across every
  speed regime (non-resonant $c > 0$, resonant $c = c_{\min}$, negative $c < 0$, and $c = 0$).
* `Papers.arxiv_2404_11251.dispMinSpeed_lt_of_isLinearTW_gamma2_zero_nonneg_real`,
  `Papers.arxiv_2404_11251.not_exists_nonneg_decaying_isLinearTW_gamma2_zero_at_minSpeed`,
  `Papers.arxiv_2404_11251.eq_zero_of_isLinearTW_gamma2_zero_nonneg_of_le_minSpeed`: linear
  unattainability and subcritical obstruction showing that every nonnegative decaying solution with
  $U_1 \not\equiv 0$ satisfies $c > c_{\min}$, even in the presence of homogeneous
  $B e^{-z/c}$ and resonant $z e^{-z/c}$ modes.
* `Papers.arxiv_2404_11251.isLinearTW_gamma2_zero_fst_zero`,
  `Papers.arxiv_2404_11251.isLinearTW_gamma2_zero_pos_witness`,
  `Papers.arxiv_2404_11251.exists_pos_decaying_isLinearTW_minSpeed_of_pos`: the $U_1 \equiv 0$
  boundary family $(0, B e^{-z/c})$ for all $c > 0$, the supercritical positive witness for
  $c > c_{\min}$, and exact attainability of `dispMinSpeed γ₁ γ₂` by a strictly positive decaying
  exponential wave whenever $\gamma_1 > 0$ and $\gamma_2 > 0$.
* `Papers.arxiv_2404_11251.IsGoOrGrowFront.linearization_isLittleO_one_gamma2_zero`,
  `Papers.arxiv_2404_11251.IsGoOrGrowFront.linearization_isBigO_sq_one_gamma2_zero`,
  `Papers.arxiv_2404_11251.IsGoOrGrowFront.eventually_zero_of_speed_zero`: leading-front
  linearization residuals ($o(U_1 + U_2)$ for continuous switching rates, $O((U_1 + U_2)^2)$ for
  differentiable switching rates) and eventual vanishing of $c = 0$ invading fronts when
  $\Gamma_2(0) = 0$ and $\Gamma_1(0) > 0$.

## Source correspondence

* `main.tex`, Section 3.3 (lines 238–255): linearised system for
  $\gamma_2 = \Gamma_2(0) = 0$, decaying mode
  $\lambda(c) = \frac{1}{2}(c + \sqrt{c^2 + 4\gamma_1})$, positivity requirement
  $c\lambda(c) - 1 > 0$, and $c > c_{\min} = 1/\sqrt{1+\gamma_1}$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_11251

open Asymptotics Filter PaperLib Polynomial
open scoped Topology

/-! ### Decay rate, characteristic roots, and threshold equivalences -/

section DecayRate

/-- The decay rate `λ(c) = (c + √(c^2 + 4 γ₁)) / 2`, so `-λ(c)` is the negative root of
`r^2 + c r - γ₁ = 0`. -/
def linearDecayRate (γ₁ c : ℝ) : ℝ :=
  (c + Real.sqrt (c ^ 2 + 4 * γ₁)) / 2

theorem linearDecayRate_def (γ₁ c : ℝ) :
    linearDecayRate γ₁ c = (c + Real.sqrt (c ^ 2 + 4 * γ₁)) / 2 := rfl

@[simp, grind =]
theorem linearDecayRate_apply (γ₁ c : ℝ) :
    linearDecayRate γ₁ c = (c + Real.sqrt (c ^ 2 + 4 * γ₁)) / 2 := rfl

/-- The positive characteristic root `r₊(c) = (-c + √(c^2 + 4 γ₁)) / 2` of
`r^2 + c r - γ₁ = 0`. -/
def linearPosRoot (γ₁ c : ℝ) : ℝ :=
  (-c + Real.sqrt (c ^ 2 + 4 * γ₁)) / 2

theorem linearPosRoot_def (γ₁ c : ℝ) :
    linearPosRoot γ₁ c = (-c + Real.sqrt (c ^ 2 + 4 * γ₁)) / 2 := rfl

@[simp, grind =]
theorem linearPosRoot_apply (γ₁ c : ℝ) :
    linearPosRoot γ₁ c = (-c + Real.sqrt (c ^ 2 + 4 * γ₁)) / 2 := rfl

theorem linearDecayRate_at_zero (γ₁ : ℝ) : linearDecayRate γ₁ 0 = Real.sqrt γ₁ := by
  rw [linearDecayRate_apply]
  have h4 : (0 : ℝ) ^ 2 + 4 * γ₁ = 2 ^ 2 * γ₁ := by ring
  rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  ring

theorem linearPosRoot_at_zero (γ₁ : ℝ) : linearPosRoot γ₁ 0 = Real.sqrt γ₁ := by
  rw [linearPosRoot_apply]
  have h4 : (0 : ℝ) ^ 2 + 4 * γ₁ = 2 ^ 2 * γ₁ := by ring
  rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  ring

theorem linearDecayRate_pos (γ₁ : ℝ) {c : ℝ} (hc : 0 < c) : 0 < linearDecayRate γ₁ c := by
  rw [linearDecayRate_apply]
  linarith [Real.sqrt_nonneg (c ^ 2 + 4 * γ₁)]

theorem linearDecayRate_pos_of_gamma1_pos {γ₁ : ℝ} (hγ₁ : 0 < γ₁) (c : ℝ) :
    0 < linearDecayRate γ₁ c := by
  rw [linearDecayRate_apply]
  have hlt : |c| < Real.sqrt (c ^ 2 + 4 * γ₁) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith)
  linarith [neg_le_abs c]

theorem linearPosRoot_nonneg {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) (c : ℝ) : 0 ≤ linearPosRoot γ₁ c := by
  rw [linearPosRoot_apply]
  have hle : c ≤ Real.sqrt (c ^ 2 + 4 * γ₁) := by
    refine le_trans (le_abs_self c) ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

theorem linearPosRoot_pos {γ₁ : ℝ} (hγ₁ : 0 < γ₁) (c : ℝ) : 0 < linearPosRoot γ₁ c := by
  rw [linearPosRoot_apply]
  have hlt : |c| < Real.sqrt (c ^ 2 + 4 * γ₁) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith)
  linarith [le_abs_self c]

theorem neg_linearDecayRate_lt_linearPosRoot {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁)
    (hne : 0 < γ₁ ∨ c ≠ 0) : -linearDecayRate γ₁ c < linearPosRoot γ₁ c := by
  rw [linearDecayRate_apply, linearPosRoot_apply]
  have hdisc : 0 < c ^ 2 + 4 * γ₁ := by
    rcases hne with hpos | hc
    · linarith [sq_nonneg c]
    · linarith [sq_pos_iff.mpr hc]
  linarith [Real.sqrt_pos.mpr hdisc]

theorem neg_linearDecayRate_ne_linearPosRoot {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁)
    (hne : 0 < γ₁ ∨ c ≠ 0) : -linearDecayRate γ₁ c ≠ linearPosRoot γ₁ c :=
  (neg_linearDecayRate_lt_linearPosRoot hγ₁ hne).ne

theorem neg_linearDecayRate_add_linearPosRoot (γ₁ c : ℝ) :
    -linearDecayRate γ₁ c + linearPosRoot γ₁ c = -c := by
  rw [linearDecayRate_apply, linearPosRoot_apply]; ring

theorem linearDecayRate_sub_linearPosRoot (γ₁ c : ℝ) :
    linearDecayRate γ₁ c - linearPosRoot γ₁ c = c := by
  rw [linearDecayRate_apply, linearPosRoot_apply]; ring

theorem linearDecayRate_mul_linearPosRoot {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) :
    linearDecayRate γ₁ c * linearPosRoot γ₁ c = γ₁ := by
  rw [linearDecayRate_apply, linearPosRoot_apply]
  have hsq : Real.sqrt (c ^ 2 + 4 * γ₁) ^ 2 = c ^ 2 + 4 * γ₁ :=
    Real.sq_sqrt (by nlinarith [sq_nonneg c])
  linear_combination hsq / 4

theorem neg_linearDecayRate_mul_linearPosRoot {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) :
    (-linearDecayRate γ₁ c) * linearPosRoot γ₁ c = -γ₁ := by
  rw [neg_mul, linearDecayRate_mul_linearPosRoot hγ₁]

theorem neg_linearDecayRate_isRoot {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) :
    (-linearDecayRate γ₁ c) ^ 2 + c * (-linearDecayRate γ₁ c) - γ₁ = 0 := by
  linear_combination (-linearDecayRate γ₁ c) * neg_linearDecayRate_add_linearPosRoot γ₁ c -
    neg_linearDecayRate_mul_linearPosRoot (c := c) hγ₁

theorem linearDecayRate_sq_sub {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) :
    linearDecayRate γ₁ c ^ 2 - c * linearDecayRate γ₁ c - γ₁ = 0 := by
  linarith [neg_linearDecayRate_isRoot (c := c) hγ₁]

theorem linearPosRoot_isRoot {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) :
    linearPosRoot γ₁ c ^ 2 + c * linearPosRoot γ₁ c - γ₁ = 0 := by
  linear_combination linearPosRoot γ₁ c * neg_linearDecayRate_add_linearPosRoot γ₁ c -
    neg_linearDecayRate_mul_linearPosRoot (c := c) hγ₁

/-- Real factorization of the characteristic polynomial `X^2 + C c * X - C γ₁`. -/
theorem charPoly_eq_mul {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) :
    (X ^ 2 + C c * X - C γ₁ : ℝ[X]) =
      (X - C (-linearDecayRate γ₁ c)) * (X - C (linearPosRoot γ₁ c)) := by
  calc
    (X ^ 2 + C c * X - C γ₁ : ℝ[X])
      = X ^ 2 - C (-c) * X + C (-γ₁) := by rw [map_neg, map_neg]; ring
    _ = X ^ 2 - C (-linearDecayRate γ₁ c + linearPosRoot γ₁ c) * X +
          C ((-linearDecayRate γ₁ c) * linearPosRoot γ₁ c) := by
        rw [neg_linearDecayRate_add_linearPosRoot, neg_linearDecayRate_mul_linearPosRoot hγ₁]
    _ = X ^ 2 - (C (-linearDecayRate γ₁ c) + C (linearPosRoot γ₁ c)) * X +
          C (-linearDecayRate γ₁ c) * C (linearPosRoot γ₁ c) := by
        rw [map_add, map_mul]
    _ = (X - C (-linearDecayRate γ₁ c)) * (X - C (linearPosRoot γ₁ c)) := by ring

/-- The characteristic polynomial `X^2 + C c * X - C γ₁` is monic whenever `0 ≤ γ₁`. -/
theorem charPoly_monic {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) (c : ℝ) :
    (X ^ 2 + C c * X - C γ₁ : ℝ[X]).Monic := by
  rw [charPoly_eq_mul hγ₁]
  exact (monic_X_sub_C _).mul (monic_X_sub_C _)

/-- Complexified linear factorization of `X^2 + C c * X - C γ₁` over `ℂ`. -/
theorem charPoly_map_ofReal {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) :
    let P : ℝ[X] := X ^ 2 + C c * X - C γ₁
    let s : Fin 2 → ℂ := ![((-linearDecayRate γ₁ c : ℝ) : ℂ), ((linearPosRoot γ₁ c : ℝ) : ℂ)]
    P.map (algebraMap ℝ ℂ) = C (P.leadingCoeff : ℂ) * ∏ i : Fin 2, (X - C (s i)) := by
  intro P s
  have hmon : P.Monic := charPoly_monic hγ₁ c
  rw [hmon.leadingCoeff, Complex.ofReal_one, map_one, one_mul, Fin.prod_univ_two]
  dsimp only [P, s]
  rw [charPoly_eq_mul hγ₁, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub,
    map_X, map_C, map_C]
  simp [Complex.coe_algebraMap]

/-- Action of `ODE.realPolyDiffOp` for `X^2 + C c * X - C γ₁` on any real function `y`. -/
theorem realPolyDiffOp_charPoly (γ₁ c : ℝ) (y : ℝ → ℝ) (z : ℝ) :
    ODE.realPolyDiffOp (X ^ 2 + C c * X - C γ₁) y z =
      deriv (deriv y) z + c * deriv y z - γ₁ * y z := by
  have hX : ∀ f : ℝ → ℝ, ODE.realPolyDiffOp X f z = deriv f z := fun f ↦ by
    have h := ODE.realPolyDiffOp_X_sub_C 0 f z
    rw [map_zero, sub_zero, zero_mul, sub_zero] at h
    exact h
  have hC : ODE.realPolyDiffOp (C γ₁) y z = γ₁ * y z := by
    have heq : (C γ₁ : ℝ[X]) = X - (X - C γ₁) := by ring
    rw [heq, ODE.realPolyDiffOp_sub_left, hX y, ODE.realPolyDiffOp_X_sub_C]
    ring
  have hX2 : ODE.realPolyDiffOp (X ^ 2) y z = deriv (deriv y) z := by
    rw [pow_two, ODE.realPolyDiffOp_mul_X, hX (deriv y)]
  rw [ODE.realPolyDiffOp_sub_left, ODE.realPolyDiffOp_add_left, hX2,
    ODE.realPolyDiffOp_C_mul, hX y, hC]

/-- Exact product identity relating `c * linearDecayRate γ₁ c - 1` to `c^2 * (1 + γ₁) - 1`. -/
theorem c_mul_linearDecayRate_sub_one_mul {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) :
    (c * linearDecayRate γ₁ c - 1) * (1 + c * linearPosRoot γ₁ c) = c ^ 2 * (1 + γ₁) - 1 := by
  linear_combination c * linearDecayRate_sub_linearPosRoot γ₁ c +
    c ^ 2 * linearDecayRate_mul_linearPosRoot (c := c) hγ₁

theorem dispMinSpeed_gamma2_zero_pos {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) : 0 < dispMinSpeed γ₁ 0 := by
  rw [dispMinSpeed_gamma2_zero hγ₁]
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))

theorem dispMinSpeed_gamma2_zero_sq {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) :
    dispMinSpeed γ₁ 0 ^ 2 = 1 / (1 + γ₁) := by
  rw [dispMinSpeed_gamma2_zero hγ₁, one_div, inv_pow, Real.sq_sqrt (by linarith), one_div]

theorem c_mul_linearDecayRate_sub_one_mul_dispMinSpeed {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) :
    (c * linearDecayRate γ₁ c - 1) * (1 + c * linearPosRoot γ₁ c) =
      (1 + γ₁) * (c - dispMinSpeed γ₁ 0) * (c + dispMinSpeed γ₁ 0) := by
  rw [c_mul_linearDecayRate_sub_one_mul hγ₁]
  have h1 : 1 + γ₁ ≠ 0 := by linarith
  have hsq := dispMinSpeed_gamma2_zero_sq hγ₁
  calc
    c ^ 2 * (1 + γ₁) - 1 = (1 + γ₁) * (c ^ 2 - 1 / (1 + γ₁)) := by field_simp [h1]
    _ = (1 + γ₁) * (c ^ 2 - dispMinSpeed γ₁ 0 ^ 2) := by rw [← hsq]
    _ = (1 + γ₁) * (c - dispMinSpeed γ₁ 0) * (c + dispMinSpeed γ₁ 0) := by ring

private lemma one_add_c_mul_posRoot_pos {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) (hc : 0 < c) :
    0 < 1 + c * linearPosRoot γ₁ c := by
  nlinarith [linearPosRoot_nonneg hγ₁ c]

/-- `0 < c * λ(c) - 1` if and only if `dispMinSpeed γ₁ 0 < c` (for `γ₁ ≥ 0`, `c > 0`). -/
theorem c_mul_linearDecayRate_sub_one_pos_iff {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) (hc : 0 < c) :
    0 < c * linearDecayRate γ₁ c - 1 ↔ dispMinSpeed γ₁ 0 < c := by
  have hfac := c_mul_linearDecayRate_sub_one_mul_dispMinSpeed (c := c) hγ₁
  have hden := one_add_c_mul_posRoot_pos hγ₁ hc
  have hsum : 0 < c + dispMinSpeed γ₁ 0 := add_pos hc (dispMinSpeed_gamma2_zero_pos hγ₁)
  have hcoef : 0 < (1 + γ₁) * (c + dispMinSpeed γ₁ 0) := mul_pos (by linarith) hsum
  constructor
  · intro hpos
    have hprod : 0 < (1 + γ₁) * (c + dispMinSpeed γ₁ 0) * (c - dispMinSpeed γ₁ 0) := by
      have hm := mul_pos hpos hden
      linarith
    linarith [pos_of_mul_pos_right hprod hcoef.le]
  · intro hgt
    have hrhs : 0 < (1 + γ₁) * (c - dispMinSpeed γ₁ 0) * (c + dispMinSpeed γ₁ 0) :=
      mul_pos (mul_pos (by linarith) (sub_pos.mpr hgt)) hsum
    rw [← hfac] at hrhs
    exact pos_of_mul_pos_left hrhs hden.le

/-- `c * λ(c) - 1 = 0` if and only if `c = dispMinSpeed γ₁ 0` (for `γ₁ ≥ 0`, `c > 0`). -/
theorem c_mul_linearDecayRate_sub_one_eq_zero_iff {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) (hc : 0 < c) :
    c * linearDecayRate γ₁ c - 1 = 0 ↔ c = dispMinSpeed γ₁ 0 := by
  have hfac := c_mul_linearDecayRate_sub_one_mul_dispMinSpeed (c := c) hγ₁
  have hden : 1 + c * linearPosRoot γ₁ c ≠ 0 := (one_add_c_mul_posRoot_pos hγ₁ hc).ne'
  have hsum : c + dispMinSpeed γ₁ 0 ≠ 0 := (add_pos hc (dispMinSpeed_gamma2_zero_pos hγ₁)).ne'
  have hγ : 1 + γ₁ ≠ 0 := by linarith
  constructor
  · intro h0
    have hrhs : (1 + γ₁) * (c - dispMinSpeed γ₁ 0) * (c + dispMinSpeed γ₁ 0) = 0 := by
      rw [← hfac, h0, zero_mul]
    have h2 := ((mul_eq_zero.mp ((mul_eq_zero.mp hrhs).resolve_right hsum)).resolve_left hγ)
    linarith
  · intro hEq
    have hrhs : (1 + γ₁) * (c - dispMinSpeed γ₁ 0) * (c + dispMinSpeed γ₁ 0) = 0 := by
      rw [hEq, sub_self, mul_zero, zero_mul]
    rw [← hfac] at hrhs
    exact (mul_eq_zero.mp hrhs).resolve_right hden

/-- `c * λ(c) - 1 < 0` if and only if `c < dispMinSpeed γ₁ 0` (for `γ₁ ≥ 0`, `c > 0`). -/
theorem c_mul_linearDecayRate_sub_one_neg_iff {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) (hc : 0 < c) :
    c * linearDecayRate γ₁ c - 1 < 0 ↔ c < dispMinSpeed γ₁ 0 := by
  rw [← not_le, ← not_le]
  refine not_congr ⟨fun hge ↦ ?_, fun hge ↦ ?_⟩
  · rcases lt_or_eq_of_le hge with hlt | heq
    · exact ((c_mul_linearDecayRate_sub_one_pos_iff hγ₁ hc).mp hlt).le
    · exact ((c_mul_linearDecayRate_sub_one_eq_zero_iff hγ₁ hc).mp heq.symm).ge
  · rcases lt_or_eq_of_le hge with hlt | heq
    · exact ((c_mul_linearDecayRate_sub_one_pos_iff hγ₁ hc).mpr hlt).le
    · exact ((c_mul_linearDecayRate_sub_one_eq_zero_iff hγ₁ hc).mpr heq.symm).ge

theorem c_mul_linearDecayRate_sub_one_ne_zero_iff {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) (hc : 0 < c) :
    c * linearDecayRate γ₁ c - 1 ≠ 0 ↔ c ≠ dispMinSpeed γ₁ 0 :=
  not_congr (c_mul_linearDecayRate_sub_one_eq_zero_iff hγ₁ hc)

theorem inv_lt_linearDecayRate_iff {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) (hc : 0 < c) :
    1 / c < linearDecayRate γ₁ c ↔ dispMinSpeed γ₁ 0 < c := by
  have hiff : 1 / c < linearDecayRate γ₁ c ↔ 0 < c * linearDecayRate γ₁ c - 1 := by
    rw [one_div, inv_lt_iff_one_lt_mul₀ hc, mul_comm, sub_pos]
  exact hiff.trans (c_mul_linearDecayRate_sub_one_pos_iff hγ₁ hc)

theorem linearDecayRate_eq_inv_iff {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) (hc : 0 < c) :
    linearDecayRate γ₁ c = 1 / c ↔ c = dispMinSpeed γ₁ 0 := by
  have hiff : linearDecayRate γ₁ c = 1 / c ↔ c * linearDecayRate γ₁ c - 1 = 0 := by
    rw [eq_div_iff hc.ne', mul_comm, sub_eq_zero]
  exact hiff.trans (c_mul_linearDecayRate_sub_one_eq_zero_iff hγ₁ hc)

theorem linearDecayRate_lt_inv_iff {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) (hc : 0 < c) :
    linearDecayRate γ₁ c < 1 / c ↔ c < dispMinSpeed γ₁ 0 := by
  have hiff : linearDecayRate γ₁ c < 1 / c ↔ c * linearDecayRate γ₁ c - 1 < 0 := by
    rw [lt_div_iff₀ hc, mul_comm, sub_neg]
  exact hiff.trans (c_mul_linearDecayRate_sub_one_neg_iff hγ₁ hc)

theorem c_mul_linearDecayRate_sub_one_neg_of_nonpos {γ₁ c : ℝ} (hγ₁ : 0 < γ₁) (hc : c ≤ 0) :
    c * linearDecayRate γ₁ c - 1 < 0 := by
  have hmul := mul_nonpos_of_nonpos_of_nonneg hc (linearDecayRate_pos_of_gamma1_pos hγ₁ c).le
  linarith

end DecayRate

/-! ### Exact classification of decaying solutions to the linear system -/

section LinearClassification

private lemma contDiff_rexp (n : WithTop ℕ∞) (r : ℝ) :
    ContDiff ℝ n (fun z : ℝ ↦ Real.exp (r * z)) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

private lemma contDiff_mul_rexp (n : WithTop ℕ∞) (A r : ℝ) :
    ContDiff ℝ n (fun z : ℝ ↦ A * Real.exp (r * z)) :=
  contDiff_const.mul (contDiff_rexp n r)

private lemma hasDerivAt_rexp (r z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (r * x)) (r * Real.exp (r * z)) z := by
  have hlin : HasDerivAt (fun x : ℝ ↦ r * x) r z := by
    simpa using (hasDerivAt_id z).const_mul r
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (r * x)) (Real.exp (r * z) * r) z :=
    (Real.hasDerivAt_exp (r * z)).comp z hlin
  convert hexp using 1
  ring

private lemma hasDerivAt_mul_rexp (A r z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ A * Real.exp (r * x)) (A * r * Real.exp (r * z)) z := by
  convert (hasDerivAt_rexp r z).const_mul A using 1
  ring

private lemma tendsto_exp_neg_mul_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun z : ℝ ↦ Real.exp (-α * z)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hα)).mpr tendsto_id)

private lemma tendsto_mul_exp_neg_mul_atTop {A α : ℝ} (hα : 0 < α) :
    Tendsto (fun z : ℝ ↦ A * Real.exp (-α * z)) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := A)).mul (tendsto_exp_neg_mul_atTop hα)

private lemma tendsto_id_mul_exp_neg_mul_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun z : ℝ ↦ z * Real.exp (-α * z)) atTop (𝓝 0) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 α hα
  exact ht.congr (fun z ↦ by simp [Real.rpow_one])

private lemma ofReal_cexp_real_mul (r z : ℝ) :
    Complex.exp ((r : ℂ) * (z : ℂ)) = (Real.exp (r * z) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]

private lemma re_complex_mul_cexp_real (c : ℂ) (r z : ℝ) :
    (c * Complex.exp ((r : ℂ) * (z : ℂ))).re = c.re * Real.exp (r * z) := by
  rw [ofReal_cexp_real_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- General `C²` solution classification of `U₁'' + c U₁' - γ₁ U₁ = 0` on `ℝ`. -/
theorem contDiff_two_secondOrder_charPoly_iff {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁)
    (hne : 0 < γ₁ ∨ c ≠ 0) (U₁ : ℝ → ℝ) :
    (ContDiff ℝ 2 U₁ ∧ ∀ z : ℝ, deriv (deriv U₁) z + c * deriv U₁ z - γ₁ * U₁ z = 0) ↔
      ∃ A D : ℝ, ∀ z : ℝ,
        U₁ z = A * Real.exp (-linearDecayRate γ₁ c * z) +
          D * Real.exp (linearPosRoot γ₁ c * z) := by
  let P : ℝ[X] := X ^ 2 + C c * X - C γ₁
  let s : Fin 2 → ℂ := ![((-linearDecayRate γ₁ c : ℝ) : ℂ), ((linearPosRoot γ₁ c : ℝ) : ℂ)]
  have hs : Function.Injective s := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · have hre : -linearDecayRate γ₁ c = linearPosRoot γ₁ c := congr_arg Complex.re hij
      exact False.elim (neg_linearDecayRate_ne_linearPosRoot hγ₁ hne hre)
    · have hre : linearPosRoot γ₁ c = -linearDecayRate γ₁ c := congr_arg Complex.re hij
      exact False.elim (neg_linearDecayRate_ne_linearPosRoot hγ₁ hne hre.symm)
    · rfl
  have hP₀ : P.leadingCoeff ≠ 0 := by
    rw [(charPoly_monic hγ₁ c).leadingCoeff]
    exact one_ne_zero
  have hP_fac : P.map (algebraMap ℝ ℂ) =
      C (P.leadingCoeff : ℂ) * ∏ i : Fin 2, (X - C (s i)) := charPoly_map_ofReal hγ₁
  have hode_iff :
      (ContDiff ℝ 2 U₁ ∧ ∀ z : ℝ, deriv (deriv U₁) z + c * deriv U₁ z - γ₁ * U₁ z = 0) ↔
        (ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) U₁ ∧ ∀ z : ℝ, ODE.realPolyDiffOp P U₁ z = 0) := by
    refine and_congr Iff.rfl (forall_congr' fun z ↦ ?_)
    rw [realPolyDiffOp_charPoly]
  rw [hode_iff, ODE.contDiff_and_realPolyDiffOp_eq_zero_iff hs hP₀ hP_fac U₁]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(w 0).re, (w 1).re, fun z ↦ ?_⟩
    have hre := congr_arg Complex.re (hw z)
    rw [Fin.sum_univ_two] at hre
    dsimp only [s] at hre
    simp only [Complex.ofReal_re, Complex.add_re, Matrix.cons_val_zero, Matrix.cons_val_one,
      re_complex_mul_cexp_real] at hre
    exact hre
  · rintro ⟨A, D, hAD⟩
    refine ⟨![(A : ℂ), (D : ℂ)], fun z ↦ ?_⟩
    rw [hAD z, Fin.sum_univ_two]
    dsimp only [s]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_exp]

/-- Classification of `C²` solutions of `U₁'' + c U₁' - γ₁ U₁ = 0` decaying to `0` at `+∞`. -/
theorem decaying_secondOrder_charPoly_iff {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁)
    (hpos : 0 < γ₁ ∨ 0 < c) (U₁ : ℝ → ℝ) :
    (ContDiff ℝ 2 U₁ ∧ (∀ z : ℝ, deriv (deriv U₁) z + c * deriv U₁ z - γ₁ * U₁ z = 0) ∧
        Tendsto U₁ atTop (𝓝 0)) ↔
      ∃ A : ℝ, ∀ z : ℝ, U₁ z = A * Real.exp (-linearDecayRate γ₁ c * z) := by
  have hne : 0 < γ₁ ∨ c ≠ 0 := hpos.imp id ne_of_gt
  have hlam : 0 < linearDecayRate γ₁ c := by
    rcases hpos with h1 | hc
    · exact linearDecayRate_pos_of_gamma1_pos h1 c
    · exact linearDecayRate_pos γ₁ hc
  have hrp : 0 ≤ linearPosRoot γ₁ c := linearPosRoot_nonneg hγ₁ c
  constructor
  · rintro ⟨hcd, hode, ht⟩
    obtain ⟨A, D, hAD⟩ := (contDiff_two_secondOrder_charPoly_iff hγ₁ hne U₁).mp ⟨hcd, hode⟩
    have hD_lim : Tendsto (fun z ↦ D * Real.exp (linearPosRoot γ₁ c * z)) atTop (𝓝 0) := by
      have hsub := ht.sub (tendsto_mul_exp_neg_mul_atTop (A := A) hlam)
      rw [sub_self] at hsub
      exact hsub.congr (fun z ↦ by linarith [hAD z])
    have hD0 : D = 0 := by
      by_contra hDne
      have hD_pos : 0 < |D| := abs_pos.mpr hDne
      have hD_abs : Tendsto (fun z ↦ |D * Real.exp (linearPosRoot γ₁ c * z)|) atTop (𝓝 0) := by
        simpa using hD_lim.abs
      obtain ⟨z₀, hz₀⟩ := ((hD_abs.eventually (gt_mem_nhds hD_pos)).and
        (eventually_ge_atTop (0 : ℝ))).exists
      have h1 : 1 ≤ Real.exp (linearPosRoot γ₁ c * z₀) := Real.one_le_exp (mul_nonneg hrp hz₀.2)
      have hle : |D| ≤ |D * Real.exp (linearPosRoot γ₁ c * z₀)| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact le_mul_of_one_le_right hD_pos.le h1
      linarith [hz₀.1]
    exact ⟨A, fun z ↦ by rw [hAD z, hD0, zero_mul, add_zero]⟩
  · rintro ⟨A, hA⟩
    have hsol := (contDiff_two_secondOrder_charPoly_iff hγ₁ hne U₁).mpr ⟨A, 0, fun z ↦ by
      rw [hA z, zero_mul, add_zero]⟩
    exact ⟨hsol.1, hsol.2, (tendsto_mul_exp_neg_mul_atTop hlam).congr (fun z ↦ (hA z).symm)⟩

/-- Classification of `C¹` solutions to the first-order homogeneous equation `c w' + w = 0`
for `c ≠ 0` using `ODE.deriv_sub_mul_eq_zero_iff`. -/
theorem contDiff_one_firstOrder_hom_iff {c : ℝ} (hc : c ≠ 0) (w : ℝ → ℝ) :
    (ContDiff ℝ 1 w ∧ ∀ z : ℝ, c * deriv w z + w z = 0) ↔
      ∃ B : ℝ, ∀ z : ℝ, w z = B * Real.exp (-z / c) := by
  constructor
  · rintro ⟨hcd, hode⟩
    have hw_diff : Differentiable ℝ w := hcd.differentiable one_ne_zero
    let wℂ : ℝ → ℂ := fun z ↦ (w z : ℂ)
    have hwℂ_hasDeriv : ∀ z : ℝ, HasDerivAt wℂ (Complex.ofRealCLM (deriv w z)) z := fun z ↦
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z (hw_diff z).hasDerivAt
    have hwℂ_diff : Differentiable ℝ wℂ := fun z ↦ (hwℂ_hasDeriv z).differentiableAt
    have hwℂ_ode : ∀ z : ℝ, deriv wℂ z - ((-1 / c : ℝ) : ℂ) * wℂ z = 0 := fun z ↦ by
      rw [(hwℂ_hasDeriv z).deriv, Complex.ofRealCLM_apply]
      have hreal : deriv w z - (-1 / c) * w z = 0 := by
        have hz := hode z
        field_simp [hc]
        linarith
      change Complex.ofReal (deriv w z) - ((-1 / c : ℝ) : ℂ) * Complex.ofReal (w z) = 0
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, hreal, Complex.ofReal_zero]
    obtain ⟨Bℂ, hB⟩ :=
      (ODE.deriv_sub_mul_eq_zero_iff ((-1 / c : ℝ) : ℂ) wℂ).mp ⟨hwℂ_diff, hwℂ_ode⟩
    refine ⟨Bℂ.re, fun z ↦ ?_⟩
    have hre := congr_arg Complex.re (hB z)
    dsimp only [wℂ] at hre
    rw [Complex.ofReal_re, re_complex_mul_cexp_real] at hre
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, neg_div] using hre
  · rintro ⟨B, hB⟩
    have hw_eq : w = fun z ↦ B * Real.exp ((-1 / c) * z) := by
      ext z; rw [hB z]; ring_nf
    rw [hw_eq]
    refine ⟨contDiff_mul_rexp 1 B (-1 / c), fun z ↦ ?_⟩
    rw [(hasDerivAt_mul_rexp B (-1 / c) z).deriv]
    field_simp [hc]
    ring

private lemma isLinearTW_gamma2_zero_snd_general_iff {γ₁ c A : ℝ} (hc : c ≠ 0)
    (hres : c * linearDecayRate γ₁ c - 1 ≠ 0) {U₁ U₂ : ℝ → ℝ}
    (hU₁ : ∀ z : ℝ, U₁ z = A * Real.exp (-linearDecayRate γ₁ c * z)) :
    (ContDiff ℝ 1 U₂ ∧ ∀ z : ℝ, c * deriv U₂ z + γ₁ * U₁ z + U₂ z = 0) ↔
      ∃ B : ℝ, ∀ z : ℝ, U₂ z =
        (γ₁ / (c * linearDecayRate γ₁ c - 1)) * A * Real.exp (-linearDecayRate γ₁ c * z) +
          B * Real.exp (-z / c) := by
  let lam := linearDecayRate γ₁ c
  let k : ℝ := (γ₁ / (c * lam - 1)) * A
  let U₂p : ℝ → ℝ := fun z ↦ k * Real.exp (-lam * z)
  have hU₂p_cd : ContDiff ℝ 1 U₂p := contDiff_mul_rexp 1 k (-lam)
  have hfac : -(c * lam - 1) * (γ₁ / (c * lam - 1)) + γ₁ = 0 := by
    rw [neg_mul, mul_div_cancel₀ _ hres]
    ring
  have hp_ode : ∀ z : ℝ, c * deriv U₂p z + γ₁ * U₁ z + U₂p z = 0 := fun z ↦ by
    rw [show deriv U₂p z = k * (-lam) * Real.exp (-lam * z) from
      (hasDerivAt_mul_rexp k (-lam) z).deriv, hU₁ z]
    dsimp only [U₂p, k]
    calc
      c * (γ₁ / (c * lam - 1) * A * (-lam) * Real.exp (-lam * z)) +
          γ₁ * (A * Real.exp (-lam * z)) +
          γ₁ / (c * lam - 1) * A * Real.exp (-lam * z)
        = (-(c * lam - 1) * (γ₁ / (c * lam - 1)) + γ₁) * (A * Real.exp (-lam * z)) := by ring
      _ = 0 := by rw [hfac, zero_mul]
  constructor
  · rintro ⟨hcd₂, heq₂⟩
    let w : ℝ → ℝ := fun z ↦ U₂ z - U₂p z
    have hw_ode : ∀ z : ℝ, c * deriv w z + w z = 0 := fun z ↦ by
      have hdw : deriv w z = deriv U₂ z - deriv U₂p z :=
        deriv_fun_sub (hcd₂.differentiable one_ne_zero z) (hU₂p_cd.differentiable one_ne_zero z)
      dsimp only [w]
      rw [hdw]
      linarith [heq₂ z, hp_ode z]
    obtain ⟨B, hB⟩ := (contDiff_one_firstOrder_hom_iff hc w).mp ⟨hcd₂.sub hU₂p_cd, hw_ode⟩
    refine ⟨B, fun z ↦ ?_⟩
    have hz := hB z
    dsimp only [w, U₂p, k, lam] at hz
    linarith
  · rintro ⟨B, hU₂⟩
    let w : ℝ → ℝ := fun z ↦ B * Real.exp (-z / c)
    have hw_sol := (contDiff_one_firstOrder_hom_iff hc w).mpr ⟨B, fun _ ↦ rfl⟩
    have hU₂_eq : U₂ = fun z ↦ U₂p z + w z := funext hU₂
    refine ⟨hU₂_eq ▸ hU₂p_cd.add hw_sol.1, fun z ↦ ?_⟩
    have hdw : deriv U₂ z = deriv U₂p z + deriv w z := by
      rw [hU₂_eq]
      exact deriv_fun_add (hU₂p_cd.differentiable one_ne_zero z)
        (hw_sol.1.differentiable one_ne_zero z)
    rw [hdw, hU₂ z]
    linarith [hp_ode z, hw_sol.2 z]

/-- Full exact classification of decaying solutions of `IsLinearTW γ₁ 0 c` in the non-resonant
regime (`γ₁ ≥ 0`, `c > 0`, `c ≠ dispMinSpeed γ₁ 0`). -/
theorem isLinearTW_gamma2_zero_decaying_iff_of_ne {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) (hc : 0 < c)
    (hne : c ≠ dispMinSpeed γ₁ 0) (U₁ U₂ : ℝ → ℝ) :
    (IsLinearTW γ₁ 0 c U₁ U₂ ∧ Tendsto U₁ atTop (𝓝 0) ∧ Tendsto U₂ atTop (𝓝 0)) ↔
      ∃ A B : ℝ,
        (∀ z : ℝ, U₁ z = A * Real.exp (-linearDecayRate γ₁ c * z)) ∧
        (∀ z : ℝ, U₂ z = (γ₁ / (c * linearDecayRate γ₁ c - 1)) * A *
          Real.exp (-linearDecayRate γ₁ c * z) + B * Real.exp (-z / c)) := by
  have hres := (c_mul_linearDecayRate_sub_one_ne_zero_iff hγ₁ hc).mpr hne
  have hlam := linearDecayRate_pos γ₁ hc
  rw [isLinearTW_iff]
  constructor
  · rintro ⟨⟨hcd₁, hcd₂, heq₁, heq₂⟩, ht₁, _⟩
    obtain ⟨A, hU₁⟩ := (decaying_secondOrder_charPoly_iff hγ₁ (Or.inr hc) U₁).mp
      ⟨hcd₁, fun z ↦ by linarith [heq₁ z], ht₁⟩
    obtain ⟨B, hU₂⟩ := (isLinearTW_gamma2_zero_snd_general_iff hc.ne' hres hU₁).mp
      ⟨hcd₂, fun z ↦ by linarith [heq₂ z]⟩
    exact ⟨A, B, hU₁, hU₂⟩
  · rintro ⟨A, B, hU₁, hU₂⟩
    have h1 := (decaying_secondOrder_charPoly_iff hγ₁ (Or.inr hc) U₁).mpr ⟨A, hU₁⟩
    have h2 := (isLinearTW_gamma2_zero_snd_general_iff hc.ne' hres hU₁).mpr ⟨B, hU₂⟩
    have ht_a : Tendsto (fun z ↦ (γ₁ / (c * linearDecayRate γ₁ c - 1)) * A *
        Real.exp (-linearDecayRate γ₁ c * z)) atTop (𝓝 0) :=
      tendsto_mul_exp_neg_mul_atTop hlam
    have ht_b : Tendsto (fun z ↦ B * Real.exp (-z / c)) atTop (𝓝 0) :=
      (tendsto_mul_exp_neg_mul_atTop (A := B) (one_div_pos.mpr hc)).congr
        (fun z ↦ by simp [div_eq_mul_inv, mul_comm])
    have ht₂ : Tendsto U₂ atTop (𝓝 0) := by
      simpa using (ht_a.add ht_b).congr (fun z ↦ (hU₂ z).symm)
    exact ⟨⟨h1.1, h2.1, fun z ↦ by linarith [h1.2.1 z], fun z ↦ by linarith [h2.2 z]⟩,
      h1.2.2, ht₂⟩

/-- Characterization of when the homogeneous `B e^{-z/c}` mode vanishes in the non-resonant
regime: `U₂` equals the pure single-mode `(γ₁ / (c λ(c) - 1)) U₁` everywhere if and only if
their values match at `0`. -/
theorem isLinearTW_gamma2_zero_pure_mode_iff {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁) (hc : 0 < c)
    (hne : c ≠ dispMinSpeed γ₁ 0) {U₁ U₂ : ℝ → ℝ} (h : IsLinearTW γ₁ 0 c U₁ U₂)
    (ht₁ : Tendsto U₁ atTop (𝓝 0)) (ht₂ : Tendsto U₂ atTop (𝓝 0)) :
    (∀ z : ℝ, U₂ z = (γ₁ / (c * linearDecayRate γ₁ c - 1)) * U₁ z) ↔
      U₂ 0 = (γ₁ / (c * linearDecayRate γ₁ c - 1)) * U₁ 0 := by
  obtain ⟨A, B, hU₁, hU₂⟩ :=
    (isLinearTW_gamma2_zero_decaying_iff_of_ne hγ₁ hc hne U₁ U₂).mp ⟨h, ht₁, ht₂⟩
  refine ⟨fun hz ↦ hz 0, fun hz0 z ↦ ?_⟩
  have h0 := hU₂ 0
  have h1 := hU₁ 0
  simp only [mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at h0 h1
  rw [h1] at hz0
  have hB0 : B = 0 := by linarith
  rw [hU₂ z, hU₁ z, hB0, zero_mul, add_zero]
  ring

/-- Full exact classification of decaying solutions of `IsLinearTW γ₁ 0 c` at the resonant
critical speed `c = dispMinSpeed γ₁ 0`. -/
theorem isLinearTW_gamma2_zero_decaying_iff_at_minSpeed {γ₁ c : ℝ} (hγ₁ : 0 ≤ γ₁)
    (hc : c = dispMinSpeed γ₁ 0) (U₁ U₂ : ℝ → ℝ) :
    (IsLinearTW γ₁ 0 c U₁ U₂ ∧ Tendsto U₁ atTop (𝓝 0) ∧ Tendsto U₂ atTop (𝓝 0)) ↔
      ∃ A B : ℝ,
        (∀ z : ℝ, U₁ z = A * Real.exp (-z / c)) ∧
        (∀ z : ℝ, U₂ z = (B - (γ₁ / c) * A * z) * Real.exp (-z / c)) := by
  have hc_pos : 0 < c := hc ▸ dispMinSpeed_gamma2_zero_pos hγ₁
  have hlam : linearDecayRate γ₁ c = 1 / c := (linearDecayRate_eq_inv_iff hγ₁ hc_pos).mpr hc
  have hneg_lam : ∀ z, -linearDecayRate γ₁ c * z = -z / c := fun z ↦ by rw [hlam]; ring
  rw [isLinearTW_iff]
  constructor
  · rintro ⟨⟨hcd₁, hcd₂, heq₁, heq₂⟩, ht₁, _⟩
    obtain ⟨A, hU₁⟩ := (decaying_secondOrder_charPoly_iff hγ₁ (Or.inr hc_pos) U₁).mp
      ⟨hcd₁, fun z ↦ by linarith [heq₁ z], ht₁⟩
    have hU₁' : ∀ z, U₁ z = A * Real.exp (-z / c) := fun z ↦ by rw [hU₁ z, hneg_lam z]
    let k : ℝ := -(γ₁ / c) * A
    let U₂p : ℝ → ℝ := fun z ↦ k * z * Real.exp ((-1 / c) * z)
    have hU₂p_cd : ContDiff ℝ 1 U₂p :=
      (contDiff_const.mul contDiff_id).mul (contDiff_rexp 1 (-1 / c))
    have hU₂p_hasDeriv : ∀ z,
        HasDerivAt U₂p (k * (1 + (-1 / c) * z) * Real.exp ((-1 / c) * z)) z := fun z ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ k * x) k z := by
        simpa using (hasDerivAt_id z).const_mul k
      convert hlin.mul (hasDerivAt_rexp (-1 / c) z) using 1
      ring
    have hp_ode : ∀ z, c * deriv U₂p z + γ₁ * U₁ z + U₂p z = 0 := fun z ↦ by
      rw [(hU₂p_hasDeriv z).deriv, hU₁' z, show -z / c = (-1 / c) * z from by ring]
      have hfac : c * (-(γ₁ / c) * A * (1 + (-1 / c) * z)) + γ₁ * A + -(γ₁ / c) * A * z = 0 := by
        field_simp [hc_pos.ne']
        ring
      dsimp only [U₂p, k]
      calc
        c * (-(γ₁ / c) * A * (1 + (-1 / c) * z) * Real.exp ((-1 / c) * z)) +
            γ₁ * (A * Real.exp ((-1 / c) * z)) +
            -(γ₁ / c) * A * z * Real.exp ((-1 / c) * z)
          = (c * (-(γ₁ / c) * A * (1 + (-1 / c) * z)) + γ₁ * A + -(γ₁ / c) * A * z) *
              Real.exp ((-1 / c) * z) := by ring
        _ = 0 := by rw [hfac, zero_mul]
    let w : ℝ → ℝ := fun z ↦ U₂ z - U₂p z
    have hw_ode : ∀ z, c * deriv w z + w z = 0 := fun z ↦ by
      have hdw : deriv w z = deriv U₂ z - deriv U₂p z :=
        deriv_fun_sub (hcd₂.differentiable one_ne_zero z) (hU₂p_cd.differentiable one_ne_zero z)
      dsimp only [w]
      rw [hdw]
      linarith [heq₂ z, hp_ode z]
    obtain ⟨B, hB⟩ := (contDiff_one_firstOrder_hom_iff hc_pos.ne' w).mp ⟨hcd₂.sub hU₂p_cd, hw_ode⟩
    refine ⟨A, B, hU₁', fun z ↦ ?_⟩
    have hz := hB z
    dsimp only [w, U₂p, k] at hz
    rw [show -z / c = (-1 / c) * z from by ring] at hz ⊢
    linarith
  · rintro ⟨A, B, hU₁, hU₂⟩
    have h1 := (decaying_secondOrder_charPoly_iff hγ₁ (Or.inr hc_pos) U₁).mpr
      ⟨A, fun z ↦ by rw [hU₁ z, hneg_lam z]⟩
    have hU₂_eq : U₂ = fun z ↦ (B - (γ₁ / c) * A * z) * Real.exp ((-1 / c) * z) := by
      ext z; rw [hU₂ z]; ring_nf
    have hcd₂ : ContDiff ℝ 1 U₂ := by
      rw [hU₂_eq]
      exact (contDiff_const.sub (contDiff_const.mul contDiff_id)).mul (contDiff_rexp 1 (-1 / c))
    have hU₂_hasDeriv : ∀ z, HasDerivAt U₂
        ((-(γ₁ / c) * A + (B - (γ₁ / c) * A * z) * (-1 / c)) * Real.exp ((-1 / c) * z)) z := by
      intro z
      rw [hU₂_eq]
      have hlin : HasDerivAt (fun x : ℝ ↦ B - (γ₁ / c) * A * x) (-(γ₁ / c) * A) z := by
        simpa using ((hasDerivAt_id z).const_mul ((γ₁ / c) * A)).const_sub B
      convert hlin.mul (hasDerivAt_rexp (-1 / c) z) using 1
      ring
    have heq₂ : ∀ z, c * deriv U₂ z + γ₁ * U₁ z + (1 - 0) * U₂ z = 0 := fun z ↦ by
      rw [(hU₂_hasDeriv z).deriv, hU₁ z, hU₂ z, show -z / c = (-1 / c) * z from by ring]
      have hfac : c * (-(γ₁ / c) * A + (B - (γ₁ / c) * A * z) * (-1 / c)) +
          γ₁ * A + (1 - 0) * (B - (γ₁ / c) * A * z) = 0 := by
        field_simp [hc_pos.ne']
        ring
      calc
        c * ((-(γ₁ / c) * A + (B - (γ₁ / c) * A * z) * (-1 / c)) * Real.exp ((-1 / c) * z)) +
            γ₁ * (A * Real.exp ((-1 / c) * z)) +
            (1 - 0) * ((B - (γ₁ / c) * A * z) * Real.exp ((-1 / c) * z))
          = (c * (-(γ₁ / c) * A + (B - (γ₁ / c) * A * z) * (-1 / c)) +
              γ₁ * A + (1 - 0) * (B - (γ₁ / c) * A * z)) * Real.exp ((-1 / c) * z) := by ring
        _ = 0 := by rw [hfac, zero_mul]
    have ht₂ : Tendsto U₂ atTop (𝓝 0) := by
      have ht_a := tendsto_mul_exp_neg_mul_atTop (A := B) (one_div_pos.mpr hc_pos)
      have ht_b : Tendsto (fun z ↦ ((γ₁ / c) * A) * (z * Real.exp (-(1 / c) * z)))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (γ₁ / c) * A)).mul
          (tendsto_id_mul_exp_neg_mul_atTop (one_div_pos.mpr hc_pos))
      have hsub := ht_a.sub ht_b
      rw [sub_self] at hsub
      exact hsub.congr (fun z ↦ by
        rw [hU₂ z, show -(1 / c) * z = -z / c from by ring]; ring)
    exact ⟨⟨h1.1, hcd₂, fun z ↦ by linarith [h1.2.1 z], heq₂⟩, h1.2.2, ht₂⟩

/-- Full exact classification of decaying solutions of `IsLinearTW γ₁ 0 c` when `γ₁ > 0` and
`c < 0`: the growing homogeneous mode `e^{-z/c}` is forced to vanish (`B = 0`). -/
theorem isLinearTW_gamma2_zero_decaying_iff_of_neg {γ₁ c : ℝ} (hγ₁ : 0 < γ₁) (hc : c < 0)
    (U₁ U₂ : ℝ → ℝ) :
    (IsLinearTW γ₁ 0 c U₁ U₂ ∧ Tendsto U₁ atTop (𝓝 0) ∧ Tendsto U₂ atTop (𝓝 0)) ↔
      ∃ A : ℝ,
        (∀ z : ℝ, U₁ z = A * Real.exp (-linearDecayRate γ₁ c * z)) ∧
        (∀ z : ℝ, U₂ z = (γ₁ / (c * linearDecayRate γ₁ c - 1)) * A *
          Real.exp (-linearDecayRate γ₁ c * z)) := by
  have hres := c_mul_linearDecayRate_sub_one_neg_of_nonpos hγ₁ hc.le
  have hlam := linearDecayRate_pos_of_gamma1_pos hγ₁ c
  rw [isLinearTW_iff]
  constructor
  · rintro ⟨⟨hcd₁, hcd₂, heq₁, heq₂⟩, ht₁, ht₂⟩
    obtain ⟨A, hU₁⟩ := (decaying_secondOrder_charPoly_iff hγ₁.le (c := c) (Or.inl hγ₁) U₁).mp
      ⟨hcd₁, fun z ↦ by linarith [heq₁ z], ht₁⟩
    obtain ⟨B, hU₂⟩ := (isLinearTW_gamma2_zero_snd_general_iff hc.ne hres.ne hU₁).mp
      ⟨hcd₂, fun z ↦ by linarith [heq₂ z]⟩
    have hp_lim : Tendsto (fun z ↦ (γ₁ / (c * linearDecayRate γ₁ c - 1)) * A *
        Real.exp (-linearDecayRate γ₁ c * z)) atTop (𝓝 0) :=
      tendsto_mul_exp_neg_mul_atTop hlam
    have hB_lim : Tendsto (fun z ↦ B * Real.exp (-z / c)) atTop (𝓝 0) := by
      have hsub := ht₂.sub hp_lim
      rw [sub_self] at hsub
      exact hsub.congr (fun z ↦ by linarith [hU₂ z])
    have hB0 : B = 0 := by
      by_contra hBne
      have hB_pos : 0 < |B| := abs_pos.mpr hBne
      have hB_abs : Tendsto (fun z ↦ |B * Real.exp (-z / c)|) atTop (𝓝 0) := by
        simpa using hB_lim.abs
      obtain ⟨z₀, hz₀⟩ := ((hB_abs.eventually (gt_mem_nhds hB_pos)).and
        (eventually_ge_atTop (0 : ℝ))).exists
      have h1 : 1 ≤ Real.exp (-z₀ / c) :=
        Real.one_le_exp (div_nonneg_of_nonpos (neg_nonpos.mpr hz₀.2) hc.le)
      have hle : |B| ≤ |B * Real.exp (-z₀ / c)| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact le_mul_of_one_le_right hB_pos.le h1
      linarith [hz₀.1]
    exact ⟨A, hU₁, fun z ↦ by rw [hU₂ z, hB0, zero_mul, add_zero]⟩
  · rintro ⟨A, hU₁, hU₂⟩
    have h1 := (decaying_secondOrder_charPoly_iff hγ₁.le (Or.inl hγ₁) U₁).mpr ⟨A, hU₁⟩
    have h2 := (isLinearTW_gamma2_zero_snd_general_iff (U₂ := U₂) hc.ne hres.ne hU₁).mpr
      ⟨0, fun z ↦ by rw [hU₂ z, zero_mul, add_zero]⟩
    have ht₂ := (tendsto_mul_exp_neg_mul_atTop
      (A := (γ₁ / (c * linearDecayRate γ₁ c - 1)) * A) hlam).congr (fun z ↦ (hU₂ z).symm)
    exact ⟨⟨h1.1, h2.1, fun z ↦ by linarith [h1.2.1 z], fun z ↦ by linarith [h2.2 z]⟩,
      h1.2.2, ht₂⟩

/-- Full exact classification of decaying solutions of `IsLinearTW γ₁ 0 0` when `γ₁ > 0`
at zero wave speed `c = 0`. -/
theorem isLinearTW_gamma2_zero_decaying_iff_zero_speed {γ₁ : ℝ} (hγ₁ : 0 < γ₁)
    (U₁ U₂ : ℝ → ℝ) :
    (IsLinearTW γ₁ 0 0 U₁ U₂ ∧ Tendsto U₁ atTop (𝓝 0) ∧ Tendsto U₂ atTop (𝓝 0)) ↔
      ∃ A : ℝ,
        (∀ z : ℝ, U₁ z = A * Real.exp (-Real.sqrt γ₁ * z)) ∧
        (∀ z : ℝ, U₂ z = -(γ₁ * A) * Real.exp (-Real.sqrt γ₁ * z)) := by
  have hlam : linearDecayRate γ₁ 0 = Real.sqrt γ₁ := linearDecayRate_at_zero γ₁
  have hsqrt : 0 < Real.sqrt γ₁ := Real.sqrt_pos.mpr hγ₁
  rw [isLinearTW_iff]
  constructor
  · rintro ⟨⟨hcd₁, _, heq₁, heq₂⟩, ht₁, _⟩
    obtain ⟨A, hU₁⟩ := (decaying_secondOrder_charPoly_iff hγ₁.le (c := 0) (Or.inl hγ₁) U₁).mp
      ⟨hcd₁, fun z ↦ by linarith [heq₁ z], ht₁⟩
    have hU₁' : ∀ z, U₁ z = A * Real.exp (-Real.sqrt γ₁ * z) := fun z ↦ by
      have hz := hU₁ z
      rwa [hlam] at hz
    refine ⟨A, hU₁', fun z ↦ ?_⟩
    have hz₂ := heq₂ z
    simp only [zero_mul, zero_add, sub_zero, one_mul] at hz₂
    rw [hU₁' z] at hz₂
    linarith
  · rintro ⟨A, hU₁, hU₂⟩
    have hU₁' : ∀ z, U₁ z = A * Real.exp (-linearDecayRate γ₁ 0 * z) := fun z ↦ by
      rw [hlam, hU₁ z]
    have h1 := (decaying_secondOrder_charPoly_iff hγ₁.le (c := 0) (Or.inl hγ₁) U₁).mpr ⟨A, hU₁'⟩
    have hU₂_eq : U₂ = fun z ↦ -(γ₁ * A) * Real.exp (-Real.sqrt γ₁ * z) := funext hU₂
    have hcd₂ : ContDiff ℝ 1 U₂ := hU₂_eq ▸ contDiff_mul_rexp 1 (-(γ₁ * A)) (-Real.sqrt γ₁)
    have heq₂ : ∀ z, 0 * deriv U₂ z + γ₁ * U₁ z + (1 - 0) * U₂ z = 0 := fun z ↦ by
      rw [hU₁ z, hU₂ z]; ring
    have ht₂ := (tendsto_mul_exp_neg_mul_atTop (A := -(γ₁ * A)) hsqrt).congr
      (fun z ↦ (hU₂ z).symm)
    exact ⟨⟨h1.1, hcd₂, fun z ↦ by linarith [h1.2.1 z], heq₂⟩, h1.2.2, ht₂⟩

end LinearClassification

/-! ### Unattainability, subcritical obstruction, and witnesses -/

section UnattainabilityAndWitnesses

/-- Linear unattainability and subcritical obstruction across all `c ∈ ℝ`: if `γ₁ > 0` and
`(U₁, U₂)` is a nonnegative decaying solution of `IsLinearTW γ₁ 0 c` with `U₁` strictly positive
somewhere, then necessarily `dispMinSpeed γ₁ 0 < c`. -/
theorem dispMinSpeed_lt_of_isLinearTW_gamma2_zero_nonneg_real {γ₁ c : ℝ} (hγ₁ : 0 < γ₁)
    {U₁ U₂ : ℝ → ℝ} (h : IsLinearTW γ₁ 0 c U₁ U₂) (ht₁ : Tendsto U₁ atTop (𝓝 0))
    (ht₂ : Tendsto U₂ atTop (𝓝 0)) (hnn : ∀ z : ℝ, 0 ≤ U₁ z ∧ 0 ≤ U₂ z)
    (hpos : ∃ z₀ : ℝ, 0 < U₁ z₀) : dispMinSpeed γ₁ 0 < c := by
  obtain ⟨z₀, hz₀⟩ := hpos
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · obtain ⟨A, hU₁, hU₂⟩ :=
      (isLinearTW_gamma2_zero_decaying_iff_of_neg hγ₁ hc_neg U₁ U₂).mp ⟨h, ht₁, ht₂⟩
    have hA_pos : 0 < A := by nlinarith [hU₁ z₀, Real.exp_pos (-linearDecayRate γ₁ c * z₀)]
    have hfac_neg : γ₁ / (c * linearDecayRate γ₁ c - 1) < 0 :=
      div_neg_of_pos_of_neg hγ₁ (c_mul_linearDecayRate_sub_one_neg_of_nonpos hγ₁ hc_neg.le)
    have hlt0 : U₂ z₀ < 0 := by
      rw [hU₂ z₀]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hfac_neg hA_pos) (Real.exp_pos _)
    linarith [(hnn z₀).2]
  · obtain ⟨A, hU₁, hU₂⟩ :=
      (isLinearTW_gamma2_zero_decaying_iff_zero_speed hγ₁ U₁ U₂).mp ⟨h, ht₁, ht₂⟩
    have hA_pos : 0 < A := by nlinarith [hU₁ z₀, Real.exp_pos (-Real.sqrt γ₁ * z₀)]
    have hlt0 : U₂ z₀ < 0 := by
      rw [hU₂ z₀]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hγ₁ hA_pos)) (Real.exp_pos _)
    linarith [(hnn z₀).2]
  · by_contra hle
    rw [not_lt] at hle
    rcases eq_or_lt_of_le hle with hc_eq | hc_lt
    · obtain ⟨A, B, hU₁, hU₂⟩ :=
        (isLinearTW_gamma2_zero_decaying_iff_at_minSpeed hγ₁.le hc_eq U₁ U₂).mp ⟨h, ht₁, ht₂⟩
      have hA_pos : 0 < A := by nlinarith [hU₁ z₀, Real.exp_pos (-z₀ / c)]
      let z₁ : ℝ := c * B / (γ₁ * A) + 1
      have hneg : B - (γ₁ / c) * A * z₁ < 0 := by
        have heq : (γ₁ / c) * A * z₁ = B + (γ₁ / c) * A := by
          dsimp only [z₁]; field_simp [hc_pos.ne', hγ₁.ne', hA_pos.ne']
        linarith [mul_pos (div_pos hγ₁ hc_pos) hA_pos]
      have hlt0 : U₂ z₁ < 0 := by rw [hU₂ z₁]; exact mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
      linarith [(hnn z₁).2]
    · obtain ⟨A, B, hU₁, hU₂⟩ :=
        (isLinearTW_gamma2_zero_decaying_iff_of_ne hγ₁.le hc_pos hc_lt.ne U₁ U₂).mp
          ⟨h, ht₁, ht₂⟩
      have hA_pos : 0 < A := by nlinarith [hU₁ z₀, Real.exp_pos (-linearDecayRate γ₁ c * z₀)]
      have hres_neg := (c_mul_linearDecayRate_sub_one_neg_iff hγ₁.le hc_pos).mpr hc_lt
      let K : ℝ := (γ₁ / (c * linearDecayRate γ₁ c - 1)) * A
      have hK_neg : K < 0 := mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hγ₁ hres_neg) hA_pos
      have hrate_pos : 0 < 1 / c - linearDecayRate γ₁ c := by
        linarith [(linearDecayRate_lt_inv_iff hγ₁.le hc_pos).mpr hc_lt]
      have htail : Tendsto (fun z ↦ K + B * Real.exp (-(1 / c - linearDecayRate γ₁ c) * z))
          atTop (𝓝 K) := by
        simpa using (tendsto_const_nhds (x := K)).add
          (tendsto_mul_exp_neg_mul_atTop (A := B) hrate_pos)
      obtain ⟨z₁, hz₁⟩ := (htail.eventually (gt_mem_nhds hK_neg)).exists
      have hfac_eq : U₂ z₁ = Real.exp (-linearDecayRate γ₁ c * z₁) *
          (K + B * Real.exp (-(1 / c - linearDecayRate γ₁ c) * z₁)) := by
        have hexp_mul : Real.exp (-linearDecayRate γ₁ c * z₁) *
            Real.exp (-(1 / c - linearDecayRate γ₁ c) * z₁) = Real.exp (-z₁ / c) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hU₂ z₁, ← hexp_mul]
        ring
      have hlt0 : U₂ z₁ < 0 := by
        rw [hfac_eq]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) hz₁
      linarith [(hnn z₁).2]

/-- Nonzero-`U₁` form of linear unattainability: if `γ₁ > 0` and `(U₁, U₂)` is a nonnegative
decaying solution of `IsLinearTW γ₁ 0 c` with `U₁ ≠ 0`, then `dispMinSpeed γ₁ 0 < c`. -/
theorem dispMinSpeed_lt_of_isLinearTW_gamma2_zero_nonneg_of_ne_zero {γ₁ c : ℝ} (hγ₁ : 0 < γ₁)
    {U₁ U₂ : ℝ → ℝ} (h : IsLinearTW γ₁ 0 c U₁ U₂) (ht₁ : Tendsto U₁ atTop (𝓝 0))
    (ht₂ : Tendsto U₂ atTop (𝓝 0)) (hnn : ∀ z : ℝ, 0 ≤ U₁ z ∧ 0 ≤ U₂ z) (hne : U₁ ≠ 0) :
    dispMinSpeed γ₁ 0 < c := by
  have hpos : ∃ z₀, 0 < U₁ z₀ := by
    by_contra hno
    push Not at hno
    exact hne (funext fun z ↦ le_antisymm (hno z) (hnn z).1)
  exact dispMinSpeed_lt_of_isLinearTW_gamma2_zero_nonneg_real hγ₁ h ht₁ ht₂ hnn hpos

/-- Unattainability of the critical speed `c = dispMinSpeed γ₁ 0` by any nonnegative decaying
solution with `U₁` somewhere positive when `γ₁ > 0`. -/
theorem not_exists_nonneg_decaying_isLinearTW_gamma2_zero_at_minSpeed {γ₁ : ℝ} (hγ₁ : 0 < γ₁) :
    ¬ ∃ U₁ U₂ : ℝ → ℝ,
      IsLinearTW γ₁ 0 (dispMinSpeed γ₁ 0) U₁ U₂ ∧
        Tendsto U₁ atTop (𝓝 0) ∧ Tendsto U₂ atTop (𝓝 0) ∧
        (∀ z : ℝ, 0 ≤ U₁ z ∧ 0 ≤ U₂ z) ∧ ∃ z₀ : ℝ, 0 < U₁ z₀ := by
  rintro ⟨U₁, U₂, h, ht₁, ht₂, hnn, hpos⟩
  have hlt := dispMinSpeed_lt_of_isLinearTW_gamma2_zero_nonneg_real hγ₁ h ht₁ ht₂ hnn hpos
  exact (lt_irrefl _ hlt).elim

/-- Impossibility of subcritical or critical speeds `c ≤ dispMinSpeed γ₁ 0` for nonnegative
decaying solutions with `U₁` somewhere positive when `γ₁ > 0`. -/
theorem not_exists_nonneg_decaying_isLinearTW_gamma2_zero_of_le_minSpeed {γ₁ c : ℝ}
    (hγ₁ : 0 < γ₁) (hc : c ≤ dispMinSpeed γ₁ 0) :
    ¬ ∃ U₁ U₂ : ℝ → ℝ,
      IsLinearTW γ₁ 0 c U₁ U₂ ∧
        Tendsto U₁ atTop (𝓝 0) ∧ Tendsto U₂ atTop (𝓝 0) ∧
        (∀ z : ℝ, 0 ≤ U₁ z ∧ 0 ≤ U₂ z) ∧ ∃ z₀ : ℝ, 0 < U₁ z₀ := by
  rintro ⟨U₁, U₂, h, ht₁, ht₂, hnn, hpos⟩
  linarith [dispMinSpeed_lt_of_isLinearTW_gamma2_zero_nonneg_real hγ₁ h ht₁ ht₂ hnn hpos]

/-- Exact characterization of nonnegative decaying solutions for `0 < c ≤ dispMinSpeed γ₁ 0` when
`γ₁ > 0`: necessarily `U₁ = 0` and `U₂(z) = B e^{-z/c}` with `B ≥ 0`. -/
theorem eq_zero_of_isLinearTW_gamma2_zero_nonneg_of_le_minSpeed {γ₁ c : ℝ} (hγ₁ : 0 < γ₁)
    (hc_pos : 0 < c) (hc_le : c ≤ dispMinSpeed γ₁ 0) {U₁ U₂ : ℝ → ℝ}
    (h : IsLinearTW γ₁ 0 c U₁ U₂) (ht₁ : Tendsto U₁ atTop (𝓝 0))
    (ht₂ : Tendsto U₂ atTop (𝓝 0)) (hnn : ∀ z : ℝ, 0 ≤ U₁ z ∧ 0 ≤ U₂ z) :
    U₁ = 0 ∧ ∃ B ≥ 0, ∀ z : ℝ, U₂ z = B * Real.exp (-z / c) := by
  have hU₁0 : U₁ = 0 := by
    by_contra hne
    linarith [dispMinSpeed_lt_of_isLinearTW_gamma2_zero_nonneg_of_ne_zero hγ₁ h ht₁ ht₂ hnn hne]
  refine ⟨hU₁0, ?_⟩
  rcases eq_or_lt_of_le hc_le with hc_eq | hc_lt
  · obtain ⟨A, B, hU₁, hU₂⟩ :=
      (isLinearTW_gamma2_zero_decaying_iff_at_minSpeed hγ₁.le hc_eq U₁ U₂).mp ⟨h, ht₁, ht₂⟩
    have hA0 : A = 0 := by
      have h1 := hU₁ 0
      simp only [hU₁0, Pi.zero_apply, neg_zero, zero_div, Real.exp_zero, mul_one] at h1
      exact h1.symm
    have hB0 : 0 ≤ B := by
      have h0 := hU₂ 0
      simp only [hA0, mul_zero, sub_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at h0
      linarith [(hnn 0).2]
    exact ⟨B, hB0, fun z ↦ by rw [hU₂ z, hA0]; simp⟩
  · obtain ⟨A, B, hU₁, hU₂⟩ :=
      (isLinearTW_gamma2_zero_decaying_iff_of_ne hγ₁.le hc_pos hc_lt.ne U₁ U₂).mp ⟨h, ht₁, ht₂⟩
    have hA0 : A = 0 := by
      have h1 := hU₁ 0
      simp only [hU₁0, Pi.zero_apply, mul_zero, Real.exp_zero, mul_one] at h1
      exact h1.symm
    have hB0 : 0 ≤ B := by
      have h0 := hU₂ 0
      simp only [hA0, mul_zero, Real.exp_zero, zero_add, neg_zero, zero_div, mul_one] at h0
      linarith [(hnn 0).2]
    exact ⟨B, hB0, fun z ↦ by rw [hU₂ z, hA0]; simp⟩

/-- Boundary family (`A = 0` caveat): for any `γ₁`, any `c > 0`, and any `B ≥ 0`, the pair
`(0, B e^{-z/c})` is a nonnegative decaying solution of `IsLinearTW γ₁ 0 c`. -/
theorem isLinearTW_gamma2_zero_fst_zero (γ₁ : ℝ) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    IsLinearTW γ₁ 0 c (fun _ ↦ 0) (fun z ↦ B * Real.exp (-z / c)) ∧
      Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun z ↦ B * Real.exp (-z / c)) atTop (𝓝 0) ∧
      ∀ z : ℝ, (0 : ℝ) ≤ 0 ∧ 0 ≤ B * Real.exp (-z / c) := by
  have hU₂_eq : (fun z : ℝ ↦ B * Real.exp (-z / c)) = fun z ↦ B * Real.exp ((-1 / c) * z) := by
    ext z; ring_nf
  have hcd₂ : ContDiff ℝ 1 (fun z : ℝ ↦ B * Real.exp (-z / c)) :=
    hU₂_eq ▸ contDiff_mul_rexp 1 B (-1 / c)
  have hTW : IsLinearTW γ₁ 0 c (fun _ ↦ 0) (fun z ↦ B * Real.exp (-z / c)) := by
    rw [isLinearTW_iff]
    refine ⟨contDiff_const, hcd₂, fun z ↦ by simp, fun z ↦ ?_⟩
    rw [hU₂_eq, (hasDerivAt_mul_rexp B (-1 / c) z).deriv]
    field_simp [hc.ne']
    ring
  have ht₂ : Tendsto (fun z ↦ B * Real.exp (-z / c)) atTop (𝓝 0) :=
    (tendsto_mul_exp_neg_mul_atTop (A := B) (one_div_pos.mpr hc)).congr
      (fun z ↦ by simp [div_eq_mul_inv, mul_comm])
  exact ⟨hTW, tendsto_const_nhds, ht₂, fun z ↦ ⟨le_rfl, mul_nonneg hB (Real.exp_pos _).le⟩⟩

/-- Positive supercritical witness: when `γ₁ > 0` and `c > dispMinSpeed γ₁ 0`, the single-mode
profile `(A e^{-λ(c) z}, (γ₁ / (c λ(c) - 1)) A e^{-λ(c) z})` with `A > 0` solves
`IsLinearTW γ₁ 0 c`, decays to `(0, 0)`, and is strictly positive everywhere. -/
theorem isLinearTW_gamma2_zero_pos_witness {γ₁ c A : ℝ} (hγ₁ : 0 < γ₁)
    (hc_gt : dispMinSpeed γ₁ 0 < c) (hA : 0 < A) :
    let U₁ : ℝ → ℝ := fun z ↦ A * Real.exp (-linearDecayRate γ₁ c * z)
    let U₂ : ℝ → ℝ := fun z ↦
      (γ₁ / (c * linearDecayRate γ₁ c - 1)) * A * Real.exp (-linearDecayRate γ₁ c * z)
    IsLinearTW γ₁ 0 c U₁ U₂ ∧ Tendsto U₁ atTop (𝓝 0) ∧ Tendsto U₂ atTop (𝓝 0) ∧
      ∀ z : ℝ, 0 < U₁ z ∧ 0 < U₂ z := by
  intro U₁ U₂
  have hc_pos : 0 < c := lt_trans (dispMinSpeed_gamma2_zero_pos hγ₁.le) hc_gt
  have hres_pos := (c_mul_linearDecayRate_sub_one_pos_iff hγ₁.le hc_pos).mpr hc_gt
  have hsol := (isLinearTW_gamma2_zero_decaying_iff_of_ne hγ₁.le hc_pos hc_gt.ne' U₁ U₂).mpr
    ⟨A, 0, fun _ ↦ rfl, fun z ↦ by dsimp only [U₂]; ring⟩
  refine ⟨hsol.1, hsol.2.1, hsol.2.2, fun z ↦ ?_⟩
  have hexp : 0 < Real.exp (-linearDecayRate γ₁ c * z) := Real.exp_pos _
  exact ⟨mul_pos hA hexp, mul_pos (mul_pos (div_pos hγ₁ hres_pos) hA) hexp⟩

/-- Sharpness of `0 < γ₁`: when `γ₁ = 0`, subcritical speeds `c < dispMinSpeed 0 0 = 1` admit
everywhere strictly positive decaying solutions of `IsLinearTW 0 0 c` (witnessed at `c = 1/2`). -/
theorem sharpness_gamma1_zero_subcritical :
    let c : ℝ := 1 / 2
    let U₁ : ℝ → ℝ := fun z ↦ Real.exp (-c * z)
    let U₂ : ℝ → ℝ := fun z ↦ Real.exp (-z / c)
    c < dispMinSpeed 0 0 ∧ IsLinearTW 0 0 c U₁ U₂ ∧
      Tendsto U₁ atTop (𝓝 0) ∧ Tendsto U₂ atTop (𝓝 0) ∧
      ∀ z : ℝ, 0 < U₁ z ∧ 0 < U₂ z := by
  intro c U₁ U₂
  have hc_pos : 0 < c := by norm_num [c]
  have hmin : dispMinSpeed 0 0 = 1 := by simp [dispMinSpeed_gamma2_zero]
  have hlt : c < dispMinSpeed 0 0 := by rw [hmin]; norm_num [c]
  have hlam : linearDecayRate 0 c = c := by
    rw [linearDecayRate_apply, mul_zero, add_zero, Real.sqrt_sq hc_pos.le]; ring
  have hsol := (isLinearTW_gamma2_zero_decaying_iff_of_ne le_rfl hc_pos hlt.ne U₁ U₂).mpr
    ⟨1, 1, fun z ↦ by dsimp only [U₁]; rw [hlam, one_mul], fun z ↦ by simp [U₂]⟩
  exact ⟨hlt, hsol.1, hsol.2.1, hsol.2.2, fun z ↦ ⟨Real.exp_pos _, Real.exp_pos _⟩⟩

/-- When both `γ₁ > 0` and `γ₂ > 0`, both diagonal entries of
`dispMatrix γ₁ γ₂ (dispSpeed γ₁ γ₂ σ) σ` are strictly negative for every `σ > 0`. -/
theorem dispMatrix_diag_neg_of_pos {γ₁ γ₂ σ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hσ : 0 < σ) :
    let c := dispSpeed γ₁ γ₂ σ; -c * σ + σ ^ 2 - γ₁ < 0 ∧ -c * σ + 1 - γ₂ < 0 := by
  intro c
  have haux : σ * dispAuxF γ₁ γ₂ σ = σ ^ 2 + (1 - γ₁ - γ₂) := by
    rw [dispAuxF_def]; field_simp [hσ.ne']
  have hdisc_mul : σ ^ 2 * dispDisc γ₁ γ₂ σ = (σ ^ 2 - (1 + γ₁ - γ₂)) ^ 2 + 4 * γ₁ * γ₂ := by
    rw [dispDisc_eq γ₁ γ₂ hσ.ne']; field_simp [hσ.ne']
  have hsqrt_mul : σ * Real.sqrt (dispDisc γ₁ γ₂ σ) =
      Real.sqrt ((σ ^ 2 - (1 + γ₁ - γ₂)) ^ 2 + 4 * γ₁ * γ₂) := by
    calc
      σ * Real.sqrt (dispDisc γ₁ γ₂ σ)
        = Real.sqrt (σ ^ 2) * Real.sqrt (dispDisc γ₁ γ₂ σ) := by rw [Real.sqrt_sq hσ.le]
      _ = Real.sqrt (σ ^ 2 * dispDisc γ₁ γ₂ σ) := (Real.sqrt_mul (sq_nonneg σ) _).symm
      _ = Real.sqrt ((σ ^ 2 - (1 + γ₁ - γ₂)) ^ 2 + 4 * γ₁ * γ₂) := by rw [hdisc_mul]
  have hlt_abs : |σ ^ 2 - (1 + γ₁ - γ₂)| < σ * Real.sqrt (dispDisc γ₁ γ₂ σ) := by
    rw [hsqrt_mul, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [mul_pos hγ₁ hγ₂])
  have h2c : 2 * c * σ = σ ^ 2 + (1 - γ₁ - γ₂) + σ * Real.sqrt (dispDisc γ₁ γ₂ σ) := by
    dsimp only [c]; rw [dispSpeed_def]; linarith [haux]
  have hle1 := le_abs_self (σ ^ 2 - (1 + γ₁ - γ₂))
  have hle2 := neg_le_abs (σ ^ 2 - (1 + γ₁ - γ₂))
  constructor <;> linarith

/-- Sharp contrast with `γ₂ = 0`: whenever `γ₁ > 0` and `γ₂ > 0`, the critical minimum speed
`dispMinSpeed γ₁ γ₂` is attained by an everywhere strictly positive decaying exponential solution
of `IsLinearTW γ₁ γ₂`. -/
theorem exists_pos_decaying_isLinearTW_minSpeed_of_pos {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁)
    (hγ₂ : 0 < γ₂) :
    ∃ σ_star > 0, ∃ A > 0, ∃ B > 0,
      IsLinearTW γ₁ γ₂ (dispMinSpeed γ₁ γ₂)
        (fun z ↦ A * Real.exp (-σ_star * z)) (fun z ↦ B * Real.exp (-σ_star * z)) ∧
      Tendsto (fun z ↦ A * Real.exp (-σ_star * z)) atTop (𝓝 0) ∧
      Tendsto (fun z ↦ B * Real.exp (-σ_star * z)) atTop (𝓝 0) ∧
      ∀ z : ℝ, 0 < A * Real.exp (-σ_star * z) ∧ 0 < B * Real.exp (-σ_star * z) := by
  obtain ⟨σ_star, hσ_pos, hmin_eq, _⟩ :=
    exists_dispSpeed_minimizer hγ₁.le hγ₂.le (Or.inl hγ₁)
  change 0 < σ_star at hσ_pos
  set c := dispMinSpeed γ₁ γ₂
  have hdiag := dispMatrix_diag_neg_of_pos hγ₁ hγ₂ hσ_pos
  rw [hmin_eq] at hdiag
  let A : ℝ := γ₂
  let B : ℝ := -(-c * σ_star + σ_star ^ 2 - γ₁)
  have hdet : (dispMatrix γ₁ γ₂ c σ_star).det = 0 := by
    rw [← hmin_eq]; exact det_dispMatrix_dispSpeed hγ₁.le hγ₂.le hσ_pos.ne'
  have hmul : (dispMatrix γ₁ γ₂ c σ_star).mulVec ![A, B] = 0 := by
    rw [dispMatrix_mulVec]
    ext i
    fin_cases i
    · change (-c * σ_star + σ_star ^ 2 - γ₁) * A + γ₂ * B = 0
      dsimp only [A, B]; ring
    · rw [det_dispMatrix] at hdet
      change γ₁ * A + (-c * σ_star + 1 - γ₂) * B = 0
      dsimp only [A, B]; linear_combination -hdet
  exact ⟨σ_star, hσ_pos, A, hγ₂, B, neg_pos.mpr hdiag.1,
    (exp_ansatz_isLinearTW_iff γ₁ γ₂ c σ_star A B).mpr hmul,
    tendsto_mul_exp_neg_mul_atTop hσ_pos, tendsto_mul_exp_neg_mul_atTop hσ_pos,
    fun z ↦ ⟨mul_pos hγ₂ (Real.exp_pos _), mul_pos (neg_pos.mpr hdiag.1) (Real.exp_pos _)⟩⟩

end UnattainabilityAndWitnesses

/-! ### Nonlinear leading-front linearization consistency and `c = 0` obstruction -/

section NonlinearConsistency

/-- Exact algebraic residual for the first equation of `IsGoOrGrowTW` relative to the `(0, 0)`
linearization. -/
theorem IsGoOrGrowTW.linearization_residual_one {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ} {U₁ U₂ : ℝ → ℝ}
    (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) (z : ℝ) :
    deriv (deriv U₁) z + c * deriv U₁ z - Γ₁ 0 * U₁ z + Γ₂ 0 * U₂ z =
      U₁ z * (Γ₁ (U₁ z + U₂ z) - Γ₁ 0) - U₂ z * (Γ₂ (U₁ z + U₂ z) - Γ₂ 0) := by
  linarith [h.ode_one z]

/-- Exact algebraic residual for the second equation of `IsGoOrGrowTW` relative to the `(0, 0)`
linearization. -/
theorem IsGoOrGrowTW.linearization_residual_two {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ} {U₁ U₂ : ℝ → ℝ}
    (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) (z : ℝ) :
    c * deriv U₂ z + Γ₁ 0 * U₁ z + (1 - Γ₂ 0) * U₂ z =
      U₂ z * (U₁ z + U₂ z) - U₁ z * (Γ₁ (U₁ z + U₂ z) - Γ₁ 0) +
        U₂ z * (Γ₂ (U₁ z + U₂ z) - Γ₂ 0) := by
  linarith [h.ode_two z]

theorem IsGoOrGrowTW.linearization_residual_one_gamma2_zero {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ}
    {U₁ U₂ : ℝ → ℝ} (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) (hΓ₂ : Γ₂ 0 = 0) (z : ℝ) :
    deriv (deriv U₁) z + c * deriv U₁ z - Γ₁ 0 * U₁ z =
      U₁ z * (Γ₁ (U₁ z + U₂ z) - Γ₁ 0) - U₂ z * Γ₂ (U₁ z + U₂ z) := by
  have hr := h.linearization_residual_one z
  rw [hΓ₂, zero_mul, add_zero, sub_zero] at hr
  exact hr

theorem IsGoOrGrowTW.linearization_residual_two_gamma2_zero {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ}
    {U₁ U₂ : ℝ → ℝ} (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) (hΓ₂ : Γ₂ 0 = 0) (z : ℝ) :
    c * deriv U₂ z + Γ₁ 0 * U₁ z + U₂ z =
      U₂ z * (U₁ z + U₂ z) - U₁ z * (Γ₁ (U₁ z + U₂ z) - Γ₁ 0) +
        U₂ z * Γ₂ (U₁ z + U₂ z) := by
  have hr := h.linearization_residual_two z
  simp only [hΓ₂, sub_zero, one_mul] at hr
  exact hr

private lemma IsGoOrGrowTW.fst_isBigO_total {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ} {U₁ U₂ : ℝ → ℝ}
    (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) : U₁ =O[atTop] (fun z ↦ U₁ z + U₂ z) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ ?_)
  have h1 := h.nonneg_one z
  have h2 := h.nonneg_two z
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1,
    abs_of_nonneg (add_nonneg h1 h2)]
  linarith

private lemma IsGoOrGrowTW.snd_isBigO_total {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ} {U₁ U₂ : ℝ → ℝ}
    (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) : U₂ =O[atTop] (fun z ↦ U₁ z + U₂ z) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ ?_)
  have h1 := h.nonneg_one z
  have h2 := h.nonneg_two z
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2,
    abs_of_nonneg (add_nonneg h1 h2)]
  linarith

private lemma isLittleO_sub_one_of_continuousAt {Γ : ℝ → ℝ} {U : ℝ → ℝ}
    (hΓ : ContinuousAt Γ 0) (hU : Tendsto U atTop (𝓝 0)) :
    (fun z ↦ Γ (U z) - Γ 0) =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [isLittleO_one_iff]
  simpa using (hΓ.tendsto.comp hU).sub (tendsto_const_nhds (x := Γ 0))

private lemma isBigO_sub_total_of_differentiableAt {Γ : ℝ → ℝ} {U : ℝ → ℝ}
    (hΓ : DifferentiableAt ℝ Γ 0) (hU : Tendsto U atTop (𝓝 0)) :
    (fun z ↦ Γ (U z) - Γ 0) =O[atTop] U := by
  obtain ⟨C, hC⟩ := hΓ.hasFDerivAt.isBigO_sub.bound
  refine IsBigO.of_bound C ?_
  filter_upwards [hU.eventually hC] with z hz
  simpa [Real.norm_eq_abs, sub_zero] using hz

/-- Leading-front asymptotic linearization for the first equation of `IsGoOrGrowFront`: when
`Γ₁` and `Γ₂` are continuous at `0`, the nonlinear residual is `o(U₁ + U₂)` as `z → +∞`. -/
theorem IsGoOrGrowFront.linearization_isLittleO_one {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ} {U₁ U₂ : ℝ → ℝ}
    (h : IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂) (hΓ₁ : ContinuousAt Γ₁ 0) (hΓ₂ : ContinuousAt Γ₂ 0) :
    (fun z ↦ deriv (deriv U₁) z + c * deriv U₁ z - Γ₁ 0 * U₁ z + Γ₂ 0 * U₂ z)
      =o[atTop] (fun z ↦ U₁ z + U₂ z) := by
  have ho₁ := isLittleO_sub_one_of_continuousAt hΓ₁ h.tendsto_total_atTop
  have ho₂ := isLittleO_sub_one_of_continuousAt hΓ₂ h.tendsto_total_atTop
  have ht₁ := (h.toIsGoOrGrowTW.fst_isBigO_total.mul_isLittleO ho₁).congr_right (fun _ ↦ mul_one _)
  have ht₂ := (h.toIsGoOrGrowTW.snd_isBigO_total.mul_isLittleO ho₂).congr_right (fun _ ↦ mul_one _)
  exact (ht₁.sub ht₂).congr_left (fun z ↦ (h.toIsGoOrGrowTW.linearization_residual_one z).symm)

/-- Leading-front asymptotic linearization for the second equation of `IsGoOrGrowFront`: when
`Γ₁` and `Γ₂` are continuous at `0`, the nonlinear residual is `o(U₁ + U₂)` as `z → +∞`. -/
theorem IsGoOrGrowFront.linearization_isLittleO_two {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ} {U₁ U₂ : ℝ → ℝ}
    (h : IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂) (hΓ₁ : ContinuousAt Γ₁ 0) (hΓ₂ : ContinuousAt Γ₂ 0) :
    (fun z ↦ c * deriv U₂ z + Γ₁ 0 * U₁ z + (1 - Γ₂ 0) * U₂ z)
      =o[atTop] (fun z ↦ U₁ z + U₂ z) := by
  have ho₁ := isLittleO_sub_one_of_continuousAt hΓ₁ h.tendsto_total_atTop
  have ho₂ := isLittleO_sub_one_of_continuousAt hΓ₂ h.tendsto_total_atTop
  have ho_tot : (fun z ↦ U₁ z + U₂ z) =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    exact h.tendsto_total_atTop
  have ht₀ := (h.toIsGoOrGrowTW.snd_isBigO_total.mul_isLittleO ho_tot).congr_right
    (fun _ ↦ mul_one _)
  have ht₁ := (h.toIsGoOrGrowTW.fst_isBigO_total.mul_isLittleO ho₁).congr_right (fun _ ↦ mul_one _)
  have ht₂ := (h.toIsGoOrGrowTW.snd_isBigO_total.mul_isLittleO ho₂).congr_right (fun _ ↦ mul_one _)
  exact ((ht₀.sub ht₁).add ht₂).congr_left
    (fun z ↦ (h.toIsGoOrGrowTW.linearization_residual_two z).symm)

theorem IsGoOrGrowFront.linearization_isLittleO_one_gamma2_zero {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ}
    {U₁ U₂ : ℝ → ℝ} (h : IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂) (hΓ₁ : ContinuousAt Γ₁ 0)
    (hΓ₂ : ContinuousAt Γ₂ 0) (hΓ₂0 : Γ₂ 0 = 0) :
    (fun z ↦ deriv (deriv U₁) z + c * deriv U₁ z - Γ₁ 0 * U₁ z)
      =o[atTop] (fun z ↦ U₁ z + U₂ z) := by
  simpa [hΓ₂0] using h.linearization_isLittleO_one hΓ₁ hΓ₂

theorem IsGoOrGrowFront.linearization_isLittleO_two_gamma2_zero {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ}
    {U₁ U₂ : ℝ → ℝ} (h : IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂) (hΓ₁ : ContinuousAt Γ₁ 0)
    (hΓ₂ : ContinuousAt Γ₂ 0) (hΓ₂0 : Γ₂ 0 = 0) :
    (fun z ↦ c * deriv U₂ z + Γ₁ 0 * U₁ z + U₂ z) =o[atTop] (fun z ↦ U₁ z + U₂ z) := by
  simpa [hΓ₂0] using h.linearization_isLittleO_two hΓ₁ hΓ₂

/-- Quadratic leading-front linearization bound for the first equation when `Γ₁, Γ₂` are
differentiable at `0` with `Γ₂ 0 = 0`: the residual is `O((U₁ + U₂)^2)` as `z → +∞`. -/
theorem IsGoOrGrowFront.linearization_isBigO_sq_one_gamma2_zero {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ}
    {U₁ U₂ : ℝ → ℝ} (h : IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂) (hΓ₁ : DifferentiableAt ℝ Γ₁ 0)
    (hΓ₂ : DifferentiableAt ℝ Γ₂ 0) (hΓ₂0 : Γ₂ 0 = 0) :
    (fun z ↦ deriv (deriv U₁) z + c * deriv U₁ z - Γ₁ 0 * U₁ z)
      =O[atTop] (fun z ↦ (U₁ z + U₂ z) ^ 2) := by
  have hO₁ := isBigO_sub_total_of_differentiableAt hΓ₁ h.tendsto_total_atTop
  have hO₂ := (isBigO_sub_total_of_differentiableAt hΓ₂ h.tendsto_total_atTop).congr_left
    (fun z ↦ by rw [hΓ₂0, sub_zero])
  have ht₁ := (h.toIsGoOrGrowTW.fst_isBigO_total.mul hO₁).congr_right (fun _ ↦ (sq _).symm)
  have ht₂ := (h.toIsGoOrGrowTW.snd_isBigO_total.mul hO₂).congr_right (fun _ ↦ (sq _).symm)
  exact (ht₁.sub ht₂).congr_left
    (fun z ↦ (h.toIsGoOrGrowTW.linearization_residual_one_gamma2_zero hΓ₂0 z).symm)

/-- Quadratic leading-front linearization bound for the second equation when `Γ₁, Γ₂` are
differentiable at `0` with `Γ₂ 0 = 0`: the residual is `O((U₁ + U₂)^2)` as `z → +∞`. -/
theorem IsGoOrGrowFront.linearization_isBigO_sq_two_gamma2_zero {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ}
    {U₁ U₂ : ℝ → ℝ} (h : IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂) (hΓ₁ : DifferentiableAt ℝ Γ₁ 0)
    (hΓ₂ : DifferentiableAt ℝ Γ₂ 0) (hΓ₂0 : Γ₂ 0 = 0) :
    (fun z ↦ c * deriv U₂ z + Γ₁ 0 * U₁ z + U₂ z) =O[atTop] (fun z ↦ (U₁ z + U₂ z) ^ 2) := by
  have hO₁ := isBigO_sub_total_of_differentiableAt hΓ₁ h.tendsto_total_atTop
  have hO₂ := (isBigO_sub_total_of_differentiableAt hΓ₂ h.tendsto_total_atTop).congr_left
    (fun z ↦ by rw [hΓ₂0, sub_zero])
  have ht₀ := (h.toIsGoOrGrowTW.snd_isBigO_total.mul
    (isBigO_refl (fun z ↦ U₁ z + U₂ z) atTop)).congr_right (fun _ ↦ (sq _).symm)
  have ht₁ := (h.toIsGoOrGrowTW.fst_isBigO_total.mul hO₁).congr_right (fun _ ↦ (sq _).symm)
  have ht₂ := (h.toIsGoOrGrowTW.snd_isBigO_total.mul hO₂).congr_right (fun _ ↦ (sq _).symm)
  exact ((ht₀.sub ht₁).add ht₂).congr_left
    (fun z ↦ (h.toIsGoOrGrowTW.linearization_residual_two_gamma2_zero hΓ₂0 z).symm)

/-- Benchmark quadratic linearization consistency for constant `Γ₁ = γ₁` and linear
`Γ₂(ρ) = β ρ`. -/
theorem linearization_isBigO_sq_const_linear {γ₁ β c : ℝ} {U₁ U₂ : ℝ → ℝ}
    (h : IsGoOrGrowFront (constSwitching γ₁) (linearSwitching β) c U₁ U₂) :
    ((fun z ↦ deriv (deriv U₁) z + c * deriv U₁ z - γ₁ * U₁ z)
      =O[atTop] (fun z ↦ (U₁ z + U₂ z) ^ 2)) ∧
      ((fun z ↦ c * deriv U₂ z + γ₁ * U₁ z + U₂ z)
        =O[atTop] (fun z ↦ (U₁ z + U₂ z) ^ 2)) := by
  have hd₁ := ((contDiff_constSwitching γ₁ (n := 1)).differentiable one_ne_zero) 0
  have hd₂ := ((contDiff_linearSwitching β (n := 1)).differentiable one_ne_zero) 0
  have h0₂ : linearSwitching β 0 = 0 := by simp [linearSwitching_apply]
  exact ⟨by simpa [constSwitching_apply] using
      h.linearization_isBigO_sq_one_gamma2_zero hd₁ hd₂ h0₂,
    by simpa [constSwitching_apply] using
      h.linearization_isBigO_sq_two_gamma2_zero hd₁ hd₂ h0₂⟩

/-- Benchmark quadratic linearization consistency for `Γ₁(ρ) = γ₁ (1 - ρ)` and `Γ₂(ρ) = β ρ`. -/
theorem linearization_isBigO_sq_oneSub_linear {γ₁ β c : ℝ} {U₁ U₂ : ℝ → ℝ}
    (h : IsGoOrGrowFront (oneSubSwitching γ₁) (linearSwitching β) c U₁ U₂) :
    ((fun z ↦ deriv (deriv U₁) z + c * deriv U₁ z - γ₁ * U₁ z)
      =O[atTop] (fun z ↦ (U₁ z + U₂ z) ^ 2)) ∧
      ((fun z ↦ c * deriv U₂ z + γ₁ * U₁ z + U₂ z)
        =O[atTop] (fun z ↦ (U₁ z + U₂ z) ^ 2)) := by
  have hd₁ := ((contDiff_oneSubSwitching γ₁ (n := 1)).differentiable one_ne_zero) 0
  have hd₂ := ((contDiff_linearSwitching β (n := 1)).differentiable one_ne_zero) 0
  have h0₁ : oneSubSwitching γ₁ 0 = γ₁ := by simp [oneSubSwitching_apply]
  have h0₂ : linearSwitching β 0 = 0 := by simp [linearSwitching_apply]
  exact ⟨by simpa [h0₁] using h.linearization_isBigO_sq_one_gamma2_zero hd₁ hd₂ h0₂,
    by simpa [h0₁] using h.linearization_isBigO_sq_two_gamma2_zero hd₁ hd₂ h0₂⟩

/-- Benchmark quadratic linearization consistency for the Hill-type switching pair. -/
theorem linearization_isBigO_sq_hill {γ₁ β k c : ℝ} (hk : k ≠ 0) {U₁ U₂ : ℝ → ℝ}
    (h : IsGoOrGrowFront (hillDecSwitching γ₁ k) (hillIncSwitching β k) c U₁ U₂) :
    ((fun z ↦ deriv (deriv U₁) z + c * deriv U₁ z - γ₁ * U₁ z)
      =O[atTop] (fun z ↦ (U₁ z + U₂ z) ^ 2)) ∧
      ((fun z ↦ c * deriv U₂ z + γ₁ * U₁ z + U₂ z)
        =O[atTop] (fun z ↦ (U₁ z + U₂ z) ^ 2)) := by
  have hd₁ := ((contDiff_hillDecSwitching hk γ₁ (n := 1)).differentiable one_ne_zero) 0
  have hd₂ := ((contDiff_hillIncSwitching hk β (n := 1)).differentiable one_ne_zero) 0
  have h0₁ : hillDecSwitching γ₁ k 0 = γ₁ := by simp [hillDecSwitching_apply]
  have h0₂ : hillIncSwitching β k 0 = 0 := by simp [hillIncSwitching_apply]
  exact ⟨by simpa [h0₁] using h.linearization_isBigO_sq_one_gamma2_zero hd₁ hd₂ h0₂,
    by simpa [h0₁] using h.linearization_isBigO_sq_two_gamma2_zero hd₁ hd₂ h0₂⟩

/-- Nonlinear `c = 0` obstruction when `Γ₁ 0 > 0` and `Γ₂ 0 < 1`: any invading front with speed
`c = 0` must vanish identically for sufficiently large `z`. -/
theorem IsGoOrGrowFront.eventually_zero_of_speed_zero_of_lt_one {Γ₁ Γ₂ : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ}
    (h : IsGoOrGrowFront Γ₁ Γ₂ 0 U₁ U₂) (hΓ₁ : ContinuousAt Γ₁ 0) (hΓ₂ : ContinuousAt Γ₂ 0)
    (hγ₁ : 0 < Γ₁ 0) (hγ₂ : Γ₂ 0 < 1) :
    ∀ᶠ z in atTop, U₁ z = 0 ∧ U₂ z = 0 := by
  have ht_a : Tendsto (fun z ↦ 1 - (U₁ z + U₂ z) - Γ₂ (U₁ z + U₂ z))
      atTop (𝓝 (1 - 0 - Γ₂ 0)) :=
    (tendsto_const_nhds.sub h.tendsto_total_atTop).sub (hΓ₂.tendsto.comp h.tendsto_total_atTop)
  have ht_b : Tendsto (fun z ↦ Γ₁ (U₁ z + U₂ z)) atTop (𝓝 (Γ₁ 0)) :=
    hΓ₁.tendsto.comp h.tendsto_total_atTop
  have hev_a : ∀ᶠ z in atTop, 0 < 1 - (U₁ z + U₂ z) - Γ₂ (U₁ z + U₂ z) :=
    ht_a.eventually (lt_mem_nhds (by linarith))
  have hev_b : ∀ᶠ z in atTop, 0 < Γ₁ (U₁ z + U₂ z) := ht_b.eventually (lt_mem_nhds hγ₁)
  filter_upwards [hev_a, hev_b] with z hza hzb
  have hz₂ := h.toIsGoOrGrowTW.ode_two z
  simp only [zero_mul, zero_add] at hz₂
  have hm₁ : 0 ≤ U₁ z * Γ₁ (U₁ z + U₂ z) := mul_nonneg (h.toIsGoOrGrowTW.nonneg_one z) hzb.le
  have hm₂ : 0 ≤ U₂ z * (1 - (U₁ z + U₂ z) - Γ₂ (U₁ z + U₂ z)) :=
    mul_nonneg (h.toIsGoOrGrowTW.nonneg_two z) hza.le
  have hzero₁ : U₁ z * Γ₁ (U₁ z + U₂ z) = 0 := by linarith
  have hzero₂ : U₂ z * (1 - (U₁ z + U₂ z) - Γ₂ (U₁ z + U₂ z)) = 0 := by linarith
  exact ⟨(mul_eq_zero.mp hzero₁).resolve_right hzb.ne',
    (mul_eq_zero.mp hzero₂).resolve_right hza.ne'⟩

/-- Nonlinear `c = 0` obstruction when `Γ₂ 0 = 0` and `Γ₁ 0 > 0`: any invading front with speed
`c = 0` must satisfy `U₁ z = 0` and `U₂ z = 0` eventually as `z → +∞`. -/
theorem IsGoOrGrowFront.eventually_zero_of_speed_zero {Γ₁ Γ₂ : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ}
    (h : IsGoOrGrowFront Γ₁ Γ₂ 0 U₁ U₂) (hΓ₁ : ContinuousAt Γ₁ 0) (hΓ₂ : ContinuousAt Γ₂ 0)
    (hγ₁ : 0 < Γ₁ 0) (hγ₂ : Γ₂ 0 = 0) :
    ∀ᶠ z in atTop, U₁ z = 0 ∧ U₂ z = 0 :=
  h.eventually_zero_of_speed_zero_of_lt_one hΓ₁ hΓ₂ hγ₁ (by linarith)

end NonlinearConsistency

end Papers.arxiv_2404_11251
