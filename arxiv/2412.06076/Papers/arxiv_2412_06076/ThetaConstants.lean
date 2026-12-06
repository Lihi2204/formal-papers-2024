module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoshi Sogo, "Theory of general theta
   relations, addition formulas, and theta constants identities", arXiv:2412.06076 (v1),
   https://arxiv.org/abs/2412.06076. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06076.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Genus-1 Elliptic Theta Functions, Theta Constants, and Cubic Symmetries

This module formalizes the genus-$1$ elliptic theta functions with arbitrary complex
characteristics, Jacobi half-characteristic theta functions $\vartheta_{\alpha\beta}(z, \tau)$,
theta constants $\genfrac{[}{]}{0pt}{}{\alpha}{\beta}(\tau)$, reflection and cubic symmetries, the
primitive cube root of unity $\omega = \mathbf{e}[1/3]$, and concrete non-vanishing and
non-equality witnesses on the upper half-plane for Kiyoshi Sogo's paper *Theory of general theta
relations, addition formulas, and theta constants identities* (`arXiv:2412.06076v1`).

All definitions and theorems in this module hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_06076.ellipticThetaChar`: genus-$1$ Riemann theta function with complex
  characteristic $(\mu', \mu'')$.
- `Papers.arxiv_2412_06076.jacobiHalfTheta`: Jacobi half-characteristic theta functions
  $\vartheta_{\alpha\beta}(z, \tau)$ for $\alpha, \beta \in \mathbb{Z}/2\mathbb{Z}$, together with
  even/odd parity identities, $\vartheta_{11}(0, \tau) = 0$, and non-vanishing witnesses at
  $\tau = i$.
- `Papers.arxiv_2412_06076.thetaConst`: genus-$1$ theta constants
  $\genfrac{[}{]}{0pt}{}{\alpha}{\beta}(\tau) = \vartheta\binom{\alpha}{\beta}(0, \tau)$ and their
  reflection symmetries under $\alpha \mapsto 1 - \alpha$ and $\beta \mapsto 1 - \beta$.
- `Papers.arxiv_2412_06076.cubeRootOmega`: primitive cube root $\omega = \mathbf{e}[1/3]$ and
  the four cubic theta-constant symmetries at denominator $3$.
- `Papers.arxiv_2412_06076.thetaConst_one_third_pow_three_ne_two_third`: strict non-equality
  $\genfrac{[}{]}{0pt}{}{1/3}{1/3}(6i)^3 \neq \genfrac{[}{]}{0pt}{}{1/3}{2/3}(6i)^3$.

## Source correspondence

- `main.tex` (`arXiv:2412.06076v1`):
  - Section 1 (`eq. (1.3)`): `ellipticThetaChar`, `jacobiHalfTheta`, `jacobiHalfTheta_eq_tsum`,
    parity identities `jacobiHalfTheta_zero_zero_neg`, `jacobiHalfTheta_zero_one_neg`,
    `jacobiHalfTheta_one_zero_neg`, `jacobiHalfTheta_one_one_neg`.
  - Section 3.2 (`eqs. (3.9)–(3.13)` and `line 661`): `thetaConst`, `thetaConst_one_sub_zero`,
    `thetaConst_zero_one_sub`, `thetaConst_one_sub`, `thetaConst_one_sub_exp`, `cubeRootOmega`,
    `thetaConst_one_third_zero_pow_three`, `thetaConst_zero_one_third_pow_three`,
    `thetaConst_one_third_one_third_pow_three`, `thetaConst_two_third_one_third_pow_three`,
    `jacobiHalfTheta_one_one_zero`.

## Formalization Notes

- In Section 3.2 (`main.tex` line 611, `eq. (3.9)`), the displayed inline series for
  $\genfrac{[}{]}{0pt}{}{\alpha}{\beta} = \vartheta\binom{\alpha}{\beta}(0, \tau)$ omits the
  exponent $2$ in $\frac{1}{2}(n + \alpha)^2 \tau$, which is present in `eqs. (3.10)–(3.12)`
  immediately following; `thetaConst` is defined via `ellipticThetaChar α β 0 τ` with the true
  quadratic exponent $\frac{1}{2}(n + \alpha)^2 \tau$.
-/

public section

namespace Papers.arxiv_2412_06076

open scoped BigOperators Matrix

/-! ### Genus-1 Elliptic Theta Functions and Jacobi Half-Characteristics -/

section EllipticTheta

/-- Genus-`1` Riemann theta function with complex characteristic `(μ', μ'')`, evaluated at
argument `z` and modular parameter `τ`. -/
noncomputable def ellipticThetaChar (μ' μ'' z τ : ℂ) : ℂ :=
  AlgebraicGeometry.thetaChar 1 (Matrix.of fun _ _ ↦ τ)
    (AlgebraicGeometry.riemannTheta 1 (Matrix.of fun _ _ ↦ τ))
    (fun _ ↦ μ') (fun _ ↦ μ'') (fun _ ↦ z)

/-- Unfolding identity for `ellipticThetaChar`. -/
theorem ellipticThetaChar_def (μ' μ'' z τ : ℂ) :
    ellipticThetaChar μ' μ'' z τ =
      AlgebraicGeometry.thetaChar 1 (Matrix.of fun _ _ ↦ τ)
        (AlgebraicGeometry.riemannTheta 1 (Matrix.of fun _ _ ↦ τ))
        (fun _ ↦ μ') (fun _ ↦ μ'') (fun _ ↦ z) := by rfl

/-- Pointwise evaluation of `ellipticThetaChar` in terms of `AlgebraicGeometry.thetaChar`. -/
@[simp, grind =]
lemma ellipticThetaChar_apply (μ' μ'' z τ : ℂ) :
    ellipticThetaChar μ' μ'' z τ =
      AlgebraicGeometry.thetaChar 1 (Matrix.of fun _ _ ↦ τ)
        (AlgebraicGeometry.riemannTheta 1 (Matrix.of fun _ _ ↦ τ))
        (fun _ ↦ μ') (fun _ ↦ μ'') (fun _ ↦ z) := by rfl

/-- At zero characteristic `(0, 0)`, `ellipticThetaChar` coincides with Mathlib's `jacobiTheta₂`. -/
theorem ellipticThetaChar_zero_zero (z τ : ℂ) :
    ellipticThetaChar 0 0 z τ = jacobiTheta₂ z τ := by
  have h0 : (fun _ : Fin 1 ↦ (0 : ℂ)) = 0 := rfl
  rw [ellipticThetaChar_apply, h0, AlgebraicGeometry.thetaChar_zero_zero,
    riemannTheta_one_eq_jacobiTheta₂]

/-- Representation of `ellipticThetaChar` via `jacobiTheta₂` and an exponential prefactor. -/
theorem ellipticThetaChar_eq_jacobiTheta₂ (μ' μ'' z τ : ℂ) :
    ellipticThetaChar μ' μ'' z τ =
      Complex.exp ((Real.pi : ℂ) * Complex.I * τ * μ' ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * μ' * (z + μ'')) *
        jacobiTheta₂ (z + μ' * τ + μ'') τ := by
  rw [ellipticThetaChar_apply, thetaChar_one_eq_jacobiTheta₂]

/-- Fourier-theta series expansion of `ellipticThetaChar` for `0 < τ.im`. -/
theorem ellipticThetaChar_eq_cexpTwoPiI_tsum {τ : ℂ} (hτ : 0 < τ.im) (μ' μ'' z : ℂ) :
    ellipticThetaChar μ' μ'' z τ =
      ∑' n : ℤ, cexpTwoPiI ((1 / 2 : ℂ) * (n + μ') ^ 2 * τ + (n + μ') * (z + μ'')) := by
  rw [ellipticThetaChar_apply, thetaChar_one_eq_cexpTwoPiI_tsum hτ]

private theorem summable_norm_ellipticThetaTerm {τ : ℂ} (hτ : 0 < τ.im) (μ' μ'' z : ℂ) :
    Summable (fun n : ℤ ↦
      ‖cexpTwoPiI ((1 / 2 : ℂ) * ((n : ℂ) + μ') ^ 2 * τ + ((n : ℂ) + μ') * (z + μ''))‖) := by
  have hS := (isSiegelUpperHalf_one_iff τ).mpr hτ
  have hinj : Function.Injective (fun n : ℤ ↦ (fun _ : Fin 1 ↦ n)) := fun _ _ h ↦ congrFun h 0
  have hbase := (AlgebraicGeometry.summable_norm_riemannThetaTerm 1 hS
    (fun _ ↦ z + μ'' + μ' * τ)).comp_injective hinj
  let c : ℂ := cexpTwoPiI ((1 / 2 : ℂ) * μ' ^ 2 * τ + μ' * (z + μ''))
  refine (hbase.mul_left ‖c‖).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← norm_mul]
  congr 1
  simp only [c, cexpTwoPiI_apply, AlgebraicGeometry.riemannThetaTerm_apply,
    AlgebraicGeometry.quadOmega_apply, AlgebraicGeometry.bilinOmega_apply,
    AlgebraicGeometry.complexDot_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ← Complex.exp_add]
  congr 1; ring

private lemma zmod2_val_one : ((1 : ZMod 2).val : ℂ) = 1 := by
  rw [ZMod.val_one, Nat.cast_one]

/-- Jacobi half-characteristic theta function `ϑ_{αβ}(z, τ)` indexed by `α, β : ZMod 2`. -/
noncomputable def jacobiHalfTheta (α β : ZMod 2) (z τ : ℂ) : ℂ :=
  ellipticThetaChar ((α.val : ℂ) / 2) ((β.val : ℂ) / 2) z τ

/-- Unfolding identity for `jacobiHalfTheta`. -/
theorem jacobiHalfTheta_def (α β : ZMod 2) (z τ : ℂ) :
    jacobiHalfTheta α β z τ = ellipticThetaChar ((α.val : ℂ) / 2) ((β.val : ℂ) / 2) z τ := by rfl

/-- Pointwise evaluation of `jacobiHalfTheta` in terms of `ellipticThetaChar`. -/
@[simp, grind =]
lemma jacobiHalfTheta_apply (α β : ZMod 2) (z τ : ℂ) :
    jacobiHalfTheta α β z τ = ellipticThetaChar ((α.val : ℂ) / 2) ((β.val : ℂ) / 2) z τ := by rfl

/-- Series expansion of `jacobiHalfTheta α β z τ` for `0 < τ.im`. -/
theorem jacobiHalfTheta_eq_tsum {τ : ℂ} (hτ : 0 < τ.im) (α β : ZMod 2) (z : ℂ) :
    jacobiHalfTheta α β z τ =
      ∑' n : ℤ,
        cexpTwoPiI
          ((1 / 2 : ℂ) * ((n : ℂ) + (α.val : ℂ) / 2) ^ 2 * τ +
            ((n : ℂ) + (α.val : ℂ) / 2) * (z + (β.val : ℂ) / 2)) := by
  rw [jacobiHalfTheta_apply, ellipticThetaChar_eq_cexpTwoPiI_tsum hτ]

/-- Even parity `ϑ_{00}(-z, τ) = ϑ_{00}(z, τ)` for `0 < τ.im`. -/
theorem jacobiHalfTheta_zero_zero_neg {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiHalfTheta 0 0 (-z) τ = jacobiHalfTheta 0 0 z τ := by
  rw [jacobiHalfTheta_eq_tsum hτ, jacobiHalfTheta_eq_tsum hτ, ← (Equiv.neg ℤ).tsum_eq]
  congr 1; ext n
  simp only [Equiv.neg_apply, ZMod.val_zero, Nat.cast_zero, zero_div, add_zero, Int.cast_neg]
  congr 1; ring

/-- Even parity `ϑ_{01}(-z, τ) = ϑ_{01}(z, τ)` for `0 < τ.im`. -/
theorem jacobiHalfTheta_zero_one_neg {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiHalfTheta 0 1 (-z) τ = jacobiHalfTheta 0 1 z τ := by
  rw [jacobiHalfTheta_eq_tsum hτ, jacobiHalfTheta_eq_tsum hτ, ← (Equiv.neg ℤ).tsum_eq]
  congr 1; ext n
  simp only [Equiv.neg_apply, ZMod.val_zero, Nat.cast_zero, zero_div, add_zero, zmod2_val_one]
  have hexp :
      (1 / 2 : ℂ) * ((-n : ℤ) : ℂ) ^ 2 * τ + ((-n : ℤ) : ℂ) * (-z + 1 / 2) =
        ((1 / 2 : ℂ) * (n : ℂ) ^ 2 * τ + (n : ℂ) * (z + 1 / 2)) + ((-n : ℤ) : ℂ) := by
    push_cast; ring
  rw [hexp, cexpTwoPiI_add_int]

/-- Even parity `ϑ_{10}(-z, τ) = ϑ_{10}(z, τ)` for `0 < τ.im`. -/
theorem jacobiHalfTheta_one_zero_neg {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiHalfTheta 1 0 (-z) τ = jacobiHalfTheta 1 0 z τ := by
  rw [jacobiHalfTheta_eq_tsum hτ, jacobiHalfTheta_eq_tsum hτ,
    ← (Equiv.subLeft (-1 : ℤ)).tsum_eq]
  congr 1; ext n
  simp only [Equiv.subLeft_apply, ZMod.val_zero, Nat.cast_zero, zero_div, add_zero, zmod2_val_one]
  congr 1; push_cast; ring

/-- Odd parity `ϑ_{11}(-z, τ) = -ϑ_{11}(z, τ)` for `0 < τ.im`. -/
theorem jacobiHalfTheta_one_one_neg {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiHalfTheta 1 1 (-z) τ = -jacobiHalfTheta 1 1 z τ := by
  rw [jacobiHalfTheta_eq_tsum hτ, jacobiHalfTheta_eq_tsum hτ, ← tsum_neg,
    ← (Equiv.subLeft (-1 : ℤ)).tsum_eq]
  congr 1; ext n
  simp only [Equiv.subLeft_apply, zmod2_val_one]
  have hexp :
      (1 / 2 : ℂ) * (((-1 - n : ℤ) : ℂ) + 1 / 2) ^ 2 * τ +
          (((-1 - n : ℤ) : ℂ) + 1 / 2) * (-z + 1 / 2) =
        (((1 / 2 : ℂ) * ((n : ℂ) + 1 / 2) ^ 2 * τ + ((n : ℂ) + 1 / 2) * (z + 1 / 2)) +
          (-1 / 2 : ℂ)) + ((-n : ℤ) : ℂ) := by push_cast; ring
  rw [hexp, cexpTwoPiI_add_int, cexpTwoPiI_add, cexpTwoPiI_neg_half, mul_neg_one]

/-- Vanishing of the odd Jacobi theta function at the origin: `ϑ_{11}(0, τ) = 0` for `0 < τ.im`. -/
theorem jacobiHalfTheta_one_one_zero {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiHalfTheta 1 1 0 τ = 0 := by
  have h := jacobiHalfTheta_one_one_neg hτ 0
  rw [neg_zero] at h
  have h2 : (2 : ℂ) * jacobiHalfTheta 1 1 0 τ = 0 := by
    rw [show (2 : ℂ) * jacobiHalfTheta 1 1 0 τ =
      jacobiHalfTheta 1 1 0 τ - (-jacobiHalfTheta 1 1 0 τ) by ring, ← h, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Non-vanishing witness `ϑ_{00}(0, i) ≠ 0` at `τ = i`. -/
theorem jacobiHalfTheta_zero_zero_zero_I_ne_zero :
    jacobiHalfTheta 0 0 0 Complex.I ≠ 0 := by
  have hmat : (Matrix.of fun _ _ : Fin 1 ↦ Complex.I) =
      Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by ext i j; fin_cases i; fin_cases j; simp
  have h0 : (fun _ : Fin 1 ↦ (0 : ℂ)) = 0 := rfl
  simp only [jacobiHalfTheta_apply, ZMod.val_zero, Nat.cast_zero, zero_div,
    ellipticThetaChar_apply, hmat, h0, AlgebraicGeometry.thetaChar_zero_zero]
  exact AlgebraicGeometry.riemannTheta_I_smul_one_zero_ne_zero 1

/-- Non-vanishing witness `ϑ_{11}(-(i + 1)/2, i) ≠ 0` at the half-period shift `z = -(i + 1)/2`. -/
theorem jacobiHalfTheta_one_one_shift_I_ne_zero :
    jacobiHalfTheta 1 1 (-(Complex.I + 1) / 2) Complex.I ≠ 0 := by
  rw [jacobiHalfTheta_apply, zmod2_val_one, ellipticThetaChar_eq_jacobiTheta₂,
    show -(Complex.I + 1) / 2 + (1 / 2 : ℂ) * Complex.I + 1 / 2 = 0 by ring]
  have hj0 : jacobiTheta₂ 0 Complex.I ≠ 0 := by
    rw [← ellipticThetaChar_zero_zero]
    have h00 := jacobiHalfTheta_zero_zero_zero_I_ne_zero
    rw [jacobiHalfTheta_apply] at h00
    simpa only [ZMod.val_zero, Nat.cast_zero, zero_div] using h00
  exact mul_ne_zero (Complex.exp_ne_zero _) hj0

end EllipticTheta

/-! ### Theta Constants and Reflection Symmetries -/

section ThetaConstants

/-- Genus-`1` theta constant `[α, β](τ) = ϑ[α; β](0, τ)` with complex characteristic `(α, β)`. -/
noncomputable def thetaConst (α β τ : ℂ) : ℂ := ellipticThetaChar α β 0 τ

/-- Unfolding identity for `thetaConst`. -/
theorem thetaConst_def (α β τ : ℂ) : thetaConst α β τ = ellipticThetaChar α β 0 τ := by rfl

/-- Pointwise evaluation of `thetaConst` in terms of `ellipticThetaChar`. -/
@[simp, grind =]
lemma thetaConst_apply (α β τ : ℂ) : thetaConst α β τ = ellipticThetaChar α β 0 τ := by rfl

/-- Evaluation of `jacobiHalfTheta α β 0 τ` as a half-characteristic `thetaConst`. -/
theorem jacobiHalfTheta_zero_eq_thetaConst (α β : ZMod 2) (τ : ℂ) :
    jacobiHalfTheta α β 0 τ = thetaConst ((α.val : ℂ) / 2) ((β.val : ℂ) / 2) τ := by simp

/-- Identification `ϑ_{00}(0, τ) = [0, 0](τ)` at the origin. -/
theorem jacobiHalfTheta_zero_zero_zero (τ : ℂ) :
    jacobiHalfTheta 0 0 0 τ = thetaConst 0 0 τ := by
  rw [jacobiHalfTheta_zero_eq_thetaConst]; simp

/-- Identification `ϑ_{01}(0, τ) = [0, 1/2](τ)` at the origin. -/
theorem jacobiHalfTheta_zero_one_zero (τ : ℂ) :
    jacobiHalfTheta 0 1 0 τ = thetaConst 0 (1 / 2) τ := by
  rw [jacobiHalfTheta_zero_eq_thetaConst, ZMod.val_zero, Nat.cast_zero, zero_div, zmod2_val_one]

/-- Identification `ϑ_{10}(0, τ) = [1/2, 0](τ)` at the origin. -/
theorem jacobiHalfTheta_one_zero_zero (τ : ℂ) :
    jacobiHalfTheta 1 0 0 τ = thetaConst (1 / 2) 0 τ := by
  rw [jacobiHalfTheta_zero_eq_thetaConst, zmod2_val_one, ZMod.val_zero, Nat.cast_zero, zero_div]

/-- Series expansion of `thetaConst α β τ` for `0 < τ.im`. -/
theorem thetaConst_eq_cexpTwoPiI_tsum {τ : ℂ} (hτ : 0 < τ.im) (α β : ℂ) :
    thetaConst α β τ =
      ∑' n : ℤ, cexpTwoPiI ((1 / 2 : ℂ) * ((n : ℂ) + α) ^ 2 * τ + ((n : ℂ) + α) * β) := by
  rw [thetaConst_apply, ellipticThetaChar_eq_cexpTwoPiI_tsum hτ, zero_add]

/-- Non-vanishing of `[0, 0](t * i)` for every positive imaginary height `0 < t`. -/
theorem thetaConst_zero_zero_mul_I_ne_zero {t : ℝ} (ht : 0 < t) :
    thetaConst 0 0 ((t : ℂ) * Complex.I) ≠ 0 := by
  have hτ : 0 < ((t : ℂ) * Complex.I).im := by simp [ht]
  let termR : ℤ → ℝ := fun n ↦ Real.exp (-Real.pi * t * (n : ℝ) ^ 2)
  have hreal : ∀ n : ℤ,
      cexpTwoPiI ((1 / 2 : ℂ) * ((n : ℂ) + 0) ^ 2 * ((t : ℂ) * Complex.I) + ((n : ℂ) + 0) * 0) =
        (termR n : ℂ) := fun n ↦ by
    rw [cexpTwoPiI_apply, Complex.ofReal_exp]; congr 1
    rw [show 2 * (Real.pi : ℂ) * Complex.I *
          ((1 / 2 : ℂ) * ((n : ℂ) + 0) ^ 2 * ((t : ℂ) * Complex.I) + ((n : ℂ) + 0) * 0) =
        (Real.pi : ℂ) * (t : ℂ) * (n : ℂ) ^ 2 * (Complex.I * Complex.I) by ring, Complex.I_mul_I]
    push_cast; ring
  have hsumC := ((summable_norm_ellipticThetaTerm hτ 0 0 0).of_norm).congr fun n ↦ by
    simpa only [zero_add] using hreal n
  have hsumR : Summable termR := (Complex.reCLM.summable hsumC).congr fun n ↦ by
    simp only [Complex.reCLM_apply, Complex.ofReal_re]
  rw [thetaConst_eq_cexpTwoPiI_tsum hτ, tsum_congr hreal, ← Complex.ofReal_tsum]
  have hle := hsumR.le_tsum (0 : ℤ) (fun _ _ ↦ Real.exp_nonneg _)
  have h0 : 0 < termR 0 := Real.exp_pos _
  exact Complex.ofReal_ne_zero.mpr (by linarith)

/-- Non-vanishing of the fundamental theta constant `[0, 0](i)` at `τ = i`. -/
theorem thetaConst_zero_zero_I_ne_zero : thetaConst 0 0 Complex.I ≠ 0 := by
  simpa using thetaConst_zero_zero_mul_I_ne_zero zero_lt_one

/-- First reflection symmetry `[1 - α, 0](τ) = [α, 0](τ)` for `0 < τ.im`. -/
theorem thetaConst_one_sub_zero {τ : ℂ} (hτ : 0 < τ.im) (α : ℂ) :
    thetaConst (1 - α) 0 τ = thetaConst α 0 τ := by
  rw [thetaConst_eq_cexpTwoPiI_tsum hτ, thetaConst_eq_cexpTwoPiI_tsum hτ,
    ← (Equiv.subLeft (-1 : ℤ)).tsum_eq]
  congr 1; ext n; simp only [Equiv.subLeft_apply, mul_zero, add_zero]; congr 1; push_cast; ring

/-- Second reflection symmetry `[0, 1 - β](τ) = [0, β](τ)` for `0 < τ.im`. -/
theorem thetaConst_zero_one_sub {τ : ℂ} (hτ : 0 < τ.im) (β : ℂ) :
    thetaConst 0 (1 - β) τ = thetaConst 0 β τ := by
  rw [thetaConst_eq_cexpTwoPiI_tsum hτ, thetaConst_eq_cexpTwoPiI_tsum hτ,
    ← (Equiv.neg ℤ).tsum_eq]
  congr 1; ext n; simp only [Equiv.neg_apply]
  rw [show (1 / 2 : ℂ) * (((-n : ℤ) : ℂ) + 0) ^ 2 * τ + (((-n : ℤ) : ℂ) + 0) * (1 - β) =
    ((1 / 2 : ℂ) * ((n : ℂ) + 0) ^ 2 * τ + ((n : ℂ) + 0) * β) + ((-n : ℤ) : ℂ) by
      push_cast; ring, cexpTwoPiI_add_int]

/-- Joint reflection symmetry `[1 - α, β](τ) = e[-α] * [α, 1 - β](τ)` for `0 < τ.im`. -/
theorem thetaConst_one_sub {τ : ℂ} (hτ : 0 < τ.im) (α β : ℂ) :
    thetaConst (1 - α) β τ = cexpTwoPiI (-α) * thetaConst α (1 - β) τ := by
  rw [thetaConst_eq_cexpTwoPiI_tsum hτ, thetaConst_eq_cexpTwoPiI_tsum hτ, ← tsum_mul_left,
    ← (Equiv.subLeft (-1 : ℤ)).tsum_eq]
  congr 1; ext n; simp only [Equiv.subLeft_apply]
  rw [show (1 / 2 : ℂ) * (((-1 - n : ℤ) : ℂ) + (1 - α)) ^ 2 * τ +
      (((-1 - n : ℤ) : ℂ) + (1 - α)) * β =
    (-α + ((1 / 2 : ℂ) * ((n : ℂ) + α) ^ 2 * τ + ((n : ℂ) + α) * (1 - β))) + ((-n : ℤ) : ℂ) by
      push_cast; ring, cexpTwoPiI_add_int, cexpTwoPiI_add]

/-- Joint reflection symmetry written with `Complex.exp (-2 * π * I * α)`. -/
theorem thetaConst_one_sub_exp {τ : ℂ} (hτ : 0 < τ.im) (α β : ℂ) :
    thetaConst (1 - α) β τ =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * α) * thetaConst α (1 - β) τ := by
  rw [thetaConst_one_sub hτ, cexpTwoPiI_apply]; congr 2; ring

/-- Shifting the second characteristic `β` by `1` multiplies `thetaConst` by `e[α]`. -/
theorem thetaConst_add_one_right {τ : ℂ} (hτ : 0 < τ.im) (α β : ℂ) :
    thetaConst α (β + 1) τ = cexpTwoPiI α * thetaConst α β τ := by
  rw [thetaConst_eq_cexpTwoPiI_tsum hτ, thetaConst_eq_cexpTwoPiI_tsum hτ, ← tsum_mul_left]
  congr 1; ext n
  rw [show (1 / 2 : ℂ) * ((n : ℂ) + α) ^ 2 * τ + ((n : ℂ) + α) * (β + 1) =
    (α + ((1 / 2 : ℂ) * ((n : ℂ) + α) ^ 2 * τ + ((n : ℂ) + α) * β)) + (n : ℂ) by ring,
    cexpTwoPiI_add_int, cexpTwoPiI_add]

end ThetaConstants

/-! ### Primitive Cube Root of Unity `ω = e[1/3]` and Cubic Symmetries -/

section CubicSymmetries

/-- The primitive cube root of unity `ω = e[1 / 3] = exp(2πi / 3)`. -/
noncomputable def cubeRootOmega : ℂ := cexpTwoPiI (1 / 3 : ℂ)

/-- Unfolding identity for `cubeRootOmega`. -/
theorem cubeRootOmega_def : cubeRootOmega = cexpTwoPiI (1 / 3 : ℂ) := by rfl

/-- Square identity `ω ^ 2 = e[2 / 3]`. -/
theorem cubeRootOmega_sq : cubeRootOmega ^ 2 = cexpTwoPiI (2 / 3 : ℂ) := by
  rw [sq, cubeRootOmega_def, ← cexpTwoPiI_add]; norm_num

/-- Cube identity `ω ^ 3 = 1`. -/
theorem cubeRootOmega_pow_three : cubeRootOmega ^ 3 = 1 := by
  rw [show cubeRootOmega ^ 3 = cubeRootOmega * cubeRootOmega ^ 2 by ring, cubeRootOmega_sq,
    cubeRootOmega_def, ← cexpTwoPiI_add, show (1 / 3 : ℂ) + 2 / 3 = ((1 : ℤ) : ℂ) by norm_num,
    cexpTwoPiI_int]

/-- Imaginary part `Im(ω) = √3 / 2`. -/
theorem cubeRootOmega_im : cubeRootOmega.im = Real.sqrt 3 / 2 := by
  rw [cubeRootOmega_def, cexpTwoPiI_apply,
    show 2 * (Real.pi : ℂ) * Complex.I * (1 / 3 : ℂ) =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]

/-- Non-triviality `ω ≠ 1` of `cubeRootOmega`. -/
theorem cubeRootOmega_ne_one : cubeRootOmega ≠ 1 := fun h ↦ by
  have him := congrArg Complex.im h
  rw [cubeRootOmega_im, Complex.one_im] at him
  linarith [show (0 : ℝ) < Real.sqrt 3 / 2 by positivity]

/-- Distinctness `ω ≠ ω ^ 2` of the two primitive cube roots of unity. -/
theorem cubeRootOmega_ne_sq : cubeRootOmega ≠ cubeRootOmega ^ 2 := fun h ↦ by
  have hmul : cubeRootOmega * (cubeRootOmega - 1) = 0 := by
    rw [show cubeRootOmega * (cubeRootOmega - 1) = cubeRootOmega ^ 2 - cubeRootOmega by ring,
      sub_eq_zero.mpr h.symm]
  exact cubeRootOmega_ne_one
    (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (cexpTwoPiI_ne_zero (1 / 3))))

/-- Cyclotomic relation `1 + ω + ω ^ 2 = 0`. -/
theorem one_add_cubeRootOmega_add_sq : 1 + cubeRootOmega + cubeRootOmega ^ 2 = 0 := by
  have hfac : (cubeRootOmega - 1) * (1 + cubeRootOmega + cubeRootOmega ^ 2) = 0 := by
    rw [show (cubeRootOmega - 1) * (1 + cubeRootOmega + cubeRootOmega ^ 2) =
      cubeRootOmega ^ 3 - 1 by ring, cubeRootOmega_pow_three, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr cubeRootOmega_ne_one)

/-- Equality `[1/3, 0](τ) = [2/3, 0](τ)` for `0 < τ.im`. -/
theorem thetaConst_one_third_zero_eq {τ : ℂ} (hτ : 0 < τ.im) :
    thetaConst (1 / 3) 0 τ = thetaConst (2 / 3) 0 τ := by
  rw [show (1 / 3 : ℂ) = 1 - 2 / 3 by norm_num, thetaConst_one_sub_zero hτ]

/-- First cubic theta-constant symmetry `[1/3, 0](τ)^3 = [2/3, 0](τ)^3` for `0 < τ.im`. -/
theorem thetaConst_one_third_zero_pow_three {τ : ℂ} (hτ : 0 < τ.im) :
    thetaConst (1 / 3) 0 τ ^ 3 = thetaConst (2 / 3) 0 τ ^ 3 := by
  rw [thetaConst_one_third_zero_eq hτ]

/-- Equality `[0, 1/3](τ) = [0, 2/3](τ)` for `0 < τ.im`. -/
theorem thetaConst_zero_one_third_eq {τ : ℂ} (hτ : 0 < τ.im) :
    thetaConst 0 (1 / 3) τ = thetaConst 0 (2 / 3) τ := by
  rw [show (1 / 3 : ℂ) = 1 - 2 / 3 by norm_num, thetaConst_zero_one_sub hτ]

/-- Second cubic theta-constant symmetry `[0, 1/3](τ)^3 = [0, 2/3](τ)^3` for `0 < τ.im`. -/
theorem thetaConst_zero_one_third_pow_three {τ : ℂ} (hτ : 0 < τ.im) :
    thetaConst 0 (1 / 3) τ ^ 3 = thetaConst 0 (2 / 3) τ ^ 3 := by
  rw [thetaConst_zero_one_third_eq hτ]

private lemma cexpTwoPiI_neg_one_third_pow_three : cexpTwoPiI (-(1 / 3 : ℂ)) ^ 3 = 1 := by
  rw [cexpTwoPiI_neg, inv_pow, ← cubeRootOmega_def, cubeRootOmega_pow_three, inv_one]

/-- Third cubic theta-constant symmetry `[1/3, 1/3](τ)^3 = [2/3, 2/3](τ)^3` for `0 < τ.im`. -/
theorem thetaConst_one_third_one_third_pow_three {τ : ℂ} (hτ : 0 < τ.im) :
    thetaConst (1 / 3) (1 / 3) τ ^ 3 = thetaConst (2 / 3) (2 / 3) τ ^ 3 := by
  have h2 : (2 / 3 : ℂ) = 1 - 1 / 3 := by norm_num
  have h1 : (1 : ℂ) - (1 - 1 / 3) = 1 / 3 := by norm_num
  conv_rhs => rw [h2, thetaConst_one_sub hτ, h1, mul_pow, cexpTwoPiI_neg_one_third_pow_three,
    one_mul]

/-- Fourth cubic theta-constant symmetry `[2/3, 1/3](τ)^3 = [1/3, 2/3](τ)^3` for `0 < τ.im`. -/
theorem thetaConst_two_third_one_third_pow_three {τ : ℂ} (hτ : 0 < τ.im) :
    thetaConst (2 / 3) (1 / 3) τ ^ 3 = thetaConst (1 / 3) (2 / 3) τ ^ 3 := by
  rw [show (2 / 3 : ℂ) = 1 - 1 / 3 by norm_num, thetaConst_one_sub hτ, mul_pow,
    cexpTwoPiI_neg_one_third_pow_three, one_mul]

end CubicSymmetries

/-! ### Conjugation on the Imaginary Axis and Strict Non-Equality at `τ = 6i` -/

section ImaginaryAxisWitness

/-- Complex conjugation on purely imaginary period `τ = t * i` (`0 < t`) negates a real second
characteristic `β` while preserving a real first characteristic `α`. -/
theorem conj_thetaConst_mul_I {t : ℝ} (ht : 0 < t) (α β : ℝ) :
    starRingEnd ℂ (thetaConst (α : ℂ) (β : ℂ) ((t : ℂ) * Complex.I)) =
      thetaConst (α : ℂ) (-(β : ℂ)) ((t : ℂ) * Complex.I) := by
  have hτ : 0 < ((t : ℂ) * Complex.I).im := by simp [ht]
  rw [thetaConst_eq_cexpTwoPiI_tsum hτ, thetaConst_eq_cexpTwoPiI_tsum hτ,
    show starRingEnd ℂ _ = ∑' n : ℤ, starRingEnd ℂ _ from Complex.conjCLE.map_tsum]
  congr 1; ext n
  simp only [cexpTwoPiI_apply, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_add, map_pow, map_div₀, map_ofNat, map_one, map_intCast,
    Complex.conj_ofReal, Complex.conj_I]
  ring

/-- On the positive imaginary axis `τ = t * i`, `[1/3, 2/3](t * i)^3` is the complex conjugate of
`[1/3, 1/3](t * i)^3`. -/
theorem thetaConst_one_third_two_third_mul_I_pow_three {t : ℝ} (ht : 0 < t) :
    thetaConst (1 / 3) (2 / 3) ((t : ℂ) * Complex.I) ^ 3 =
      starRingEnd ℂ (thetaConst (1 / 3) (1 / 3) ((t : ℂ) * Complex.I) ^ 3) := by
  have hτ : 0 < ((t : ℂ) * Complex.I).im := by simp [ht]
  have hshift : (2 / 3 : ℂ) = -(((1 / 3 : ℝ) : ℂ)) + 1 := by push_cast; ring
  have hcast : (((1 / 3 : ℝ) : ℂ)) = (1 / 3 : ℂ) := by push_cast; ring
  rw [hshift, thetaConst_add_one_right hτ, ← hcast, ← conj_thetaConst_mul_I ht (1 / 3) (1 / 3),
    hcast, mul_pow, ← cubeRootOmega_def, cubeRootOmega_pow_three, one_mul, map_pow]

private lemma norm_thetaTerm_six_I (n : ℤ) :
    ‖cexpTwoPiI
        ((1 / 2 : ℂ) * ((n : ℂ) + 1 / 3) ^ 2 * (6 * Complex.I) + ((n : ℂ) + 1 / 3) * (1 / 3))‖ =
      Real.exp (-6 * Real.pi * ((n : ℝ) + 1 / 3) ^ 2) := by
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I *
          ((1 / 2 : ℂ) * ((n : ℂ) + 1 / 3) ^ 2 * (6 * Complex.I) +
            ((n : ℂ) + 1 / 3) * (1 / 3)) =
        ((-6 * Real.pi * ((n : ℝ) + 1 / 3) ^ 2 : ℝ) : ℂ) +
          ((2 * Real.pi * ((n : ℝ) + 1 / 3) / 3 : ℝ) : ℂ) * Complex.I := by
    calc 2 * (Real.pi : ℂ) * Complex.I *
          ((1 / 2 : ℂ) * ((n : ℂ) + 1 / 3) ^ 2 * (6 * Complex.I) + ((n : ℂ) + 1 / 3) * (1 / 3))
      _ = 6 * (Real.pi : ℂ) * ((n : ℂ) + 1 / 3) ^ 2 * (Complex.I * Complex.I) +
            (2 * (Real.pi : ℂ) * ((n : ℂ) + 1 / 3) / 3) * Complex.I := by ring
      _ = ((-6 * Real.pi * ((n : ℝ) + 1 / 3) ^ 2 : ℝ) : ℂ) +
            ((2 * Real.pi * ((n : ℝ) + 1 / 3) / 3 : ℝ) : ℂ) * Complex.I := by
          rw [Complex.I_mul_I]; push_cast; ring
  rw [cexpTwoPiI_apply, hexp, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- Strict positivity of the imaginary part of `[1/3, 1/3](6i)^3`. -/
theorem thetaConst_one_third_six_I_pow_three_im_pos :
    0 < (thetaConst (1 / 3) (1 / 3) (6 * Complex.I) ^ 3).im := by
  have hτ : 0 < (6 * Complex.I : ℂ).im := by simp
  let f : ℤ → ℂ := fun n ↦
    cexpTwoPiI
      ((1 / 2 : ℂ) * ((n : ℂ) + 1 / 3) ^ 2 * (6 * Complex.I) + ((n : ℂ) + 1 / 3) * (1 / 3))
  set z : ℂ := thetaConst (1 / 3) (1 / 3) (6 * Complex.I)
  set z₀ : ℂ := f 0
  set u : ℝ := Real.exp (-2 * Real.pi / 3)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_lt : u < 1 / 4 := by
    have hexp1 : 2 < Real.exp (Real.pi / 3) := by
      linarith [Real.pi_gt_three, Real.add_one_le_exp (Real.pi / 3)]
    have hexp2 : 4 < Real.exp (2 * Real.pi / 3) := by
      rw [show 2 * Real.pi / 3 = Real.pi / 3 + Real.pi / 3 by ring, Real.exp_add]; nlinarith
    have hprod : u * Real.exp (2 * Real.pi / 3) = 1 := by
      rw [← Real.exp_add, show -2 * Real.pi / 3 + 2 * Real.pi / 3 = 0 by ring, Real.exp_zero]
    nlinarith
  have hz0_norm : ‖z₀‖ = u := by
    dsimp only [z₀, f, u]; rw [norm_thetaTerm_six_I 0]; congr 1; norm_num; ring
  have hz0_cube : z₀ ^ 3 = ((u ^ 3 : ℝ) : ℂ) * cubeRootOmega := by
    have hf0 : z₀ = cexpTwoPiI ((1 / 3 : ℂ) * Complex.I + 1 / 9) := by
      dsimp only [z₀, f]; congr 1; norm_num; ring
    have h3 : z₀ ^ 3 = cexpTwoPiI (Complex.I + 1 / 3) := by
      rw [show z₀ ^ 3 = z₀ * z₀ * z₀ by ring, hf0, ← cexpTwoPiI_add, ← cexpTwoPiI_add]
      congr 1; ring
    rw [h3, cexpTwoPiI_add, ← cubeRootOmega_def]
    congr 1
    have hI : 2 * (Real.pi : ℂ) * Complex.I * Complex.I = ((-2 * Real.pi : ℝ) : ℂ) := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * Complex.I =
        2 * (Real.pi : ℂ) * (Complex.I * Complex.I) by ring, Complex.I_mul_I]; push_cast; ring
    have hu3 : u ^ 3 = Real.exp (-2 * Real.pi) := by
      dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [cexpTwoPiI_apply, hI, hu3, Complex.ofReal_exp]
  have hz0_im : (4 / 5) * u ^ 3 ≤ (z₀ ^ 3).im := by
    have him : (((u ^ 3 : ℝ) : ℂ) * cubeRootOmega).im = u ^ 3 * cubeRootOmega.im := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hz0_cube, him, cubeRootOmega_im]
    have hsq : (8 / 5 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith [pow_pos hu_pos 3]
  have hsum_norm : Summable (fun n : ℤ ↦ ‖f n‖) := by
    simpa only [f, zero_add] using summable_norm_ellipticThetaTerm hτ (1 / 3) (1 / 3) 0
  have hsum_nat_norm : Summable (fun k : ℕ ↦ ‖f k‖) :=
    hsum_norm.comp_injective Nat.cast_injective
  have hsum_pos_norm : Summable (fun k : ℕ ↦ ‖f ((k : ℤ) + 1)‖) :=
    hsum_norm.comp_injective fun _ _ h ↦ Int.natCast_inj.mp (by omega)
  have hsum_neg_norm : Summable (fun k : ℕ ↦ ‖f (-((k : ℤ) + 1))‖) :=
    hsum_norm.comp_injective fun _ _ h ↦ Int.natCast_inj.mp (by omega)
  have hz_split :
      z - z₀ = (∑' k : ℕ, f ((k : ℤ) + 1)) + ∑' k : ℕ, f (-((k : ℤ) + 1)) := by
    have hz_tsum : z = ∑' n : ℤ, f n := thetaConst_eq_cexpTwoPiI_tsum hτ (1 / 3) (1 / 3)
    have h1 := tsum_of_nat_of_neg_add_one hsum_nat_norm.of_norm hsum_neg_norm.of_norm
    have h2 := hsum_nat_norm.of_norm.tsum_eq_zero_add
    have hcast_pos : (fun k : ℕ ↦ f ((k + 1 : ℕ) : ℤ)) = fun k : ℕ ↦ f ((k : ℤ) + 1) := by
      ext k; push_cast; rfl
    rw [hcast_pos] at h2
    rw [hz_tsum, h1, h2]
    dsimp only [z₀]; push_cast; ring
  have hq_eq : Real.exp (-8 * Real.pi / 3) = u ^ 4 := by
    dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hu4_lt : u ^ 4 < (1 / 4 : ℝ) ^ 4 := pow_lt_pow_left₀ hu_lt hu_pos.le (by norm_num)
  have hq_nonneg : 0 ≤ u ^ 4 := by positivity
  have hq_lt_one : u ^ 4 < 1 := by linarith
  have hgeom : Summable (fun k : ℕ ↦ u ^ 4 * (u ^ 4) ^ k) :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left (u ^ 4)
  have hgeom_tsum : (∑' k : ℕ, u ^ 4 * (u ^ 4) ^ k) = u ^ 4 * (1 - u ^ 4)⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt_one]
  have hterm_le : ∀ (n : ℤ) (k : ℕ),
      (4 / 9 : ℝ) * ((k : ℝ) + 1) ≤ ((n : ℝ) + 1 / 3) ^ 2 → ‖f n‖ ≤ u ^ 4 * (u ^ 4) ^ k := by
    intro n k hquad
    rw [norm_thetaTerm_six_I]
    have hexp_le : Real.exp (-6 * Real.pi * ((n : ℝ) + 1 / 3) ^ 2) ≤
        Real.exp ((-8 * Real.pi / 3) * ((k : ℝ) + 1)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hk1 : (-8 * Real.pi / 3) * ((k : ℝ) + 1) =
        (-8 * Real.pi / 3) + (k : ℕ) * (-8 * Real.pi / 3) := by ring
    exact hexp_le.trans_eq (by rw [hk1, Real.exp_add, Real.exp_nat_mul, hq_eq])
  have htail_pos : ‖∑' k : ℕ, f ((k : ℤ) + 1)‖ ≤ u ^ 4 * (1 - u ^ 4)⁻¹ :=
    (norm_tsum_le_tsum_norm hsum_pos_norm).trans
      ((hsum_pos_norm.tsum_le_tsum
        (fun k ↦ hterm_le _ k (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]))
        hgeom).trans_eq hgeom_tsum)
  have htail_neg : ‖∑' k : ℕ, f (-((k : ℤ) + 1))‖ ≤ u ^ 4 * (1 - u ^ 4)⁻¹ :=
    (norm_tsum_le_tsum_norm hsum_neg_norm).trans
      ((hsum_neg_norm.tsum_le_tsum
        (fun k ↦ hterm_le _ k (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]))
        hgeom).trans_eq hgeom_tsum)
  have hdiff : ‖z - z₀‖ ≤ 3 * u ^ 4 := by
    have hinv : (1 - u ^ 4)⁻¹ ≤ 3 / 2 :=
      (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    have htri : ‖z - z₀‖ ≤ 2 * (u ^ 4 * (1 - u ^ 4)⁻¹) := by
      rw [hz_split]
      linarith [norm_add_le (∑' k : ℕ, f ((k : ℤ) + 1)) (∑' k : ℕ, f (-((k : ℤ) + 1)))]
    nlinarith
  have hu3_lt : u ^ 3 < (1 / 4 : ℝ) ^ 3 := pow_lt_pow_left₀ hu_lt hu_pos.le (by norm_num)
  have hz_norm : ‖z‖ ≤ (5 / 4) * u := by
    have h1 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by simpa [add_sub_cancel] using norm_add_le z₀ (z - z₀)
    rw [hz0_norm] at h1; nlinarith
  have hcube_diff : ‖z ^ 3 - z₀ ^ 3‖ < (1 / 5) * u ^ 3 := by
    have hfac : z ^ 3 - z₀ ^ 3 = (z - z₀) * (z ^ 2 + z * z₀ + z₀ ^ 2) := by ring
    have hquad_norm : ‖z ^ 2 + z * z₀ + z₀ ^ 2‖ ≤ ‖z‖ ^ 2 + ‖z‖ * u + u ^ 2 := by
      have ha := norm_add_le (z ^ 2 + z * z₀) (z₀ ^ 2)
      have hb := norm_add_le (z ^ 2) (z * z₀)
      simp only [norm_pow, norm_mul, hz0_norm] at ha hb
      linarith
    have h1 : ‖z ^ 3 - z₀ ^ 3‖ ≤ ‖z - z₀‖ * (‖z‖ ^ 2 + ‖z‖ * u + u ^ 2) := by
      rw [hfac, norm_mul]
      exact mul_le_mul_of_nonneg_left hquad_norm (norm_nonneg _)
    have h2 : ‖z‖ ^ 2 + ‖z‖ * u + u ^ 2 ≤ (61 / 16) * u ^ 2 := by nlinarith [norm_nonneg z]
    have h3 : ‖z ^ 3 - z₀ ^ 3‖ ≤ (183 / 16) * u ^ 6 :=
      (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))).trans
        ((mul_le_mul_of_nonneg_right hdiff (by positivity)).trans_eq (by ring))
    have h6 : (183 / 16) * u ^ 6 < (1 / 5) * u ^ 3 := by
      rw [show u ^ 6 = u ^ 3 * u ^ 3 by ring]; nlinarith [pow_pos hu_pos 3]
    exact h3.trans_lt h6
  have him_diff : (z₀ ^ 3).im - (z ^ 3).im ≤ ‖z ^ 3 - z₀ ^ 3‖ := by
    rw [show (z₀ ^ 3).im - (z ^ 3).im = -(z ^ 3 - z₀ ^ 3).im by simp]
    exact (neg_le_abs _).trans (Complex.abs_im_le_norm _)
  nlinarith [pow_pos hu_pos 3]

/-- Strict non-equality `[1/3, 1/3](6i)^3 ≠ [1/3, 2/3](6i)^3` at `τ = 6i`. -/
theorem thetaConst_one_third_pow_three_ne_two_third :
    thetaConst (1 / 3) (1 / 3) (6 * Complex.I) ^ 3 ≠
      thetaConst (1 / 3) (2 / 3) (6 * Complex.I) ^ 3 := by
  intro h
  have h6 : (6 : ℂ) = ((6 : ℝ) : ℂ) := by norm_num
  rw [h6, thetaConst_one_third_two_third_mul_I_pow_three (by norm_num), ← h6] at h
  have him := congrArg Complex.im h
  rw [Complex.conj_im] at him
  linarith [thetaConst_one_third_six_I_pow_three_im_pos]

end ImaginaryAxisWitness

end Papers.arxiv_2412_06076
