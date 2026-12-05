module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kiprono, János Tóth, "Symbolic
   Solution of Systems of Polynomial Differential Equations Via The Cauchy-Riemann Equations.
   Applications to Kinetic Differential Equations", arXiv:2402.09842 (v1),
   https://arxiv.org/abs/2402.09842. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09842.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Linear and Second-Degree Two-Variable Cauchy--Riemann Systems (Sections 3.1, 3.2, Appendix 6.2)

This module formalizes Sections 3.1, 3.2, and Appendix Section 6.2 of Kiprono and Tóth,
*Symbolic Solution of Systems of Polynomial Differential Equations Via The Cauchy-Riemann
Equations. Applications to Kinetic Differential Equations* (`arXiv:2402.09842v1`):

1. **Section 3.1 (Linear systems)**: Cauchy--Riemann conditions (`linearPolyU`, `linearPolyV`,
   `satisfiesCauchyRiemann2_linear_iff`), complex ODE reduction (`hasDerivAt_linearComplex_iff`),
   explicit complex and real solutions with global uniqueness (`linearComplexSol`,
   `linearComplexSol_unique`, `linearRealSolX`, `linearRealSolY`, `hasDerivAt_linearRealSol`,
   `linearRealSol_unique`), kinetic characterization (`hasNoNegativeCrossEffect_linearCR_iff`),
   and kinetic explicit solutions (`linearRealSolX_kinetic`, `linearRealSolY_kinetic`).
2. **Section 3.2 (Second-degree systems)**: Cauchy--Riemann conditions (`quadPolyU`, `quadPolyV`,
   `satisfiesCauchyRiemann2_quad_iff`), complex ODE reduction (`quadComplexPoly`,
   `hasDerivAt_quadComplex_iff`), and kinetic characterization
   (`hasNoNegativeCrossEffect_quadCR_iff`).
3. **Appendix Section 6.2 (Addendum to the second-degree case)**: symmetric complex solutions
   (`quadComplexSol1`, `quadComplexSol2`, `quadComplexSol1_eq_quadComplexSol2`,
   `hasDerivAt_quadComplexSol1`, `hasDerivAt_quadComplexSol1_secondComplex`), Euler expansion
   (`quadComplexSol1_euler`), and the complete quadratic root characterization (`quadRootForm1`,
   `quadRootForm2`, `quadRoot_ratio_eq`, `quadDiscRe`, `quadDiscIm`, `quadDisc_eq`,
   `isRoot_quadComplexPoly_iff_generic`, `isRoot_quadComplexPoly_iff_negReal`).

## Main declarations

- `Papers.arxiv_2402_09842.linearPolyU`, `Papers.arxiv_2402_09842.linearPolyV`,
  `Papers.arxiv_2402_09842.satisfiesCauchyRiemann2_linear_iff`,
  `Papers.arxiv_2402_09842.hasDerivAt_linearComplex_iff`
- `Papers.arxiv_2402_09842.linearComplexSol`,
  `Papers.arxiv_2402_09842.hasDerivAt_linearComplexSol`,
  `Papers.arxiv_2402_09842.linearComplexSol_unique`,
  `Papers.arxiv_2402_09842.linearRealSolX`, `Papers.arxiv_2402_09842.linearRealSolY`,
  `Papers.arxiv_2402_09842.hasDerivAt_linearRealSol`,
  `Papers.arxiv_2402_09842.hasNoNegativeCrossEffect_linearCR_iff`,
  `Papers.arxiv_2402_09842.linearRealSolX_kinetic`,
  `Papers.arxiv_2402_09842.linearRealSolY_kinetic`
- `Papers.arxiv_2402_09842.quadPolyU`, `Papers.arxiv_2402_09842.quadPolyV`,
  `Papers.arxiv_2402_09842.satisfiesCauchyRiemann2_quad_iff`,
  `Papers.arxiv_2402_09842.quadComplexPoly`,
  `Papers.arxiv_2402_09842.hasDerivAt_quadComplex_iff`,
  `Papers.arxiv_2402_09842.hasNoNegativeCrossEffect_quadCR_iff`
- `Papers.arxiv_2402_09842.quadComplexSol1`, `Papers.arxiv_2402_09842.quadComplexSol2`,
  `Papers.arxiv_2402_09842.hasDerivAt_quadComplexSol1`,
  `Papers.arxiv_2402_09842.quadComplexSol1_euler`
- `Papers.arxiv_2402_09842.quadRoot_ratio_eq`, `Papers.arxiv_2402_09842.quadDiscRe`,
  `Papers.arxiv_2402_09842.quadDiscIm`, `Papers.arxiv_2402_09842.quadDisc_eq`,
  `Papers.arxiv_2402_09842.isRoot_quadComplexPoly_iff_generic`,
  `Papers.arxiv_2402_09842.isRoot_quadComplexPoly_iff_negReal`

## Source correspondence

- `_main.tex` (`arXiv:2402.09842v1`):
  - Section 3.1.
  - Section 3.2.
  - Appendix Section 6.2.

## Formalization Notes

- Section 3.1 (`\label{eq:linearcomplexsolexpanded}`, L331--334 of `arXiv:2402.09842v1`): uses
  `cos(bt)`, `sin(bt)`, and `+sin(bt)` in `y(t)`; `linearRealSolX_expanded` and
  `linearRealSolY_expanded` state the corrected form with `cos(ct)`, `sin(ct)`, and `-sin(ct)`.
- Section 3.2 (`\label{eq:secondkinetic}`, L415 of `arXiv:2402.09842v1`): appends a spurious
  `+ d y` term to `\dot{y}`; `hasNoNegativeCrossEffect_quadCR_iff` treats the Cauchy--Riemann
  system `\label{eq:realsecondx}`--`\label{eq:realsecondy}` without `+ d y`.
- Appendix Section 6.2 (macros `\dsqr`, `\deaF` at L104--105 and Proposition at L1052--1069 of
  `arXiv:2402.09842v1`): the discriminant parts are `quadDiscRe = b² - c² - 4 a d - 2 e A` and
  `quadDiscIm = 2 a e - 2 b c - 4 d A`, and the nonpositive real-axis case
  `quadDiscIm = 0 ∧ quadDiscRe ≤ 0` is separated into `isRoot_quadComplexPoly_iff_negReal`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_09842

open Complex

/-! ### Private Algebraic and Analytic Helpers -/

private lemma complex_sub_mul_I_ne_zero {b c : ℝ} (hbc : b ^ 2 + c ^ 2 ≠ 0) :
    (b : ℂ) - (c : ℂ) * I ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    sub_zero, zero_re, sub_im, mul_im, add_zero, zero_sub, zero_im, neg_eq_zero] at hre him
  exact hbc (by rw [hre, him]; norm_num)

private lemma hasDerivAt_complex_exp_mul (μ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * (s : ℂ))) (μ * Complex.exp (μ * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ ↦ μ * (s : ℂ)) μ t := by
    simpa only [mul_one] using h1.const_mul μ
  simpa only [Function.comp_def, mul_comm] using
    (Complex.hasDerivAt_exp (μ * (t : ℂ))).comp t h2

private lemma coeff_add_apply (p q : MvPolynomial (Fin 2) ℝ) (m : Fin 2 →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  simpa only [MvPolynomial.lcoeff_apply] using map_add (MvPolynomial.lcoeff ℝ m) p q

private lemma finsupp2_eq_iff (s m : Fin 2 →₀ ℕ) : s = m ↔ m 0 = s 0 ∧ m 1 = s 1 := by
  rw [Finsupp.ext_iff, Fin.forall_fin_two]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0.symm, h1.symm⟩, fun ⟨h0, h1⟩ ↦ ⟨h0.symm, h1.symm⟩⟩

private lemma coeff_C_mul_X (r : ℝ) (k : Fin 2) (m : Fin 2 →₀ ℕ) :
    (MvPolynomial.C r * MvPolynomial.X k : MvPolynomial (Fin 2) ℝ).coeff m =
      if Finsupp.single k 1 = m then r else 0 := by
  rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]

private lemma coeff_C_mul_X_sq (r : ℝ) (k : Fin 2) (m : Fin 2 →₀ ℕ) :
    (MvPolynomial.C r * MvPolynomial.X k ^ 2 : MvPolynomial (Fin 2) ℝ).coeff m =
      if Finsupp.single k 2 = m then r else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]

private lemma coeff_C_mul_X0_mul_X1 (r : ℝ) (m : Fin 2 →₀ ℕ) :
    (MvPolynomial.C r * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).coeff m =
      if Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 = m then r else 0 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]

/-! ## Section 3.1: Linear Two-Variable Cauchy--Riemann Systems -/

/-- General two-variable linear polynomial `a + b x + c y` for `\dot{x}` in Section 3.1,
with `X 0` representing `x` and `X 1` representing `y`. -/
noncomputable def linearPolyU (a b c : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1

/-- Definitional unfolding of `linearPolyU`. -/
theorem linearPolyU_def (a b c : ℝ) :
    linearPolyU a b c =
      MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 +
        MvPolynomial.C c * MvPolynomial.X 1 := by rfl

/-- Evaluation of `linearPolyU` at a point `v : Fin 2 → ℝ`. -/
@[simp]
theorem eval_linearPolyU (a b c : ℝ) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v (linearPolyU a b c) = a + b * v 0 + c * v 1 := by
  simp [linearPolyU_def]

/-- General two-variable linear polynomial `A + B x + C y` for `\dot{y}` in Section 3.1. -/
noncomputable def linearPolyV (A B C : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C A + MvPolynomial.C B * MvPolynomial.X 0 + MvPolynomial.C C * MvPolynomial.X 1

/-- Definitional unfolding of `linearPolyV`. -/
theorem linearPolyV_def (A B C : ℝ) :
    linearPolyV A B C =
      MvPolynomial.C A + MvPolynomial.C B * MvPolynomial.X 0 +
        MvPolynomial.C C * MvPolynomial.X 1 := by rfl

/-- Evaluation of `linearPolyV` at a point `v : Fin 2 → ℝ`. -/
@[simp]
theorem eval_linearPolyV (A B C : ℝ) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v (linearPolyV A B C) = A + B * v 0 + C * v 1 := by
  simp [linearPolyV_def]

private lemma coeff_linearPolyU (a b c : ℝ) (m : Fin 2 →₀ ℕ) :
    (linearPolyU a b c).coeff m =
      (if m 0 = 0 ∧ m 1 = 0 then a else 0) +
      (if m 0 = 1 ∧ m 1 = 0 then b else 0) +
      (if m 0 = 0 ∧ m 1 = 1 then c else 0) := by
  rw [linearPolyU_def, coeff_add_apply, coeff_add_apply, MvPolynomial.coeff_C, coeff_C_mul_X,
    coeff_C_mul_X]
  simp only [finsupp2_eq_iff, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]

/-- **Section 3.1 (Cauchy--Riemann condition for linear systems)**: `(linearPolyU a b c,
linearPolyV A B C)` satisfies `SatisfiesCauchyRiemann2` if and only if `C = b` and `B = -c`. -/
theorem satisfiesCauchyRiemann2_linear_iff (a b c A B C : ℝ) :
    SatisfiesCauchyRiemann2 (linearPolyU a b c) (linearPolyV A B C) ↔ C = b ∧ B = -c := by
  rw [satisfiesCauchyRiemann2_iff, linearPolyU_def, linearPolyV_def]
  have hp0 (p q r : ℝ) : MvPolynomial.pderiv (0 : Fin 2)
      (MvPolynomial.C p + MvPolynomial.C q * MvPolynomial.X 0 +
        MvPolynomial.C r * MvPolynomial.X 1) = MvPolynomial.C q := by
    simp [MvPolynomial.pderiv_X]
  have hp1 (p q r : ℝ) : MvPolynomial.pderiv (1 : Fin 2)
      (MvPolynomial.C p + MvPolynomial.C q * MvPolynomial.X 0 +
        MvPolynomial.C r * MvPolynomial.X 1) = MvPolynomial.C r := by
    simp [MvPolynomial.pderiv_X]
  rw [hp0, hp1, hp1, hp0, ← map_neg, MvPolynomial.C_inj, MvPolynomial.C_inj]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, by linarith⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by ring⟩

/-- **Section 3.1 (complex ODE reduction)**: `(x, y)` solves `\dot{x} = a + b x + c y`,
`\dot{y} = A - c x + b y` at `t` if and only if `z = x + i y` solves
`\dot{z} = (a + i A) + (b - i c) z` at `t`. -/
theorem hasDerivAt_linearComplex_iff (a A b c : ℝ) {x y : ℝ → ℝ} {t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ (x s : ℂ) + (y s : ℂ) * I)
        (((a : ℂ) + (A : ℂ) * I) +
          ((b : ℂ) - (c : ℂ) * I) * ((x t : ℂ) + (y t : ℂ) * I)) t ↔
      HasDerivAt x (a + b * x t + c * y t) t ∧
        HasDerivAt y (A - c * x t + b * y t) t := by
  have hrhs : (((a : ℂ) + (A : ℂ) * I) +
      ((b : ℂ) - (c : ℂ) * I) * ((x t : ℂ) + (y t : ℂ) * I)) =
      ((a + b * x t + c * y t : ℝ) : ℂ) + ((A - c * x t + b * y t : ℝ) : ℂ) * I := by
    apply Complex.ext <;>
      (simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
        I_re, I_im]; ring)
  rw [hrhs, hasDerivAt_complex_of_real_pair]

/-- Explicit complex solution of `\dot{z} = (a + i A) + (b - i c) z` with `z(0) = x₀ + i y₀`. -/
noncomputable def linearComplexSol (a A b c x₀ y₀ t : ℝ) : ℂ :=
  Complex.exp (((b : ℂ) - (c : ℂ) * I) * (t : ℂ)) *
      (((x₀ : ℂ) + (y₀ : ℂ) * I) +
        ((a : ℂ) + (A : ℂ) * I) / ((b : ℂ) - (c : ℂ) * I)) -
    ((a : ℂ) + (A : ℂ) * I) / ((b : ℂ) - (c : ℂ) * I)

/-- Definitional unfolding of `linearComplexSol`. -/
theorem linearComplexSol_def (a A b c x₀ y₀ t : ℝ) :
    linearComplexSol a A b c x₀ y₀ t =
      Complex.exp (((b : ℂ) - (c : ℂ) * I) * (t : ℂ)) *
          (((x₀ : ℂ) + (y₀ : ℂ) * I) +
            ((a : ℂ) + (A : ℂ) * I) / ((b : ℂ) - (c : ℂ) * I)) -
        ((a : ℂ) + (A : ℂ) * I) / ((b : ℂ) - (c : ℂ) * I) := by rfl

/-- Initial condition `linearComplexSol a A b c x₀ y₀ 0 = x₀ + i y₀`. -/
@[simp]
theorem linearComplexSol_zero (a A b c x₀ y₀ : ℝ) :
    linearComplexSol a A b c x₀ y₀ 0 = (x₀ : ℂ) + (y₀ : ℂ) * I := by
  simp [linearComplexSol_def]

/-- **Section 3.1 (complex solution verification)**: when `b² + c² ≠ 0`, `linearComplexSol`
solves `\dot{z} = (a + i A) + (b - i c) z` for all `t : ℝ`. -/
theorem hasDerivAt_linearComplexSol (a A b c x₀ y₀ : ℝ) (hbc : b ^ 2 + c ^ 2 ≠ 0) (t : ℝ) :
    HasDerivAt (linearComplexSol a A b c x₀ y₀)
      (((a : ℂ) + (A : ℂ) * I) +
        ((b : ℂ) - (c : ℂ) * I) * linearComplexSol a A b c x₀ y₀ t) t := by
  have hμ : (b : ℂ) - (c : ℂ) * I ≠ 0 := complex_sub_mul_I_ne_zero hbc
  set μ : ℂ := (b : ℂ) - (c : ℂ) * I
  set α : ℂ := (a : ℂ) + (A : ℂ) * I
  set C₀ : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * I + α / μ
  have hsol : HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * (s : ℂ)) * C₀ - α / μ)
      ((μ * Complex.exp (μ * (t : ℂ))) * C₀) t :=
    ((hasDerivAt_complex_exp_mul μ t).mul_const C₀).sub_const (α / μ)
  have hval : (μ * Complex.exp (μ * (t : ℂ))) * C₀ =
      α + μ * (Complex.exp (μ * (t : ℂ)) * C₀ - α / μ) := by
    field_simp [hμ]; ring
  rw [hval] at hsol
  exact hsol

/-- **Section 3.1 (global uniqueness)**: when `b² + c² ≠ 0`, every global solution `z : ℝ → ℂ`
of `\dot{z} = (a + i A) + (b - i c) z` with `z(0) = x₀ + i y₀` equals `linearComplexSol`. -/
theorem linearComplexSol_unique (a A b c x₀ y₀ : ℝ) (hbc : b ^ 2 + c ^ 2 ≠ 0)
    {z : ℝ → ℂ} (hz0 : z 0 = (x₀ : ℂ) + (y₀ : ℂ) * I)
    (hz : ∀ t : ℝ, HasDerivAt z
      (((a : ℂ) + (A : ℂ) * I) + ((b : ℂ) - (c : ℂ) * I) * z t) t) (t : ℝ) :
    z t = linearComplexSol a A b c x₀ y₀ t := by
  set μ : ℂ := (b : ℂ) - (c : ℂ) * I
  set w : ℝ → ℂ := fun s ↦ z s - linearComplexSol a A b c x₀ y₀ s
  set g : ℝ → ℂ := fun s ↦ Complex.exp ((-μ) * (s : ℂ)) * w s
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hw : HasDerivAt w (μ * w s) s := by
      convert (hz s).sub (hasDerivAt_linearComplexSol a A b c x₀ y₀ hbc s) using 1
      simp only [w]; ring
    convert (hasDerivAt_complex_exp_mul (-μ) s).mul hw using 1
    ring
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  have hg0 : g 0 = 0 := by simp [g, w, hz0]
  rw [hg0] at hconst
  exact sub_eq_zero.mp ((mul_eq_zero.mp hconst).resolve_left (Complex.exp_ne_zero _))

/-- Explicit real `x`-solution of the linear Cauchy--Riemann system from Section 3.1. -/
noncomputable def linearRealSolX (a A b c x₀ y₀ t : ℝ) : ℝ :=
  (Real.exp (b * t) *
      (Real.cos (c * t) * (a * b - A * c + x₀ * (b ^ 2 + c ^ 2)) +
        Real.sin (c * t) * (a * c + A * b + y₀ * (b ^ 2 + c ^ 2))) -
      a * b + A * c) / (b ^ 2 + c ^ 2)

/-- Definitional unfolding of `linearRealSolX`. -/
theorem linearRealSolX_def (a A b c x₀ y₀ t : ℝ) :
    linearRealSolX a A b c x₀ y₀ t =
      (Real.exp (b * t) *
          (Real.cos (c * t) * (a * b - A * c + x₀ * (b ^ 2 + c ^ 2)) +
            Real.sin (c * t) * (a * c + A * b + y₀ * (b ^ 2 + c ^ 2))) -
          a * b + A * c) / (b ^ 2 + c ^ 2) := by rfl

/-- Explicit real `y`-solution of the linear Cauchy--Riemann system from Section 3.1. -/
noncomputable def linearRealSolY (a A b c x₀ y₀ t : ℝ) : ℝ :=
  (Real.exp (b * t) *
      (Real.cos (c * t) * (a * c + A * b + y₀ * (b ^ 2 + c ^ 2)) -
        Real.sin (c * t) * (a * b - A * c + x₀ * (b ^ 2 + c ^ 2))) -
      a * c - A * b) / (b ^ 2 + c ^ 2)

/-- Definitional unfolding of `linearRealSolY`. -/
theorem linearRealSolY_def (a A b c x₀ y₀ t : ℝ) :
    linearRealSolY a A b c x₀ y₀ t =
      (Real.exp (b * t) *
          (Real.cos (c * t) * (a * c + A * b + y₀ * (b ^ 2 + c ^ 2)) -
            Real.sin (c * t) * (a * b - A * c + x₀ * (b ^ 2 + c ^ 2))) -
          a * c - A * b) / (b ^ 2 + c ^ 2) := by rfl

private lemma linearComplexSol_eq_real_parts (a A b c x₀ y₀ : ℝ) (hbc : b ^ 2 + c ^ 2 ≠ 0)
    (t : ℝ) :
    linearComplexSol a A b c x₀ y₀ t =
      ((Real.exp (b * t) *
          (Real.cos (c * t) * (x₀ + (a * b - A * c) / (b ^ 2 + c ^ 2)) +
            Real.sin (c * t) * (y₀ + (a * c + A * b) / (b ^ 2 + c ^ 2))) -
          (a * b - A * c) / (b ^ 2 + c ^ 2) : ℝ) : ℂ) +
      ((Real.exp (b * t) *
          (-Real.sin (c * t) * (x₀ + (a * b - A * c) / (b ^ 2 + c ^ 2)) +
            Real.cos (c * t) * (y₀ + (a * c + A * b) / (b ^ 2 + c ^ 2))) -
          (a * c + A * b) / (b ^ 2 + c ^ 2) : ℝ) : ℂ) * I := by
  rw [linearComplexSol_def]
  have hrat : ((a : ℂ) + (A : ℂ) * I) / ((b : ℂ) - (c : ℂ) * I) =
      (((a * b - A * c) / (b ^ 2 + c ^ 2) : ℝ) : ℂ) +
        (((a * c + A * b) / (b ^ 2 + c ^ 2) : ℝ) : ℂ) * I := by
    have h := complexRatio_eq a A b (-c) (by simpa [neg_sq] using hbc)
    rw [show (b : ℂ) + ((-c : ℝ) : ℂ) * I = (b : ℂ) - (c : ℂ) * I by push_cast; ring] at h
    rw [h]
    apply Complex.ext <;> (simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
      I_re, I_im, mul_zero, mul_one, sub_self, add_zero, zero_add, neg_sq]; ring)
  have hexp : Complex.exp (((b : ℂ) - (c : ℂ) * I) * (t : ℂ)) =
      (Real.exp (b * t) : ℂ) * ((Real.cos (c * t) : ℂ) - (Real.sin (c * t) : ℂ) * I) := by
    rw [show ((b : ℂ) - (c : ℂ) * I) * (t : ℂ) =
        ((b * t : ℝ) : ℂ) + ((-(c * t) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hrat, hexp]
  apply Complex.ext <;>
    (simp only [sub_re, sub_im, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im,
      I_re, I_im]; ring)

/-- Real part of `linearComplexSol` equals `linearRealSolX` when `b² + c² ≠ 0`. -/
theorem linearComplexSol_re (a A b c x₀ y₀ : ℝ) (hbc : b ^ 2 + c ^ 2 ≠ 0) (t : ℝ) :
    (linearComplexSol a A b c x₀ y₀ t).re = linearRealSolX a A b c x₀ y₀ t := by
  rw [linearComplexSol_eq_real_parts a A b c x₀ y₀ hbc, linearRealSolX_def]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  field_simp [hbc]; ring

/-- Imaginary part of `linearComplexSol` equals `linearRealSolY` when `b² + c² ≠ 0`. -/
theorem linearComplexSol_im (a A b c x₀ y₀ : ℝ) (hbc : b ^ 2 + c ^ 2 ≠ 0) (t : ℝ) :
    (linearComplexSol a A b c x₀ y₀ t).im = linearRealSolY a A b c x₀ y₀ t := by
  rw [linearComplexSol_eq_real_parts a A b c x₀ y₀ hbc, linearRealSolY_def]
  simp only [add_im, ofReal_im, mul_im, I_im, mul_one, ofReal_re, I_re, mul_zero, add_zero,
    zero_add]
  field_simp [hbc]; ring

/-- **Section 3.1 (repaired Euler expansion for `x(t)`)**: separated trigonometric form of
`linearRealSolX` with arguments `c * t` when `b² + c² ≠ 0`. -/
theorem linearRealSolX_expanded (a A b c x₀ y₀ : ℝ) (hbc : b ^ 2 + c ^ 2 ≠ 0) (t : ℝ) :
    linearRealSolX a A b c x₀ y₀ t =
      Real.exp (b * t) *
          (Real.cos (c * t) * (x₀ + (a * b - A * c) / (b ^ 2 + c ^ 2)) +
            Real.sin (c * t) * (y₀ + (a * c + A * b) / (b ^ 2 + c ^ 2))) -
        (a * b - A * c) / (b ^ 2 + c ^ 2) := by
  rw [linearRealSolX_def]; field_simp [hbc]; ring

/-- **Section 3.1 (repaired Euler expansion for `y(t)`)**: separated trigonometric form of
`linearRealSolY` with arguments `c * t` and `-Real.sin (c * t)` when `b² + c² ≠ 0`. -/
theorem linearRealSolY_expanded (a A b c x₀ y₀ : ℝ) (hbc : b ^ 2 + c ^ 2 ≠ 0) (t : ℝ) :
    linearRealSolY a A b c x₀ y₀ t =
      Real.exp (b * t) *
          (-Real.sin (c * t) * (x₀ + (a * b - A * c) / (b ^ 2 + c ^ 2)) +
            Real.cos (c * t) * (y₀ + (a * c + A * b) / (b ^ 2 + c ^ 2))) -
        (a * c + A * b) / (b ^ 2 + c ^ 2) := by
  rw [linearRealSolY_def]; field_simp [hbc]; ring

/-- Initial condition `linearRealSolX a A b c x₀ y₀ 0 = x₀` when `b² + c² ≠ 0`. -/
theorem linearRealSolX_zero (a A b c x₀ y₀ : ℝ) (hbc : b ^ 2 + c ^ 2 ≠ 0) :
    linearRealSolX a A b c x₀ y₀ 0 = x₀ := by
  rw [← linearComplexSol_re a A b c x₀ y₀ hbc 0, linearComplexSol_zero]; simp

/-- Initial condition `linearRealSolY a A b c x₀ y₀ 0 = y₀` when `b² + c² ≠ 0`. -/
theorem linearRealSolY_zero (a A b c x₀ y₀ : ℝ) (hbc : b ^ 2 + c ^ 2 ≠ 0) :
    linearRealSolY a A b c x₀ y₀ 0 = y₀ := by
  rw [← linearComplexSol_im a A b c x₀ y₀ hbc 0, linearComplexSol_zero]; simp

/-- **Section 3.1 (real solution verification)**: when `b² + c² ≠ 0`, `(linearRealSolX,
linearRealSolY)` solves the real linear Cauchy--Riemann ODE system for all `t : ℝ`. -/
theorem hasDerivAt_linearRealSol (a A b c x₀ y₀ : ℝ) (hbc : b ^ 2 + c ^ 2 ≠ 0) (t : ℝ) :
    HasDerivAt (linearRealSolX a A b c x₀ y₀)
        (a + b * linearRealSolX a A b c x₀ y₀ t + c * linearRealSolY a A b c x₀ y₀ t) t ∧
      HasDerivAt (linearRealSolY a A b c x₀ y₀)
        (A - c * linearRealSolX a A b c x₀ y₀ t + b * linearRealSolY a A b c x₀ y₀ t) t := by
  rw [← hasDerivAt_linearComplex_iff]
  have hfun : (fun s : ℝ ↦
      (linearRealSolX a A b c x₀ y₀ s : ℂ) + (linearRealSolY a A b c x₀ y₀ s : ℂ) * I) =
      linearComplexSol a A b c x₀ y₀ := by
    funext s
    apply Complex.ext
    · simp [linearComplexSol_re a A b c x₀ y₀ hbc s]
    · simp [linearComplexSol_im a A b c x₀ y₀ hbc s]
  rw [hfun, congrFun hfun t]
  exact hasDerivAt_linearComplexSol a A b c x₀ y₀ hbc t

/-- **Section 3.1 (global uniqueness of the real solution)**: when `b² + c² ≠ 0`, any global
solution `(x, y)` of the linear Cauchy--Riemann ODE with `x(0) = x₀`, `y(0) = y₀` equals
`(linearRealSolX, linearRealSolY)` on `ℝ`. -/
theorem linearRealSol_unique (a A b c x₀ y₀ : ℝ) (hbc : b ^ 2 + c ^ 2 ≠ 0)
    {x y : ℝ → ℝ} (hx0 : x 0 = x₀) (hy0 : y 0 = y₀)
    (hxy : ∀ t : ℝ, HasDerivAt x (a + b * x t + c * y t) t ∧
      HasDerivAt y (A - c * x t + b * y t) t) (t : ℝ) :
    x t = linearRealSolX a A b c x₀ y₀ t ∧ y t = linearRealSolY a A b c x₀ y₀ t := by
  have hz := linearComplexSol_unique a A b c x₀ y₀ hbc
    (z := fun s : ℝ ↦ (x s : ℂ) + (y s : ℂ) * I) (by simp [hx0, hy0])
    (fun s ↦ (hasDerivAt_linearComplex_iff a A b c).mpr (hxy s)) t
  exact ⟨by simpa [linearComplexSol_re a A b c x₀ y₀ hbc t] using congrArg Complex.re hz,
    by simpa [linearComplexSol_im a A b c x₀ y₀ hbc t] using congrArg Complex.im hz⟩

/-- **Section 3.1 (kinetic characterization)**: the linear two-variable Cauchy--Riemann system
has no negative cross-effects if and only if `0 ≤ a`, `0 ≤ A`, and `c = 0`. -/
theorem hasNoNegativeCrossEffect_linearCR_iff (a A b c : ℝ) :
    HasNoNegativeCrossEffect ![linearPolyU a b c, linearPolyV A (-c) b] ↔
      0 ≤ a ∧ 0 ≤ A ∧ c = 0 := by
  rw [hasNoNegativeCrossEffect_iff]
  have hV : linearPolyV A (-c) b = linearPolyU A (-c) b := rfl
  constructor
  · intro h
    have ha : 0 ≤ a := by simpa [coeff_linearPolyU] using h 0 0 rfl
    have hA : 0 ≤ A := by simpa [hV, coeff_linearPolyU] using h 1 0 rfl
    have hc1 : 0 ≤ c := by simpa [coeff_linearPolyU] using h 0 (Finsupp.single 1 1) (by simp)
    have hc2 : c ≤ 0 := by simpa [hV, coeff_linearPolyU] using h 1 (Finsupp.single 0 1) (by simp)
    exact ⟨ha, hA, le_antisymm hc2 hc1⟩
  · rintro ⟨ha, hA, rfl⟩ i m hm
    fin_cases i
    · change 0 ≤ (linearPolyU a b 0).coeff m
      have hm0 : m 0 = 0 := hm
      simp only [coeff_linearPolyU, hm0, zero_ne_one, false_and, ↓reduceIte]
      split_ifs <;> linarith
    · change 0 ≤ (linearPolyV A (-0) b).coeff m
      have hm1 : m 1 = 0 := hm
      rw [hV]
      simp only [coeff_linearPolyU, hm1, zero_ne_one, and_false, ↓reduceIte]
      split_ifs <;> linarith

/-- **Section 3.1 (kinetic explicit `x`-solution)**: at `c = 0`, `b ≠ 0`, `linearRealSolX`
reduces to `(x₀ + a / b) * exp (b * t) - a / b`. -/
theorem linearRealSolX_kinetic (a A b x₀ y₀ : ℝ) (hb : b ≠ 0) (t : ℝ) :
    linearRealSolX a A b 0 x₀ y₀ t = (x₀ + a / b) * Real.exp (b * t) - a / b := by
  rw [linearRealSolX_def]
  simp only [zero_mul, Real.cos_zero, Real.sin_zero, mul_zero, sub_zero, add_zero, one_mul,
    zero_pow two_ne_zero]
  field_simp [hb]; ring

/-- **Section 3.1 (kinetic explicit `y`-solution)**: at `c = 0`, `b ≠ 0`, `linearRealSolY`
reduces to `(y₀ + A / b) * exp (b * t) - A / b`. -/
theorem linearRealSolY_kinetic (a A b x₀ y₀ : ℝ) (hb : b ≠ 0) (t : ℝ) :
    linearRealSolY a A b 0 x₀ y₀ t = (y₀ + A / b) * Real.exp (b * t) - A / b := by
  rw [linearRealSolY_def]
  simp only [zero_mul, Real.cos_zero, Real.sin_zero, mul_zero, sub_zero, add_zero, one_mul,
    zero_pow two_ne_zero, zero_add]
  field_simp [hb]; ring

/-! ## Section 3.2: Second-Degree Two-Variable Cauchy--Riemann Systems -/

/-- General two-variable second-degree polynomial `a + b x + c y + d x² + e x y + f y²`
for `\dot{x}` in Section 3.2. -/
noncomputable def quadPolyU (a b c d e f : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 +
    MvPolynomial.C d * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C e * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C f * MvPolynomial.X 1 ^ 2

/-- Definitional unfolding of `quadPolyU`. -/
theorem quadPolyU_def (a b c d e f : ℝ) :
    quadPolyU a b c d e f =
      MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 +
        MvPolynomial.C c * MvPolynomial.X 1 +
        MvPolynomial.C d * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C e * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C f * MvPolynomial.X 1 ^ 2 := by rfl

/-- Evaluation of `quadPolyU` at a point `v : Fin 2 → ℝ`. -/
@[simp]
theorem eval_quadPolyU (a b c d e f : ℝ) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v (quadPolyU a b c d e f) =
      a + b * v 0 + c * v 1 + d * v 0 ^ 2 + e * v 0 * v 1 + f * v 1 ^ 2 := by
  simp [quadPolyU_def]

/-- General two-variable second-degree polynomial `A + B x + C y + D x² + E x y + F y²`
for `\dot{y}` in Section 3.2. -/
noncomputable def quadPolyV (A B C D E F : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C A + MvPolynomial.C B * MvPolynomial.X 0 + MvPolynomial.C C * MvPolynomial.X 1 +
    MvPolynomial.C D * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C E * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C F * MvPolynomial.X 1 ^ 2

/-- Definitional unfolding of `quadPolyV`. -/
theorem quadPolyV_def (A B C D E F : ℝ) :
    quadPolyV A B C D E F =
      MvPolynomial.C A + MvPolynomial.C B * MvPolynomial.X 0 +
        MvPolynomial.C C * MvPolynomial.X 1 +
        MvPolynomial.C D * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C E * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C F * MvPolynomial.X 1 ^ 2 := by rfl

/-- Evaluation of `quadPolyV` at a point `v : Fin 2 → ℝ`. -/
@[simp]
theorem eval_quadPolyV (A B C D E F : ℝ) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v (quadPolyV A B C D E F) =
      A + B * v 0 + C * v 1 + D * v 0 ^ 2 + E * v 0 * v 1 + F * v 1 ^ 2 := by
  simp [quadPolyV_def]

private lemma coeff_quadPolyU (a b c d e f : ℝ) (m : Fin 2 →₀ ℕ) :
    (quadPolyU a b c d e f).coeff m =
      (if m 0 = 0 ∧ m 1 = 0 then a else 0) +
      (if m 0 = 1 ∧ m 1 = 0 then b else 0) +
      (if m 0 = 0 ∧ m 1 = 1 then c else 0) +
      (if m 0 = 2 ∧ m 1 = 0 then d else 0) +
      (if m 0 = 1 ∧ m 1 = 1 then e else 0) +
      (if m 0 = 0 ∧ m 1 = 2 then f else 0) := by
  rw [quadPolyU_def, coeff_add_apply, coeff_add_apply, coeff_add_apply, coeff_add_apply,
    coeff_add_apply, MvPolynomial.coeff_C, coeff_C_mul_X, coeff_C_mul_X, coeff_C_mul_X_sq,
    coeff_C_mul_X0_mul_X1, coeff_C_mul_X_sq]
  simp only [finsupp2_eq_iff, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]

private lemma pderiv0_quadPolyU (a b c d e f : ℝ) :
    MvPolynomial.pderiv (0 : Fin 2) (quadPolyU a b c d e f) =
      linearPolyU b (2 * d) e := by
  rw [quadPolyU_def, linearPolyU_def, sq, sq]
  simp only [map_add, MvPolynomial.pderiv_C, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), map_mul, map_ofNat]
  ring

private lemma pderiv1_quadPolyU (a b c d e f : ℝ) :
    MvPolynomial.pderiv (1 : Fin 2) (quadPolyU a b c d e f) =
      linearPolyU c e (2 * f) := by
  rw [quadPolyU_def, linearPolyU_def, sq, sq]
  simp only [map_add, MvPolynomial.pderiv_C, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), map_mul, map_ofNat]
  ring

/-- **Section 3.2 (Cauchy--Riemann condition for second-degree systems)**: `(quadPolyU a b c d e f,
quadPolyV A B C D E F)` satisfies `SatisfiesCauchyRiemann2` if and only if
`B = -c`, `C = b`, `D = -e / 2`, `E = 2 * d`, `F = e / 2`, and `f = -d`. -/
theorem satisfiesCauchyRiemann2_quad_iff (a b c d e f A B C D E F : ℝ) :
    SatisfiesCauchyRiemann2 (quadPolyU a b c d e f) (quadPolyV A B C D E F) ↔
      B = -c ∧ C = b ∧ D = -e / 2 ∧ E = 2 * d ∧ F = e / 2 ∧ f = -d := by
  have hV : quadPolyV A B C D E F = quadPolyU A B C D E F := rfl
  rw [satisfiesCauchyRiemann2_iff, hV, pderiv0_quadPolyU, pderiv1_quadPolyU,
    pderiv1_quadPolyU, pderiv0_quadPolyU]
  constructor
  · rintro ⟨h1, h2⟩
    have hc0 : b = C := by
      simpa [coeff_linearPolyU] using congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff 0) h1
    have hx0 : 2 * d = E := by
      simpa [coeff_linearPolyU] using
        congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff (Finsupp.single 0 1)) h1
    have hy0 : e = 2 * F := by
      simpa [coeff_linearPolyU] using
        congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff (Finsupp.single 1 1)) h1
    have hc1 : c = -B := by
      simpa [coeff_linearPolyU] using congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff 0) h2
    have hx1 : e = -(2 * D) := by
      simpa [coeff_linearPolyU] using
        congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff (Finsupp.single 0 1)) h2
    have hy1 : 2 * f = -E := by
      simpa [coeff_linearPolyU] using
        congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff (Finsupp.single 1 1)) h2
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    constructor
    · congr 1; ring
    · simp only [linearPolyU_def, show (2 * (-d) : ℝ) = -(2 * d) by ring,
        show (2 * (-e / 2) : ℝ) = -e by ring, map_neg]
      ring

/-- Complex quadratic polynomial `z ↦ (a + i A) + (b - i c) z + (d - i e / 2) z²` from
Section 3.2 and Appendix Section 6.2. -/
noncomputable def quadComplexPoly (a A b c d e : ℝ) (z : ℂ) : ℂ :=
  ((a : ℂ) + (A : ℂ) * I) + ((b : ℂ) - (c : ℂ) * I) * z +
    ((d : ℂ) - (e : ℂ) / 2 * I) * z ^ 2

/-- Definitional unfolding of `quadComplexPoly`. -/
theorem quadComplexPoly_def (a A b c d e : ℝ) (z : ℂ) :
    quadComplexPoly a A b c d e z =
      ((a : ℂ) + (A : ℂ) * I) + ((b : ℂ) - (c : ℂ) * I) * z +
        ((d : ℂ) - (e : ℂ) / 2 * I) * z ^ 2 := by rfl

/-- **Section 3.2 (complex ODE reduction)**: `(x, y)` solves the second-degree Cauchy--Riemann
system `\dot{x} = a + b x + c y + d x² + e x y - d y²`,
`\dot{y} = A - c x + b y - (e/2) x² + 2 d x y + (e/2) y²` at `t` if and only if
`z = x + i y` solves `\dot{z} = (a + i A) + (b - i c) z + (d - i e / 2) z²` at `t`. -/
theorem hasDerivAt_quadComplex_iff (a A b c d e : ℝ) {x y : ℝ → ℝ} {t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ (x s : ℂ) + (y s : ℂ) * I)
        (((a : ℂ) + (A : ℂ) * I) +
          ((b : ℂ) - (c : ℂ) * I) * ((x t : ℂ) + (y t : ℂ) * I) +
          ((d : ℂ) - (e : ℂ) / 2 * I) * ((x t : ℂ) + (y t : ℂ) * I) ^ 2) t ↔
      HasDerivAt x
          (a + b * x t + c * y t + d * x t ^ 2 + e * x t * y t - d * y t ^ 2) t ∧
        HasDerivAt y
          (A - c * x t + b * y t - e / 2 * x t ^ 2 + 2 * d * x t * y t + e / 2 * y t ^ 2) t := by
  have hrhs : (((a : ℂ) + (A : ℂ) * I) +
      ((b : ℂ) - (c : ℂ) * I) * ((x t : ℂ) + (y t : ℂ) * I) +
      ((d : ℂ) - (e : ℂ) / 2 * I) * ((x t : ℂ) + (y t : ℂ) * I) ^ 2) =
      ((a + b * x t + c * y t + d * x t ^ 2 + e * x t * y t - d * y t ^ 2 : ℝ) : ℂ) +
        ((A - c * x t + b * y t - e / 2 * x t ^ 2 +
          2 * d * x t * y t + e / 2 * y t ^ 2 : ℝ) : ℂ) * I := by
    apply Complex.ext <;>
      (simp only [sq, add_re, add_im, sub_re, sub_im, mul_re, mul_im, div_ofNat_re,
        div_ofNat_im, ofReal_re, ofReal_im, I_re, I_im]; ring)
  rw [hrhs, hasDerivAt_complex_of_real_pair]

/-- **Section 3.2 (kinetic characterization)**: the second-degree two-variable Cauchy--Riemann
polynomial system has no negative cross-effects if and only if
`0 ≤ a`, `0 ≤ A`, `c = 0`, `d ≤ 0`, and `e ≤ 0`. -/
theorem hasNoNegativeCrossEffect_quadCR_iff (a A b c d e : ℝ) :
    HasNoNegativeCrossEffect
        ![quadPolyU a b c d e (-d), quadPolyV A (-c) b (-e / 2) (2 * d) (e / 2)] ↔
      0 ≤ a ∧ 0 ≤ A ∧ c = 0 ∧ d ≤ 0 ∧ e ≤ 0 := by
  rw [hasNoNegativeCrossEffect_iff]
  have hV : quadPolyV A (-c) b (-e / 2) (2 * d) (e / 2) =
      quadPolyU A (-c) b (-e / 2) (2 * d) (e / 2) := rfl
  constructor
  · intro h
    have ha : 0 ≤ a := by simpa [coeff_quadPolyU] using h 0 0 rfl
    have hA : 0 ≤ A := by simpa [hV, coeff_quadPolyU] using h 1 0 rfl
    have hc1 : 0 ≤ c := by simpa [coeff_quadPolyU] using h 0 (Finsupp.single 1 1) (by simp)
    have hc2 : c ≤ 0 := by simpa [hV, coeff_quadPolyU] using h 1 (Finsupp.single 0 1) (by simp)
    have hd : d ≤ 0 := by simpa [coeff_quadPolyU] using h 0 (Finsupp.single 1 2) (by simp)
    have he : 0 ≤ -e / 2 := by simpa [hV, coeff_quadPolyU] using h 1 (Finsupp.single 0 2) (by simp)
    exact ⟨ha, hA, le_antisymm hc2 hc1, hd, by linarith⟩
  · rintro ⟨ha, hA, rfl, hd, he⟩ i m hm
    fin_cases i
    · change 0 ≤ (quadPolyU a b 0 d e (-d)).coeff m
      have hm0 : m 0 = 0 := hm
      simp only [coeff_quadPolyU, hm0, zero_ne_one, (by norm_num : (0 : ℕ) ≠ 2), false_and,
        ↓reduceIte]
      split_ifs <;> linarith
    · change 0 ≤ (quadPolyV A (-0) b (-e / 2) (2 * d) (e / 2)).coeff m
      have hm1 : m 1 = 0 := hm
      rw [hV]
      simp only [coeff_quadPolyU, hm1, zero_ne_one, (by norm_num : (0 : ℕ) ≠ 2), and_false,
        ↓reduceIte]
      split_ifs <;> linarith

/-! ## Appendix Section 6.2: Second-Degree Complex Solution and Explicit Roots -/

/-- First symmetric rational-exponential complex solution of `\dot{z} = c₂ (z - z₁) (z - z₂)`
with `z(0) = z₀` from Appendix Section 6.2. -/
noncomputable def quadComplexSol1 (c₂ z₁ z₂ z₀ : ℂ) (t : ℝ) : ℂ :=
  z₁ + (z₂ - z₁) / (1 - (z₀ - z₂) / (z₀ - z₁) * Complex.exp (c₂ * (z₂ - z₁) * (t : ℂ)))

/-- Definitional unfolding of `quadComplexSol1`. -/
theorem quadComplexSol1_def (c₂ z₁ z₂ z₀ : ℂ) (t : ℝ) :
    quadComplexSol1 c₂ z₁ z₂ z₀ t =
      z₁ + (z₂ - z₁) /
        (1 - (z₀ - z₂) / (z₀ - z₁) * Complex.exp (c₂ * (z₂ - z₁) * (t : ℂ))) := by rfl

/-- Second symmetric rational-exponential complex solution (exchanging `z₁` and `z₂`)
from Appendix Section 6.2. -/
noncomputable def quadComplexSol2 (c₂ z₁ z₂ z₀ : ℂ) (t : ℝ) : ℂ :=
  z₂ + (z₁ - z₂) / (1 - (z₀ - z₁) / (z₀ - z₂) * Complex.exp (c₂ * (z₁ - z₂) * (t : ℂ)))

/-- Definitional unfolding of `quadComplexSol2`. -/
theorem quadComplexSol2_def (c₂ z₁ z₂ z₀ : ℂ) (t : ℝ) :
    quadComplexSol2 c₂ z₁ z₂ z₀ t =
      z₂ + (z₁ - z₂) /
        (1 - (z₀ - z₁) / (z₀ - z₂) * Complex.exp (c₂ * (z₁ - z₂) * (t : ℂ))) := by rfl

/-- **Appendix Section 6.2 (symmetry of the complex solution)**: whenever `z₀ ≠ z₁`, `z₀ ≠ z₂`,
and the denominator of `quadComplexSol1` is nonzero at `t`, `quadComplexSol1` and
`quadComplexSol2` coincide. -/
theorem quadComplexSol1_eq_quadComplexSol2 {c₂ z₁ z₂ z₀ : ℂ} {t : ℝ}
    (hz₀₁ : z₀ ≠ z₁) (hz₀₂ : z₀ ≠ z₂)
    (hden : 1 - (z₀ - z₂) / (z₀ - z₁) * Complex.exp (c₂ * (z₂ - z₁) * (t : ℂ)) ≠ 0) :
    quadComplexSol1 c₂ z₁ z₂ z₀ t = quadComplexSol2 c₂ z₁ z₂ z₀ t := by
  rw [quadComplexSol1_def, quadComplexSol2_def]
  set E : ℂ := Complex.exp (c₂ * (z₂ - z₁) * (t : ℂ))
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have h01 : z₀ - z₁ ≠ 0 := sub_ne_zero.mpr hz₀₁
  have h02 : z₀ - z₂ ≠ 0 := sub_ne_zero.mpr hz₀₂
  set u : ℂ := (z₀ - z₂) / (z₀ - z₁) * E
  have hu : u ≠ 0 := mul_ne_zero (div_ne_zero h02 h01) hE
  have huinv : (z₀ - z₁) / (z₀ - z₂) * Complex.exp (c₂ * (z₁ - z₂) * (t : ℂ)) = u⁻¹ := by
    have hEinv : Complex.exp (c₂ * (z₁ - z₂) * (t : ℂ)) = E⁻¹ := by
      rw [show c₂ * (z₁ - z₂) * (t : ℂ) = -(c₂ * (z₂ - z₁) * (t : ℂ)) by ring, Complex.exp_neg]
    rw [hEinv]
    simp only [u]
    field_simp [h01, h02, hE]
  rw [huinv, show 1 - u⁻¹ = -(1 - u) / u by field_simp [hu]; ring]
  field_simp [hu, hden]
  ring

/-- Initial condition `quadComplexSol1 c₂ z₁ z₂ z₀ 0 = z₀` when `z₁ ≠ z₂` and `z₀ ≠ z₁`. -/
theorem quadComplexSol1_zero {c₂ z₁ z₂ z₀ : ℂ} (hz₁₂ : z₁ ≠ z₂) (hz₀₁ : z₀ ≠ z₁) :
    quadComplexSol1 c₂ z₁ z₂ z₀ 0 = z₀ := by
  rw [quadComplexSol1_def]
  have h01 : z₀ - z₁ ≠ 0 := sub_ne_zero.mpr hz₀₁
  have h21 : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hz₁₂.symm
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [show 1 - (z₀ - z₂) / (z₀ - z₁) = (z₂ - z₁) / (z₀ - z₁) by field_simp [h01]; ring]
  field_simp [h01, h21]; ring

/-- Initial condition `quadComplexSol2 c₂ z₁ z₂ z₀ 0 = z₀` when `z₁ ≠ z₂` and `z₀ ≠ z₂`. -/
theorem quadComplexSol2_zero {c₂ z₁ z₂ z₀ : ℂ} (hz₁₂ : z₁ ≠ z₂) (hz₀₂ : z₀ ≠ z₂) :
    quadComplexSol2 c₂ z₁ z₂ z₀ 0 = z₀ := by
  simpa [quadComplexSol2_def, quadComplexSol1_def] using
    quadComplexSol1_zero (c₂ := c₂) hz₁₂.symm hz₀₂

/-- **Appendix Section 6.2 (derivative of `quadComplexSol1`)**: wherever its denominator is
nonzero at `t`, `quadComplexSol1 c₂ z₁ z₂ z₀` solves `\dot{z} = c₂ (z - z₁) (z - z₂)`. -/
theorem hasDerivAt_quadComplexSol1 (c₂ z₁ z₂ z₀ : ℂ) {t : ℝ}
    (hden : 1 - (z₀ - z₂) / (z₀ - z₁) * Complex.exp (c₂ * (z₂ - z₁) * (t : ℂ)) ≠ 0) :
    HasDerivAt (quadComplexSol1 c₂ z₁ z₂ z₀)
      (c₂ * (quadComplexSol1 c₂ z₁ z₂ z₀ t - z₁) *
        (quadComplexSol1 c₂ z₁ z₂ z₀ t - z₂)) t := by
  set K : ℂ := (z₀ - z₂) / (z₀ - z₁)
  set lam : ℂ := c₂ * (z₂ - z₁)
  have hD : HasDerivAt (fun s : ℝ ↦ 1 - K * Complex.exp (lam * (s : ℂ)))
      (-(K * (lam * Complex.exp (lam * (t : ℂ))))) t :=
    ((hasDerivAt_complex_exp_mul lam t).const_mul K).const_sub (1 : ℂ)
  have hq : HasDerivAt (fun s : ℝ ↦ z₁ + (z₂ - z₁) / (1 - K * Complex.exp (lam * (s : ℂ))))
      (0 + ((0 * (1 - K * Complex.exp (lam * (t : ℂ))) -
        (z₂ - z₁) * -(K * (lam * Complex.exp (lam * (t : ℂ))))) /
        (1 - K * Complex.exp (lam * (t : ℂ))) ^ 2)) t :=
    (hasDerivAt_const t z₁).add ((hasDerivAt_const t (z₂ - z₁)).div hD hden)
  have hval : 0 + ((0 * (1 - K * Complex.exp (lam * (t : ℂ))) -
      (z₂ - z₁) * -(K * (lam * Complex.exp (lam * (t : ℂ))))) /
      (1 - K * Complex.exp (lam * (t : ℂ))) ^ 2) =
      c₂ * (quadComplexSol1 c₂ z₁ z₂ z₀ t - z₁) *
        (quadComplexSol1 c₂ z₁ z₂ z₀ t - z₂) := by
    rw [quadComplexSol1_def]
    set u : ℂ := K * Complex.exp (lam * (t : ℂ))
    have hden' : 1 - u ≠ 0 := hden
    have hmul : K * (lam * Complex.exp (lam * (t : ℂ))) = c₂ * (z₂ - z₁) * u := by
      simp only [u, lam]; ring
    rw [hmul]
    field_simp [hden']; ring
  rw [hval] at hq
  exact hq

/-- Factorization of `quadComplexPoly a A b c d e` from two distinct roots `z₁ ≠ z₂`. -/
theorem quadComplexPoly_eq_mul_of_roots {a A b c d e : ℝ} {z₁ z₂ : ℂ}
    (hz₁ : quadComplexPoly a A b c d e z₁ = 0) (hz₂ : quadComplexPoly a A b c d e z₂ = 0)
    (hne : z₁ ≠ z₂) (z : ℂ) :
    quadComplexPoly a A b c d e z =
      ((d : ℂ) - (e : ℂ) / 2 * I) * (z - z₁) * (z - z₂) := by
  rw [quadComplexPoly_def] at hz₁ hz₂ ⊢
  set c₀ : ℂ := (a : ℂ) + (A : ℂ) * I
  set c₁ : ℂ := (b : ℂ) - (c : ℂ) * I
  set c₂ : ℂ := (d : ℂ) - (e : ℂ) / 2 * I
  have hc₁ : c₁ = -c₂ * (z₁ + z₂) := by
    have hdiff : (z₁ - z₂) * (c₁ + c₂ * (z₁ + z₂)) = 0 := by linear_combination hz₁ - hz₂
    linear_combination (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
  have hc₀ : c₀ = c₂ * z₁ * z₂ := by linear_combination hz₁ - z₁ * hc₁
  rw [hc₀, hc₁]; ring

/-- **Appendix Section 6.2 (solution of the complex quadratic ODE)**: when `z₁ ≠ z₂` are the
roots of `quadComplexPoly a A b c d e`, `quadComplexSol1 ((d : ℂ) - (e : ℂ) / 2 * I) z₁ z₂ z₀`
solves `\dot{z} = (a + i A) + (b - i c) z + (d - i e / 2) z²` where its denominator is nonzero. -/
theorem hasDerivAt_quadComplexSol1_secondComplex {a A b c d e : ℝ} {z₁ z₂ z₀ : ℂ} {t : ℝ}
    (hz₁ : quadComplexPoly a A b c d e z₁ = 0) (hz₂ : quadComplexPoly a A b c d e z₂ = 0)
    (hne : z₁ ≠ z₂)
    (hden : 1 - (z₀ - z₂) / (z₀ - z₁) *
      Complex.exp (((d : ℂ) - (e : ℂ) / 2 * I) * (z₂ - z₁) * (t : ℂ)) ≠ 0) :
    HasDerivAt (quadComplexSol1 ((d : ℂ) - (e : ℂ) / 2 * I) z₁ z₂ z₀)
      (quadComplexPoly a A b c d e
        (quadComplexSol1 ((d : ℂ) - (e : ℂ) / 2 * I) z₁ z₂ z₀ t)) t := by
  rw [quadComplexPoly_eq_mul_of_roots hz₁ hz₂ hne]
  exact hasDerivAt_quadComplexSol1 ((d : ℂ) - (e : ℂ) / 2 * I) z₁ z₂ z₀ hden

/-- **Appendix Section 6.2 (Euler expansion of `quadComplexSol1`)**: with `zₖ = xₖ + i yₖ` and
`c₂ = d - i e / 2`, whenever `z₀ ≠ z₁` and the rational denominator is nonzero at `t`, the
exponential factor expands into real exponent `d * (x₂ - x₁) + (e / 2) * (y₂ - y₁)` and frequency
`Ω = -(e / 2) * (x₂ - x₁) + d * (y₂ - y₁)`. -/
theorem quadComplexSol1_euler (d e x₀ y₀ x₁ y₁ x₂ y₂ t : ℝ)
    (hz₀₁ : ((x₀ : ℂ) + (y₀ : ℂ) * I) ≠ ((x₁ : ℂ) + (y₁ : ℂ) * I))
    (hden : 1 - ((((x₀ : ℂ) + (y₀ : ℂ) * I) - ((x₂ : ℂ) + (y₂ : ℂ) * I)) /
      (((x₀ : ℂ) + (y₀ : ℂ) * I) - ((x₁ : ℂ) + (y₁ : ℂ) * I))) *
      Complex.exp (((d : ℂ) - (e : ℂ) / 2 * I) *
        (((x₂ : ℂ) + (y₂ : ℂ) * I) - ((x₁ : ℂ) + (y₁ : ℂ) * I)) * (t : ℂ)) ≠ 0) :
    quadComplexSol1 ((d : ℂ) - (e : ℂ) / 2 * I)
        ((x₁ : ℂ) + (y₁ : ℂ) * I) ((x₂ : ℂ) + (y₂ : ℂ) * I) ((x₀ : ℂ) + (y₀ : ℂ) * I) t =
      ((x₁ : ℂ) + (y₁ : ℂ) * I) +
        (((x₂ - x₁ : ℝ) : ℂ) + ((y₂ - y₁ : ℝ) : ℂ) * I) /
          (1 - ((((x₀ - x₂ : ℝ) : ℂ) + ((y₀ - y₂ : ℝ) : ℂ) * I) /
            (((x₀ - x₁ : ℝ) : ℂ) + ((y₀ - y₁ : ℝ) : ℂ) * I)) *
            (Real.exp ((d * (x₂ - x₁) + e / 2 * (y₂ - y₁)) * t) : ℂ) *
            ((Real.cos ((-(e / 2) * (x₂ - x₁) + d * (y₂ - y₁)) * t) : ℂ) +
              (Real.sin ((-(e / 2) * (x₂ - x₁) + d * (y₂ - y₁)) * t) : ℂ) * I)) := by
  rw [quadComplexSol1_def]
  have hsub (u₁ v₁ u₂ v₂ : ℝ) : ((u₁ : ℂ) + (v₁ : ℂ) * I) - ((u₂ : ℂ) + (v₂ : ℂ) * I) =
      ((u₁ - u₂ : ℝ) : ℂ) + ((v₁ - v₂ : ℝ) : ℂ) * I := by push_cast; ring
  have hexp : Complex.exp (((d : ℂ) - (e : ℂ) / 2 * I) *
      (((x₂ - x₁ : ℝ) : ℂ) + ((y₂ - y₁ : ℝ) : ℂ) * I) * (t : ℂ)) =
      (Real.exp ((d * (x₂ - x₁) + e / 2 * (y₂ - y₁)) * t) : ℂ) *
        ((Real.cos ((-(e / 2) * (x₂ - x₁) + d * (y₂ - y₁)) * t) : ℂ) +
          (Real.sin ((-(e / 2) * (x₂ - x₁) + d * (y₂ - y₁)) * t) : ℂ) * I) := by
    have harg : ((d : ℂ) - (e : ℂ) / 2 * I) *
        (((x₂ - x₁ : ℝ) : ℂ) + ((y₂ - y₁ : ℝ) : ℂ) * I) * (t : ℂ) =
        (((d * (x₂ - x₁) + e / 2 * (y₂ - y₁)) * t : ℝ) : ℂ) +
          (((-(e / 2) * (x₂ - x₁) + d * (y₂ - y₁)) * t : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp only [mul_re, sub_re, ofReal_re, div_ofNat_re, mul_im, sub_im, ofReal_im,
          div_ofNat_im, I_re, I_im, add_re, add_im, mul_zero, mul_one, zero_div, sub_zero,
          zero_sub, sub_self, add_zero, zero_add]
        ring
      · simp only [mul_im, sub_im, ofReal_im, div_ofNat_im, mul_re, sub_re, ofReal_re,
          div_ofNat_re, I_re, I_im, add_im, add_re, mul_zero, mul_one, zero_div, sub_zero,
          zero_sub, sub_self, add_zero, zero_add]
        ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hden_ne : 1 - ((((x₀ - x₂ : ℝ) : ℂ) + ((y₀ - y₂ : ℝ) : ℂ) * I) /
      (((x₀ - x₁ : ℝ) : ℂ) + ((y₀ - y₁ : ℝ) : ℂ) * I)) *
      (Real.exp ((d * (x₂ - x₁) + e / 2 * (y₂ - y₁)) * t) : ℂ) *
      ((Real.cos ((-(e / 2) * (x₂ - x₁) + d * (y₂ - y₁)) * t) : ℂ) +
        (Real.sin ((-(e / 2) * (x₂ - x₁) + d * (y₂ - y₁)) * t) : ℂ) * I) ≠ 0 := by
    rw [mul_assoc, ← hexp, ← hsub x₂ y₂ x₁ y₁, ← hsub x₀ y₀ x₂ y₂, ← hsub x₀ y₀ x₁ y₁]
    exact hden
  have h01_ne : (((x₀ - x₁ : ℝ) : ℂ) + ((y₀ - y₁ : ℝ) : ℂ) * I) ≠ 0 := by
    rw [← hsub x₀ y₀ x₁ y₁]
    exact sub_ne_zero.mpr hz₀₁
  congr 1
  rw [hsub x₂ y₂ x₁ y₁, hsub x₀ y₀ x₂ y₂, hsub x₀ y₀ x₁ y₁, hexp]
  field_simp [h01_ne, hden_ne]

/-! ### Explicit Root Formulas for the Complex Quadratic Polynomial -/

/-- Complex-ratio form `((-b + s q) + i (c + s r)) / (2 d - i e)` of the quadratic root formula
from Appendix Section 6.2 with sign `s ∈ {1, -1}`. -/
noncomputable def quadRootForm1 (b c d e q r s : ℝ) : ℂ :=
  (((-b + s * q : ℝ) : ℂ) + ((c + s * r : ℝ) : ℂ) * I) / ((2 * d : ℂ) - (e : ℂ) * I)

/-- Definitional unfolding of `quadRootForm1`. -/
theorem quadRootForm1_def (b c d e q r s : ℝ) :
    quadRootForm1 b c d e q r s =
      (((-b + s * q : ℝ) : ℂ) + ((c + s * r : ℝ) : ℂ) * I) /
        ((2 * d : ℂ) - (e : ℂ) * I) := by rfl

/-- Expanded real-and-imaginary form of the quadratic root formula from Appendix Section 6.2
with sign `s ∈ {1, -1}`. -/
noncomputable def quadRootForm2 (b c d e q r s : ℝ) : ℂ :=
  (((s * 2 * d * q - 2 * b * d - e * c - s * e * r) / (4 * d ^ 2 + e ^ 2) : ℝ) : ℂ) +
    (((2 * c * d + s * 2 * d * r + s * e * q - b * e) / (4 * d ^ 2 + e ^ 2) : ℝ) : ℂ) * I

/-- Definitional unfolding of `quadRootForm2`. -/
theorem quadRootForm2_def (b c d e q r s : ℝ) :
    quadRootForm2 b c d e q r s =
      (((s * 2 * d * q - 2 * b * d - e * c - s * e * r) / (4 * d ^ 2 + e ^ 2) : ℝ) : ℂ) +
        (((2 * c * d + s * 2 * d * r + s * e * q - b * e) /
          (4 * d ^ 2 + e ^ 2) : ℝ) : ℂ) * I := by rfl

/-- **Appendix Section 6.2 (ratio identity)**: explicit real and imaginary parts of
`((-b + s q) + i (c + s r)) / (2 d - i e)` whenever `4 d² + e² ≠ 0`. -/
theorem quadRoot_ratio_eq (b c d e q r s : ℝ) (hde : 4 * d ^ 2 + e ^ 2 ≠ 0) :
    (((-b + s * q : ℝ) : ℂ) + ((c + s * r : ℝ) : ℂ) * I) / ((2 * d : ℂ) - (e : ℂ) * I) =
      (((s * 2 * d * q - 2 * b * d - e * c - s * e * r) / (4 * d ^ 2 + e ^ 2) : ℝ) : ℂ) +
        (((2 * c * d + s * 2 * d * r + s * e * q - b * e) /
          (4 * d ^ 2 + e ^ 2) : ℝ) : ℂ) * I := by
  have hden : (2 * d) ^ 2 + (-e) ^ 2 ≠ 0 := by
    have heq : (2 * d) ^ 2 + (-e) ^ 2 = 4 * d ^ 2 + e ^ 2 := by ring
    rwa [heq]
  have h := complexRatio_eq (-b + s * q) (c + s * r) (2 * d) (-e) hden
  rw [show ((2 * d : ℝ) : ℂ) + ((-e : ℝ) : ℂ) * I = (2 * d : ℂ) - (e : ℂ) * I by
    push_cast; ring] at h
  rw [h]
  apply Complex.ext <;> (simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
    I_re, I_im, mul_zero, mul_one, sub_self, add_zero, zero_add]; ring)

/-- Equivalence of `quadRootForm1` and `quadRootForm2` whenever `4 d² + e² ≠ 0`. -/
theorem quadRootForm1_eq_quadRootForm2 (b c d e q r s : ℝ) (hde : 4 * d ^ 2 + e ^ 2 ≠ 0) :
    quadRootForm1 b c d e q r s = quadRootForm2 b c d e q r s :=
  quadRoot_ratio_eq b c d e q r s hde

private lemma four_mul_sq_add_sq_ne_zero_of_complex {d e : ℝ}
    (hde : (d : ℂ) - (e : ℂ) / 2 * I ≠ 0) : 4 * d ^ 2 + e ^ 2 ≠ 0 := by
  intro h0
  have hd : d = 0 := by nlinarith [sq_nonneg d, sq_nonneg e]
  have he : e = 0 := by nlinarith [sq_nonneg d, sq_nonneg e]
  exact hde (by simp [hd, he])

/-- Real part `b² - c² - 4 a d - 2 e A` of `(b - i c)² - 4 (d - i e / 2) (a + i A)`. -/
def quadDiscRe (a b c d e A : ℝ) : ℝ :=
  b ^ 2 - c ^ 2 - 4 * a * d - 2 * e * A

/-- Definitional unfolding of `quadDiscRe`. -/
theorem quadDiscRe_def (a b c d e A : ℝ) :
    quadDiscRe a b c d e A = b ^ 2 - c ^ 2 - 4 * a * d - 2 * e * A := by rfl

/-- Imaginary part `2 a e - 2 b c - 4 d A` of `(b - i c)² - 4 (d - i e / 2) (a + i A)`. -/
def quadDiscIm (a b c d e A : ℝ) : ℝ :=
  2 * a * e - 2 * b * c - 4 * d * A

/-- Definitional unfolding of `quadDiscIm`. -/
theorem quadDiscIm_def (a b c d e A : ℝ) :
    quadDiscIm a b c d e A = 2 * a * e - 2 * b * c - 4 * d * A := by rfl

/-- Decomposition of the complex quadratic discriminant into `quadDiscRe` and `quadDiscIm`. -/
theorem quadDisc_eq (a b c d e A : ℝ) :
    ((b : ℂ) - (c : ℂ) * I) ^ 2 -
        4 * ((d : ℂ) - (e : ℂ) / 2 * I) * ((a : ℂ) + (A : ℂ) * I) =
      (quadDiscRe a b c d e A : ℂ) + (quadDiscIm a b c d e A : ℂ) * I := by
  rw [quadDiscRe_def, quadDiscIm_def]
  apply Complex.ext <;>
    (simp only [sq, sub_re, sub_im, add_re, add_im, mul_re, mul_im, div_ofNat_re, div_ofNat_im,
      ofReal_re, ofReal_im, re_ofNat, im_ofNat, I_re, I_im]; ring)

/-- Real part `q = √((ξ + √(ξ² + η²)) / 2)` of the discriminant square root. -/
noncomputable def quadRootQ (a b c d e A : ℝ) : ℝ :=
  Real.sqrt ((quadDiscRe a b c d e A +
    Real.sqrt (quadDiscRe a b c d e A ^ 2 + quadDiscIm a b c d e A ^ 2)) / 2)

/-- Definitional unfolding of `quadRootQ`. -/
theorem quadRootQ_def (a b c d e A : ℝ) :
    quadRootQ a b c d e A =
      Real.sqrt ((quadDiscRe a b c d e A +
        Real.sqrt (quadDiscRe a b c d e A ^ 2 + quadDiscIm a b c d e A ^ 2)) / 2) := by rfl

/-- Imaginary part `r = η / √(2 (ξ + √(ξ² + η²)))` of the discriminant square root. -/
noncomputable def quadRootR (a b c d e A : ℝ) : ℝ :=
  quadDiscIm a b c d e A /
    Real.sqrt (2 * (quadDiscRe a b c d e A +
      Real.sqrt (quadDiscRe a b c d e A ^ 2 + quadDiscIm a b c d e A ^ 2)))

/-- Definitional unfolding of `quadRootR`. -/
theorem quadRootR_def (a b c d e A : ℝ) :
    quadRootR a b c d e A =
      quadDiscIm a b c d e A /
        Real.sqrt (2 * (quadDiscRe a b c d e A +
          Real.sqrt (quadDiscRe a b c d e A ^ 2 + quadDiscIm a b c d e A ^ 2))) := by rfl

/-- Identification of `quadRootQ + i * quadRootR` with `complexSqrtForm1`. -/
theorem quadRootQR_eq_complexSqrtForm1 (a b c d e A : ℝ) :
    (quadRootQ a b c d e A : ℂ) + (quadRootR a b c d e A : ℂ) * I =
      complexSqrtForm1 (quadDiscRe a b c d e A) (quadDiscIm a b c d e A) := by
  set ξ := quadDiscRe a b c d e A
  set η := quadDiscIm a b c d e A
  have hnonneg : 0 ≤ ξ + Real.sqrt (ξ ^ 2 + η ^ 2) := by
    have h1 : |ξ| ≤ Real.sqrt (ξ ^ 2 + η ^ 2) := by
      have h2 := Real.sqrt_le_sqrt (show |ξ| ^ 2 ≤ ξ ^ 2 + η ^ 2 by
        rw [sq_abs]; nlinarith [sq_nonneg η])
      rwa [Real.sqrt_sq (abs_nonneg ξ)] at h2
    linarith [neg_abs_le ξ]
  apply Complex.ext
  · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, complexSqrtForm1_re, quadRootQ_def]
    rw [Real.sqrt_div hnonneg, add_comm]
  · simp only [add_im, ofReal_im, mul_im, I_im, mul_one, ofReal_re, I_re, mul_zero, add_zero,
      zero_add, complexSqrtForm1_im, quadRootR_def]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), add_comm ξ]

/-- When `quadDiscIm ≠ 0 ∨ 0 < quadDiscRe`, `quadRootQ + i * quadRootR` squares to
`quadDiscRe + i * quadDiscIm`. -/
theorem sq_quadRootQR_generic {a b c d e A : ℝ}
    (hdisc : quadDiscIm a b c d e A ≠ 0 ∨ 0 < quadDiscRe a b c d e A) :
    ((quadRootQ a b c d e A : ℂ) + (quadRootR a b c d e A : ℂ) * I) ^ 2 =
      (quadDiscRe a b c d e A : ℂ) + (quadDiscIm a b c d e A : ℂ) * I := by
  by_cases hη : quadDiscIm a b c d e A = 0
  · have hξ : 0 < quadDiscRe a b c d e A := hdisc.resolve_left (not_not.mpr hη)
    set ξ := quadDiscRe a b c d e A
    have hq : quadRootQ a b c d e A = Real.sqrt ξ := by
      rw [quadRootQ_def, hη, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hξ.le]
      congr 1; ring
    have hr : quadRootR a b c d e A = 0 := by rw [quadRootR_def, hη, zero_div]
    rw [hq, hr, hη]
    apply Complex.ext
    · simp only [sq, mul_re, add_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, mul_im, add_im]
      nlinarith [Real.sq_sqrt hξ.le]
    · simp [sq]
  · rw [quadRootQR_eq_complexSqrtForm1]
    exact sq_complexSqrtForm1 (quadDiscRe a b c d e A) hη

/-- Root characterization of `quadComplexPoly a A b c d e` given any `(q, r)` with
`(q + i r)² = quadDiscRe + i * quadDiscIm`. -/
theorem isRoot_quadComplexPoly_iff_of_sq {a A b c d e q r : ℝ}
    (hde : (d : ℂ) - (e : ℂ) / 2 * I ≠ 0)
    (hqr : ((q : ℂ) + (r : ℂ) * I) ^ 2 =
      (quadDiscRe a b c d e A : ℂ) + (quadDiscIm a b c d e A : ℂ) * I) (z : ℂ) :
    quadComplexPoly a A b c d e z = 0 ↔
      z = quadRootForm1 b c d e q r 1 ∨ z = quadRootForm1 b c d e q r (-1) := by
  set c₂ : ℂ := (d : ℂ) - (e : ℂ) / 2 * I
  set c₁ : ℂ := (b : ℂ) - (c : ℂ) * I
  have h2c₂ : (2 * d : ℂ) - (e : ℂ) * I ≠ 0 := by
    rw [show (2 * d : ℂ) - (e : ℂ) * I = 2 * c₂ by simp only [c₂]; ring]
    exact mul_ne_zero two_ne_zero hde
  have hcomp : 4 * c₂ * quadComplexPoly a A b c d e z =
      (((2 * d : ℂ) - (e : ℂ) * I) * z + c₁) ^ 2 - ((q : ℂ) + (r : ℂ) * I) ^ 2 := by
    rw [hqr, ← quadDisc_eq, quadComplexPoly_def]; simp only [c₁, c₂]; ring
  have hiff1 : quadComplexPoly a A b c d e z = 0 ↔
      (((2 * d : ℂ) - (e : ℂ) * I) * z + c₁) ^ 2 = ((q : ℂ) + (r : ℂ) * I) ^ 2 := by
    constructor
    · intro hz; exact sub_eq_zero.mp (by rw [← hcomp, hz, mul_zero])
    · intro hsq
      exact (mul_eq_zero.mp (by rw [hcomp, hsq, sub_self])).resolve_left
        (mul_ne_zero (by norm_num) hde)
  rw [hiff1, sq_eq_sq_iff_eq_or_eq_neg]
  have hsign (s : ℝ) : ((2 * d : ℂ) - (e : ℂ) * I) * z + c₁ =
      (s : ℂ) * ((q : ℂ) + (r : ℂ) * I) ↔ z = quadRootForm1 b c d e q r s := by
    rw [quadRootForm1_def, eq_div_iff h2c₂]
    constructor <;> intro h <;> (push_cast at h ⊢; simp only [c₁] at h ⊢; linear_combination h)
  simpa using or_congr (hsign 1) (hsign (-1))

/-- **Repaired Appendix Proposition (generic case, ratio form)**: when `d - i e / 2 ≠ 0` and
`quadDiscIm ≠ 0 ∨ 0 < quadDiscRe`, the roots of `quadComplexPoly a A b c d e` are given by
`quadRootForm1` with `q = quadRootQ` and `r = quadRootR`. -/
theorem isRoot_quadComplexPoly_iff_generic {a A b c d e : ℝ}
    (hde : (d : ℂ) - (e : ℂ) / 2 * I ≠ 0)
    (hdisc : quadDiscIm a b c d e A ≠ 0 ∨ 0 < quadDiscRe a b c d e A) (z : ℂ) :
    quadComplexPoly a A b c d e z = 0 ↔
      z = quadRootForm1 b c d e (quadRootQ a b c d e A) (quadRootR a b c d e A) 1 ∨
        z = quadRootForm1 b c d e (quadRootQ a b c d e A) (quadRootR a b c d e A) (-1) :=
  isRoot_quadComplexPoly_iff_of_sq hde (sq_quadRootQR_generic hdisc) z

/-- **Repaired Appendix Proposition (generic case, expanded form)**: when `d - i e / 2 ≠ 0` and
`quadDiscIm ≠ 0 ∨ 0 < quadDiscRe`, the roots of `quadComplexPoly a A b c d e` are given by
`quadRootForm2` with `q = quadRootQ` and `r = quadRootR`. -/
theorem isRoot_quadComplexPoly_iff_generic_expanded {a A b c d e : ℝ}
    (hde : (d : ℂ) - (e : ℂ) / 2 * I ≠ 0)
    (hdisc : quadDiscIm a b c d e A ≠ 0 ∨ 0 < quadDiscRe a b c d e A) (z : ℂ) :
    quadComplexPoly a A b c d e z = 0 ↔
      z = quadRootForm2 b c d e (quadRootQ a b c d e A) (quadRootR a b c d e A) 1 ∨
        z = quadRootForm2 b c d e (quadRootQ a b c d e A) (quadRootR a b c d e A) (-1) := by
  have hde' : 4 * d ^ 2 + e ^ 2 ≠ 0 := four_mul_sq_add_sq_ne_zero_of_complex hde
  rw [isRoot_quadComplexPoly_iff_generic hde hdisc,
    quadRootForm1_eq_quadRootForm2 _ _ _ _ _ _ _ hde',
    quadRootForm1_eq_quadRootForm2 _ _ _ _ _ _ _ hde']

/-- **Repaired Appendix Proposition (boundary case, ratio form)**: when `d - i e / 2 ≠ 0`,
`quadDiscIm = 0`, and `quadDiscRe ≤ 0`, the roots of `quadComplexPoly a A b c d e` are given by
`quadRootForm1` with `q = 0` and `r = √(-quadDiscRe)`. -/
theorem isRoot_quadComplexPoly_iff_negReal {a A b c d e : ℝ}
    (hde : (d : ℂ) - (e : ℂ) / 2 * I ≠ 0)
    (hη : quadDiscIm a b c d e A = 0) (hξ : quadDiscRe a b c d e A ≤ 0) (z : ℂ) :
    quadComplexPoly a A b c d e z = 0 ↔
      z = quadRootForm1 b c d e 0 (Real.sqrt (-quadDiscRe a b c d e A)) 1 ∨
        z = quadRootForm1 b c d e 0 (Real.sqrt (-quadDiscRe a b c d e A)) (-1) := by
  refine isRoot_quadComplexPoly_iff_of_sq hde ?_ z
  rw [hη]
  apply Complex.ext
  · simp only [sq, mul_re, add_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, mul_im, add_im, zero_add]
    nlinarith [Real.sq_sqrt (neg_nonneg.mpr hξ)]
  · simp [sq]

/-- **Repaired Appendix Proposition (boundary case, expanded form)**: when `d - i e / 2 ≠ 0`,
`quadDiscIm = 0`, and `quadDiscRe ≤ 0`, the roots of `quadComplexPoly a A b c d e` are given by
`quadRootForm2` with `q = 0` and `r = √(-quadDiscRe)`. -/
theorem isRoot_quadComplexPoly_iff_negReal_expanded {a A b c d e : ℝ}
    (hde : (d : ℂ) - (e : ℂ) / 2 * I ≠ 0)
    (hη : quadDiscIm a b c d e A = 0) (hξ : quadDiscRe a b c d e A ≤ 0) (z : ℂ) :
    quadComplexPoly a A b c d e z = 0 ↔
      z = quadRootForm2 b c d e 0 (Real.sqrt (-quadDiscRe a b c d e A)) 1 ∨
        z = quadRootForm2 b c d e 0 (Real.sqrt (-quadDiscRe a b c d e A)) (-1) := by
  have hde' : 4 * d ^ 2 + e ^ 2 ≠ 0 := four_mul_sq_add_sq_ne_zero_of_complex hde
  rw [isRoot_quadComplexPoly_iff_negReal hde hη hξ,
    quadRootForm1_eq_quadRootForm2 _ _ _ _ _ _ _ hde',
    quadRootForm1_eq_quadRootForm2 _ _ _ _ _ _ _ hde']

end Papers.arxiv_2402_09842
