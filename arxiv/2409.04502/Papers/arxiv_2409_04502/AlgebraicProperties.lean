module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto S. Costas-Santos, "On Polar Jacobi
   Polynomials", arXiv:2409.04502 (v1), https://arxiv.org/abs/2409.04502, DOI:
   https://doi.org/10.3390/math12172767. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.04502/README.md.
-/

public import Papers.arxiv_2409_04502.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Algebraic Properties of Polar Jacobi Polynomials

Formalizes Section 1 Sobolev orthogonality and all Section 2 algebraic, integral, recurrence,
ultraspherical, negative-integer factorization, and parity results for polar Jacobi polynomials,
together with errata counterexamples for the unnormalized Pochhammer contour `γ`, the `n = 0,
α + β + 1 = 0` squared-norm singularity, and the `n = 0` moment formula in Theorem 2's proof.

## Main declarations

* `Papers.«arxiv-2409.04502».sobolevJacobiOrthogPoly_orthogonal`: Sobolev orthogonality of `Q_n`.
* `Papers.«arxiv-2409.04502».prop_jacobi_basic_alg`,
  `Papers.«arxiv-2409.04502».prop_jacobi_basic`: basic Jacobi polynomial relations (1)–(6).
* `Papers.«arxiv-2409.04502».pochhammer_unnormalized_contour_erratum`,
  `Papers.«arxiv-2409.04502».eq_JSN_zero_chebyshev_singularity_erratum`: contour vanishing and
  `Γ(0)/Γ(0)` singularity counterexamples.
* `Papers.«arxiv-2409.04502».polarJacobiPoly_mul_X_sub_C_eq_sub`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_eval_eq_div`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_eq_deriv_combination_cleared`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_eq_deriv_combination`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_mul_X_sub_C_eq_structure`: polar-to-Jacobi bridges.
* `Papers.«arxiv-2409.04502».integral_polarDiffOp_mul_monicJacobiPoly`,
  `Papers.«arxiv-2409.04502».integral_polarDiffOp_mul_monicJacobiPoly_self_eq_gamma`,
  `Papers.«arxiv-2409.04502».integral_sub_xi_mul_polarJacobiPoly_mul_monicJacobiPoly`:
  orthogonality and moment identities with `P_m^{(α, β)}`.
* `Papers.«arxiv-2409.04502».polarJacobiPoly_three_term_zero`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_three_term_succ`,
  `Papers.«arxiv-2409.04502».polarDiffOp_mul_X_sub_C_expansion`,
  `Papers.«arxiv-2409.04502».integral_polarDiffOp_expansion_mul_monicJacobiPoly`,
  `Papers.«arxiv-2409.04502».integral_sub_xi_mul_polarDiffOp_add_mul_monicJacobiPoly`,
  `Papers.«arxiv-2409.04502».thm_2_proof_eq_thm2_3_small_n_counterexample`: polar three-term
  recurrence and small-`n` integral-proof erratum witness.
* `Papers.«arxiv-2409.04502».polarJacobiRecA_ultraspherical`,
  `Papers.«arxiv-2409.04502».polarJacobiRecB_ultraspherical`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_ultraspherical_three_term_zero`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_ultraspherical_three_term_succ`: ultraspherical case.
* `Papers.«arxiv-2409.04502».monicJacobi_neg_nat_factorization`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_neg_nat_left_one`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_neg_nat_left_one_eq_shift`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_neg_nat_right_neg_one`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_neg_nat_right_neg_one_eq_shift`,
  `Papers.«arxiv-2409.04502».polarJacobiRecA_neg_nat_left`,
  `Papers.«arxiv-2409.04502».polarJacobiRecB_neg_nat_left`,
  `Papers.«arxiv-2409.04502».polarJacobiRecA_neg_nat_right`,
  `Papers.«arxiv-2409.04502».polarJacobiRecB_neg_nat_right`: negative-integer factorizations.
* `Papers.«arxiv-2409.04502».polarJacobiPoly_comp_neg_X`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_eval_neg`: parity relations.

## Source correspondence

* `mathematics-3160533.tex` (`arXiv:2409.04502v1`, L153–685):
  - `\label{eq:orthsobjac}`, `\label{eq:primitive}`, `\label{eq:relpoljac}`:
    `sobolevJacobiOrthogPoly_orthogonal`.
  - `\label{eq:JTTRR}`–`\label{eq:JFSO}` (Proposition 1(1)–(6)): `prop_jacobi_basic_alg`,
    `prop_jacobi_basic`.
  - `\label{lem:1}` (`\label{eq:RJPoJ2}`, `\label{eq:RJPoJ3}`, `\label{eq:RJPoJ1}`,
    `\label{eq:aux1}`): `polarJacobiPoly_mul_X_sub_C_eq_sub`, `polarJacobiPoly_eval_eq_div`,
    `polarJacobiPoly_eq_deriv_combination_cleared`, `polarJacobiPoly_eq_deriv_combination`,
    `polarJacobiPoly_mul_X_sub_C_eq_structure`.
  - `\label{thm:1}` (`\label{eq:JPoOrt}`, `\label{eq:JPoint2}`):
    `integral_polarDiffOp_mul_monicJacobiPoly`,
    `integral_polarDiffOp_mul_monicJacobiPoly_self_eq_gamma`,
    `integral_sub_xi_mul_polarJacobiPoly_mul_monicJacobiPoly`.
  - `\label{thm:2}` (`\label{eq:PoJRR}`, `\label{eq:thm2-1}`, `\label{eq:thm2-2}`,
    `\label{eq:thm2-3}`): `polarJacobiPoly_three_term_zero`, `polarJacobiPoly_three_term_succ`,
    `polarDiffOp_mul_X_sub_C_expansion`, `integral_polarDiffOp_expansion_mul_monicJacobiPoly`,
    `integral_sub_xi_mul_polarDiffOp_add_mul_monicJacobiPoly`.
  - `\label{cor:1}` (`\label{eq:PogePRR}`): `polarJacobiRecA_ultraspherical`,
    `polarJacobiRecB_ultraspherical`, `polarJacobiPoly_ultraspherical_three_term_zero`,
    `polarJacobiPoly_ultraspherical_three_term_succ`.
  - `\label{eq:26}`, `\label{eq:27}`, `\label{cor:2}` (`\label{eq:28}`–`\label{eq:31}`):
    `monicJacobi_neg_nat_factorization`, `polarJacobiPoly_neg_nat_left_one`,
    `polarJacobiPoly_neg_nat_left_one_eq_shift`, `polarJacobiPoly_neg_nat_right_neg_one`,
    `polarJacobiPoly_neg_nat_right_neg_one_eq_shift`, `polarJacobiRecA_neg_nat_left`,
    `polarJacobiRecB_neg_nat_left`, `polarJacobiRecA_neg_nat_right`,
    `polarJacobiRecB_neg_nat_right`.
  - `\label{eq:33}`, `\label{lem: 2}` (`\label{eq:34}`): `polarJacobiPoly_comp_neg_X`,
    `polarJacobiPoly_eval_neg`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_04502

open Finset MeasureTheory Polynomial
open scoped Nat

private lemma intervalIntegrable_poly_mul_poly {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re)
    (P Q : ℂ[X]) : IntervalIntegrable
      (fun x : ℝ ↦ P.eval (x : ℂ) * Q.eval (x : ℂ) * jacobiComplexWeight α β x)
      volume (-1) 1 := by
  simpa [eval_mul] using intervalIntegrable_jacobiComplexWeight_mul_poly hα hβ (P * Q)

section SobolevOrthogonality

/-- Orthogonality of the Sobolev Jacobi orthogonal sequence `Q_n = sobolevJacobiOrthogPoly`
with respect to `sobolevJacobiInner α β 1 ξ` for `-1 < α.re`, `-1 < β.re`, and `m ≠ n`. -/
theorem sobolevJacobiOrthogPoly_orthogonal {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re)
    (ξ : ℂ) {m n : ℕ} (hmn : m ≠ n) :
    sobolevJacobiInner α β 1 ξ (sobolevJacobiOrthogPoly ℂ α β ξ m)
      (sobolevJacobiOrthogPoly ℂ α β ξ n) = 0 := by
  rw [sobolevJacobiInner_def]
  cases m with
  | zero =>
    cases n with
    | zero => exact False.elim (hmn rfl)
    | succ l =>
      rw [sobolevJacobiOrthogPoly_zero, sobolevJacobiOrthogPoly_succ_eq_polarPrimitivePoly,
        eval_xi_polarPrimitivePoly, derivative_one]
      simp
  | succ k =>
    cases n with
    | zero =>
      rw [sobolevJacobiOrthogPoly_zero, sobolevJacobiOrthogPoly_succ_eq_polarPrimitivePoly,
        eval_xi_polarPrimitivePoly, derivative_one]
      simp
    | succ l =>
      rw [sobolevJacobiOrthogPoly_succ_eq_polarPrimitivePoly,
        sobolevJacobiOrthogPoly_succ_eq_polarPrimitivePoly, eval_xi_polarPrimitivePoly,
        mul_zero, zero_mul, zero_add, derivative_polarPrimitivePoly, derivative_polarPrimitivePoly]
      have hconst : (fun x : ℝ ↦
          (C ((k : ℂ) + 1) * monicJacobiPoly ℂ α β k).eval (x : ℂ) *
            (C ((l : ℂ) + 1) * monicJacobiPoly ℂ α β l).eval (x : ℂ) *
            jacobiComplexWeight α β x) =
          fun x : ℝ ↦ (((k : ℂ) + 1) * ((l : ℂ) + 1)) *
            ((monicJacobiPoly ℂ α β k).eval (x : ℂ) *
              (monicJacobiPoly ℂ α β l).eval (x : ℂ) * jacobiComplexWeight α β x) := by
        ext x
        simp only [eval_mul, eval_C]
        ring
      rw [hconst, intervalIntegral.integral_const_mul,
        integral_monicJacobiPoly_mul_eq_zero hα hβ (by omega : k ≠ l), mul_zero]

end SobolevOrthogonality

section PropositionOne

/-- Algebraic items (1), (2), (3), (5), and (6) of Proposition 1 for `monicJacobiPoly` over any
characteristic-zero field `K` under regularity. -/
theorem prop_jacobi_basic_alg (K : Type*) [Field K] [CharZero K] (α β : K) (n : ℕ)
    (hreg : ∀ m, n ≤ m → m ≤ 2 * n + 2 → α + β + (m : K) ≠ 0) :
    (monicJacobiPoly K α β (n + 1) =
        (X - C (monicJacobiRecBeta α β n)) * monicJacobiPoly K α β n -
          C (monicJacobiRecGamma α β n) * monicJacobiPoly K α β (n - 1)) ∧
      ((1 - X ^ 2) * (monicJacobiPoly K α β n).derivative =
        -C (n : K) * monicJacobiPoly K α β (n + 1) +
          C (monicJacobiStructBetaHat α β n) * monicJacobiPoly K α β n +
          C (monicJacobiStructGammaHat α β n) * monicJacobiPoly K α β (n - 1)) ∧
      (monicJacobiPoly K (α - 1) (β - 1) (n + 1) =
        monicJacobiPoly K α β (n + 1) +
          C (monicJacobiStructBetaTilde α β n) * monicJacobiPoly K α β n +
          C (monicJacobiStructGammaTilde α β n) * monicJacobiPoly K α β (n - 1)) ∧
      ((1 - X ^ 2) * (monicJacobiPoly K α β n).derivative.derivative +
        (C (β - α) - C (α + β + 2) * X) * (monicJacobiPoly K α β n).derivative =
        -C ((n : K) * (α + β + n + 1)) * monicJacobiPoly K α β n) ∧
      ((monicJacobiPoly K α β n).derivative =
        C (n : K) * monicJacobiPoly K (α + 1) (β + 1) (n - 1)) := by
  refine ⟨monicJacobiPoly_three_term α β n hreg, monicJacobiPoly_first_structure α β n hreg,
    monicJacobiPoly_second_structure α β n hreg, monicJacobiPoly_ode α β n, ?_⟩
  cases n with
  | zero => simp [monicJacobiPoly_zero]
  | succ m =>
    have hder := derivative_monicJacobiPoly_succ α β m fun k hk ↦ by
      convert hreg (k + m + 2) (by omega) (by omega) using 1
      push_cast
      ring
    simpa [Nat.cast_succ] using hder

/-- Complex-parameter Proposition 1 bundling items (1)–(6) for `monicJacobiPoly ℂ α β n` when
`-1 < α.re`, `-1 < β.re`, and the regularity denominators are nonzero. -/
theorem prop_jacobi_basic {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re) (n : ℕ)
    (hreg : ∀ m, n ≤ m → m ≤ 2 * n + 2 → α + β + (m : ℂ) ≠ 0) :
    (monicJacobiPoly ℂ α β (n + 1) =
        (X - C (monicJacobiRecBeta α β n)) * monicJacobiPoly ℂ α β n -
          C (monicJacobiRecGamma α β n) * monicJacobiPoly ℂ α β (n - 1)) ∧
      ((1 - X ^ 2) * (monicJacobiPoly ℂ α β n).derivative =
        -C (n : ℂ) * monicJacobiPoly ℂ α β (n + 1) +
          C (monicJacobiStructBetaHat α β n) * monicJacobiPoly ℂ α β n +
          C (monicJacobiStructGammaHat α β n) * monicJacobiPoly ℂ α β (n - 1)) ∧
      (monicJacobiPoly ℂ (α - 1) (β - 1) (n + 1) =
        monicJacobiPoly ℂ α β (n + 1) +
          C (monicJacobiStructBetaTilde α β n) * monicJacobiPoly ℂ α β n +
          C (monicJacobiStructGammaTilde α β n) * monicJacobiPoly ℂ α β (n - 1)) ∧
      (∫ x in (-1 : ℝ)..1,
          ((monicJacobiPoly ℂ α β n).eval (x : ℂ)) ^ 2 * jacobiComplexWeight α β x =
        (2 : ℂ) ^ (2 * (n : ℂ) + α + β + 1) * (n ! : ℂ) *
          Complex.Gamma (α + (n : ℂ) + 1) * Complex.Gamma (β + (n : ℂ) + 1) *
          Complex.Gamma (α + β + (n : ℂ) + 1) /
          (Complex.Gamma (α + β + 2 * (n : ℂ) + 1) *
            Complex.Gamma (α + β + 2 * (n : ℂ) + 2))) ∧
      ((1 - X ^ 2) * (monicJacobiPoly ℂ α β n).derivative.derivative +
        (C (β - α) - C (α + β + 2) * X) * (monicJacobiPoly ℂ α β n).derivative =
        -C ((n : ℂ) * (α + β + n + 1)) * monicJacobiPoly ℂ α β n) ∧
      ((monicJacobiPoly ℂ α β n).derivative =
        C (n : ℂ) * monicJacobiPoly ℂ (α + 1) (β + 1) (n - 1)) := by
  rcases prop_jacobi_basic_alg ℂ α β n hreg with ⟨h1, h2, h3, h5, h6⟩
  refine ⟨h1, h2, h3, integral_monicJacobiPoly_sq hα hβ n ?_, h5, h6⟩
  cases n with
  | zero =>
    right
    simpa using hreg 1 (by omega) (by omega)
  | succ m => left; exact Nat.succ_ne_zero m

end PropositionOne

section LemmaOne

/-- Cleared-denominator bridge between `polarJacobiPoly K α β ξ n` and
`monicJacobiPoly K (α - 1) (β - 1) (n + 1)` over any characteristic-zero field `K`. -/
theorem polarJacobiPoly_mul_X_sub_C_eq_sub {K : Type*} [Field K] [CharZero K]
    {α β : K} (ξ : K) (n : ℕ) (hreg : ∀ k < n + 1, (k : K) + n + α + β ≠ 0) :
    (X - C ξ) * polarJacobiPoly K α β ξ n =
      monicJacobiPoly K (α - 1) (β - 1) (n + 1) -
        C ((monicJacobiPoly K (α - 1) (β - 1) (n + 1)).eval ξ) := by
  set Q : K[X] := monicJacobiPoly K (α - 1) (β - 1) (n + 1) -
    C ((monicJacobiPoly K (α - 1) (β - 1) (n + 1)).eval ξ)
  have hQ_root : Q.IsRoot ξ := by simp [Q]
  obtain ⟨P, hP⟩ := Polynomial.dvd_iff_isRoot.mpr hQ_root
  have hreg' : ∀ k < n + 1, (k : K) + (n + 1 : ℕ) + (α - 1) + (β - 1) + 1 ≠ 0 := by
    intro k hk
    convert hreg k hk using 1
    push_cast
    ring
  have hder : Q.derivative = C ((n : K) + 1) * monicJacobiPoly K α β n := by
    dsimp only [Q]
    rw [derivative_sub, derivative_C, sub_zero, derivative_monicJacobiPoly_succ (α - 1) (β - 1) n
      hreg', sub_add_cancel, sub_add_cancel]
  have hL : polarDiffOp K ξ P = C ((n : K) + 1) * monicJacobiPoly K α β n := by
    rw [polarDiffOp_apply, ← hder, hP, derivative_mul, derivative_sub, derivative_X, derivative_C,
      sub_zero, one_mul]
  have hPeq := eq_polarJacobiPoly_of_polarDiffOp hL
  rw [← hPeq, ← hP]

/-- Pointwise divided form of `polarJacobiPoly_mul_X_sub_C_eq_sub` for `z ≠ ξ`. -/
theorem polarJacobiPoly_eval_eq_div {K : Type*} [Field K] [CharZero K]
    {α β ξ z : K} (n : ℕ) (hz : z ≠ ξ) (hreg : ∀ k < n + 1, (k : K) + n + α + β ≠ 0) :
    (polarJacobiPoly K α β ξ n).eval z =
      ((monicJacobiPoly K (α - 1) (β - 1) (n + 1)).eval z -
        (monicJacobiPoly K (α - 1) (β - 1) (n + 1)).eval ξ) / (z - ξ) := by
  have hev := congrArg (eval z) (polarJacobiPoly_mul_X_sub_C_eq_sub ξ n hreg)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hev
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hz) (by linear_combination hev)

/-- Cleared polynomial derivative-combination representation of `(X - C ξ) * polarJacobiPoly`. -/
theorem polarJacobiPoly_eq_deriv_combination_cleared {K : Type*} [Field K] [CharZero K]
    {α β : K} (ξ : K) (n : ℕ) (hreg : ∀ m, n ≤ m → m ≤ 2 * n → α + β + (m : K) ≠ 0) :
    C (α + β + (n : K)) * ((X - C ξ) * polarJacobiPoly K α β ξ n) =
      (X - C ξ) * ((X + C ξ) * (monicJacobiPoly K α β n).derivative +
          C (α + β) * monicJacobiPoly K α β n) +
        C (ξ ^ 2 - 1) * ((monicJacobiPoly K α β n).derivative -
          C ((monicJacobiPoly K α β n).derivative.eval ξ)) +
        C (α - β + ξ * (α + β)) * (monicJacobiPoly K α β n -
          C ((monicJacobiPoly K α β n).eval ξ)) := by
  have hreg1 : ∀ k < n + 1, (k : K) + n + α + β ≠ 0 := fun k hk ↦ by
    convert hreg (k + n) (by omega) (by omega) using 1
    push_cast
    ring
  have hsub := polarJacobiPoly_mul_X_sub_C_eq_sub ξ n hreg1
  have hsh := monicJacobiPoly_deriv_shift_lower α β n hreg
  have hsh' : C (α + β + (n : K)) * monicJacobiPoly K (α - 1) (β - 1) (n + 1) =
      -((1 - X ^ 2) * (monicJacobiPoly K α β n).derivative +
        (C (β - α) - C (α + β) * X) * monicJacobiPoly K α β n) := by
    linear_combination hsh
  have hsh_ev := congrArg (eval ξ) hsh'
  simp only [eval_neg, eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C] at hsh_ev
  rw [hsub, mul_sub, hsh', ← map_mul, hsh_ev]
  simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_one]
  ring

/-- Pointwise divided derivative-combination formula for `polarJacobiPoly K α β ξ n` at `z ≠ ξ`. -/
theorem polarJacobiPoly_eq_deriv_combination {K : Type*} [Field K] [CharZero K]
    {α β ξ z : K} (n : ℕ) (hz : z ≠ ξ)
    (hreg : ∀ m, n ≤ m → m ≤ 2 * n → α + β + (m : K) ≠ 0) :
    (polarJacobiPoly K α β ξ n).eval z =
      1 / (α + β + (n : K)) *
        ((z + ξ) * (monicJacobiPoly K α β n).derivative.eval z +
          (ξ ^ 2 - 1) / (z - ξ) * ((monicJacobiPoly K α β n).derivative.eval z -
            (monicJacobiPoly K α β n).derivative.eval ξ) +
          (α + β) * (monicJacobiPoly K α β n).eval z +
          (α - β + ξ * (α + β)) / (z - ξ) * ((monicJacobiPoly K α β n).eval z -
            (monicJacobiPoly K α β n).eval ξ)) := by
  have hden : α + β + (n : K) ≠ 0 := hreg n le_rfl (by omega)
  have hzx : z - ξ ≠ 0 := sub_ne_zero.mpr hz
  have hev := congrArg (eval z) (polarJacobiPoly_eq_deriv_combination_cleared ξ n hreg)
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X] at hev
  field_simp [hden, hzx]
  linear_combination hev

/-- Structure-relation bridge expressing `(X - C ξ) * polarJacobiPoly K α β ξ n` in terms of
`monicJacobiPoly K α β (n + 1)`, `n`, and `n - 1`. -/
theorem polarJacobiPoly_mul_X_sub_C_eq_structure {K : Type*} [Field K] [CharZero K]
    {α β : K} (ξ : K) (n : ℕ) (hreg : ∀ m, n ≤ m → m ≤ 2 * n + 2 → α + β + (m : K) ≠ 0) :
    (X - C ξ) * polarJacobiPoly K α β ξ n =
      monicJacobiPoly K α β (n + 1) +
        C (monicJacobiStructBetaTilde α β n) * monicJacobiPoly K α β n +
        C (monicJacobiStructGammaTilde α β n) * monicJacobiPoly K α β (n - 1) -
        C ((monicJacobiPoly K (α - 1) (β - 1) (n + 1)).eval ξ) := by
  have hreg1 : ∀ k < n + 1, (k : K) + n + α + β ≠ 0 := fun k hk ↦ by
    convert hreg (k + n) (by omega) (by omega) using 1
    push_cast
    ring
  rw [polarJacobiPoly_mul_X_sub_C_eq_sub ξ n hreg1, monicJacobiPoly_second_structure α β n hreg]

end LemmaOne

section TheoremOne

/-- Orthogonality of `L_ξ(P_n)` against `monicJacobiPoly ℂ α β m` on `(-1, 1)` for `-1 < α.re`
and `-1 < β.re`. -/
theorem integral_polarDiffOp_mul_monicJacobiPoly {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re)
    (ξ : ℂ) (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        (polarDiffOp ℂ ξ (polarJacobiPoly ℂ α β ξ n)).eval (x : ℂ) *
          (monicJacobiPoly ℂ α β m).eval (x : ℂ) * jacobiComplexWeight α β x =
      if m = n then
        ((n : ℂ) + 1) * ∫ x in (-1 : ℝ)..1,
          ((monicJacobiPoly ℂ α β n).eval (x : ℂ)) ^ 2 * jacobiComplexWeight α β x
      else 0 := by
  rw [polarDiffOp_polarJacobiPoly]
  have hconst : (fun x : ℝ ↦
      (C ((n : ℂ) + 1) * monicJacobiPoly ℂ α β n).eval (x : ℂ) *
        (monicJacobiPoly ℂ α β m).eval (x : ℂ) * jacobiComplexWeight α β x) =
      fun x : ℝ ↦ ((n : ℂ) + 1) * ((monicJacobiPoly ℂ α β n).eval (x : ℂ) *
        (monicJacobiPoly ℂ α β m).eval (x : ℂ) * jacobiComplexWeight α β x) := by
    ext x
    simp only [eval_mul, eval_C]
    ring
  rw [hconst, intervalIntegral.integral_const_mul]
  split_ifs with hmn
  · subst hmn
    simp only [sq]
  · rw [integral_monicJacobiPoly_mul_eq_zero hα hβ (Ne.symm hmn), mul_zero]

/-- Explicit Gamma-function formula for the diagonal case `m = n` of
`integral_polarDiffOp_mul_monicJacobiPoly` when `n ≠ 0 ∨ α + β + 1 ≠ 0`. -/
theorem integral_polarDiffOp_mul_monicJacobiPoly_self_eq_gamma {α β : ℂ}
    (hα : -1 < α.re) (hβ : -1 < β.re) (ξ : ℂ) (n : ℕ) (hn : n ≠ 0 ∨ α + β + 1 ≠ 0) :
    ∫ x in (-1 : ℝ)..1,
        (polarDiffOp ℂ ξ (polarJacobiPoly ℂ α β ξ n)).eval (x : ℂ) *
          (monicJacobiPoly ℂ α β n).eval (x : ℂ) * jacobiComplexWeight α β x =
      ((n : ℂ) + 1) * ((2 : ℂ) ^ (2 * (n : ℂ) + α + β + 1) * (n ! : ℂ) *
        Complex.Gamma (α + (n : ℂ) + 1) * Complex.Gamma (β + (n : ℂ) + 1) *
        Complex.Gamma (α + β + (n : ℂ) + 1) /
        (Complex.Gamma (α + β + 2 * (n : ℂ) + 1) *
          Complex.Gamma (α + β + 2 * (n : ℂ) + 2))) := by
  rw [integral_polarDiffOp_mul_monicJacobiPoly hα hβ ξ n n, ite_eq_left_iff.mpr (by simp),
    integral_monicJacobiPoly_sq hα hβ n hn]

/-- Exact 6-case moment integral of `(x - ξ) P_n(x) P_m^{(α, β)}(x)` against the Jacobi weight
on `(-1, 1)` for `1 < n`, `-1 < α.re`, and `-1 < β.re`. -/
theorem integral_sub_xi_mul_polarJacobiPoly_mul_monicJacobiPoly {α β : ℂ}
    (hα : -1 < α.re) (hβ : -1 < β.re) (ξ : ℂ) {n : ℕ} (hn : 1 < n) (m : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        ((x : ℂ) - ξ) * (polarJacobiPoly ℂ α β ξ n).eval (x : ℂ) *
          (monicJacobiPoly ℂ α β m).eval (x : ℂ) * jacobiComplexWeight α β x =
      if m = 0 then
        -((2 : ℂ) ^ (α + β + 1) * Complex.Gamma (α + 1) * Complex.Gamma (β + 1) /
          Complex.Gamma (α + β + 2) *
          (monicJacobiPoly ℂ (α - 1) (β - 1) (n + 1)).eval ξ)
      else if m = n - 1 then
        monicJacobiStructGammaTilde α β n * ∫ x in (-1 : ℝ)..1,
          ((monicJacobiPoly ℂ α β (n - 1)).eval (x : ℂ)) ^ 2 * jacobiComplexWeight α β x
      else if m = n then
        monicJacobiStructBetaTilde α β n * ∫ x in (-1 : ℝ)..1,
          ((monicJacobiPoly ℂ α β n).eval (x : ℂ)) ^ 2 * jacobiComplexWeight α β x
      else if m = n + 1 then
        ∫ x in (-1 : ℝ)..1,
          ((monicJacobiPoly ℂ α β (n + 1)).eval (x : ℂ)) ^ 2 * jacobiComplexWeight α β x
      else 0 := by
  have hreg : ∀ k, n ≤ k → k ≤ 2 * n + 2 → α + β + (k : ℂ) ≠ 0 := fun k hk _ h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    linarith
  have hstr := polarJacobiPoly_mul_X_sub_C_eq_structure ξ n hreg
  let P := monicJacobiPoly ℂ α β
  let c0 := (monicJacobiPoly ℂ (α - 1) (β - 1) (n + 1)).eval ξ
  have hfn : (fun x : ℝ ↦ ((x : ℂ) - ξ) * (polarJacobiPoly ℂ α β ξ n).eval (x : ℂ) *
      (P m).eval (x : ℂ) * jacobiComplexWeight α β x) =
      fun x : ℝ ↦
        ((P (n + 1)).eval (x : ℂ) * (P m).eval (x : ℂ) * jacobiComplexWeight α β x +
          monicJacobiStructBetaTilde α β n *
            ((P n).eval (x : ℂ) * (P m).eval (x : ℂ) * jacobiComplexWeight α β x)) +
          (monicJacobiStructGammaTilde α β n *
            ((P (n - 1)).eval (x : ℂ) * (P m).eval (x : ℂ) * jacobiComplexWeight α β x) -
          c0 * ((P 0).eval (x : ℂ) * (P m).eval (x : ℂ) * jacobiComplexWeight α β x)) := by
    ext x
    have hev := congrArg (eval (x : ℂ)) hstr
    simp only [eval_sub, eval_add, eval_mul, eval_X, eval_C] at hev
    simp only [P, c0, monicJacobiPoly_zero, eval_one]
    linear_combination (P m).eval (x : ℂ) * jacobiComplexWeight α β x * hev
  have hi1 := intervalIntegrable_poly_mul_poly hα hβ (P (n + 1)) (P m)
  have hi2 := (intervalIntegrable_poly_mul_poly hα hβ (P n) (P m)).const_mul
    (monicJacobiStructBetaTilde α β n)
  have hi3 := (intervalIntegrable_poly_mul_poly hα hβ (P (n - 1)) (P m)).const_mul
    (monicJacobiStructGammaTilde α β n)
  have hi4 := (intervalIntegrable_poly_mul_poly hα hβ (P 0) (P m)).const_mul c0
  rw [hfn, intervalIntegral.integral_add (hi1.add hi2) (hi3.sub hi4),
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_sub hi3 hi4,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hort {k : ℕ} (hk : k ≠ m) :
      ∫ x in (-1 : ℝ)..1, (P k).eval (x : ℂ) * (P m).eval (x : ℂ) *
        jacobiComplexWeight α β x = 0 :=
    integral_monicJacobiPoly_mul_eq_zero hα hβ hk
  split_ifs with hm0 hmn1 hmn hmn2
  · rw [hort (by omega : n + 1 ≠ m), hort (by omega : n ≠ m), hort (by omega : n - 1 ≠ m)]
    subst hm0
    have h0 := integral_monicJacobiPoly_zero_sq hα hβ
    simp only [sq] at h0
    rw [show ∫ x in (-1 : ℝ)..1, (P 0).eval (x : ℂ) * (P 0).eval (x : ℂ) *
        jacobiComplexWeight α β x = _ from h0]
    ring
  · rw [hort (by omega : n + 1 ≠ m), hort (by omega : n ≠ m), hort (by omega : 0 ≠ m)]
    subst hmn1
    simp [P, sq]
  · rw [hort (by omega : n + 1 ≠ m), hort (by omega : n - 1 ≠ m), hort (by omega : 0 ≠ m)]
    subst hmn
    simp [P, sq]
  · rw [hort (by omega : n ≠ m), hort (by omega : n - 1 ≠ m), hort (by omega : 0 ≠ m)]
    subst hmn2
    simp [P, sq]
  · rw [hort (by omega : n + 1 ≠ m), hort (by omega : n ≠ m), hort (by omega : n - 1 ≠ m),
      hort (by omega : 0 ≠ m)]
    ring

end TheoremOne

section TheoremTwo

/-- Degree-zero polar Jacobi three-term relation (`P_{-1} = 0`) over any characteristic-zero
field `K` under regularity `α + β + m ≠ 0` for `m ∈ {0, 1, 2}`. -/
theorem polarJacobiPoly_three_term_zero {K : Type*} [Field K] [CharZero K]
    (α β ξ : K) (hreg : ∀ m : ℕ, 0 ≤ m → m ≤ 2 → α + β + (m : K) ≠ 0) :
    polarJacobiPoly K α β ξ 1 =
      (X + C (polarJacobiRecA α β 0)) * polarJacobiPoly K α β ξ 0 +
        C ((monicJacobiPoly K (α - 1) (β - 1) 1).eval ξ) := by
  have h0 : α + β ≠ 0 := by simpa using hreg 0 le_rfl (by omega)
  have h2 : α + β + 2 ≠ 0 := by simpa using hreg 2 (by omega) (by omega)
  have h0' : (α - 1) + (β - 1) + 2 ≠ 0 := by convert h0 using 1; ring
  rw [polarJacobiPoly_one α β ξ h2, polarJacobiPoly_zero, monicJacobiPoly_one (α - 1) (β - 1) h0',
    polarJacobiRecA_def]
  simp only [Nat.cast_zero, mul_zero, add_zero, mul_one, eval_add, eval_X, eval_C]
  rw [add_assoc X, ← C_add]
  congr 2
  field_simp [h0, h2]
  ring

/-- Three-term recurrence relation for `polarJacobiPoly K α β ξ (m + 2)` over any
characteristic-zero field `K` under regularity. -/
theorem polarJacobiPoly_three_term_succ {K : Type*} [Field K] [CharZero K]
    (α β ξ : K) (m : ℕ)
    (hreg : ∀ j, m + 1 ≤ j → j ≤ 2 * m + 4 → α + β + (j : K) ≠ 0) :
    polarJacobiPoly K α β ξ (m + 2) =
      (X + C (polarJacobiRecA α β (m + 1))) * polarJacobiPoly K α β ξ (m + 1) +
        C (polarJacobiRecB α β (m + 1)) * polarJacobiPoly K α β ξ m +
        C ((monicJacobiPoly K (α - 1) (β - 1) (m + 2)).eval ξ) := by
  symm
  refine eq_polarJacobiPoly_of_polarDiffOp ?_
  set n : ℕ := m + 1
  set s : K := α + β + 2 * (n : K)
  have hsm1 : s - 1 ≠ 0 := by
    convert hreg (2 * m + 1) (by omega) (by omega) using 1
    dsimp only [s, n]; push_cast; ring
  have hs0 : s ≠ 0 := by
    convert hreg (2 * m + 2) (by omega) (by omega) using 1
    dsimp only [s, n]; push_cast; ring
  have hs1 : s + 1 ≠ 0 := by
    convert hreg (2 * m + 3) (by omega) (by omega) using 1
    dsimp only [s, n]; push_cast; ring
  have hs2 : s + 2 ≠ 0 := by
    convert hreg (2 * m + 4) (by omega) (by omega) using 1
    dsimp only [s, n]; push_cast; ring
  have hstr := polarJacobiPoly_mul_X_sub_C_eq_structure ξ n hreg
  have hrec := monicJacobiPoly_three_term α β n hreg
  rw [show n - 1 = m from Nat.add_sub_cancel m 1] at hstr hrec
  have hL_prod :
      polarDiffOp K ξ ((X + C (polarJacobiRecA α β n)) * polarJacobiPoly K α β ξ n) =
        (X + C (polarJacobiRecA α β n)) * (C ((n : K) + 1) * monicJacobiPoly K α β n) +
          (X - C ξ) * polarJacobiPoly K α β ξ n := by
    have hL1 := polarDiffOp_polarJacobiPoly (K := K) α β ξ n
    rw [polarDiffOp_apply] at hL1 ⊢
    rw [derivative_mul, derivative_add, derivative_X, derivative_C, add_zero, one_mul]
    linear_combination (X + C (polarJacobiRecA α β n)) * hL1
  have hL_prev :
      polarDiffOp K ξ (C (polarJacobiRecB α β n) * polarJacobiPoly K α β ξ m) =
        C (polarJacobiRecB α β n * ((m : K) + 1)) * monicJacobiPoly K α β m := by
    have hL0 := polarDiffOp_polarJacobiPoly (K := K) α β ξ m
    rw [polarDiffOp_apply] at hL0 ⊢
    rw [derivative_C_mul, map_mul]
    linear_combination C (polarJacobiRecB α β n) * hL0
  have hL_const :
      polarDiffOp K ξ (C ((monicJacobiPoly K (α - 1) (β - 1) (m + 2)).eval ξ)) =
        C ((monicJacobiPoly K (α - 1) (β - 1) (m + 2)).eval ξ) := by
    simp [polarDiffOp_apply]
  have hA : ((n : K) + 1) * (monicJacobiRecBeta α β n + polarJacobiRecA α β n) +
      monicJacobiStructBetaTilde α β n = 0 := by
    rw [monicJacobiRecBeta_def, polarJacobiRecA_def, monicJacobiStructBetaTilde_def]
    change ((n : K) + 1) * ((β ^ 2 - α ^ 2) / (s * (s + 2)) +
        (α + β - 2) * (α - β) / (s * (s + 2))) +
      (2 * (n : K) + 2) * (α - β) / (s * (s + 2)) = 0
    field_simp [hs0, hs2]
    ring
  have hB : ((n : K) + 1) * monicJacobiRecGamma α β n +
      monicJacobiStructGammaTilde α β n + ((m : K) + 1) * polarJacobiRecB α β n = 0 := by
    rw [monicJacobiRecGamma_def, monicJacobiStructGammaTilde_def, polarJacobiRecB_def]
    change ((n : K) + 1) * (4 * (n : K) * (α + n) * (β + n) * (α + β + n) /
        ((s - 1) * s ^ 2 * (s + 1))) +
      -(4 * (n : K) * ((n : K) + 1) * (α + n) * (β + n)) / ((s - 1) * s ^ 2 * (s + 1)) +
      ((m : K) + 1) * (-(4 * ((n : K) + 1) * (α + n) * (β + n) * (α + β + n - 1)) /
        ((s - 1) * s ^ 2 * (s + 1))) = 0
    field_simp [hsm1, hs0, hs1]
    dsimp only [n]
    push_cast
    ring
  have hCA : C (((n : K) + 1) * (monicJacobiRecBeta α β n + polarJacobiRecA α β n) +
      monicJacobiStructBetaTilde α β n) = 0 := by rw [hA, map_zero]
  have hCB : C (((n : K) + 1) * monicJacobiRecGamma α β n +
      monicJacobiStructGammaTilde α β n + ((m : K) + 1) * polarJacobiRecB α β n) = 0 := by
    rw [hB, map_zero]
  rw [map_add, map_add, hL_prod, hL_prev, hL_const, hstr]
  rw [show (m + 2 : ℕ) = n + 1 from rfl,
    show ((n + 1 : ℕ) : K) + 1 = (n : K) + 1 + 1 by push_cast; ring]
  simp only [map_add, map_mul, map_one] at hCA hCB ⊢
  linear_combination -(C (n : K) + 1) * hrec + hCA * monicJacobiPoly K α β n +
    hCB * monicJacobiPoly K α β m

/-- Differential expansion identity (`eq:thm2-1`) for any linear combination
`(X - C ξ) * P_n = ∑_{k=0}^{n+1} ν_k P_k` under `polarDiffOp K ξ`. -/
theorem polarDiffOp_mul_X_sub_C_expansion {K : Type*} [Field K] [CharZero K]
    {α β ξ : K} {n : ℕ} {ν : ℕ → K}
    (hν : (X - C ξ) * polarJacobiPoly K α β ξ n =
      ∑ k ∈ range (n + 2), C (ν k) * polarJacobiPoly K α β ξ k) :
    (X - C ξ) * (polarJacobiPoly K α β ξ n + C ((n : K) + 1) * monicJacobiPoly K α β n) =
      ∑ k ∈ range (n + 2), C (ν k) * polarDiffOp K ξ (polarJacobiPoly K α β ξ k) := by
  have hL := congrArg (polarDiffOp K ξ) hν
  rw [map_sum] at hL
  have hLHS : polarDiffOp K ξ ((X - C ξ) * polarJacobiPoly K α β ξ n) =
      (X - C ξ) * (polarJacobiPoly K α β ξ n + C ((n : K) + 1) * monicJacobiPoly K α β n) := by
    have hP := polarDiffOp_polarJacobiPoly (K := K) α β ξ n
    rw [polarDiffOp_apply] at hP ⊢
    rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    linear_combination (X - C ξ) * hP
  have hRHS :
      ∑ k ∈ range (n + 2), polarDiffOp K ξ (C (ν k) * polarJacobiPoly K α β ξ k) =
      ∑ k ∈ range (n + 2), C (ν k) * polarDiffOp K ξ (polarJacobiPoly K α β ξ k) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul, map_smul, Polynomial.smul_eq_C_mul]
  exact hLHS.symm.trans (hL.trans hRHS)

/-- Orthogonality contraction (`eq:thm2-2`) for `0 ≤ m ≤ n` against `monicJacobiPoly ℂ α β m`. -/
theorem integral_polarDiffOp_expansion_mul_monicJacobiPoly {α β : ℂ}
    (hα : -1 < α.re) (hβ : -1 < β.re) (ξ : ℂ) {n m : ℕ} (hmn : m ≤ n) (ν : ℕ → ℂ) :
    ∑ k ∈ range (n + 2), ν k * ∫ x in (-1 : ℝ)..1,
        (polarDiffOp ℂ ξ (polarJacobiPoly ℂ α β ξ k)).eval (x : ℂ) *
          (monicJacobiPoly ℂ α β m).eval (x : ℂ) * jacobiComplexWeight α β x =
      ν m * ((m : ℂ) + 1) * ∫ x in (-1 : ℝ)..1,
        ((monicJacobiPoly ℂ α β m).eval (x : ℂ)) ^ 2 * jacobiComplexWeight α β x := by
  simp_rw [integral_polarDiffOp_mul_monicJacobiPoly hα hβ ξ m]
  rw [sum_eq_single m]
  · simp [mul_assoc]
  · intro k _ hkm
    simp [Ne.symm hkm]
  · intro hm
    exact False.elim (hm (mem_range.mpr (by omega)))

/-- Moment formula (`eq:thm2-3`) for
`I_{n,m} = ∫_{-1}^1 (x - ξ) P_m^{(α, β)}(x) (P_n(x) + (n + 1) P_n^{(α, β)}(x)) w(x) dx`
when `1 < n` and `m ≤ n`. -/
theorem integral_sub_xi_mul_polarDiffOp_add_mul_monicJacobiPoly {α β : ℂ}
    (hα : -1 < α.re) (hβ : -1 < β.re) (ξ : ℂ) {n m : ℕ} (hn : 1 < n) (hmn : m ≤ n) :
    ∫ x in (-1 : ℝ)..1,
        ((x : ℂ) - ξ) * (monicJacobiPoly ℂ α β m).eval (x : ℂ) *
          ((polarJacobiPoly ℂ α β ξ n).eval (x : ℂ) +
            ((n : ℂ) + 1) * (monicJacobiPoly ℂ α β n).eval (x : ℂ)) *
          jacobiComplexWeight α β x =
      if m = 0 then
        -((2 : ℂ) ^ (α + β + 1) * (monicJacobiPoly ℂ (α - 1) (β - 1) (n + 1)).eval ξ *
          (Complex.Gamma (α + 1) * Complex.Gamma (β + 1) / Complex.Gamma (α + β + 2)))
      else if m = n - 1 then
        -(monicJacobiStructGammaTilde α β n * (α + β + (n : ℂ) - 1)) *
          ∫ x in (-1 : ℝ)..1,
            ((monicJacobiPoly ℂ α β (n - 1)).eval (x : ℂ)) ^ 2 * jacobiComplexWeight α β x
      else if m = n then
        ((2 - α - β) / 2 * monicJacobiStructBetaTilde α β n - ξ * ((n : ℂ) + 1)) *
          ∫ x in (-1 : ℝ)..1,
            ((monicJacobiPoly ℂ α β n).eval (x : ℂ)) ^ 2 * jacobiComplexWeight α β x
      else 0 := by
  let P := monicJacobiPoly ℂ α β
  have hfn : (fun x : ℝ ↦ ((x : ℂ) - ξ) * (P m).eval (x : ℂ) *
      ((polarJacobiPoly ℂ α β ξ n).eval (x : ℂ) + ((n : ℂ) + 1) * (P n).eval (x : ℂ)) *
      jacobiComplexWeight α β x) =
      fun x : ℝ ↦
        ((x : ℂ) - ξ) * (polarJacobiPoly ℂ α β ξ n).eval (x : ℂ) * (P m).eval (x : ℂ) *
          jacobiComplexWeight α β x +
        ((n : ℂ) + 1) * (((x : ℂ) - ξ) * (P m).eval (x : ℂ) * (P n).eval (x : ℂ) *
          jacobiComplexWeight α β x) := by
    ext x
    ring
  have hiA : IntervalIntegrable (fun x : ℝ ↦ ((x : ℂ) - ξ) *
      (polarJacobiPoly ℂ α β ξ n).eval (x : ℂ) * (P m).eval (x : ℂ) *
      jacobiComplexWeight α β x) volume (-1) 1 := by
    convert intervalIntegrable_poly_mul_poly hα hβ ((X - C ξ) * polarJacobiPoly ℂ α β ξ n) (P m)
      using 1
    ext x
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_assoc]
  have hiB : IntervalIntegrable (fun x : ℝ ↦ ((n : ℂ) + 1) *
      (((x : ℂ) - ξ) * (P m).eval (x : ℂ) * (P n).eval (x : ℂ) *
      jacobiComplexWeight α β x)) volume (-1) 1 := by
    convert (intervalIntegrable_poly_mul_poly hα hβ ((X - C ξ) * P m) (P n)).const_mul
      ((n : ℂ) + 1) using 1
    ext x
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_assoc]
  rw [hfn, intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const_mul,
    integral_sub_xi_mul_polarJacobiPoly_mul_monicJacobiPoly hα hβ ξ hn m]
  have hreg_j : ∀ k : ℕ, 2 ≤ k → α + β + (k : ℂ) ≠ 0 := fun k hk h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hreg_all : ∀ k, n ≤ k → k ≤ 2 * n + 2 → α + β + (k : ℂ) ≠ 0 :=
    fun k hk _ ↦ hreg_j k (by omega)
  have hrec := monicJacobiPoly_three_term α β n hreg_all
  have hsub_n : (X - C ξ) * P n = P (n + 1) + C (monicJacobiRecBeta α β n - ξ) * P n +
      C (monicJacobiRecGamma α β n) * P (n - 1) := by
    simp only [P, map_sub] at hrec ⊢
    linear_combination -hrec
  have hJ_self : ∫ x in (-1 : ℝ)..1, ((x : ℂ) - ξ) * (P n).eval (x : ℂ) * (P n).eval (x : ℂ) *
      jacobiComplexWeight α β x =
      (monicJacobiRecBeta α β n - ξ) *
        ∫ x in (-1 : ℝ)..1, ((P n).eval (x : ℂ)) ^ 2 * jacobiComplexWeight α β x := by
    have hfn' : (fun x : ℝ ↦ ((x : ℂ) - ξ) * (P n).eval (x : ℂ) * (P n).eval (x : ℂ) *
        jacobiComplexWeight α β x) =
        fun x : ℝ ↦
          ((P (n + 1)).eval (x : ℂ) * (P n).eval (x : ℂ) * jacobiComplexWeight α β x +
            (monicJacobiRecBeta α β n - ξ) *
              ((P n).eval (x : ℂ) * (P n).eval (x : ℂ) * jacobiComplexWeight α β x)) +
          monicJacobiRecGamma α β n *
            ((P (n - 1)).eval (x : ℂ) * (P n).eval (x : ℂ) * jacobiComplexWeight α β x) := by
      ext x
      have hev := congrArg (eval (x : ℂ)) hsub_n
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C] at hev
      linear_combination (P n).eval (x : ℂ) * jacobiComplexWeight α β x * hev
    have h1 := intervalIntegrable_poly_mul_poly hα hβ (P (n + 1)) (P n)
    have h2 := (intervalIntegrable_poly_mul_poly hα hβ (P n) (P n)).const_mul
      (monicJacobiRecBeta α β n - ξ)
    have h3 := (intervalIntegrable_poly_mul_poly hα hβ (P (n - 1)) (P n)).const_mul
      (monicJacobiRecGamma α β n)
    rw [hfn', intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_monicJacobiPoly_mul_eq_zero hα hβ (by omega : n + 1 ≠ n),
      integral_monicJacobiPoly_mul_eq_zero hα hβ (by omega : n - 1 ≠ n)]
    simp [sq]
  have hJ_prev : ∫ x in (-1 : ℝ)..1,
      ((x : ℂ) - ξ) * (P (n - 1)).eval (x : ℂ) * (P n).eval (x : ℂ) *
        jacobiComplexWeight α β x =
      monicJacobiRecGamma α β n *
        ∫ x in (-1 : ℝ)..1, ((P (n - 1)).eval (x : ℂ)) ^ 2 * jacobiComplexWeight α β x := by
    have hfn' : (fun x : ℝ ↦ ((x : ℂ) - ξ) * (P (n - 1)).eval (x : ℂ) * (P n).eval (x : ℂ) *
        jacobiComplexWeight α β x) =
        fun x : ℝ ↦
          ((P (n + 1)).eval (x : ℂ) * (P (n - 1)).eval (x : ℂ) * jacobiComplexWeight α β x +
            (monicJacobiRecBeta α β n - ξ) *
              ((P n).eval (x : ℂ) * (P (n - 1)).eval (x : ℂ) * jacobiComplexWeight α β x)) +
          monicJacobiRecGamma α β n *
            ((P (n - 1)).eval (x : ℂ) * (P (n - 1)).eval (x : ℂ) *
              jacobiComplexWeight α β x) := by
      ext x
      have hev := congrArg (eval (x : ℂ)) hsub_n
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C] at hev
      linear_combination (P (n - 1)).eval (x : ℂ) * jacobiComplexWeight α β x * hev
    have h1 := intervalIntegrable_poly_mul_poly hα hβ (P (n + 1)) (P (n - 1))
    have h2 := (intervalIntegrable_poly_mul_poly hα hβ (P n) (P (n - 1))).const_mul
      (monicJacobiRecBeta α β n - ξ)
    have h3 := (intervalIntegrable_poly_mul_poly hα hβ (P (n - 1)) (P (n - 1))).const_mul
      (monicJacobiRecGamma α β n)
    rw [hfn', intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_monicJacobiPoly_mul_eq_zero hα hβ (by omega : n + 1 ≠ n - 1),
      integral_monicJacobiPoly_mul_eq_zero hα hβ (by omega : n ≠ n - 1)]
    simp [sq]
  have hJ_lt (hm_lt : m < n - 1) :
      ∫ x in (-1 : ℝ)..1, ((x : ℂ) - ξ) * (P m).eval (x : ℂ) * (P n).eval (x : ℂ) *
        jacobiComplexWeight α β x = 0 := by
    have hdeg : ((X - C ξ) * P m).degree < (n : WithBot ℕ) := by
      have h1 : (X - C ξ : ℂ[X]).degree ≤ 1 := degree_X_sub_C_le ξ
      have h2 : (P m).degree ≤ (m : WithBot ℕ) := by
        dsimp only [P]
        rw [monicJacobiPoly_def]
        exact (degree_mul_le _ _).trans
          ((add_le_add degree_C_le (degree_jacobiPoly_le ℂ α β m)).trans (by simp))
      refine (degree_mul_le _ _).trans_lt ((add_le_add h1 h2).trans_lt ?_)
      norm_cast
      omega
    have heq := integral_poly_mul_monicJacobiPoly_eq_zero hα hβ n hdeg
    simpa [eval_mul, eval_sub, eval_X, eval_C, mul_assoc] using heq
  set s : ℂ := α + β + 2 * (n : ℂ)
  have hsm1 : s - 1 ≠ 0 := by
    convert hreg_j (2 * n - 1) (by omega) using 1
    dsimp only [s]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
  have hs0 : s ≠ 0 := by convert hreg_j (2 * n) (by omega) using 1; dsimp only [s]; push_cast; ring
  have hs1 : s + 1 ≠ 0 := by
    convert hreg_j (2 * n + 1) (by omega) using 1; dsimp only [s]; push_cast; ring
  have hs2 : s + 2 ≠ 0 := by
    convert hreg_j (2 * n + 2) (by omega) using 1; dsimp only [s]; push_cast; ring
  split_ifs with hm0 hmn1 hmn hmn2
  · rw [hJ_lt (by omega), mul_zero, add_zero]
    ring
  · rw [hmn1, hJ_prev]
    have hcoef : monicJacobiStructGammaTilde α β n + ((n : ℂ) + 1) * monicJacobiRecGamma α β n =
        -(monicJacobiStructGammaTilde α β n * (α + β + (n : ℂ) - 1)) := by
      rw [monicJacobiStructGammaTilde_def, monicJacobiRecGamma_def]
      change -(4 * (n : ℂ) * ((n : ℂ) + 1) * (α + n) * (β + n)) / ((s - 1) * s ^ 2 * (s + 1)) +
          ((n : ℂ) + 1) * (4 * (n : ℂ) * (α + n) * (β + n) * (α + β + n) /
            ((s - 1) * s ^ 2 * (s + 1))) =
        -(-(4 * (n : ℂ) * ((n : ℂ) + 1) * (α + n) * (β + n)) / ((s - 1) * s ^ 2 * (s + 1)) *
          (α + β + (n : ℂ) - 1))
      field_simp [hsm1, hs0, hs1]
      ring
    linear_combination (∫ x in (-1 : ℝ)..1,
      ((P (n - 1)).eval (x : ℂ)) ^ 2 * jacobiComplexWeight α β x) * hcoef
  · rw [hmn, hJ_self]
    have hcoef : monicJacobiStructBetaTilde α β n +
          ((n : ℂ) + 1) * (monicJacobiRecBeta α β n - ξ) =
        (2 - α - β) / 2 * monicJacobiStructBetaTilde α β n - ξ * ((n : ℂ) + 1) := by
      rw [monicJacobiStructBetaTilde_def, monicJacobiRecBeta_def]
      change (2 * (n : ℂ) + 2) * (α - β) / (s * (s + 2)) +
          ((n : ℂ) + 1) * ((β ^ 2 - α ^ 2) / (s * (s + 2)) - ξ) =
        (2 - α - β) / 2 * ((2 * (n : ℂ) + 2) * (α - β) / (s * (s + 2))) - ξ * ((n : ℂ) + 1)
      field_simp [hs0, hs2]
      ring
    linear_combination (∫ x in (-1 : ℝ)..1,
      ((P n).eval (x : ℂ)) ^ 2 * jacobiComplexWeight α β x) * hcoef
  · omega
  · rw [hJ_lt (by omega), mul_zero, add_zero]

/-- Erratum witness for the proof of Theorem 2 (`\label{eq:thm2-3}`): the paper invoked
`\label{eq:JPoint2}` without noting `1 < n`, whereas at `n = 0, m = 0, α = 1, β = 0, ξ = 0`,
`I_{0,0} = -4/3` while the `m = 0` branch of `\label{eq:thm2-3}` evaluates to `-2`. -/
theorem thm_2_proof_eq_thm2_3_small_n_counterexample :
    let α : ℂ := 1
    let β : ℂ := 0
    let ξ : ℂ := 0
    (∫ x in (-1 : ℝ)..1,
        ((x : ℂ) - ξ) * (monicJacobiPoly ℂ α β 0).eval (x : ℂ) *
          ((polarJacobiPoly ℂ α β ξ 0).eval (x : ℂ) +
            ((0 : ℂ) + 1) * (monicJacobiPoly ℂ α β 0).eval (x : ℂ)) *
          jacobiComplexWeight α β x = -(4 / 3 : ℂ)) ∧
      (-((2 : ℂ) ^ (α + β + 1) * (monicJacobiPoly ℂ (α - 1) (β - 1) 1).eval ξ *
          (Complex.Gamma (α + 1) * Complex.Gamma (β + 1) / Complex.Gamma (α + β + 2))) =
        (-2 : ℂ)) ∧
      (-(4 / 3 : ℂ) ≠ -2) := by
  dsimp only
  refine ⟨?_, ?_, by norm_num⟩
  · have hfn : (fun x : ℝ ↦ ((x : ℂ) - 0) * (monicJacobiPoly ℂ 1 0 0).eval (x : ℂ) *
        ((polarJacobiPoly ℂ 1 0 0 0).eval (x : ℂ) +
          ((0 : ℂ) + 1) * (monicJacobiPoly ℂ 1 0 0).eval (x : ℂ)) *
        jacobiComplexWeight 1 0 x) =
        fun x : ℝ ↦ (2 : ℂ) * ((x : ℂ) - (x : ℂ) ^ 2) := by
      ext x
      rw [monicJacobiPoly_zero, polarJacobiPoly_zero, jacobiComplexWeight_def]
      simp [Complex.cpow_one, Complex.cpow_zero]
      ring
    have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (2 : ℂ) * ((t : ℂ) ^ 2 / 2 - (t : ℂ) ^ 3 / 3))
          ((2 : ℂ) * ((x : ℂ) - (x : ℂ) ^ 2)) x := fun x _ ↦ by
      have h2 := (((hasDerivAt_id (x : ℂ)).pow 2).div_const (2 : ℂ)).comp_ofReal
      have h3 := (((hasDerivAt_id (x : ℂ)).pow 3).div_const (3 : ℂ)).comp_ofReal
      refine ((h2.sub h3).const_mul (2 : ℂ)).congr_deriv ?_
      simp only [id_eq]
      ring
    have hint : IntervalIntegrable (fun x : ℝ ↦ (2 : ℂ) * ((x : ℂ) - (x : ℂ) ^ 2))
        volume (-1) 1 :=
      (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
    rw [hfn, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  · have hP1 : monicJacobiPoly ℂ ((1 : ℂ) - 1) ((0 : ℂ) - 1) 1 = X + C (1 : ℂ) := by
      rw [monicJacobiPoly_one _ _ (by norm_num)]
      norm_num
    have hG2 : Complex.Gamma (2 : ℂ) = 1 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one 1 one_ne_zero,
        Complex.Gamma_one, mul_one]
    have hG3 : Complex.Gamma (3 : ℂ) = 2 := by
      rw [show (3 : ℂ) = 2 + 1 by norm_num, Complex.Gamma_add_one 2 two_ne_zero, hG2, mul_one]
    rw [hP1, eval_add, eval_X, eval_C, zero_add]
    norm_num [hG2, hG3]

end TheoremTwo

section CorollaryOne

/-- In the ultraspherical case `β = α`, `polarJacobiRecA α α n` vanishes identically. -/
@[simp]
theorem polarJacobiRecA_ultraspherical {K : Type*} [Field K] (α : K) (n : ℕ) :
    polarJacobiRecA α α n = 0 := by
  simp [polarJacobiRecA_def]

/-- Simplified ultraspherical recurrence coefficient `polarJacobiRecB α α n` when `α + n ≠ 0`. -/
theorem polarJacobiRecB_ultraspherical {K : Type*} [Field K] [CharZero K] (α : K) (n : ℕ)
    (h : α + (n : K) ≠ 0) :
    polarJacobiRecB α α n =
      -((n : K) + 1) * (2 * α + (n : K) - 1) /
        ((2 * α + 2 * (n : K) - 1) * (2 * α + 2 * (n : K) + 1)) := by
  rw [polarJacobiRecB_def]
  have h4 : (4 : K) * (α + (n : K)) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 h)
  rw [show -(4 * ((n : K) + 1) * (α + n) * (α + n) * (α + α + n - 1)) =
      (4 * (α + (n : K)) ^ 2) * (-((n : K) + 1) * (2 * α + (n : K) - 1)) by ring,
    show (α + α + 2 * (n : K) - 1) * (α + α + 2 * (n : K)) ^ 2 * (α + α + 2 * (n : K) + 1) =
      (4 * (α + (n : K)) ^ 2) * ((2 * α + 2 * (n : K) - 1) * (2 * α + 2 * (n : K) + 1)) by ring,
    mul_div_mul_left _ _ h4]

/-- Ultraspherical (`β = α`) degree-zero polar three-term recurrence (`eq:PogePRR` at `n = 0`). -/
theorem polarJacobiPoly_ultraspherical_three_term_zero {K : Type*} [Field K] [CharZero K]
    (α ξ : K) (hreg : ∀ m : ℕ, 0 ≤ m → m ≤ 2 → 2 * α + (m : K) ≠ 0) :
    polarJacobiPoly K α α ξ 1 =
      X * polarJacobiPoly K α α ξ 0 +
        C ((monicJacobiPoly K (α - 1) (α - 1) 1).eval ξ) := by
  have h := polarJacobiPoly_three_term_zero α α ξ fun m h1 h2 ↦ by
    convert hreg m h1 h2 using 1
    ring
  simpa using h

/-- Ultraspherical (`β = α`) polar three-term recurrence (`eq:PogePRR` at `n = m + 1`). -/
theorem polarJacobiPoly_ultraspherical_three_term_succ {K : Type*} [Field K] [CharZero K]
    (α ξ : K) (m : ℕ)
    (hreg : ∀ j, m + 1 ≤ j → j ≤ 2 * m + 4 → 2 * α + (j : K) ≠ 0) :
    polarJacobiPoly K α α ξ (m + 2) =
      X * polarJacobiPoly K α α ξ (m + 1) -
        C (((m : K) + 2) * (2 * α + (m : K)) /
            ((2 * α + 2 * (m : K) + 1) * (2 * α + 2 * (m : K) + 3))) *
          polarJacobiPoly K α α ξ m +
        C ((monicJacobiPoly K (α - 1) (α - 1) (m + 2)).eval ξ) := by
  have h := polarJacobiPoly_three_term_succ α α ξ m fun j h1 h2 ↦ by
    convert hreg j h1 h2 using 1
    ring
  have hm1 : α + ((m + 1 : ℕ) : K) ≠ 0 := by
    have h2m := hreg (2 * m + 2) (by omega) (by omega)
    intro h0
    apply h2m
    push_cast at h0 ⊢
    linear_combination 2 * h0
  rw [polarJacobiRecA_ultraspherical, polarJacobiRecB_ultraspherical α (m + 1) hm1] at h
  simp only [map_zero, add_zero] at h
  rw [h]
  congr 1
  rw [sub_eq_add_neg (X * polarJacobiPoly K α α ξ (m + 1)), ← neg_mul, ← C_neg]
  congr 2
  push_cast
  ring

end CorollaryOne

section ParityHelper

private lemma polarJacobiPoly_comp_neg_X_aux {K : Type*} [Field K] [CharZero K]
    (α β ξ : K) (n : ℕ) :
    (polarJacobiPoly K α β ξ n).comp (-X) =
      C ((-1 : K) ^ n) * polarJacobiPoly K β α (-ξ) n := by
  have hsq : C ((-1 : K) ^ n) * C ((-1 : K) ^ n) = (1 : K[X]) := by
    rw [← map_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, map_one]
  have hP : C ((-1 : K) ^ n) * (polarJacobiPoly K α β ξ n).comp (-X) =
      polarJacobiPoly K β α (-ξ) n := by
    refine eq_polarJacobiPoly_of_polarDiffOp ?_
    have hL := congrArg (·.comp (-X)) (polarDiffOp_polarJacobiPoly (K := K) α β ξ n)
    rw [polarDiffOp_apply, add_comp, mul_comp, sub_comp, X_comp, C_comp] at hL
    have hder : (polarJacobiPoly K α β ξ n).derivative.comp (-X) =
        -((polarJacobiPoly K α β ξ n).comp (-X)).derivative := by
      have h1 : ((polarJacobiPoly K α β ξ n).comp (-X)).derivative =
          -((polarJacobiPoly K α β ξ n).derivative.comp (-X)) := by
        rw [derivative_comp, derivative_neg, derivative_X]
        ring
      linear_combination h1
    have hneg_X : (-X - C ξ : K[X]) = -(X - C (-ξ)) := by rw [map_neg]; ring
    rw [hder, hneg_X, neg_mul_neg] at hL
    rw [polarDiffOp_apply, derivative_C_mul]
    have hL' := congrArg (C ((-1 : K) ^ n) * ·) hL
    rw [mul_comp, C_comp, monicJacobiPoly_comp_neg_X, mul_add,
      mul_left_comm (C ((-1 : K) ^ n)) (X - C (-ξ))] at hL'
    rw [mul_left_comm (C ((-1 : K) ^ n)) (C ((n : K) + 1)),
      ← mul_assoc (C ((-1 : K) ^ n)) (C ((-1 : K) ^ n)), hsq, one_mul] at hL'
    exact hL'
  have hmul := congrArg (C ((-1 : K) ^ n) * ·) hP
  rw [← mul_assoc, hsq, one_mul] at hmul
  exact hmul

private lemma monicJacobiPoly_differential_shift {K : Type*} [Field K] [CharZero K]
    (α β : K) (n : ℕ) :
    (X - 1) * (monicJacobiPoly K (α + 1) (β - 1) n).derivative +
      C (α + 1) * monicJacobiPoly K (α + 1) (β - 1) n =
      C ((n : K) + α + 1) * monicJacobiPoly K α β n := by
  have h := congrArg (·.comp (-X)) (jacobiPoly_differential_shift K (β - 1) (α + 1) n)
  simp only [add_comp, mul_comp, X_comp, one_comp, C_comp, jacobiPoly_comp_neg_X,
    sub_add_cancel, add_sub_cancel_right] at h
  have hder : (jacobiPoly K (β - 1) (α + 1) n).derivative.comp (-X) =
      -(C ((-1 : K) ^ n) * (jacobiPoly K (α + 1) (β - 1) n).derivative) := by
    have h1 : ((jacobiPoly K (β - 1) (α + 1) n).comp (-X)).derivative =
        -(jacobiPoly K (β - 1) (α + 1) n).derivative.comp (-X) := by
      rw [derivative_comp, derivative_neg, derivative_X]
      ring
    rw [jacobiPoly_comp_neg_X, derivative_C_mul] at h1
    linear_combination h1
  rw [hder, show (-X + 1 : K[X]) = -(X - 1) by ring, neg_mul_neg] at h
  have hcancel : (X - 1) * (jacobiPoly K (α + 1) (β - 1) n).derivative +
        C (α + 1) * jacobiPoly K (α + 1) (β - 1) n =
      C ((n : K) + α + 1) * jacobiPoly K α β n := by
    rw [← add_assoc (n : K) α 1] at h
    apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero n (by norm_num : (-1 : K) ≠ 0)))
    linear_combination h
  have hmul := congrArg
    (C ((2 : K) ^ n / Ring.choose (α + β + 2 * (n : K)) n) * ·) hcancel
  rw [monicJacobiPoly_def, monicJacobiPoly_def, derivative_C_mul,
    show (α + 1) + (β - 1) + 2 * (n : K) = α + β + 2 * (n : K) by ring]
  linear_combination hmul

end ParityHelper

section CorollaryTwo

/-- Negative-integer factorizations (`eq:26`, `eq:27`) for monic Jacobi polynomials. -/
theorem monicJacobi_neg_nat_factorization {K : Type*} [Field K] [CharZero K]
    (α β : K) {k n : ℕ} (hkn : k ≤ n) :
    ((∀ j < n, (j : K) + n + (-(k : K)) + β + 1 ≠ 0) →
        monicJacobiPoly K (-(k : K)) β n =
          (X - 1) ^ k * monicJacobiPoly K (k : K) β (n - k)) ∧
      ((∀ j < n, (j : K) + n + α + (-(k : K)) + 1 ≠ 0) →
        monicJacobiPoly K α (-(k : K)) n =
          (X + 1) ^ k * monicJacobiPoly K α (k : K) (n - k)) :=
  ⟨fun hreg ↦ monicJacobiPoly_neg_nat_left β hkn hreg,
   fun hreg ↦ monicJacobiPoly_neg_nat_right α hkn hreg⟩

/-- Pole-`1` left negative-integer factorization (`eq:28`): for `1 ≤ k`,
`P_{n+k}(X; -k, β; 1) = (X - 1)^k P_n^{(k + 1, β - 1)}(X)` under minimal regularity. -/
theorem polarJacobiPoly_neg_nat_left_one {K : Type*} [Field K] [CharZero K]
    (β : K) {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (hreg : ∀ j < n + k, (j : K) + (n : K) + β + 1 ≠ 0) :
    polarJacobiPoly K (-(k : K)) β 1 (n + k) =
      (X - 1) ^ k * monicJacobiPoly K ((k : K) + 1) (β - 1) n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  symm
  refine eq_polarJacobiPoly_of_polarDiffOp ?_
  have hsh := monicJacobiPoly_differential_shift ((r + 1 : ℕ) : K) β n
  have hreg' : ∀ j < n + (r + 1),
      (j : K) + ((n + (r + 1) : ℕ) : K) + (-((r + 1 : ℕ) : K)) + β + 1 ≠ 0 := by
    intro j hj
    convert hreg j hj using 1
    push_cast
    ring
  have hfac := monicJacobiPoly_neg_nat_left β (k := r + 1) (n := n + (r + 1))
    (Nat.le_add_left (r + 1) n) hreg'
  simp only [Nat.add_sub_cancel] at hfac
  have hder : ((X - 1 : K[X]) ^ (r + 1)).derivative = C ((r : K) + 1) * (X - 1) ^ r := by
    rw [derivative_pow, derivative_sub, derivative_X, derivative_one, sub_zero, mul_one,
      Nat.add_sub_cancel, Nat.cast_succ, C_add, map_one]
  rw [polarDiffOp_apply, map_one, derivative_mul, hder, hfac]
  have hpow : (X - 1 : K[X]) * (X - 1) ^ r = (X - 1) ^ (r + 1) := (pow_succ' _ _).symm
  have hC : C (((r + 1 : ℕ) : K) + 1) = C ((r : K) + 1) + 1 := by
    push_cast
    rw [map_add, map_add, map_one]
  calc (X - 1) ^ (r + 1) * monicJacobiPoly K (((r + 1 : ℕ) : K) + 1) (β - 1) n +
        (X - 1) * (C ((r : K) + 1) * (X - 1) ^ r *
          monicJacobiPoly K (((r + 1 : ℕ) : K) + 1) (β - 1) n +
          (X - 1) ^ (r + 1) * (monicJacobiPoly K (((r + 1 : ℕ) : K) + 1) (β - 1) n).derivative)
      = (X - 1) ^ (r + 1) * ((X - 1) *
          (monicJacobiPoly K (((r + 1 : ℕ) : K) + 1) (β - 1) n).derivative +
          C (((r + 1 : ℕ) : K) + 1) * monicJacobiPoly K (((r + 1 : ℕ) : K) + 1) (β - 1) n) := by
          rw [hC]
          linear_combination -C ((r : K) + 1) *
            monicJacobiPoly K (((r + 1 : ℕ) : K) + 1) (β - 1) n * hpow
    _ = (X - 1) ^ (r + 1) *
          (C ((n : K) + ((r + 1 : ℕ) : K) + 1) * monicJacobiPoly K ((r + 1 : ℕ) : K) β n) := by
          rw [hsh]
    _ = C (((n + (r + 1) : ℕ) : K) + 1) *
          ((X - 1) ^ (r + 1) * monicJacobiPoly K ((r + 1 : ℕ) : K) β n) := by
          push_cast; ring

/-- Pole-`1` shifted recurrence presentation (`eq:29`, with `P_{-1} = 0` at `n = 0`). -/
theorem polarJacobiPoly_neg_nat_left_one_eq_shift {K : Type*} [Field K] [CharZero K]
    (β : K) {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (hreg : ∀ j < n + k, (j : K) + (n : K) + β + 1 ≠ 0) :
    polarJacobiPoly K (-(k : K)) β 1 (n + k) =
      (X - 1) ^ k * ((X - 1) *
          (if n = 0 then 0 else polarJacobiPoly K ((k : K) + 2) β 1 (n - 1)) +
        C ((monicJacobiPoly K ((k : K) + 1) (β - 1) n).eval 1)) := by
  rw [polarJacobiPoly_neg_nat_left_one β hk n hreg]
  cases n with
  | zero => simp [monicJacobiPoly_zero]
  | succ m =>
    have hreg' : ∀ j < m + 1, (j : K) + m + ((k : K) + 2) + β ≠ 0 := fun j hj ↦ by
      convert hreg (j + k) (by omega) using 1
      push_cast
      ring
    have hsub := polarJacobiPoly_mul_X_sub_C_eq_sub (K := K) (α := (k : K) + 2) (β := β) 1 m
      hreg'
    rw [map_one, show (k : K) + 2 - 1 = (k : K) + 1 by ring] at hsub
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    congr 1
    linear_combination -hsub

/-- Pole-`-1` right negative-integer factorization (`eq:30`): for `1 ≤ k`,
`P_{n+k}(X; α, -k; -1) = (X + 1)^k P_n^{(α - 1, k + 1)}(X)` under minimal regularity. -/
theorem polarJacobiPoly_neg_nat_right_neg_one {K : Type*} [Field K] [CharZero K]
    (α : K) {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (hreg : ∀ j < n + k, (j : K) + (n : K) + α + 1 ≠ 0) :
    polarJacobiPoly K α (-(k : K)) (-1) (n + k) =
      (X + 1) ^ k * monicJacobiPoly K (α - 1) ((k : K) + 1) n := by
  have hleft := congrArg (·.comp (-X)) (polarJacobiPoly_neg_nat_left_one α hk n hreg)
  rw [polarJacobiPoly_comp_neg_X_aux, mul_comp, pow_comp, sub_comp, X_comp, one_comp,
    monicJacobiPoly_comp_neg_X] at hleft
  have hpow_neg : ((-X - 1 : K[X]) ^ k) = C ((-1 : K) ^ k) * (X + 1) ^ k := by
    rw [show (-X - 1 : K[X]) = C (-1 : K) * (X + 1) by simp only [map_neg, map_one]; ring,
      mul_pow, ← map_pow]
  rw [hpow_neg] at hleft
  apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero (n + k) (by norm_num : (-1 : K) ≠ 0)))
  rw [hleft, show (-1 : K) ^ (n + k) = (-1 : K) ^ k * (-1 : K) ^ n by rw [← pow_add]; ring_nf,
    map_mul]
  ring

/-- Pole-`-1` shifted recurrence presentation (`eq:31`, with `P_{-1} = 0` at `n = 0`). -/
theorem polarJacobiPoly_neg_nat_right_neg_one_eq_shift {K : Type*} [Field K] [CharZero K]
    (α : K) {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (hreg : ∀ j < n + k, (j : K) + (n : K) + α + 1 ≠ 0) :
    polarJacobiPoly K α (-(k : K)) (-1) (n + k) =
      (X + 1) ^ k * ((X + 1) *
          (if n = 0 then 0 else polarJacobiPoly K α ((k : K) + 2) (-1) (n - 1)) +
        C ((monicJacobiPoly K (α - 1) ((k : K) + 1) n).eval (-1))) := by
  rw [polarJacobiPoly_neg_nat_right_neg_one α hk n hreg]
  cases n with
  | zero => simp [monicJacobiPoly_zero]
  | succ m =>
    have hreg' : ∀ j < m + 1, (j : K) + m + α + ((k : K) + 2) ≠ 0 := fun j hj ↦ by
      convert hreg (j + k) (by omega) using 1
      push_cast
      ring
    have hsub := polarJacobiPoly_mul_X_sub_C_eq_sub (K := K) (α := α) (β := (k : K) + 2)
      (-1) m hreg'
    rw [map_neg, map_one, sub_neg_eq_add, show (k : K) + 2 - 1 = (k : K) + 1 by ring] at hsub
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    congr 1
    linear_combination -hsub

/-- Left-parameter recurrence-shift identity `a_{n+k}(-k, β) = a_{n-1}(k + 2, β)` for `1 ≤ n`. -/
theorem polarJacobiRecA_neg_nat_left {K : Type*} [Field K] (β : K) (k : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    polarJacobiRecA (-(k : K)) β (n + k) = polarJacobiRecA ((k : K) + 2) β (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [polarJacobiRecA_def, polarJacobiRecA_def, Nat.add_sub_cancel]
  push_cast
  congr 1 <;> ring

/-- Left-parameter recurrence-shift identity `b_{n+k}(-k, β) = b_{n-1}(k + 2, β)` for `1 ≤ n`. -/
theorem polarJacobiRecB_neg_nat_left {K : Type*} [Field K] (β : K) (k : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    polarJacobiRecB (-(k : K)) β (n + k) = polarJacobiRecB ((k : K) + 2) β (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [polarJacobiRecB_def, polarJacobiRecB_def, Nat.add_sub_cancel]
  push_cast
  congr 1 <;> ring

/-- Right-parameter recurrence-shift identity `a_{n+k}(α, -k) = a_{n-1}(α, k + 2)` for `1 ≤ n`. -/
theorem polarJacobiRecA_neg_nat_right {K : Type*} [Field K] (α : K) (k : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    polarJacobiRecA α (-(k : K)) (n + k) = polarJacobiRecA α ((k : K) + 2) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [polarJacobiRecA_def, polarJacobiRecA_def, Nat.add_sub_cancel]
  push_cast
  congr 1 <;> ring

/-- Right-parameter recurrence-shift identity `b_{n+k}(α, -k) = b_{n-1}(α, k + 2)` for `1 ≤ n`. -/
theorem polarJacobiRecB_neg_nat_right {K : Type*} [Field K] (α : K) (k : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    polarJacobiRecB α (-(k : K)) (n + k) = polarJacobiRecB α ((k : K) + 2) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [polarJacobiRecB_def, polarJacobiRecB_def, Nat.add_sub_cancel]
  push_cast
  congr 1 <;> ring

end CorollaryTwo

section LemmaTwo

/-- Polynomial parity relation (`eq:34`):
`P_n(-X; α, β; ξ) = (-1)^n P_n(X; β, α; -ξ)` unconditionally over `K[X]`. -/
theorem polarJacobiPoly_comp_neg_X {K : Type*} [Field K] [CharZero K]
    (α β ξ : K) (n : ℕ) :
    (polarJacobiPoly K α β ξ n).comp (-X) =
      C ((-1 : K) ^ n) * polarJacobiPoly K β α (-ξ) n :=
  polarJacobiPoly_comp_neg_X_aux α β ξ n

/-- Pointwise parity relation (`eq:34`):
`P_n(-z; α, β; ξ) = (-1)^n P_n(z; β, α; -ξ)` unconditionally for all `z, ξ : K`. -/
theorem polarJacobiPoly_eval_neg {K : Type*} [Field K] [CharZero K]
    (α β ξ : K) (n : ℕ) (z : K) :
    (polarJacobiPoly K α β ξ n).eval (-z) =
      (-1 : K) ^ n * (polarJacobiPoly K β α (-ξ) n).eval z := by
  simpa [eval_comp] using congrArg (eval z) (polarJacobiPoly_comp_neg_X α β ξ n)

end LemmaTwo

section ContourAndSingularityErrata

private def polyAntideriv (P : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ range (P.natDegree + 1), C (P.coeff k / ((k : ℂ) + 1)) * X ^ (k + 1)

private lemma closed_loop_poly_integral_eq_zero (P : ℂ[X]) {γ γ' : ℝ → ℂ} {a b : ℝ}
    (hγ : ∀ t ∈ Set.uIcc a b, HasDerivAt γ (γ' t) t)
    (hγ' : ContinuousOn γ' (Set.uIcc a b)) (hclosed : γ b = γ a) :
    ∫ t in a..b, P.eval (γ t) * ((1 - γ t) ^ (0 : ℂ) * (1 + γ t) ^ (0 : ℂ)) * γ' t = 0 := by
  have hfn : (fun t : ℝ ↦ P.eval (γ t) *
      ((1 - γ t) ^ (0 : ℂ) * (1 + γ t) ^ (0 : ℂ)) * γ' t) =
      fun t : ℝ ↦ P.eval (γ t) * γ' t := by
    ext t
    simp [Complex.cpow_zero]
  have hQ_deriv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ (polyAntideriv P).eval (γ s)) (P.eval (γ t) * γ' t) t := by
    intro t ht
    let f : ℕ → ℝ → ℂ := fun k s ↦ (P.coeff k / ((k : ℂ) + 1)) * γ s ^ (k + 1)
    have hsum_eq : (fun s : ℝ ↦ (polyAntideriv P).eval (γ s)) =
        ∑ k ∈ range (P.natDegree + 1), f k := by
      ext s
      simp [f, polyAntideriv, eval_finsetSum, Finset.sum_apply]
    have hterm : ∀ k ∈ range (P.natDegree + 1),
        HasDerivAt (f k) (P.coeff k * γ t ^ k * γ' t) t := by
      intro k _
      have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hpow := ((hγ t ht).pow (k + 1)).const_mul (P.coeff k / ((k : ℂ) + 1))
      refine hpow.congr_deriv ?_
      simp only [Nat.add_sub_cancel, Nat.cast_succ]
      calc (P.coeff k / ((k : ℂ) + 1)) * (((k : ℂ) + 1) * γ t ^ k * γ' t) =
            ((P.coeff k / ((k : ℂ) + 1)) * ((k : ℂ) + 1)) * γ t ^ k * γ' t := by ring
        _ = P.coeff k * γ t ^ k * γ' t := by rw [div_mul_cancel₀ _ hk]
    have hsum := HasDerivAt.sum hterm
    rw [hsum_eq]
    refine hsum.congr_deriv ?_
    rw [← Finset.sum_mul, ← P.eval_eq_sum_range]
  have hcont_γ : ContinuousOn γ (Set.uIcc a b) :=
    fun t ht ↦ (hγ t ht).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ ↦ P.eval (γ t) * γ' t) volume a b :=
    ((P.continuous.comp_continuousOn hcont_γ).mul hγ').intervalIntegrable
  rw [hfn, intervalIntegral.integral_eq_sub_of_hasDerivAt hQ_deriv hint, hclosed, sub_self]

/-- **Erratum for unnormalized Pochhammer contour `\int_\gamma` (`\label{eq:orthsobjac}`,
`\label{eq:orthjac}`, `\label{eq:JSN}`, `\label{thm:1}`, `\label{eq:thm2-2}`–`\label{eq:thm2-3}`)**:
for `α = β = 0`, any closed `C^1` loop integral `∫_a^b P(γ(t)) (1 - γ(t))^0 (1 + γ(t))^0 γ'(t) dt`
vanishes identically by the Fundamental Theorem of Calculus, so `\eqref{eq:JSN}` at `n = 0` yields
`0 ≠ 2` and `\eqref{eq:orthsobjac}` collapses to the degenerate rank-1 pairing `f(ξ) * g(ξ)`
(making `X - C ξ` orthogonal to every polynomial). Illustrated concretely by the smooth closed
figure-eight contour `γ₀(t) = (3 / 2) * cos t + i * sin (2 * t)` on `[0, 2π]` avoiding `{±1}`. -/
theorem pochhammer_unnormalized_contour_erratum :
    (∀ {γ γ' : ℝ → ℂ} {a b : ℝ},
      (∀ t ∈ Set.uIcc a b, HasDerivAt γ (γ' t) t) →
      ContinuousOn γ' (Set.uIcc a b) → γ b = γ a →
      (∀ P : ℂ[X], ∫ t in a..b,
        P.eval (γ t) * ((1 - γ t) ^ (0 : ℂ) * (1 + γ t) ^ (0 : ℂ)) * γ' t = 0) ∧
      (∫ t in a..b, ((monicJacobiPoly ℂ 0 0 0).eval (γ t)) ^ 2 *
        ((1 - γ t) ^ (0 : ℂ) * (1 + γ t) ^ (0 : ℂ)) * γ' t ≠ 2) ∧
      (∀ ξ : ℂ, ∀ f g : ℂ[X], f.eval ξ * g.eval ξ +
        ∫ t in a..b, f.derivative.eval (γ t) * g.derivative.eval (γ t) *
          ((1 - γ t) ^ (0 : ℂ) * (1 + γ t) ^ (0 : ℂ)) * γ' t = f.eval ξ * g.eval ξ) ∧
      (∀ ξ : ℂ, ∀ g : ℂ[X], (X - C ξ).eval ξ * g.eval ξ +
        ∫ t in a..b, (X - C ξ).derivative.eval (γ t) * g.derivative.eval (γ t) *
          ((1 - γ t) ^ (0 : ℂ) * (1 + γ t) ^ (0 : ℂ)) * γ' t = 0)) ∧
    (let γ₀ : ℝ → ℂ := fun t ↦ ((3 / 2 * Real.cos t : ℝ) : ℂ) +
      Complex.I * ((Real.sin (2 * t) : ℝ) : ℂ)
    let γ₀' : ℝ → ℂ := fun t ↦ ((-(3 / 2) * Real.sin t : ℝ) : ℂ) +
      Complex.I * ((2 * Real.cos (2 * t) : ℝ) : ℂ)
    (∀ t : ℝ, γ₀ t ≠ 1 ∧ γ₀ t ≠ -1) ∧
      (∀ t : ℝ, HasDerivAt γ₀ (γ₀' t) t) ∧ Continuous γ₀' ∧
      γ₀ (2 * Real.pi) = γ₀ 0 ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), ((monicJacobiPoly ℂ 0 0 0).eval (γ₀ t)) ^ 2 *
        ((1 - γ₀ t) ^ (0 : ℂ) * (1 + γ₀ t) ^ (0 : ℂ)) * γ₀' t = 0)) := by
  refine ⟨fun {γ γ' a b} hγ hγ' hclosed ↦ ?_, ?_⟩
  · have hP : ∀ P : ℂ[X], ∫ t in a..b, P.eval (γ t) *
        ((1 - γ t) ^ (0 : ℂ) * (1 + γ t) ^ (0 : ℂ)) * γ' t = 0 :=
      fun P ↦ closed_loop_poly_integral_eq_zero P hγ hγ' hclosed
    refine ⟨hP, ?_, ?_, ?_⟩
    · have h0 : ∫ t in a..b, ((monicJacobiPoly ℂ 0 0 0).eval (γ t)) ^ 2 *
          ((1 - γ t) ^ (0 : ℂ) * (1 + γ t) ^ (0 : ℂ)) * γ' t = 0 := by
        simpa [monicJacobiPoly_zero] using hP 1
      rw [h0]
      norm_num
    · intro ξ f g
      have hfg := hP (f.derivative * g.derivative)
      simp only [eval_mul] at hfg
      rw [hfg, add_zero]
    · intro ξ g
      have hfg := hP ((X - C ξ).derivative * g.derivative)
      simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, zero_add] at hfg ⊢
      exact hfg
  · intro γ₀ γ₀'
    have havoid : ∀ t : ℝ, γ₀ t ≠ 1 ∧ γ₀ t ≠ -1 := fun t ↦ by
      have him : (γ₀ t).im = Real.sin (2 * t) := by
        dsimp only [γ₀]
        rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hre : (γ₀ t).re = 3 / 2 * Real.cos t := by
        dsimp only [γ₀]
        rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hnot : ∀ s : ℝ, s = 1 ∨ s = -1 → γ₀ t ≠ (s : ℂ) := fun s hs heq ↦ by
        have him0 : Real.sin (2 * t) = 0 := by
          have := congrArg Complex.im heq
          simpa [him] using this
        have hsin2 : 2 * Real.sin t * Real.cos t = 0 := by
          simpa [Real.sin_two_mul] using him0
        rcases mul_eq_zero.mp hsin2 with h1 | hcos0
        · have hsin0 : Real.sin t = 0 := (mul_eq_zero.mp h1).resolve_left two_ne_zero
          have hcos2 : Real.cos t ^ 2 = 1 := by
            linarith [Real.sin_sq_add_cos_sq t, show Real.sin t ^ 2 = 0 by rw [hsin0]; norm_num]
          have hre_eq : (γ₀ t).re = s := by
            have := congrArg Complex.re heq
            simpa using this
          have hs2 : s ^ 2 = 1 := by
            rcases hs with rfl | rfl <;> norm_num
          have hsq : (9 / 4 : ℝ) * Real.cos t ^ 2 = s ^ 2 := by
            have h32 : 3 / 2 * Real.cos t = s := by linarith [hre, hre_eq]
            linear_combination (3 / 2 * Real.cos t + s) * h32
          linarith [hsq, hcos2, hs2]
        · have hre_eq : (γ₀ t).re = s := by
            have := congrArg Complex.re heq
            simpa using this
          rw [hre, hcos0, mul_zero] at hre_eq
          rcases hs with rfl | rfl <;> norm_num at hre_eq
      exact ⟨by simpa using hnot 1 (Or.inl rfl), by simpa using hnot (-1) (Or.inr rfl)⟩
    have hderiv : ∀ t : ℝ, HasDerivAt γ₀ (γ₀' t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ ((3 / 2 * Real.cos s : ℝ) : ℂ))
          ((-(3 / 2) * Real.sin t : ℝ) : ℂ) t := by
        have hr := ((Real.hasDerivAt_cos t).const_mul (3 / 2 : ℝ)).ofReal_comp
        refine hr.congr_deriv ?_
        push_cast
        ring
      have h2 : HasDerivAt (fun s : ℝ ↦ Complex.I * ((Real.sin (2 * s) : ℝ) : ℂ))
          (Complex.I * ((2 * Real.cos (2 * t) : ℝ) : ℂ)) t := by
        have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s)) (Real.cos (2 * t) * 2) t := by
          have hl : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
            simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
          exact (Real.hasDerivAt_sin (2 * t)).comp t hl
        have hr := (hs.ofReal_comp).const_mul Complex.I
        refine hr.congr_deriv ?_
        push_cast
        ring
      exact h1.add h2
    have hcont : Continuous γ₀' := by fun_prop
    have hcl : γ₀ (2 * Real.pi) = γ₀ 0 := by
      dsimp only [γ₀]
      rw [Real.cos_two_pi, Real.cos_zero, mul_zero, Real.sin_zero,
        show 2 * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi by ring, Real.sin_nat_mul_pi]
    refine ⟨havoid, hderiv, hcont, hcl, ?_⟩
    have hint0 := closed_loop_poly_integral_eq_zero (monicJacobiPoly ℂ 0 0 0 ^ 2)
      (fun t _ ↦ hderiv t) hcont.continuousOn hcl
    simpa [sq] using hint0

/-- **Erratum for `eq:JSN` at `n = 0, α + β + 1 = 0`**: even on the convergent real interval
`(-1, 1)` for `-1 < α.re, -1 < β.re`, the squared-norm formula in Proposition 1(4)
(`\label{eq:JSN}`) contains a removable `Γ(0) / Γ(0)` singularity at `n = 0, α = β = -1 / 2`
(evaluating to `0` under totalized `Complex.Gamma 0 = 0`, while the actual integral equals `π`). -/
theorem eq_JSN_zero_chebyshev_singularity_erratum :
    let α : ℂ := -1 / 2
    let β : ℂ := -1 / 2
    (∫ x in (-1 : ℝ)..1,
        ((monicJacobiPoly ℂ α β 0).eval (x : ℂ)) ^ 2 * jacobiComplexWeight α β x =
      (Real.pi : ℂ)) ∧
      ((2 : ℂ) ^ (2 * (0 : ℂ) + α + β + 1) * ((0 : ℕ)! : ℂ) *
        Complex.Gamma (α + (0 : ℂ) + 1) * Complex.Gamma (β + (0 : ℂ) + 1) *
        Complex.Gamma (α + β + (0 : ℂ) + 1) /
        (Complex.Gamma (α + β + 2 * (0 : ℂ) + 1) *
          Complex.Gamma (α + β + 2 * (0 : ℂ) + 2)) = 0) ∧
      ((Real.pi : ℂ) ≠ 0) := by
  intro α β
  have hα : -1 < α.re := by dsimp [α]; norm_num
  have hβ : -1 < β.re := by dsimp [β]; norm_num
  have hint : ∫ x in (-1 : ℝ)..1,
      ((monicJacobiPoly ℂ α β 0).eval (x : ℂ)) ^ 2 * jacobiComplexWeight α β x =
      (Real.pi : ℂ) := by
    rw [integral_monicJacobiPoly_zero_sq hα hβ]
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp only [α, β]
    rw [show (-1 / 2 : ℂ) + -1 / 2 + 1 = 0 by norm_num,
      show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num,
      show (-1 / 2 : ℂ) + -1 / 2 + 2 = 1 by norm_num,
      Complex.cpow_zero, one_mul, Complex.Gamma_one, div_one,
      Complex.Gamma_one_half_eq, ← Complex.cpow_add _ _ hpi0]
    norm_num
  have hrhs : (2 : ℂ) ^ (2 * (0 : ℂ) + α + β + 1) * ((0 : ℕ)! : ℂ) *
      Complex.Gamma (α + (0 : ℂ) + 1) * Complex.Gamma (β + (0 : ℂ) + 1) *
      Complex.Gamma (α + β + (0 : ℂ) + 1) /
      (Complex.Gamma (α + β + 2 * (0 : ℂ) + 1) *
        Complex.Gamma (α + β + 2 * (0 : ℂ) + 2)) = 0 := by
    have h0 : α + β + (0 : ℂ) + 1 = 0 := by dsimp [α, β]; norm_num
    rw [h0, Complex.Gamma_zero, mul_zero, zero_div]
  exact ⟨hint, hrhs, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero⟩

end ContourAndSingularityErrata

end Papers.arxiv_2409_04502

end
