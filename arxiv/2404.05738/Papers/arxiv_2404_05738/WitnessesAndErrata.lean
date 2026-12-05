module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Cerda-Morales, "On Generalized
   Bihyperbolic Third-order Jacobsthal Polynomials", arXiv:2404.05738 (v1),
   https://arxiv.org/abs/2404.05738v1, DOI: https://doi.org/10.21136/MB.2024.0037-24. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_05738.BinetAndIdentities
public import Papers.arxiv_2404_05738.GeneratingFunction
public import Papers.arxiv_2404_05738.SumsAndMatrices
import Mathlib.Analysis.Normed.Field.Instances

/-!
# Intended-Domain Witnesses and Source Discrepancy Counterexamples

This module provides concrete non-degenerate intended-domain joint-satisfiability witnesses over `ℝ`
and `ℂ`, together with compiling Lean counterexamples on genuine carriers for the two source
discrepancies in Gamaliel Cerda-Morales, *"On Generalized Bihyperbolic Third-order Jacobsthal
Polynomials"* (`arXiv:2404.05738v1`).

## Main declarations

* `Papers.arxiv_2404_05738.bihyperbolicJacobsthal_two_zero`,
  `Papers.arxiv_2404_05738.bihyperbolicJacobsthal_two_one`,
  `Papers.arxiv_2404_05738.bihyperbolicJacobsthal_two_two`,
  `Papers.arxiv_2404_05738.bihyperbolicJacobsthal_two_three`: concrete evaluations of
  `bihyperbolicJacobsthal (2 : ℝ) n` for `n = 0, 1, 2, 3`.
* `Papers.arxiv_2404_05738.intendedDomainWitness`: joint satisfiability of all standing and
  theorem hypotheses alongside non-vanishing, non-scalarity, and explicit instances of the Binet,
  Vajda, Catalan, Cassini, d'Ocagne, formal and analytic generating function, summation, and
  `3 × 3` matrix generator identities.
* `Papers.arxiv_2404_05738.erratum_generating_function_paper_denom_ne`: counterexample in
  `PowerSeries (Bihyperbolic ℝ)` showing that the printed generating-function denominator does not
  multiply `genFunBihyperbolicJacobsthal` to `genFunNumer`.
* `Papers.arxiv_2404_05738.erratum_generating_function_analytic_counterexample`: analytic
  counterexample at `x = 2`, `t = 1 / 6` inside the convergence disk `‖t‖ * (3 + ‖x‖) < 1`.
* `Papers.arxiv_2404_05738.erratum_summation_index_counterexample`: counterexample at `x = 2`,
  `n = 1`, `(a, b, c) = (1, 2, 3)` showing that the literal constant-index sum differs from the
  closed-form summation formula whereas the `s`-indexed sum agrees with it.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2404.05738v1`):
* Concrete evaluations at `x = 2`: `bihyperbolicJacobsthal_two_zero` through
  `bihyperbolicJacobsthal_two_three`.
* Joint intended-domain witness across all Section 2 theorems: `intendedDomainWitness`.
* Generating function denominator discrepancy (Section 2, lines 306, 320, 330):
  `erratum_generating_function_paper_denom_ne`,
  `erratum_generating_function_analytic_counterexample`.
* Summation dummy-index discrepancy (Section 2, lines 337, 344, 363):
  `erratum_summation_index_counterexample`.

## Formalization Notes

1. **Generating function denominator exponent (Section 2, lines 306, 320, 330)**: The denominator
   of `g_{\mathcal{BJ}}(t; x)` is printed as `1 - (x - 1)t - (x - 1)t^3 - x t^3` rather than
   `1 - (x - 1)t - (x - 1)t^2 - x t^3`, although the intermediate expansions on lines 312–316
   compute `(x - 1)t^2 g_{\mathcal{BJ}}(t; x)`. At `x = 2`, `(a, b, c) = (1, 2, 3)`, the
   degree-`2` coefficient of the formal product and the analytic evaluation at `t = 1 / 6` both
   refute the printed formula while confirming the repaired denominator.
2. **Summation dummy index (Section 2, lines 337, 344, 363)**: The summands inside
   `\sum_{s=0}^{n}` and `\sum_{s=0}^{n+1}` are printed with fixed upper-limit index `n` rather
   than the dummy variable `s`, although the inductive step on line 363 adds the `(n + 1)`-st
   term. At `x = 2`, `n = 1`, `(a, b, c) = (1, 2, 3)`, the constant-index sum `2 • BJ_1(2)`
   differs from the closed-form RHS, which equals `BJ_0(2) + BJ_1(2)`.
-/

@[expose] public section

namespace Papers.arxiv_2404_05738

open scoped Matrix

/-! ### Concrete evaluations over `ℝ` -/

/-- Concrete evaluation `BJ_0(2) = 0 + j₁ + j₂ + 2 j₃` in `Bihyperbolic ℝ`. -/
theorem bihyperbolicJacobsthal_two_zero :
    bihyperbolicJacobsthal (2 : ℝ) 0 = Bihyperbolic.mk₄ 0 1 1 2 := by
  ext <;> simp <;> norm_num

/-- Concrete evaluation `BJ_1(2) = 1 + j₁ + 2 j₂ + 5 j₃` in `Bihyperbolic ℝ`. -/
theorem bihyperbolicJacobsthal_two_one :
    bihyperbolicJacobsthal (2 : ℝ) 1 = Bihyperbolic.mk₄ 1 1 2 5 := by
  ext <;> simp <;> norm_num

/-- Concrete evaluation `BJ_2(2) = 1 + 2 j₁ + 5 j₂ + 9 j₃` in `Bihyperbolic ℝ`. -/
theorem bihyperbolicJacobsthal_two_two :
    bihyperbolicJacobsthal (2 : ℝ) 2 = Bihyperbolic.mk₄ 1 2 5 9 := by
  ext <;> simp <;> norm_num

/-- Concrete evaluation `BJ_3(2) = 2 + 5 j₁ + 9 j₂ + 18 j₃` in `Bihyperbolic ℝ`. -/
theorem bihyperbolicJacobsthal_two_three :
    bihyperbolicJacobsthal (2 : ℝ) 3 = Bihyperbolic.mk₄ 2 5 9 18 := by
  ext <;> simp <;> norm_num

private lemma witness_binet :
    genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 2 =
      ((2 : ℂ) ^ 2 + 2 + 1)⁻¹ • ((2 : ℂ) ^ (2 + 1) • thetaElem (2 : ℂ) 2 3 5) -
        (((2 : ℂ) - omega₁ℂ) * (omega₁ℂ - omega₂ℂ))⁻¹ •
          (omega₁ℂ ^ (2 + 1) • phiElem omega₁ℂ 2 3 5) +
        (((2 : ℂ) - omega₂ℂ) * (omega₁ℂ - omega₂ℂ))⁻¹ •
          (omega₂ℂ ^ (2 + 1) • phiElem omega₂ℂ 2 3 5) :=
  genBihyperbolicJacobsthal_binet omega₁ℂ_sq_add omega₂ℂ_sq_add omega₁ℂ_ne_omega₂ℂ
    (by norm_num) 2 3 5 2

private lemma witness_vajda :
    genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (1 + 2) *
        genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (1 + 3) -
      genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 1 *
        genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (1 + 2 + 3) =
      (((2 : ℂ) ^ 2 + 2 + 1) ^ 2)⁻¹ •
        ((((2 : ℂ) ^ 2 + 2 + 1) * aAux omega₁ℂ omega₂ℂ 2 * aAux omega₁ℂ omega₂ℂ 3) •
            (phiElem omega₁ℂ 2 3 5 * phiElem omega₂ℂ 2 3 5) +
          ((2 : ℂ) ^ (1 + 1) • thetaElem (2 : ℂ) 2 3 5) *
            (bAux (2 : ℂ) omega₁ℂ omega₂ℂ 2 3 5 (1 + 3 : ℕ) 2 -
              (2 : ℂ) ^ 3 • bAux (2 : ℂ) omega₁ℂ omega₂ℂ 2 3 5 1 2)) :=
  vajda_genBihyperbolicJacobsthal omega₁ℂ_sq_add omega₂ℂ_sq_add omega₁ℂ_ne_omega₂ℂ
    (by norm_num) 2 3 5 1 2 3

private lemma witness_catalan :
    genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (3 + 2) *
        genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (3 - 2) -
      genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 3 ^ 2 =
      (((2 : ℂ) ^ 2 + 2 + 1) ^ 2)⁻¹ •
        (-(((2 : ℂ) ^ 2 + 2 + 1) * aAux omega₁ℂ omega₂ℂ 2 ^ 2) •
            (phiElem omega₁ℂ 2 3 5 * phiElem omega₂ℂ 2 3 5) +
          ((2 : ℂ) ^ (3 + 1) • thetaElem (2 : ℂ) 2 3 5) *
            (bAux (2 : ℂ) omega₁ℂ omega₂ℂ 2 3 5 (3 - 2 : ℕ) 2 -
              (2 : ℂ) ^ (-(2 : ℤ)) • bAux (2 : ℂ) omega₁ℂ omega₂ℂ 2 3 5 3 2)) :=
  catalan_genBihyperbolicJacobsthal omega₁ℂ_sq_add omega₂ℂ_sq_add omega₁ℂ_ne_omega₂ℂ
    (by norm_num) (by norm_num) 2 3 5 3 2 (by omega)

private lemma witness_cassini :
    genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (2 + 1) *
        genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (2 - 1) -
      genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 2 ^ 2 =
      (((2 : ℂ) ^ 2 + 2 + 1) ^ 2)⁻¹ •
        (-((2 : ℂ) ^ 2 + 2 + 1) • (phiElem omega₁ℂ 2 3 5 * phiElem omega₂ℂ 2 3 5) +
          ((2 : ℂ) ^ (2 + 1) • thetaElem (2 : ℂ) 2 3 5) *
            (bAux (2 : ℂ) omega₁ℂ omega₂ℂ 2 3 5 (2 - 1 : ℕ) 1 -
              (2 : ℂ)⁻¹ • bAux (2 : ℂ) omega₁ℂ omega₂ℂ 2 3 5 2 1)) :=
  cassini_genBihyperbolicJacobsthal omega₁ℂ_sq_add omega₂ℂ_sq_add omega₁ℂ_ne_omega₂ℂ
    (by norm_num) (by norm_num) 2 3 5 2 (by omega)

private lemma witness_docagne :
    genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (3 + 1) *
        genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 1 -
      genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 3 *
        genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (1 + 1) =
      (((2 : ℂ) ^ 2 + 2 + 1) ^ 2)⁻¹ •
        ((((2 : ℂ) ^ 2 + 2 + 1) * aAux omega₁ℂ omega₂ℂ ((1 : ℤ) - 3)) •
            (phiElem omega₁ℂ 2 3 5 * phiElem omega₂ℂ 2 3 5) +
          ((2 : ℂ) ^ (3 + 1) • thetaElem (2 : ℂ) 2 3 5) *
            (bAux (2 : ℂ) omega₁ℂ omega₂ℂ 2 3 5 1 1 -
              (2 : ℂ) ^ ((1 : ℤ) - 3) • bAux (2 : ℂ) omega₁ℂ omega₂ℂ 2 3 5 3 1)) :=
  docagne_genBihyperbolicJacobsthal omega₁ℂ_sq_add omega₂ℂ_sq_add omega₁ℂ_ne_omega₂ℂ
    (by norm_num) (by norm_num) 2 3 5 1 3 (by omega)

private lemma witness_genfun_sum_matrix :
    (genFunDenom (2 : ℝ) * genFunBihyperbolicJacobsthal (2 : ℝ) 1 2 3 =
        genFunNumer (2 : ℝ) 1 2 3 ∧
      genFunDenom (2 : ℝ) * genFunBihyperbolicJacobsthal (2 : ℝ) 2 3 5 =
        genFunNumer (2 : ℝ) 2 3 5 ∧
      genFunDenomEval (2 : ℝ) (1 / 6 : ℝ) ≠ 0 ∧
      analyticGenFun (2 : ℝ) (1 / 6 : ℝ) 1 2 3 =
        (genFunDenomEval (2 : ℝ) (1 / 6 : ℝ))⁻¹ •
          genFunNumerEval (2 : ℝ) (1 / 6 : ℝ) 1 2 3 ∧
      analyticGenFun (2 : ℝ) (1 / 6 : ℝ) 2 3 5 =
        (genFunDenomEval (2 : ℝ) (1 / 6 : ℝ))⁻¹ •
          genFunNumerEval (2 : ℝ) (1 / 6 : ℝ) 2 3 5 ∧
      ∑ s ∈ Finset.range (2 + 1), genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 s =
        (3 * ((2 : ℂ) - 1))⁻¹ •
          ((2 * (2 : ℂ) - 3) • genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 0 +
            ((2 : ℂ) - 2) • genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 1 -
            genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 2 +
            genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (2 + 2) -
            ((2 : ℂ) - 2) • genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (2 + 1) +
            (2 : ℂ) • genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 2) ∧
      ![genBihyperbolicJacobsthal (2 : ℝ) 2 3 5 (2 + 2),
          genBihyperbolicJacobsthal (2 : ℝ) 2 3 5 (2 + 1),
          genBihyperbolicJacobsthal (2 : ℝ) 2 3 5 2] =
        jacobsthalQMatrixBihyperbolic (2 : ℝ) *ᵥ
          ![genBihyperbolicJacobsthal (2 : ℝ) 2 3 5 (2 + 1),
            genBihyperbolicJacobsthal (2 : ℝ) 2 3 5 2,
            genBihyperbolicJacobsthal (2 : ℝ) 2 3 5 (2 - 1)] ∧
      genBihyperbolicJacobsthalMatrix (2 : ℝ) 2 3 5 2 =
        genBihyperbolicJacobsthalMatrix (2 : ℝ) 2 3 5 0 *
          (jacobsthalQMatrix (2 : ℝ) ^ 2).map (algebraMap ℝ (Bihyperbolic ℝ))) :=
  ⟨genFunDenom_mul_genFunBihyperbolicJacobsthal (2 : ℝ) 1 2 3,
    genFunDenom_mul_genFunBihyperbolicJacobsthal (2 : ℝ) 2 3 5,
    genFunDenomEval_ne_zero (by norm_num),
    analyticGenFun_eq_inv_smul_numer (by norm_num) 1 2 3,
    analyticGenFun_eq_inv_smul_numer (by norm_num) 2 3 5,
    sum_genBihyperbolicJacobsthal_eq (by norm_num) (by norm_num) 2 3 5 2,
    mulVec_genBihyperbolicJacobsthal (2 : ℝ) 2 3 5 (by omega),
    genBihyperbolicJacobsthalMatrix_eq_mul_map_pow (2 : ℝ) 2 3 5 2⟩

/-- Joint intended-domain witness establishing simultaneous satisfiability of all theorem
hypotheses on `x = 2` (`ℝ` and `ℂ`), `(a, b, c) = (1, 2, 3)` and `(2, 3, 5)`, `t = 1 / 6`, and
`omega₁ℂ, omega₂ℂ : ℂ`, together with non-vanishing, non-scalarity in `Bihyperbolic ℝ`, and
explicit instances of the Binet, Vajda, Catalan, Cassini, d'Ocagne, formal and analytic
generating function, summation, and `3 × 3` matrix generator identities. -/
theorem intendedDomainWitness :
    (omega₁ℂ ^ 2 + omega₁ℂ + 1 = 0 ∧
      omega₂ℂ ^ 2 + omega₂ℂ + 1 = 0 ∧
      omega₁ℂ ≠ omega₂ℂ ∧
      (2 : ℂ) ^ 3 ≠ 1 ∧
      (2 : ℂ) ≠ 0 ∧
      (3 : ℂ) ≠ 0 ∧
      (2 : ℂ) ≠ 1 ∧
      ‖(1 / 6 : ℝ)‖ * (3 + ‖(2 : ℝ)‖) < 1 ∧
      (1 ≤ 1 ∧ 1 ≤ 2 ∧ 1 ≤ 3) ∧
      (1 ≤ 2 ∧ 1 ≤ 3 ∧ 1 ≤ 5)) ∧
    (bihyperbolicJacobsthal (2 : ℝ) 0 ≠ 0 ∧
      bihyperbolicJacobsthal (2 : ℝ) 0 ∉ Set.range (algebraMap ℝ (Bihyperbolic ℝ)) ∧
      genBihyperbolicJacobsthal (2 : ℝ) 2 3 5 0 ≠ 0 ∧
      genBihyperbolicJacobsthal (2 : ℝ) 2 3 5 0 ∉
        Set.range (algebraMap ℝ (Bihyperbolic ℝ))) ∧
    (genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 2 =
        ((2 : ℂ) ^ 2 + 2 + 1)⁻¹ • ((2 : ℂ) ^ (2 + 1) • thetaElem (2 : ℂ) 2 3 5) -
          (((2 : ℂ) - omega₁ℂ) * (omega₁ℂ - omega₂ℂ))⁻¹ •
            (omega₁ℂ ^ (2 + 1) • phiElem omega₁ℂ 2 3 5) +
          (((2 : ℂ) - omega₂ℂ) * (omega₁ℂ - omega₂ℂ))⁻¹ •
            (omega₂ℂ ^ (2 + 1) • phiElem omega₂ℂ 2 3 5) ∧
      genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (1 + 2) *
          genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (1 + 3) -
        genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 1 *
          genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (1 + 2 + 3) =
        (((2 : ℂ) ^ 2 + 2 + 1) ^ 2)⁻¹ •
          ((((2 : ℂ) ^ 2 + 2 + 1) * aAux omega₁ℂ omega₂ℂ 2 * aAux omega₁ℂ omega₂ℂ 3) •
              (phiElem omega₁ℂ 2 3 5 * phiElem omega₂ℂ 2 3 5) +
            ((2 : ℂ) ^ (1 + 1) • thetaElem (2 : ℂ) 2 3 5) *
              (bAux (2 : ℂ) omega₁ℂ omega₂ℂ 2 3 5 (1 + 3 : ℕ) 2 -
                (2 : ℂ) ^ 3 • bAux (2 : ℂ) omega₁ℂ omega₂ℂ 2 3 5 1 2)) ∧
      genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (3 + 2) *
          genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (3 - 2) -
        genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 3 ^ 2 =
        (((2 : ℂ) ^ 2 + 2 + 1) ^ 2)⁻¹ •
          (-(((2 : ℂ) ^ 2 + 2 + 1) * aAux omega₁ℂ omega₂ℂ 2 ^ 2) •
              (phiElem omega₁ℂ 2 3 5 * phiElem omega₂ℂ 2 3 5) +
            ((2 : ℂ) ^ (3 + 1) • thetaElem (2 : ℂ) 2 3 5) *
              (bAux (2 : ℂ) omega₁ℂ omega₂ℂ 2 3 5 (3 - 2 : ℕ) 2 -
                (2 : ℂ) ^ (-(2 : ℤ)) • bAux (2 : ℂ) omega₁ℂ omega₂ℂ 2 3 5 3 2)) ∧
      genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (2 + 1) *
          genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (2 - 1) -
        genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 2 ^ 2 =
        (((2 : ℂ) ^ 2 + 2 + 1) ^ 2)⁻¹ •
          (-((2 : ℂ) ^ 2 + 2 + 1) • (phiElem omega₁ℂ 2 3 5 * phiElem omega₂ℂ 2 3 5) +
            ((2 : ℂ) ^ (2 + 1) • thetaElem (2 : ℂ) 2 3 5) *
              (bAux (2 : ℂ) omega₁ℂ omega₂ℂ 2 3 5 (2 - 1 : ℕ) 1 -
                (2 : ℂ)⁻¹ • bAux (2 : ℂ) omega₁ℂ omega₂ℂ 2 3 5 2 1)) ∧
      genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (3 + 1) *
          genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 1 -
        genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 3 *
          genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (1 + 1) =
        (((2 : ℂ) ^ 2 + 2 + 1) ^ 2)⁻¹ •
          ((((2 : ℂ) ^ 2 + 2 + 1) * aAux omega₁ℂ omega₂ℂ ((1 : ℤ) - 3)) •
              (phiElem omega₁ℂ 2 3 5 * phiElem omega₂ℂ 2 3 5) +
            ((2 : ℂ) ^ (3 + 1) • thetaElem (2 : ℂ) 2 3 5) *
              (bAux (2 : ℂ) omega₁ℂ omega₂ℂ 2 3 5 1 1 -
                (2 : ℂ) ^ ((1 : ℤ) - 3) • bAux (2 : ℂ) omega₁ℂ omega₂ℂ 2 3 5 3 1))) ∧
    (genFunDenom (2 : ℝ) * genFunBihyperbolicJacobsthal (2 : ℝ) 1 2 3 =
        genFunNumer (2 : ℝ) 1 2 3 ∧
      genFunDenom (2 : ℝ) * genFunBihyperbolicJacobsthal (2 : ℝ) 2 3 5 =
        genFunNumer (2 : ℝ) 2 3 5 ∧
      genFunDenomEval (2 : ℝ) (1 / 6 : ℝ) ≠ 0 ∧
      analyticGenFun (2 : ℝ) (1 / 6 : ℝ) 1 2 3 =
        (genFunDenomEval (2 : ℝ) (1 / 6 : ℝ))⁻¹ •
          genFunNumerEval (2 : ℝ) (1 / 6 : ℝ) 1 2 3 ∧
      analyticGenFun (2 : ℝ) (1 / 6 : ℝ) 2 3 5 =
        (genFunDenomEval (2 : ℝ) (1 / 6 : ℝ))⁻¹ •
          genFunNumerEval (2 : ℝ) (1 / 6 : ℝ) 2 3 5 ∧
      ∑ s ∈ Finset.range (2 + 1), genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 s =
        (3 * ((2 : ℂ) - 1))⁻¹ •
          ((2 * (2 : ℂ) - 3) • genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 0 +
            ((2 : ℂ) - 2) • genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 1 -
            genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 2 +
            genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (2 + 2) -
            ((2 : ℂ) - 2) • genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 (2 + 1) +
            (2 : ℂ) • genBihyperbolicJacobsthal (2 : ℂ) 2 3 5 2) ∧
      ![genBihyperbolicJacobsthal (2 : ℝ) 2 3 5 (2 + 2),
          genBihyperbolicJacobsthal (2 : ℝ) 2 3 5 (2 + 1),
          genBihyperbolicJacobsthal (2 : ℝ) 2 3 5 2] =
        jacobsthalQMatrixBihyperbolic (2 : ℝ) *ᵥ
          ![genBihyperbolicJacobsthal (2 : ℝ) 2 3 5 (2 + 1),
            genBihyperbolicJacobsthal (2 : ℝ) 2 3 5 2,
            genBihyperbolicJacobsthal (2 : ℝ) 2 3 5 (2 - 1)] ∧
      genBihyperbolicJacobsthalMatrix (2 : ℝ) 2 3 5 2 =
        genBihyperbolicJacobsthalMatrix (2 : ℝ) 2 3 5 0 *
          (jacobsthalQMatrix (2 : ℝ) ^ 2).map (algebraMap ℝ (Bihyperbolic ℝ))) := by
  refine ⟨⟨omega₁ℂ_sq_add, omega₂ℂ_sq_add, omega₁ℂ_ne_omega₂ℂ, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, ⟨by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega⟩⟩, ?_,
    ⟨witness_binet, witness_vajda, witness_catalan, witness_cassini, witness_docagne⟩,
    witness_genfun_sum_matrix⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg Bihyperbolic.coord₁ h
    simp at h1
  · rintro ⟨r, hr⟩
    have h1 := congrArg Bihyperbolic.coord₁ hr
    simp at h1
  · intro h
    have h1 := congrArg Bihyperbolic.coord₁ h
    simp at h1
    norm_num at h1
  · rintro ⟨r, hr⟩
    have h1 := congrArg Bihyperbolic.coord₁ hr
    simp at h1
    norm_num at h1

/-! ### Compiling counterexamples for source discrepancies -/

/-- Counterexample in `PowerSeries (Bihyperbolic ℝ)` at `x = 2`, `(a, b, c) = (1, 2, 3)` showing
that the printed generating-function denominator `1 - (x - 1)t - (x - 1)t^3 - x t^3`
(`genFunPaperDenom 2`) does not multiply `genFunBihyperbolicJacobsthal 2 1 2 3` to
`genFunNumer 2 1 2 3`: at degree `2`, the first bihyperbolic coordinate of the LHS is `1`,
whereas the first bihyperbolic coordinate of the RHS is `0`. -/
theorem erratum_generating_function_paper_denom_ne :
    genFunPaperDenom (2 : ℝ) * genFunBihyperbolicJacobsthal (2 : ℝ) 1 2 3 ≠
      genFunNumer (2 : ℝ) 1 2 3 := by
  intro h
  have h2 := congrArg (PowerSeries.coeff 2) h
  set g := genFunBihyperbolicJacobsthal (2 : ℝ) 1 2 3
  have hmul : genFunPaperDenom (2 : ℝ) * g =
      g - PowerSeries.C (((2 : ℝ) - 1) • (1 : Bihyperbolic ℝ)) * (PowerSeries.X * g) -
        PowerSeries.C (((2 : ℝ) - 1) • (1 : Bihyperbolic ℝ)) * (PowerSeries.X ^ 3 * g) -
        PowerSeries.C ((2 : ℝ) • (1 : Bihyperbolic ℝ)) * (PowerSeries.X ^ 3 * g) := by
    change (1 - PowerSeries.C (((2 : ℝ) - 1) • (1 : Bihyperbolic ℝ)) * PowerSeries.X -
        PowerSeries.C (((2 : ℝ) - 1) • (1 : Bihyperbolic ℝ)) * PowerSeries.X ^ 3 -
        PowerSeries.C ((2 : ℝ) • (1 : Bihyperbolic ℝ)) * PowerSeries.X ^ 3) * g = _
    simp only [sub_mul, one_mul, mul_assoc]
  rw [hmul] at h2
  have hcoeff3 : PowerSeries.coeff 2 (PowerSeries.X ^ 3 * g) = 0 := by
    simp [PowerSeries.coeff_X_pow_mul']
  have hrhs : PowerSeries.coeff 2 (genFunNumer (2 : ℝ) 1 2 3) =
      genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 2 -
        ((2 : ℝ) - 1) • genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 1 -
        ((2 : ℝ) - 1) • genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 0 := by
    change PowerSeries.coeff 2
        (PowerSeries.C (genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 0) +
          PowerSeries.C (genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 1 -
            ((2 : ℝ) - 1) • genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 0) * PowerSeries.X +
          PowerSeries.C (genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 2 -
            ((2 : ℝ) - 1) • genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 1 -
            ((2 : ℝ) - 1) • genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 0) *
            PowerSeries.X ^ 2) = _
    simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow]
    norm_num
  simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hcoeff3, mul_zero,
    sub_zero, hrhs] at h2
  have hc := congrArg Bihyperbolic.coord₁ h2
  simp only [g, coeff_genFunBihyperbolicJacobsthal, ← bihyperbolicJacobsthal_def,
    bihyperbolicJacobsthal_two_zero, bihyperbolicJacobsthal_two_one,
    bihyperbolicJacobsthal_two_two, map_sub, map_smul, Bihyperbolic.coord₁_mk₄, smul_eq_mul] at hc
  norm_num at hc

/-- Analytic generating function counterexample at `x = 2` and `t = 1 / 6` inside the convergence
disk `‖t‖ * (3 + ‖x‖) < 1`: the printed rational expression with denominator
`1 - (x - 1)t - (x - 1)t^3 - x t^3` differs from `analyticGenFun 2 (1 / 6) 1 2 3`, whereas the
repaired denominator `genFunDenomEval 2 (1 / 6)` recovers `analyticGenFun 2 (1 / 6) 1 2 3`. -/
theorem erratum_generating_function_analytic_counterexample :
    ‖(1 / 6 : ℝ)‖ * (3 + ‖(2 : ℝ)‖) < 1 ∧
      (1 - ((2 : ℝ) - 1) * (1 / 6 : ℝ) - ((2 : ℝ) - 1) * (1 / 6 : ℝ) ^ 3 -
          (2 : ℝ) * (1 / 6 : ℝ) ^ 3)⁻¹ •
        genFunNumerEval (2 : ℝ) (1 / 6 : ℝ) 1 2 3 ≠
      analyticGenFun (2 : ℝ) (1 / 6 : ℝ) 1 2 3 ∧
      (genFunDenomEval (2 : ℝ) (1 / 6 : ℝ))⁻¹ •
        genFunNumerEval (2 : ℝ) (1 / 6 : ℝ) 1 2 3 =
      analyticGenFun (2 : ℝ) (1 / 6 : ℝ) 1 2 3 := by
  have ht : ‖(1 / 6 : ℝ)‖ * (3 + ‖(2 : ℝ)‖) < 1 := by norm_num
  have heq : (genFunDenomEval (2 : ℝ) (1 / 6 : ℝ))⁻¹ •
      genFunNumerEval (2 : ℝ) (1 / 6 : ℝ) 1 2 3 =
      analyticGenFun (2 : ℝ) (1 / 6 : ℝ) 1 2 3 :=
    (analyticGenFun_eq_inv_smul_numer ht 1 2 3).symm
  refine ⟨ht, ?_, heq⟩
  intro h
  rw [← heq] at h
  have hnumer : Bihyperbolic.coord₁ (genFunNumerEval (2 : ℝ) (1 / 6 : ℝ) 1 2 3) = 1 := by
    change Bihyperbolic.coord₁
        (genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 0 +
          (1 / 6 : ℝ) • (genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 1 -
            ((2 : ℝ) - 1) • genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 0) +
          (1 / 6 : ℝ) ^ 2 • (genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 2 -
            ((2 : ℝ) - 1) • genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 1 -
            ((2 : ℝ) - 1) • genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 0)) = 1
    simp only [← bihyperbolicJacobsthal_def, bihyperbolicJacobsthal_two_zero,
      bihyperbolicJacobsthal_two_one, bihyperbolicJacobsthal_two_two, map_add, map_sub, map_smul,
      Bihyperbolic.coord₁_mk₄, smul_eq_mul]
    norm_num
  have hdenom : genFunDenomEval (2 : ℝ) (1 / 6 : ℝ) = 43 / 54 := by
    change 1 - ((2 : ℝ) - 1) * (1 / 6 : ℝ) - ((2 : ℝ) - 1) * (1 / 6 : ℝ) ^ 2 -
      (2 : ℝ) * (1 / 6 : ℝ) ^ 3 = 43 / 54
    norm_num
  have hc := congrArg Bihyperbolic.coord₁ h
  simp only [map_smul, smul_eq_mul, hnumer, hdenom] at hc
  norm_num at hc

/-- Summation dummy-index counterexample at `x = 2`, `n = 1`, `(a, b, c) = (1, 2, 3)`: the
literal constant-index sum `∑ _s ∈ Finset.range 2, genBihyperbolicJacobsthal 2 1 2 3 1` differs
from the closed-form summation RHS, whereas
`∑ s ∈ Finset.range 2, genBihyperbolicJacobsthal 2 1 2 3 s` equals it. -/
theorem erratum_summation_index_counterexample :
    (∑ _s ∈ Finset.range 2, genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 1 ≠
      (3 * ((2 : ℝ) - 1))⁻¹ •
        ((2 * (2 : ℝ) - 3) • genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 0 +
          ((2 : ℝ) - 2) • genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 1 -
          genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 2 +
          genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 (1 + 2) -
          ((2 : ℝ) - 2) • genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 (1 + 1) +
          (2 : ℝ) • genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 1)) ∧
    (∑ s ∈ Finset.range 2, genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 s =
      (3 * ((2 : ℝ) - 1))⁻¹ •
        ((2 * (2 : ℝ) - 3) • genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 0 +
          ((2 : ℝ) - 2) • genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 1 -
          genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 2 +
          genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 (1 + 2) -
          ((2 : ℝ) - 2) • genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 (1 + 1) +
          (2 : ℝ) • genBihyperbolicJacobsthal (2 : ℝ) 1 2 3 1)) := by
  have heq := sum_genBihyperbolicJacobsthal_eq (by norm_num : (3 : ℝ) ≠ 0)
    (by norm_num : (2 : ℝ) ≠ 1) 1 2 3 1
  refine ⟨?_, heq⟩
  intro h
  rw [← heq] at h
  have hc := congrArg Bihyperbolic.coord₀ h
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, map_add,
    ← bihyperbolicJacobsthal_def, bihyperbolicJacobsthal_two_zero,
    bihyperbolicJacobsthal_two_one, Bihyperbolic.coord₀_mk₄] at hc
  norm_num at hc

end Papers.arxiv_2404_05738
