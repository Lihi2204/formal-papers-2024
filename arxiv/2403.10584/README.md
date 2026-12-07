# The apolar inner product and a Bombieri type inequality for polynomials (`arXiv:2403.10584v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The apolar inner product and a Bombieri type inequality for polynomials*
- **Author(s)**: J. M. Aldaz, A. Bravo, H. Render
- **Copyright**: Copyright © 2024 J. M. Aldaz, A. Bravo, H. Render (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.10584 (`arXiv:2403.10584v1`); J. Inequal. Appl. 2025, Paper No. 90, 8 pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Formalization Scope

This directory contains a complete Lean 4 formalization of every definition, construction, lemma,
theorem, example, and counterexample in `main.tex`
(`arXiv:2403.10584v1`), built on top of `Mathlib`, `TauCeti`, and `PaperLib` under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.
All declarations live inside `namespace Papers.arxiv_2403_10584`.

One literal statement discrepancy in Theorem 8 (`main.tex:436-443`) — a
target typo (`ℂ^d → ℂ` for `ℂ^d → ℂ^d`) and missing unitarity of the variable change
(where `|det T| = 1` alone admits a shear counterexample) — is explicitly refuted and sharply
repaired for unitary `U ∈ U(d)`; see [Formalization Notes](#formalization-notes). No downstream results depend on
that discrepancy.

## Module Structure

- [`../arxiv_2403_10584.lean`](Papers/arxiv_2403_10584/): root module importing the four submodules.
- [`ApolarDefs.lean`](Papers/arxiv_2403_10584/ApolarDefs.lean) (Sections 1–2 & Section 3 counterexample):
  - `apolarInner`, `apolarNorm`, `bombieriInner`: apolar inner product (linear in the first
    argument, conjugate-linear in the second), apolar norm, and Bombieri inner product via
    `MvPolynomial.fischerInner` and `MvPolynomial.fischerNorm`.
  - `apolarInner_eq_diffOp`, `apolarInner_eq_sum`, `apolarInner_monomial`, `bombieriInner_monomial`:
    differential-operator and monomial formulas (Equation (2)).
  - `multiHomog_bombieri_ineq`, `oneHomog_bombieri_ineq`: homogeneous multilinear Bombieri
    inequality (Equation (1)) and extension to one homogeneous, one arbitrary factor.
  - `counterexample_inhomogeneous_bombieri`: `(x - 1)(x + 1) = x^2 - 1` counterexample with
    `‖x - 1‖_a^2 ‖x + 1‖_a^2 = 4` and `‖x^2 - 1‖_a^2 = 3`.
- [`BombieriType.lean`](Papers/arxiv_2403_10584/BombieriType.lean) (Section 3):
  - `oneVarHomog`: one-variable homogenization `P_{hom}` via `MvPolynomial.projHomogenize`.
  - `oneVarHomog_mul`, `oneVarHomog_prod` (Lemma 2): homogenization commutes with
    products.
  - `apolarNorm_sq_le_oneVarHomog`, `oneVarHomog_apolarNorm_sq_le`, `homogenization_norm_bounds`
    (Lemma 3): `‖P‖_a^2 ≤ ‖P_{hom}‖_a^2 ≤ (deg P)! ‖P‖_a^2`.
  - `bombieriType` (Theorem 1):
    `(n₁ + ⋯ + n_s)! ‖P₁ ⋯ P_s‖_a^2 ≥ ‖P₁‖_a^2 ⋯ ‖P_s‖_a^2`.
  - `bombieriType_lowTermsZero` (Theorem 4): sharpened constant `(j + i)!` when
    low-degree homogeneous components vanish.
- [`SpecialCases.lean`](Papers/arxiv_2403_10584/SpecialCases.lean) (Section 4, first half):
  - `bombieriPos` (Theorem 5): `‖P * Q‖_a ≥ ‖P‖_a ‖Q‖_a` for real nonnegative
    coefficients.
  - `manyVarHomog`, `twoVarEvenHomog`, `twoVarEvenHomog_eq_manyVarHomog`,
    `apolarNorm_twoVarEvenHomog_sq`: many-variable and two-variable even homogenizations.
  - `bombieriEven` (Theorem 6): `((m + n) / 2)! ‖P * Q‖_a ≥ ‖P‖_a ‖Q‖_a` for
    even-exponent polynomials.
- [`BargmannAndPowers.lean`](Papers/arxiv_2403_10584/BargmannAndPowers.lean) (Section 4, second half & Section 5):
  - `apolarInner_eq_integral_bargmannFockMeasure`, `bargmann_integral_repr` (Theorem 7,
    Equation (8)): Bargmann's integral representation over `ℝ^{2d}` with integrability.
  - `apolarInner_linearSubst_unitary`, `apolarNorm_linearSubst_unitary`,
    `apolarNorm_mul_of_disjoint_vars`: unitary invariance and variable-block factorization.
  - `bombieriJensen_counterexample_of_det_eq_one`, `bombieriJensen_of_unitary`,
    `bombieriJensen_of_unitary_nonvacuous` (Theorem 8): shear counterexample,
    sharp unitary repair, and non-diagonal `U(2)` witness.
  - `exists_equality_one_var_nonconstant`: Section 4 univariate non-constant equality example (Example 9).
  - `apolarNorm_le_of_coeff_eq_on_support`: term-deletion monotonicity.
  - `counterexample_nonmonotone_add_higher_deg`: failure of product monotonicity upon adding a
    higher-degree homogeneous term (`(1 + tx)(1 - tx)` vs. `1 - tx`).
  - `bombieriJensen2` (Theorem 10): `‖P^s‖_a ≥ ‖P‖_a^s` for `s ≥ 1`.
  - `tendsto_apolarNorm_pow_root_atTop` (Theorem 11): `lim_{s → ∞} ‖P^s‖_a^{1/s} = ∞` for non-constant `P`.

## Formalization Notes

Notes on source statement discrepancies encountered while formalizing J. M. Aldaz, A. Bravo,
and H. Render, *The apolar inner product and a Bombieri type inequality for polynomials*
(`arXiv:2403.10584v1`, `main.tex`).

### Theorem 8 (`main.tex:436-443`)

1. **Codomain typo (`ℂ^d → ℂ` vs. `ℂ^d → ℂ^d`)**: The source statement writes
   "suppose there is a linear change of variables $T: \mathbb{C}^d \to \mathbb{C}$ which makes
   $P$ and $Q$ depend on disjoint sets of variables". On $\mathbb{C}^d$, a linear change of
   variables is an endomorphism $T : \mathbb{C}^d \to \mathbb{C}^d$.
2. **Missing unitarity hypothesis**: The source theorem assumes only that "the absolute value
   of the Jacobian determinant of $T$ takes the constant value $1$", whereas the proof invokes
   Bargmann's integral representation (Equation (8), weight $e^{-|x|^2 - |y|^2} = e^{-|z|^2}$)
   and cites `[Rezn93, Main Theorem]`. Unitary invariance of the Gaussian weight holds for
   unitary maps $U \in U(d)$ (`|det U| = 1` alone does not preserve the apolar norm). Under all
   standing and local assumptions of the literal unimodular statement, equality can fail:
   - **Formal counterexample**: `Papers.arxiv_2403_10584.bombieriJensen_counterexample_of_det_eq_one`
     (proved under standard Lean axioms) takes $d = 2$, $P(z_0, z_1) = z_0 + z_1$,
     $Q(z_0, z_1) = z_1$, and the invertible linear shear $T(w_0, w_1) = (w_0 - w_1, w_1)$,
     satisfying `IsUnit T.det`, `‖T.det‖ = 1`, `|T.realify.det| = 1`, and variable separation
     `(P ∘ T)(w) = w_0`, `(Q ∘ T)(w) = w_1`, while
     `‖P * Q‖_a^2 = ‖z_0 z_1 + z_1^2‖_a^2 = 3 ≠ 2 = ‖P‖_a^2 * ‖Q‖_a^2`.
   - **Sharp repair**: `Papers.arxiv_2403_10584.bombieriJensen_of_unitary` adds the
     unitary hypothesis `U : Matrix.unitaryGroup (Fin d) ℂ` and establishes
     `apolarNorm (P * Q) = apolarNorm P * apolarNorm Q` via Bargmann's integral representation
     and unitary invariance (`Papers.arxiv_2403_10584.apolarNorm_linearSubst_unitary`).
     Non-vacuity on non-diagonal unitary rotations and mixed-variable polynomials is witnessed
     by `Papers.arxiv_2403_10584.bombieriJensen_of_unitary_nonvacuous`.
