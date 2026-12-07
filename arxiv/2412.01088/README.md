# Formalization of `arXiv:2412.01088`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of N. A. Rather, Ishfaq Dar, and Suhail Gulzar, *"On the zeros of certain composite polynomials and an operator preserving inequalities"*, *The Ramanujan Journal* (2020; arXiv preprint `arXiv:2412.01088v1`, 2024).

## Source & Attribution

- **Title**: *On the zeros of certain composite polynomials and an operator preserving inequalities*
- **Author(s)**: N. A. Rather, Ishfaq Dar, Suhail Gulzar
- **Copyright**: Copyright © 2020 N. A. Rather, Ishfaq Dar, Suhail Gulzar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.01088v1 (`arXiv:2412.01088v1`, uploaded 2024); DOI: https://doi.org/10.1007/s11139-020-00261-2; The Ramanujan Journal (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, constructions, intermediate lemmas, theorems, corollaries, and remarks in `main.tex` are formalized completely in `namespace Papers.arxiv_2412_01088` and proved under standard Lean axioms. There are no figures in the source manuscript.

## Formalization Notes

- **Canonical carriers**: Polynomials over `ℂ` (`ℂ[X]`), symmetric multivariate polynomials (`MvPolynomial (Fin n) ℂ` and `MvPolynomial.IsSymmetric`), self-inversive polynomials via `TauCeti.conjReciprocalPolynomials (n : ℤ)`, circle supremum norms (`Polynomial.circleSupNorm`), Laguerre polar derivatives (`Polynomial.polarDeriv`), conjugate-reciprocal polynomials (`Polynomial.conjReverse`), and circle extrema (`Polynomial.circleMaxModulus`).
- **Tacit non-degeneracy assumptions made explicit**:
  - In Theorem A and Theorem 1.1, the shift parameter satisfies `σ ≠ 0` so the circular region `|z| ≤ s |z - σ|` is non-degenerate and `g(σ) ≠ 0` (which reduces to `λ₀ ≠ 0` when `n = 0`; for `n ≥ 1`, `λ₀ = 0` is admissible). In `composite_zeros_disk`, the hypothesis `m ≤ n` from the abstract is not needed and the theorem is proved for all `m : ℕ`.
  - In Remarks 1.1–1.3, setting `λᵢ = 0` for `i = 0, ..., m - 1` presupposes `1 ≤ m` (handled separately alongside `m = 0` in Remark 1.1 and alongside the `m = 0` Ankeny–Rivlin inequality in Remark 1.2).
  - In Theorems 1.3 and 1.4, sharpness for `P(z) = a z^n + b` (`|a| = |b| ≠ 0`) and `P(z) = z^n + 1` holds at a point `z` on every circle `|z| = R` (`0 ≤ R`) for general complex multipliers `λ`, identically on `ℂ` when `λ₀ = 0`, and along the positive real ray `z = R ≥ 0` when all `λᵢ` are real and nonnegative.

## Module Structure

| Module | Summary |
|:--- |:--- |
| [Papers/arxiv_2412_01088.lean](Papers/arxiv_2412_01088/) | Root export module re-exporting all formalization submodules. |
| [Defs.lean](Papers/arxiv_2412_01088/Defs.lean) | `mardenCompositeLinearMap`, `mardenMultiplierPoly`, `ratherOperator`, Taylor-shift identities, and monomial specializations. |
| [AzizCoincidence.lean](Papers/arxiv_2412_01088/AzizCoincidence.lean) | Formal-degree exterior Laguerre polar-derivative theorem, Aziz's coincidence lemma (Lemma 2.1), and symmetric multi-affine polynomial representation. |
| [CompositeZeros.lean](Papers/arxiv_2412_01088/CompositeZeros.lean) | Theorems A and 1.1, Theorem 1.2 + sharpness, Corollary 1.1 + sharpness, Remark 1.1, and joint non-vacuity witness. |
| [OperatorInequalities.lean](Papers/arxiv_2412_01088/OperatorInequalities.lean) | Lemmas 2.2–2.3, Theorem 1.3 + sharpness, Remark 1.2, Theorem 1.4 + sharpness, Remark 1.3, and joint non-vacuity witness. |

## Source Correspondence

| Source Statement (`main.tex`) | Lean Declaration (`Papers.arxiv_2412_01088.*`) |
|:--- |:--- |
| Section 1 (`h`, `g`, `φ`, `N[P]`) | `mardenCompositeLinearMap`, `mardenMultiplierPoly`, `ratherOperator` |
| Theorem A | `marden_composite_zeros_disk` |
| Theorem 1.1 | `composite_zeros_disk` |
| Theorem 1.2 | `ratherOperator_norm_eval_le_of_norm_eval_le_sphere`, `ratherOperator_exp_I_mul_eq` |
| Corollary 1.1 | `ratherOperator_norm_eval_le`, `ratherOperator_monomial_sharp` |
| Remark 1.1 | `norm_eval_iterate_derivative_le_circleSupNorm` |
| Theorem 1.3 | `ratherOperator_norm_eval_le_half_add_of_ne_zero_ball`, `ratherOperator_binomial_sharp`, `ratherOperator_binomial_eq_of_lam_zero` |
| Remark 1.2 | `norm_eval_iterate_derivative_le_half_of_ne_zero_ball`, `norm_eval_le_ankeny_rivlin_of_ratherOperator` |
| Theorem 1.4 | `ratherOperator_norm_eval_le_of_mem_conjReciprocal`, `ratherOperator_norm_eval_le_of_conjReverse_eq_C_mul`, `ratherOperator_X_pow_add_one_sharp`, `ratherOperator_X_pow_add_one_eq_real` |
| Remark 1.3 | `norm_eval_iterate_derivative_le_half_of_mem_conjReciprocal` |
| Lemma 2.1 | `aziz_coincidence` |
| Lemma 2.2 | `ratherOperator_norm_eval_le_conjReverse` |
| Lemma 2.3 | `ratherOperator_norm_eval_add_conjReverse_le` |
