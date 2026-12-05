# A Comparison of Mixed Precision Iterative Refinement Approaches for Least-Squares Problems (`arXiv:2405.18363v2`)

Lean 4 formalization of Erin Carson and Ieva Daužickaitė, *A Comparison of Mixed Precision Iterative Refinement Approaches for Least-Squares Problems* (`arXiv:2405.18363v2`, *SIAM Journal on Matrix Analysis and Applications*, 2025).

## Source & Attribution

- **Title**: *A Comparison of Mixed Precision Iterative Refinement Approaches for Least-Squares Problems*
- **Author(s)**: Erin Carson, Ieva Daužickaitė
- **Copyright**: Copyright © 2024–2025 Erin Carson, Ieva Daužickaitė (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18363 (`arXiv:2405.18363v2`); DOI: https://doi.org/10.1137/24m1664927; *SIAM Journal on Matrix Analysis and Applications* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Analytical Scope**: Formalizes all mathematical definitions, algorithms, forward-error bounds, recognition and convergence criteria, Björck's dichotomy, optimal diagonal scaling formulas, preconditioning equivalences, and the Section 8 decision tree from Sections 1–4, 6, 7.2, and 8 of `main_final.tex` (`arXiv:2405.18363v2`). The empirical MATLAB/Advanpix numerical experiments in Section 7 (`Figures 7.1–7.13`) and hardware operation-count estimates in `Table 8.1` are empirical benchmarks and are not formalized.

## Module Overview

### Reusable Numerical Analysis Modules (`PaperLib`)

- `PaperLib/NumericalAnalysis/IterativeRefinement/TriangularSolve.lean`: Perturbation bounds for triangular and transpose-triangular solves (`FloatingPoint.exists_backwardError_flForwardSub`, `FloatingPoint.exists_backwardError_flForwardSub_transpose`, `FloatingPoint.exists_backwardError_flBackSub`).
- `PaperLib/NumericalAnalysis/IterativeRefinement/LeastSquaresPerturbation.lean`: Rectangular spectral condition number $\kappa_2(A) = \|A\|_2 \|A^\dagger\|_2$, minimum singular value $\sigma_{\min}(A)$, and Wedin's perturbation theorem for full-column-rank linear least squares (`Matrix.rectCondNumber`, `Matrix.minSingularValue`, `Matrix.wedin_leastSquares_perturbation`, `Matrix.wedin_leastSquares_perturbation_of_transpose_mulVec_eq_zero`).
- `PaperLib/NumericalAnalysis/IterativeRefinement/AugmentedSaddle.lean`: Björck's $(m + n) \times (m + n)$ augmented saddle-point system $\widetilde{A} = \begin{pmatrix} I & A \\ A^T & 0 \end{pmatrix}$, block $LDL^T$ factorization, Householder-QR perturbation bounds, and exact/optimal diagonal scaling (`Matrix.augmentedMatrix`, `Matrix.scaledAugmentedMatrix`, `Matrix.augmentedMatrix_eq_ldl_of_qr`, `Matrix.augmentedQRExactSolve`, `Matrix.bjorck_symmSaddle_perturbation`, `Matrix.bjorck_twoSidedSaddle_perturbation`, `Matrix.diagonal_scaling_augmentedMatrix`, `Matrix.splitPrecond_congruence_scaledAugmentedMatrix`).

### Paper Formalization (`namespace Papers.arxiv_2405_18363`)

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2405_18363/LeastSquaresSystem.lean` | Sections 1–2 (`\label{eq:LS}`, Algorithm 2.1, `\eqref{eq:LS_forward_error_bound}`, `\eqref{eq:gol_wilk_condition}`) | Pseudoinverse solution $x^* = A^\dagger b$, residual $r^* = b - A x^*$, exact one-step convergence, Householder-QR forward error bounds, Golub–Wilkinson recognition condition, and explicit $3 \times 2$ obstruction witnesses. |
| `Papers/arxiv_2405_18363/SemiNormal.lean` | Section 3 (Algorithm 3.1, `\eqref{eq:condition_recognise_semi_normal}`, Theorem 3.2, Observation 3.3, Section 3.3.1) | Computed Householder $R$-factor bounds, semi-normal solution recognition and $3 \times 2$ separation over the LS approach, mixed-precision relative forward error recurrence (Theorem 3.2), limiting accuracy (Observation 3.3), and corrected semi-normal equations (CSNE) bounds. |
| `Papers/arxiv_2405_18363/AugmentedSystem.lean` | Section 4 (Algorithm 4.1, Lemma 4.2, `\eqref{eq:condition_bjorck}`, `\eqref{eq:condition_x_convergence}`–`\eqref{eq:condition_r_convergence}`, `NB`, Section 4.4) & Section 7.2 (`\eqref{eq:split_precond}`) | Block $LDL^T$ and four-step QR update, forward error bounds for $\delta \hat{x}$ and $\delta \hat{r}$ (Lemma 4.2), Björck recognition and convergence conditions, universal dichotomy (`NB`) and individual $3 \times 2$ counterexamples, diagonal scaling and optimal $\alpha = 2^{-1/2}\sigma_{\min}(A)$, and split preconditioning. |
| `Papers/arxiv_2405_18363/CombinedApproach.lean` | Section 6 (Algorithm 6.1), Section 7.2, & Section 8 (Figure 8.1) | Block inverse $\widetilde{A}^{-1}$, equivalence of the three decoupled least-squares subproblems with the augmented update, residual sensitivity of $\delta x_i^{(2)}$, right/left preconditioning invariance, the Section 8 decision tree (`LSIRMethod`, `selectLSIRMethod`), cross-method comparisons, and a joint non-vacuity witness across all four methods. |
| `Papers/arxiv_2405_18363.lean` | All above | Top-level export module re-exporting all four formalization modules. |
