# Formalization of *A comparison study of supervised learning techniques for the approximation of high dimensional functions and feedback control* (`arXiv:2402.01402v1`)

Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of Mathias Oster, Luca Saluzzi, and Tizian Wenzel, *A comparison study of supervised learning techniques for the approximation of high dimensional functions and feedback control* (`arXiv:2402.01402v1`, `main.tex`).

## Formalization Notes

The notes below record three statement discrepancies identified during the formalization of Mathias Oster, Luca Saluzzi, and Tizian Wenzel, *A comparison study of supervised learning techniques for the approximation of high dimensional functions and feedback control* (`arXiv:2402.01402v1`, `main.tex`).

### 1. Detectability vs. Positive Definiteness of the LQR Algebraic Riccati Solution

- **Compiled location**: `main.tex`, Subsection 2.1 (`State-Dependent Riccati Equation`), lines 251–261.
- **Note**: The preprint states that if $(A, B)$ is stabilizable and $(A, Q^{1/2})$ is detectable, then the algebraic Riccati equation $A^\top P + P A - P B R^{-1} B^\top P + Q = 0$ admits a "unique positive definite solution" $P \in \mathbb{R}^{d \times d}$. Under stabilizability of $(A, B)$ and detectability of $(A, Q^{1/2})$ (with $Q \succeq 0$ and $R \succ 0$), the unique stabilizing solution $P$ is positive semidefinite rather than strictly positive definite; strict positive definiteness requires full observability of $(A, Q^{1/2})$.
- **Formalization and counterexample**:
  - `Papers.arxiv_2402_01402.LQR.existsUnique_posSemidef_isContinuousARE` (`Papers/arxiv_2402_01402/RiccatiLQR.lean`) proves existence and uniqueness of the positive semidefinite stabilizing solution under stabilizability of $(A, B)$ and detectability of $(A, Q^{1/2})$.
  - `Papers.arxiv_2402_01402.LQR.posDef_of_isStabilizingCARE_of_isObservable` (`Papers/arxiv_2402_01402/RiccatiLQR.lean`) proves $P \succ 0$ when $(A, Q^{1/2})$ is observable.
  - `Papers.arxiv_2402_01402.LQR.lqr_detectable_not_posDef_counterexample` (`Papers/arxiv_2402_01402/RiccatiLQR.lean`) constructs an explicit $2 \times 2$ counterexample with $A = \mathrm{diag}(-1, 1)$, $B = I_2$, $R = I_2$, and $Q = \mathrm{diag}(0, 3) \neq 0$, where $(A, B)$ is controllable (hence stabilizable) and $(A, Q^{1/2})$ is detectable, yet the unique positive semidefinite stabilizing CARE solution $P_0 = \mathrm{diag}(0, 3)$ is singular ($\neg P_0 \succ 0$) and no positive definite CARE solution exists.

### 2. State-Weight Term in Eq. (12)

- **Compiled location**: `main.tex`, Subsection 2.1, Eq. (12), line 269.
- **Note**: Eq. (12) is printed as
  $$A^\top(y) P(y) + P(y) A(y) - P(y) B(y) R^{-1} B^\top(y) P(y) + Q = -Q(y),$$
  duplicating the state weight on both sides rather than $+ Q(y) = 0$.
- **Formalization and witness**:
  - `Papers.arxiv_2402_01402.OptimalControl.IsPointwiseStabilizingSDRE` and `Papers.arxiv_2402_01402.OptimalControl.existsUnique_isPointwiseStabilizingSDRE` (`Papers/arxiv_2402_01402/SDREAndTwoBoxes.lean`) formalize the state-dependent CARE $A^\top(y) P(y) + P(y) A(y) - P(y) B(y) R^{-1} B^\top(y) P(y) + Q(y) = 0$.
  - `Papers.arxiv_2402_01402.OptimalControl.sdre_duplicated_stateWeight_fin_one_witness` (`Papers/arxiv_2402_01402/SDREAndTwoBoxes.lean`) verifies in dimension $d = 1$ with $A = 0$, $B = 1$, $R = \frac{1}{2} I_1$, and $Q = c I_1$ ($c > 0$) that the genuine CARE solution is $P_{\mathrm{care}} = \sqrt{c/2}\,I_1$, whereas the literal equation $+ Q = -Q$ yields $P_{\mathrm{dup}} = \sqrt{c}\,I_1 \neq P_{\mathrm{care}}$.

### 3. Scalar Feedback Factor in the Academic SDRE Example

- **Compiled location**: `main.tex`, Subsection 4.3 (`Academic Optimal Control Example`), lines 906–910.
- **Note**: With $B = I_d$, $R = \frac{1}{2} I_d$, and $P(x) = \frac{1}{2}\mathrm{diag}(\partial_{x_1} V(x)/x_1, \dots, \partial_{x_d} V(x)/x_d)$, substituting into the SDRE feedback law $u(x) = -R^{-1} B^\top P(x) x$ gives $u(x) = -2 P(x) x = -\nabla V(x)$, matching the optimal HJB feedback control. Line 908 instead prints $u(x) = -\frac{1}{2} P(x) x = -\frac{1}{4} \nabla V$ (substituting $R$ in place of $R^{-1} = 2 I_d$).
- **Formalization and witness**:
  - `Papers.arxiv_2402_01402.Benchmarks.academic_sdreFeedback_eq_neg_gradV` (`Papers/arxiv_2402_01402/Benchmarks.lean`) proves that for $x_i \neq 0$, `OptimalControl.sdreFeedback` with $R = \frac{1}{2} I_d$ and `academicDiagonalP` equals $-\nabla V(x)$, agreeing with `OptimalControl.optimalFeedback`.
  - `Papers.arxiv_2402_01402.Benchmarks.academic_literal_formula_eq_neg_quarter_gradV` (`Papers/arxiv_2402_01402/Benchmarks.lean`) proves that the literal expression $-\frac{1}{2} P(x) x$ evaluates to $-\frac{1}{4} \nabla V(x)$ when $x_i \neq 0$, differing from $-\nabla V(x)$ whenever $\nabla V(x) \neq 0$.

## Source & Attribution

- **Title**: *A comparison study of supervised learning techniques for the approximation of high dimensional functions and feedback control*
- **Author(s)**: Mathias Oster, Luca Saluzzi, Tizian Wenzel
- **Copyright**: Copyright © 2024 Mathias Oster, Luca Saluzzi, Tizian Wenzel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.01402 (`arXiv:2402.01402v1`); arXiv `math.NA` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

This formalization covers the mathematical definitions, optimality theorems, algebraic and functional identities, benchmark specifications, and equilibrium analyses across Sections 2, 3, and 4 of `arXiv:2402.01402v1` under standard Lean axioms:

- **Section 2 (Optimal Control, LQR, and SDRE)**: Control-affine infinite-horizon optimal control, Hamilton–Jacobi–Bellman (HJB) residual and verification theorems (`HJBVerification.lean`), continuous-time Hurwitz stabilizability/detectability duality, Kleinman continuous-time algebraic Riccati equation (CARE) existence/uniqueness, closed-loop LQR optimality and observability positive-definiteness (`RiccatiLQR.lean`), and pointwise State-Dependent Riccati Equation (SDRE) existence/uniqueness, surrogate gradient feedback error bounds, and Two-Boxes local exponential stabilization (`SDREAndTwoBoxes.lean`).
- **Section 3 (Supervised Learning Architectures)**: Functional Tensor Trains (FTT), matrix-chain contraction equivalence, rank-1 outer-product and rank-2 additive representations, parameter complexity bounds, discrete quadrature Parseval identities, block-sparse upper-shift TT cores (`p = 4, g = 3`) with total-degree conservation, variable locality, and TT-Gradient Cross loss (`TensorTrains.lean`); strictly positive definite kernels, Moore–Aronszajn RKHS existence/uniqueness, Gaussian, exponential, and Matérn radial basis kernels, and fractional Sobolev norm equivalence (`KernelRKHS.lean`); empirical MSE orthogonal projection and Tikhonov-regularized kernel ridge regression representer theorems (`KernelRepresenter.lean`); and feedforward and residual neural network layers, Lipschitz continuity, zero-weight identity recovery, non-closure under addition of fixed-width ReLU networks, and the 16D benchmark architecture parameter count (`NeuralNetworks.lean`).
- **Section 4 (Analytical Benchmarks and Equilibria)**: Relative $\ell^2$ test error, low-rank vs. high-rank benchmark functions, localized kink regularity family, academic HJB inverse design and diagonal SDRE factorization, and 1D Neumann Allen–Cahn semi-discretization equilibria and Fourier initial conditions (`Benchmarks.lean`).

Empirical numerical experiments, solver runtime measurements, and non-formalized heuristic commentary in Section 4 are outside the scope of the Lean formalization. Three compiled statement discrepancies in `arXiv:2402.01402v1` are documented with verified repairs and counterexamples in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2402_01402.lean` — Root umbrella importing all formalized modules.
- `Papers/arxiv_2402_01402/HJBVerification.lean` — Control-affine trajectories, HJB residual, Hamiltonian completion of squares, and infinite-horizon HJB verification (Section 2, Eqs. (1)–(6)).
- `Papers/arxiv_2402_01402/RiccatiLQR.lean` — Hurwitz stabilizability/detectability duality, Kleinman CARE existence and uniqueness, LQR closed-loop cost optimality, observability positive-definiteness, and a `Fin 2` counterexample (Subsection 2.1, Eqs. (7)–(10)).
- `Papers/arxiv_2402_01402/SDREAndTwoBoxes.lean` — Pointwise SDRE existence and uniqueness, `Fin 1` comparison witness for Eq. (12), surrogate gradient feedback bounds, and Two-Boxes local exponential stabilization (Subsections 2.1, 3.2.2, and 4.4, Eqs. (11)–(12)).
- `Papers/arxiv_2402_01402/TensorTrains.lean` — Functional Tensor Train evaluation, matrix-chain contraction, rank-1 and rank-2 realizations, storage count bound, discrete Parseval norm identity, block-sparse cores (Example 1, Block Sparsity), variable locality (Definition 1), and TT-Gradient Cross loss (Subsection 3.2, Eqs. (14)–(17)).
- `Papers/arxiv_2402_01402/KernelRKHS.lean` — Strictly positive definite kernels, Moore–Aronszajn RKHS existence and uniqueness, finite sample span dimension, and Gaussian, exponential, and Matérn kernels with fractional Sobolev norm equivalence (Subsections 3.1 and 3.3, Eq. (18)).
- `Papers/arxiv_2402_01402/KernelRepresenter.lean` — Empirical MSE orthogonal projection representer theorem, minimum-norm interpolation, and Tikhonov-regularized kernel ridge regression representer theorem (Subsections 3.1 and 3.3, Eqs. (13) and (19)).
- `Papers/arxiv_2402_01402/NeuralNetworks.lean` — Feedforward and residual layers, Lipschitz bounds, zero-weight identity recovery, non-closure under addition of fixed-width ReLU networks, and the 16D architecture (`797,185` parameters) (Subsections 3.1, 3.4, and Section 4, Eqs. (20)–(21)).
- `Papers/arxiv_2402_01402/Benchmarks.lean` — Relative $\ell^2$ test error, low- vs. high-rank benchmark functions, localized kink regularity family, academic HJB inverse design and diagonal SDRE factorization, and 1D Neumann Allen–Cahn equilibria (Section 4, Eqs. (22)–(26)).
