# Formalization of `arXiv:2404.19163v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, mixed-precision matrix splitting bounds, polynomial error expansions, parameter-free cubic stopping criterion, convergence proofs, and numerical-matrix constructions in:

> Adela Habib, Joshua Finkelstein, and Anders M. N. Niklasson, *Efficient Mixed-Precision Matrix Factorization of the Inverse Overlap Matrix in Electronic Structure Calculations with AI-Hardware and GPUs*, `arXiv:2404.19163v1` (2024).

## Formalization Notes

The notes below record three minor typographical and algebraic discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2404.19163v1`) during formalization, together with their machine-checked counterexamples and amended statements in `Papers/arxiv_2404_19163/PolynomialIteration.lean` and `Papers/arxiv_2404_19163/ApplicationsAndErrata.lean`.

### 1. Left-hand side symbol in the $\delta_n$-expanded iterate update (`main.tex`, line 197)

- **Source statement**: In Section 3 (Eq. (16), `main.tex`, line 197), replacing $X_n$ by $\delta_n = X_n - I$ in the polynomial expansion is printed as
  $$X_{n+1} = Z_n \left(\sum_{k=0}^m c_k \delta_n^k \right).$$
- **Note**: The left-hand side is printed as the Gram residual $X_{n+1} = Z_{n+1}^{\mathsf{T}} S Z_{n+1}$ rather than the factor iterate $Z_{n+1}$ (compare Eq. (13): $Z_{n+1} = Z_n \sum_{k=0}^m a_k X_n^k$). For $m = 2$, $Z_{n+1} = Z_n (I - \frac{1}{2}\delta_n + \frac{3}{8}\delta_n^2)$, whereas $X_{n+1} = I + \frac{5}{8}\delta_n^3 - \frac{15}{64}\delta_n^4 + \frac{9}{64}\delta_n^5$ for symmetric $S$.
- **Counterexample and formalization**: `erratum_delta_form_lhs_counterexample` (`ApplicationsAndErrata.lean`) proves that on the $2 \times 2$ symmetric positive-definite matrix $S = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ and $Z_0 = \begin{pmatrix} 3/4 & -1/4 \\ -1/4 & 3/4 \end{pmatrix}$, $X_1 \neq Z_0 (I - \frac{1}{2}\delta_0 + \frac{3}{8}\delta_0^2)$. The repaired factor update is formalized in `iterPoly2_eq_delta_form` (`PolynomialIteration.lean`).

### 2. Missing $\sin(j + 1)$ factor in the synthetic pre-overlap matrix (`main.tex`, line 397)

- **Source statement**: In Section 5.1 (Eq. (39), `main.tex`, line 397), the synthetic pre-overlap matrix is printed as
  $$\tilde{S}_{i,j} := \exp\!\left(\frac{-|i-j|}{2}\right)\sin(i+1), \qquad 1 \le i, j \le N,$$
  immediately after stating (line 395) that $\tilde{S}$ mimics symmetry, sparsity, and positive definiteness.
- **Note**: Because the factor $\sin(i+1)$ depends only on the row index $i$ and omits the corresponding column factor $\sin(j+1)$, $\tilde{S}_{1,2} = e^{-1/2}\sin 2 \neq e^{-1/2}\sin 3 = \tilde{S}_{2,1}$, so $\tilde{S}$ is not symmetric for $N \ge 2$.
- **Counterexample and formalization**: `erratum_synthetic_preoverlap_not_symm` (`ApplicationsAndErrata.lean`) proves `¬ (syntheticPreOverlapRaw 2).IsSymm` by comparing entries $(1, 0)$ and $(0, 1)$ (corresponding to $1$-based $(2, 1)$ and $(1, 2)$, giving $\sin 3 < \sin 2$). In Lean, 0-based `i, j : Fin N` encode the paper's $1$-based indices $i + 1, j + 1 \in \{1, \dots, N\}$, so the sine factors are evaluated at $(i : \mathbb{R}) + 2$ and $(j : \mathbb{R}) + 2$. The symmetric construction $\tilde{S}^{\mathrm{sym}}_{i,j} = \exp(-|i-j|/2)\sin(i+1)\sin(j+1)$ ($1 \le i, j \le N$) is formalized in `syntheticPreOverlapSymm` and `isSymm_syntheticPreOverlapSymm` (`ApplicationsAndErrata.lean`).

### 3. Sign and polynomial-coefficient typos in Appendix A (`main.tex`, lines 636–637, 643, 652–653)

- **Source statements**:
  1. In Appendix A (lines 636–637), substituting $X_n = I + \delta_n$ into $Z_{n+1}^{\mathsf{T}} S Z_{n+1}$ is printed with $(I - \delta_n)$ in place of $(I + \delta_n)$ (and $\delta_0^k$ in place of $\delta_n^k$ in lines 641–646), although lines 641–646 expand $(a_0 + a_1(1 + \delta_n) + a_2(1 + \delta_n)^2)^2(1 + \delta_n)$.
  2. On line 643, the coefficient of $\delta_n^2$ in the symbolic expansion is printed as $2a_0 a_1 + 6a_0 a_2 + 6a_1^2 + 12a_1 a_2 + 10a_2^2$ (with $6a_1^2$ instead of $3a_1^2$).
  3. On line 652, the intermediate fraction $2 \cdot \frac{15}{8} \cdot \frac{3}{8}$ is printed as $\frac{90}{4}$ instead of $\frac{90}{64}$ (while line 653 combines both $\frac{90}{64}$ terms into $180$ in the numerator) before arriving at the valid final value $c = \frac{5}{8}$.
- **Counterexample and formalization**: `erratum_appendixA_quadratic_coeff_counterexample` (`ApplicationsAndErrata.lean`) proves that at $(a_0, a_1, a_2) = (15/8, -5/4, 3/8)$ the printed expression evaluates to $75/16 \neq 0$. The exact general degree-5 polynomial expansion with $3a_1^2$ in `errCoeff₂` and its specialization $X_{n+1} - I = \frac{5}{8}\delta_n^3 - \frac{15}{64}\delta_n^4 + \frac{9}{64}\delta_n^5$ are proved in `mul_iterPoly_sq_eq_delta_poly` and `iterX_succ_sub_one` (`PolynomialIteration.lean`).

## Source & Attribution

- **Title**: *Efficient Mixed-Precision Matrix Factorization of the Inverse Overlap Matrix in Electronic Structure Calculations with AI-Hardware and GPUs*
- **Author(s)**: Adela Habib, Joshua Finkelstein, Anders M. N. Niklasson
- **Copyright**: Copyright © 2024 Adela Habib, Joshua Finkelstein, Anders M. N. Niklasson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.19163 (`arXiv:2404.19163v1`); arXiv physics.comp-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem and definition in this formalization is proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- All declarations live inside `namespace Papers.arxiv_2404_19163`.
- **Formalized mathematical content**:
  - Congruence transformation of the generalized eigenvalue problem $H C = S C \boldsymbol{\varepsilon}$ into standard form $H^\perp C^\perp = C^\perp \boldsymbol{\varepsilon}$ via $Z^{\mathsf{T}} S Z = I$ (Section 2.1, Eqs. (5), (10), (11)), including existence and symmetry of the canonical Löwdin factor $S^{-1/2}$.
  - Hadamard matrix splitting $A \approx A^{(h)} + A^{(l)}$, exact splitting identity $A^{(h)} + A^{(l)} = A - A \circ \Delta_h \circ \Delta_l$, componentwise $u_{\mathrm{half}}^2 = 2^{-22}$ error bound, and $(h)(h) + (h)(l) + (l)(h)$ bilinear product and symmetric square decompositions (Section 3.1–3.2, Eqs. (17), (18), (25), (29), (32)).
  - Second-order polynomial iteration $Z_{n+1} = Z_n (a_0 I + a_1 X_n + a_2 X_n^2)$ with $(a_0, a_1, a_2) = (15/8, -5/4, 3/8)$, equivalent $\delta_n$-expansion, general Appendix A degree-5 error polynomial, and canonical cubic residual identity $X_{n+1} - I = \frac{5}{8}\delta_n^3 - \frac{15}{64}\delta_n^4 + \frac{9}{64}\delta_n^5$ (Section 3, Section 4.1, Appendix A).
  - Submultiplicative residual norm bounds, parameter-free stopping ratio $\|X_{n+1} - I\| / \|X_n - I\|^3 < 1$ for $0 < \|X_n - I\| < 1$ (instantiated for both the Frobenius norm $\|\cdot\|_{\mathrm{F}}$ and the spectral $2$-norm $\|\cdot\|_2$), super-exponential decay $\|X_n - I\| \le \|X_0 - I\|^{3^n}$, convergence $X_n \to I$ and $Z_n \to Z$ with $Z^{\mathsf{T}} S Z = I$ and $Z Z^{\mathsf{T}} = S^{-1}$, Table 1 precision scheme taxonomy, and exact-arithmetic invariants of Algorithms 1–3 (Section 3 Eq. (14), Table 1, Section 4).
  - Synthetic overlap matrix spectral shift positive definiteness (Section 5.1), block zero-padding invariance (Section 5.4), an explicit $2 \times 2$ non-diagonal symmetric positive-definite non-vacuity witness, and machine-checked counterexamples for three minor source discrepancies (`## Formalization Notes`).
- **Experimental benchmarks**: Section 5 (`Figures 1–4`) also reports empirical wall-clock timings and norm trajectories on Nvidia A100 GPU / Tensor core hardware and a GPAW $\mathrm{Ag}_{561}$ matrix; those hardware timing measurements are empirical experiments rather than mathematical theorems.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2404_19163/Congruence.lean` | Section 2.1 | `IsGenEigenpair`, `IsInvOverlapFactor`, `lowdinFactor`, `orthHamiltonian`, `orthEigenvectors`, `congruence_transform_iff` |
| `Papers/arxiv_2404_19163/MatrixSplitting.lean` | Section 3.1–3.2 | `uHalf`, `uSingle`, `splitHigh`, `splitLow`, `splitHigh_add_splitLow`, `split_componentwise_error_bound`, `mulThreeTerm`, `sqThreeTerm` |
| `Papers/arxiv_2404_19163/PolynomialIteration.lean` | Section 3, Section 4.1, Appendix A | `iterPoly`, `iterPoly2`, `iterPoly2_eq_delta_form`, `iterZ`, `iterX`, `mul_iterPoly_sq_eq_delta_poly`, `iterX_succ_sub_one` |
| `Papers/arxiv_2404_19163/Convergence.lean` | Section 3 Eq. (14), Table 1, Section 4 | `norm_iterX_succ_sub_one_le`, `stopping_ratio_lt_one`, `frobenius_stopping_ratio_lt_one`, `l2Op_stopping_ratio_lt_one`, `tendsto_iterX_one`, `exists_tendsto_iterZ`, `PrecisionScheme`, `runAlgTol`, `runAlgStopping`, `runAlgStoppingRefine`, `refinement_step_cubic_bound` |
| `Papers/arxiv_2404_19163/ApplicationsAndErrata.lean` | Section 5.1, Section 5.4, Appendix A | `syntheticPreOverlapSymm`, `posDef_spectralShiftOverlap`, `perturbedLowdinGuess`, `zeroPadMatrix`, `iterX_zeroPadMatrix`, `witnessS_posDef`, `erratum_*` |
