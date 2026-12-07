# On the Hypomonotone Class of Variational Inequalities (`arXiv:2410.09182v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Khaled Alomar and Tatjana Chavdarova, *On the Hypomonotone Class of Variational Inequalities* (`arXiv:2410.09182v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Statement discrepancies and formalization notes recorded against the compiled source `main.tex` (`arXiv:2410.09182v2`).

### 1. Non-Normality of the Linear Part in Example 2 (`main.tex:254-273`)

- **Source statement**: In Section 4, Example 2 defines the planar affine operator
  $$T_2\begin{bmatrix} x \\ y \end{bmatrix} = \begin{bmatrix} 2x + y - 1 \\ -x - 1.5y + 1 \end{bmatrix}$$
  and remarks (`main.tex:272`) that one can verify that $T_2$ is hypomonotone and not monotone by computing its eigenvalues ($\lambda = \frac{1}{4}(1 - \sqrt{33}) < 0$) and applying Theorem `\label{th:spe-charac-normal-operator}`.
- **Note**: Theorem `\label{th:spe-charac-normal-operator}` requires the operator to be linear and normal ($T T^\dagger = T^\dagger T$). Here $T_2$ is affine rather than linear, and its linear part
  $$A_2 = \begin{bmatrix} 2 & 1 \\ -1 & -3/2 \end{bmatrix}$$
  is not normal because $(A_2 A_2^\top)_{1,2} = -\frac{7}{2} \ne \frac{7}{2} = (A_2^\top A_2)_{1,2}$.
- **Formalization resolution**: Both conclusions stated for $T_2$ remain completely true and are proved directly in `Papers/arxiv_2410_09182/ExamplesAndDivergence.lean`:
  - `example2Op_not_isMonotoneOp` proves non-monotonicity using the source's witnesses $z_1 = [0, 0]^\top$ and $z_2 = [0, 1]^\top$.
  - `example2Op_isHypomonotoneOp` proves directly that $T_2$ is $\frac{3}{2}$-hypomonotone.
  - `example2Matrix_eigenvalue_neg` verifies that $\lambda = \frac{1}{4}(1 - \sqrt{33}) < 0$ is a root of the characteristic polynomial of $A_2$, and `example2Matrix_not_isStarNormal` records that $A_2$ is not normal.

### 2. Non-Normality of the Counterexample Matrix in Remark (`main.tex:447-449`)

- **Source statement**: Following Theorem `\label{th:divergence}`, the Remark (`main.tex:447-449`) notes that the linear operator $F(x) = \mathbf{A}x$ with
  $$\mathbf{A} = \begin{bmatrix} -2 & 0 \\ -1 & -2 \end{bmatrix}$$
  is hypomonotone and not monotone, attributing this to Theorem `\label{th:spe-charac-normal-operator}` via the negative eigenvalue $\lambda = -2$.
- **Note**: The matrix $\mathbf{A}$ is lower-triangular Jordan-block-like and not normal:
  $$\mathbf{A}\mathbf{A}^\top = \begin{bmatrix} 4 & 2 \\ 2 & 5 \end{bmatrix} \ne \begin{bmatrix} 5 & 2 \\ 2 & 4 \end{bmatrix} = \mathbf{A}^\top\mathbf{A}.$$
  Thus Theorem `\label{th:spe-charac-normal-operator}` does not directly apply to $F$.
- **Formalization resolution**: Both conclusions of the Remark hold unconditionally and are proved directly in `Papers/arxiv_2410_09182/ExamplesAndDivergence.lean`:
  - `divOp_isHypomonotoneOp` proves directly that $F$ is $\frac{5}{2}$-hypomonotone.
  - `divOp_not_isMonotoneOp` proves directly that $F$ is not monotone (using $x_0 = [1, 0]^\top$).
  - `divMatrix_not_isStarNormal` and `divLinOp_not_isStarNormal` verify that $\mathbf{A}$ and the induced operator on $\mathbb{R}^2$ are not normal. (By contrast, the saddle game operator in Section 5.1, `expGameLinOp`, is normal and satisfies all hypotheses of Theorem `\label{th:spe-charac-normal-operator}`, as formalized in `expGameOp_isHypomonotone_and_not_isMonotone`.)

## Source & Attribution

- **Title**: *On the Hypomonotone Class of Variational Inequalities*
- **Author(s)**: Khaled Alomar, Tatjana Chavdarova
- **Copyright**: Copyright © 2024 Khaled Alomar, Tatjana Chavdarova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.09182 (`arXiv:2410.09182v2`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, theorems, examples, and appendix characterizations from `arXiv:2410.09182v2` (`main.tex`) over real and complex inner product spaces and Euclidean spaces, proved under standard Lean axioms:

1. **Core Definitions & Operator Relations (`Papers/arxiv_2410_09182/Defs.lean`)**:
   - Unconstrained variational inequality (`\eqref{eq:vi}`) and its equivalence with `F xStar = 0` (`isVariationalInequalitySol_univ_iff`, `isVariationalInequalitySol_univ_iff_eq_zero`).
   - Korpelevich's extragradient iteration (`\eqref{eq:eg}`) on unconstrained inner product spaces (`egMid`, `egSeq`, `egMid_eq`, `egSeq_succ`).
   - Monotonicity, $\mu$-hypomonotonicity, Lipschitz continuity, and the implication from $L$-Lipschitz continuity to $L$-hypomonotonicity (`isHypomonotoneOp_of_lipschitzWith`).
   - Normal complex matrices (`\label{def:normal}`, `isStarNormal_matrix_iff`).
   - Set-valued operator graphs (`\label{def:graph}`, `opGraph`, `singleOpGraph`), relational operator inverses (`\label{def:invese-operator}`, `opInv`, `opGraph_opInv_eq_image_swap`, `not_opInv_comp_eq_id_const`), cohypomonotonicity (`\label{def:cohypomonotone}`, `IsCohypomonotoneOp`), and the duality equivalence between $\rho$-hypomonotonicity of $F$ and $\rho$-cohypomonotonicity of $F^{-1}$ (`isHypomonotone_iff_opInv_isCohypomonotone`).

2. **Spectral Characterization of Normal Operators (`Papers/arxiv_2410_09182/SpectralCharacterization.lean`)**:
   - Unitary diagonalization of normal matrices with eigenvalue verification (`\label{thm:spectral}`, `normal_matrix_spectral_theorem`).
   - Normality of the matrix representation of a normal operator with respect to an orthonormal basis (`\label{lem:normal-operator}`, `toMatrix_adjoint_eq_conjTranspose`, `isStarNormal_toMatrix_of_isStarNormal`).
   - **Normal Spectral Characterization Theorem** (`\label{th:spe-charac-normal-operator}`, `normal_spectral_characterization`, `normal_spectral_characterization_clm`): every normal linear operator $T : \mathcal{H} \to \mathcal{H}$ on a finite-dimensional real Hilbert space possessing at least one complex eigenvalue $\lambda \in \mathrm{Spec}(T_{\mathbb{C}})$ with $\mathfrak{R}(\lambda) < 0$ is hypomonotone and not monotone.

3. **Concrete Examples & Extragradient Divergence (`Papers/arxiv_2410_09182/ExamplesAndDivergence.lean`)**:
   - **Example 1**: concave scaling operator $T_1(x) = -\mu x$ on $\mathbb{R}^2$ (`example1Op_isHypomonotoneOp`, `example1Op_not_isMonotoneOp`, `example1Op_lipschitzWith`).
   - **Example 2**: planar affine operator $T_2(x, y) = (2x + y - 1, -x - \frac{3}{2}y + 1)$ (`example2Op_not_isMonotoneOp`, `example2Op_isHypomonotoneOp`, `example2Matrix_eigenvalue_neg`, `example2Matrix_not_isStarNormal`).
   - **Extragradient Divergence Theorem**: closed-form iterates (`egSeq_divOp_eq`), strict norm growth (`norm_egSeq_divOp_strictMono`), and divergence $\|x_k\| \to +\infty$ for every step size $\gamma > 0$ from $x_0 = [1, 0]^\top$ on $F(x) = \begin{bmatrix} -2 & 0 \\ -1 & -2 \end{bmatrix} x$ (`tendsto_norm_egSeq_divOp_atTop`), together with direct $\frac{5}{2}$-hypomonotonicity (`divOp_isHypomonotoneOp`) and non-monotonicity (`divOp_not_isMonotoneOp`).
   - **Saddle Game (`\eqref{eq:numerical_exp}`)**: $\min_x \max_y (-x^2 + xy + y^2)$, whose normal saddle gradient operator $F(x, y) = (-2x + y, -x - 2y)$ has eigenvalue $-2 + i$ with $\mathfrak{R}(\lambda) = -2 < 0$, satisfies `normal_spectral_characterization` (`expGameOp_isHypomonotone_and_not_isMonotone`), and diverges under extragradient for every $\gamma > 0$ from any nonzero initial point (`tendsto_norm_egSeq_expGameOp_atTop`).

See `## Formalization Notes` for two minor formalization notes concerning the invocations of Theorem `\label{th:spe-charac-normal-operator}` on non-normal planar examples.
