# A Method to Extrapolate the Data for the Inverse Magnetisation Problem with a Planar Sample

Formalization in Lean 4 (`v4.36.0`) of Dmitry Ponomarev, *A method to extrapolate the data for the inverse magnetisation problem with a planar sample* (`arXiv:2411.09331v1`, 2024).

## Formalization Notes

1. **Bottom-left operator entry in Algorithm step `(iv)` (`ponomarev_paper_preprint.tex`, Section 2, Eq. `(2.3)`, line 139)**:
   - **Compiled statement (`arXiv:2411.09331v1`, line 139)**: The second equation of the coupled eigenvalue problem in step `(iv)` of the Algorithm is written as
     $$K_{12} \star_Q \varphi_{12}^n + \mathcal{S}_J K_3 \star_Q \varphi_3^n = \lambda_n \varphi_3^n \quad \text{on } Q,$$
     repeating $K_{12} \star_Q$ in the $(2, 1)$ block position.
   - **Note**: In the justification section immediately following (lines 188–194), the coupled block operator is defined as
     $$\mathcal{L}_J := \begin{bmatrix} K_{12} \star_Q & K_3 \star_Q \\ K_3 \star_Q & \mathcal{S}_J K_3 \star_Q \end{bmatrix},$$
     which is self-adjoint on $[L^2(Q)]^2$ (`Papers.arxiv_2411_09331.isSelfAdjoint_blockOpL`) and therefore has real eigenvalues $\lambda_n \in \mathbb{R}$ and mutually orthogonal eigenvectors. With $K_{12} \star_Q$ in the $(2, 1)$ entry, the operator is asymmetric because $K_{12} = -\frac{1}{2} p_h < 0$ whereas $K_3 = -\frac{1}{2} \partial_h p_h > 0$ for $|\mathbf{x} - \mathbf{t}| < \sqrt{2}\,h$.
   - **Counterexample and formalization**: `Papers.arxiv_2411_09331.not_isSelfAdjoint_printedBlockOpL` in `Papers/arxiv-2411.09331/ExtrapolationAlgorithm.lean` proves that the literal printed operator (`Papers.arxiv_2411_09331.printedBlockOpL`) fails `IsSelfAdjoint` on the intended-domain disk $Q = B(0, 1/2) \subset \mathbb{R}^2$ at height $h = 1$ for every truncation rank $J \in \mathbb{N}$ and eigenmode family $(\phi_j, \mu_j)$. `DoubleSpectralData.eig_coupled_bot` uses the symmetric $(2, 1)$ operator $K_3 \star_Q$ matching $\mathcal{L}_J$.

## Source & Attribution

- **Title**: *A Method to Extrapolate the Data for the Inverse Magnetisation Problem with a Planar Sample*
- **Author(s)**: Dmitry Ponomarev
- **Copyright**: Copyright © 2024 Dmitry Ponomarev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.09331 (`arXiv:2411.09331v1`); arXiv math.AP (2024-11-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All formal mathematical definitions, propositions, equations, operator identities, and spectral algorithm constructions in Sections 1 and 2 of `arXiv:2411.09331v1` (`ponomarev_paper_preprint.tex`) are formalized in Lean 4 inside `namespace Papers.arxiv_2411_09331` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with one typographical operator-entry repair in Section 2, Eq. `(2.3)` documented in `## Formalization Notes`. Section 3 consists solely of numerical experiments and plots illustrating the algorithm on a four-rectangle sample and contains no mathematical propositions or proofs to formalize.

## Module Map

- [`Papers/arxiv-2411.09331.lean`](Papers/arxiv_2411_09331/): Top-level umbrella re-exporting all six formalization modules.
- [`Papers/arxiv-2411.09331/PoissonKernel.lean`](Papers/arxiv_2411_09331/PoissonKernel.lean): Two-dimensional Poisson kernel $p_h(\mathbf{x}) = \frac{h}{2\pi (|\mathbf{x}|^2 + h^2)^{3/2}}$, partial derivatives $\partial_{x_1} p_h$, $\partial_{x_2} p_h$, $\partial_h p_h$, the forward vertical magnetic field operator $B_3(\mathbf{x}, h)$ (Eq. `(1.1)`), smoothness, pointwise decay bounds, and $L^1 / L^2$ integrability estimates.
- [`Papers/arxiv-2411.09331/PoissonKernelAnalytic.lean`](Papers/arxiv_2411_09331/PoissonKernelAnalytic.lean): Support-restriction equivalence, holomorphic extension of $B_3(\cdot, h)$ to the complex strip $\{|\mathrm{Im}\, z_1|, |\mathrm{Im}\, z_2| < h/2\}$, real-analyticity on $\mathbb{R}^2$, and unique continuation from any nonempty open set $Q \subseteq \mathbb{R}^2$.
- [`Papers/arxiv-2411.09331/FourierUniqueness.lean`](Papers/arxiv_2411_09331/FourierUniqueness.lean): Two-dimensional Fourier transforms of $p_h$, $\partial_{x_i} p_h$, and $\partial_h p_h$, the Riesz-transform representation $B_3(\mathbf{x}, h) = -\frac{1}{2}(\partial_h p_h \star f_M)(\mathbf{x})$ with $f_M = \mathcal{R}_1 M_1 + \mathcal{R}_2 M_2 + M_3$ (Eq. `(2.1)`), positivity and injectivity of $-\frac{1}{2}(\partial_h p_h \star \cdot)$ on $L^2(\mathbb{R}^2)$, and global uniqueness of the extrapolant $B_3^{\mathrm{ext}}$ (Proposition 1).
- [`Papers/arxiv-2411.09331/TruncatedOperators.lean`](Papers/arxiv_2411_09331/TruncatedOperators.lean): Truncated convolution operators $K_{12} \star_Q$ and $K_3 \star_Q$ on $L^2(Q)$, Hilbert–Schmidt compactness and self-adjointness, strict negativity and dense range of $K_{12} \star_Q$, orthonormal eigenbasis $(\phi_j, \mu_j)$, auxiliary operator $\mathcal{S}_J$ (Eq. `(2.2)`), kernel identity with remainder $r_J$ satisfying $\|r_J(\cdot, \mathbf{x})\|_{L^2(Q)} \to 0$ uniformly on $Q$, and self-adjointness of $\mathcal{S}_J (K_3 \star_Q)$.
- [`Papers/arxiv-2411.09331/BlockOperator.lean`](Papers/arxiv_2411_09331/BlockOperator.lean): Weak-derivative integration by parts for $(M_1, M_2) \in [W^{1,2}(\mathbb{R}^2)]^2$ supported in $Q$, coupled vector system (Eq. `(2.8)`), self-adjoint compact $2 \times 2$ block operator $\mathcal{L}_J$ on $[L^2(Q)]^2$, spectral basis of $\mathcal{L}_J$, and reformulated equation (Eq. `(2.9)`) whose defect tends to $0$ in $L^2(Q)$ as $J \to \infty$.
- [`Papers/arxiv-2411.09331/ExtrapolationAlgorithm.lean`](Papers/arxiv_2411_09331/ExtrapolationAlgorithm.lean): Double-spectral extrapolation algorithm steps `(i)`–`(v)` (Eqs. `(2.3)`–`(2.6)`), spectral expansion coefficients $b_n$, extended modes $\widetilde{\varphi}_{12}^n$ on $\mathbb{R}^2$, consistency $\widetilde{\varphi}_{12}^n = \varphi_{12}^n$ almost everywhere on $Q$, global real-analyticity of $B_3^{\mathrm{ext}}$ on $\mathbb{R}^2$, a concrete non-degenerate intended-domain witness on the open unit disk, and the counterexample `not_isSelfAdjoint_printedBlockOpL` for Eq. `(2.3)`.
