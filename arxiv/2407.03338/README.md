# Formalization of `arXiv:2407.03338v1`: Error Inhibiting Methods for Finite Elements

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following five typographical discrepancies appear in the compiled LaTeX source `16_05_2024.tex` (`arXiv:2407.03338v1`, submitted 2024-05-16). Each entry below cites the exact compiled source location, describes the discrepancy, identifies the formal Lean counterexample under the paper's standing assumptions, and points to the amended definition and theorems.

### 1. Zero-Frequency Sign in Partner-Mode Phase Identities (Appendix A, Eq. `\label{3.40}`, lines 1800–1805)

- **Source location**: `16_05_2024.tex` (`arXiv:2407.03338v1`), Appendix A, Eq. `\eqref{3.40}` (lines 1800–1805).
- **Description**: In Eq. `\eqref{3.30}` (lines 1786–1793), the partner frequency is defined by $\nu = \omega - N$ for $\omega > 0$ and $\nu = \omega + N$ for $\omega \le 0$. Immediately below in Eq. `\eqref{3.40}`, the first branch is written for $\omega \ge 0$ rather than $\omega > 0$, stating $e^{i\nu x_{j-1/4}} = -i e^{i\omega x_{j-1/4}}$ and $e^{i\nu x_{j+1/4}} = i e^{i\omega x_{j+1/4}}$ at $\omega = 0$. Because $\nu(0) = N$ and $x_{j-1/4} = jh + h/4$ with $Nh = 2\pi$, one actually has $e^{i N x_{j-1/4}} = e^{i\pi/2} = +i$ and $e^{i N x_{j+1/4}} = e^{3i\pi/2} = -i$, matching the second branch ($\omega \le 0$). (Notice that line 1882 immediately shifts to $\omega > 0$ for the coupled $2 \times 2$ block eigenanalysis.)
- **Lean counterexample**: `Papers.arxiv_2407_03338.exp_bfdPartnerFreq_zero_leftNode_ne_neg_I_mul` in `Papers/arxiv_2407_03338/PseudoFourier.lean`, proved for every `N > 0` and every cell index `j : ℕ`, showing $\exp(i \nu(0) x_{j-1/4}) = i \ne -i \exp(i \cdot 0 \cdot x_{j-1/4})$.
- **Amended formalization**: `exp_bfdPartnerFreq_leftNode_of_pos` / `exp_bfdPartnerFreq_rightNode_of_pos` (`0 < ω`) and `exp_bfdPartnerFreq_leftNode_of_nonpos` / `exp_bfdPartnerFreq_rightNode_of_nonpos` (`ω ≤ 0`) in `Papers/arxiv_2407_03338/PseudoFourier.lean`, together with the separate $\omega = 0$ eigenspace treatment in `pseudoFourierStencil_mode_zero` and `pseudoFourierStencil_partnerMode_zero`.

### 2. Sign of `+\Delta` in Second Symbol $\hat{Q}_2(\omega)$ (Appendix A, Eq. `\label{3.58}`, line 1939)

- **Source location**: `16_05_2024.tex` (`arXiv:2407.03338v1`), Appendix A, Eq. `\eqref{3.58}` (first occurrence, lines 1934–1942; specifically line 1939).
- **Description**: In line 1939, the second eigenvalue symbol $\hat{Q}_2(\omega)$ is printed with $+\Delta$, duplicating the expression for $\hat{Q}_1(\omega)$ in line 1937. Solving the eigenvalue system `\eqref{3.513}` with $r_2 = i(\Omega - \Delta) / (16 c \sin(h\omega/4)\cos^5(h\omega/4))$ requires $-\Delta$ (as also reflected in the asymptotic expansion `\eqref{3.80}` at line 1976, where $\hat{Q}_2(0) = -32(2-c)/(3h^2)$).
- **Lean counterexample**: `Papers.arxiv_2407_03338.bfdSymbol1_violates_second_eigenvalue_system_four_one` in `Papers/arxiv_2407_03338/PseudoFourier.lean`, proved for the grid `(N, ω, c) = (4, 1, -4/13)` (standing assumptions `0 < ω < N` and `|c| ≤ 1, c ≠ 0`), showing that $\Delta > 0$ and that `bfdSymbol1` ($+\Delta$) fails the second eigenvalue system whereas `bfdSymbol2` ($-\Delta$) satisfies both equations.
- **Amended formalization**: `bfdSymbol2` in `Papers/arxiv_2407_03338/PseudoFourier.lean`, together with `bfdRatio_bfdSymbol_eigenvalue_system`, `pseudoFourierStencil_eigenvec2`, and `bfdSymbol2_taylor_isBigO` in `Papers/arxiv_2407_03338/ModeEvolution.lean`.

### 3. Sign of `i` in Second Eigenvector Coefficient $\alpha_2$ (Appendix A, Eq. `\label{3.58}`, line 1959)

- **Source location**: `16_05_2024.tex` (`arXiv:2407.03338v1`), Appendix A, Eq. `\eqref{3.58}` (second occurrence, lines 1958–1960; specifically line 1959).
- **Description**: In line 1959, $\alpha_2$ is printed as $+i (r_2 / |r_2|) / \sqrt{1 + |r_2|^2}$ alongside $\beta_2 = |r_2| / \sqrt{1 + |r_2|^2}$. However, line 1897 defines $r_k = i \beta_k / \alpha_k$, for which $\alpha_2 = +i (r_2 / |r_2|) / \sqrt{1 + |r_2|^2}$ yields $i \beta_2 / \alpha_2 = -r_2$ instead of $r_2$. Changing the leading sign to $\alpha_2 = -i (r_2 / |r_2|) / \sqrt{1 + |r_2|^2}$ gives both $|\alpha_2|^2 + |\beta_2|^2 = 1$ and $i \beta_2 / \alpha_2 = r_2$.
- **Lean counterexample**: `Papers.arxiv_2407_03338.pseudoFourierAlpha2Literal_counterexample_four_one` in `Papers/arxiv_2407_03338/PseudoFourier.lean`, proved for `(N, ω, c) = (4, 1, -4/13)`, verifying that `pseudoFourierAlpha2Literal` gives `I * β₂ / α₂_lit = -bfdRatio2 ≠ bfdRatio2`, while the repaired `pseudoFourierAlpha2` gives `I * β₂ / α₂ = bfdRatio2`.
- **Amended formalization**: `pseudoFourierAlpha2` and `pseudoFourierAlpha2_beta2_norm_and_ratio` in `Papers/arxiv_2407_03338/PseudoFourier.lean`, and the resulting eigenvector equation `pseudoFourierStencil_eigenvec2`.

### 4. Boundary Source Evaluation Point in 2D Compatibility Identity (Section 2.5.4, line 1675)

- **Source location**: `16_05_2024.tex` (`arXiv:2407.03338v1`), Section 2.5.4, displayed system lines 1665–1680 (specifically line 1675).
- **Description**: In the formula for $u_{xxxx}(\pi, y, t)$ obtained by differentiating the 2D forced heat equation $u_t = u_{xx} + u_{yy} + F(x, y, t)$ along $x = \pi$, the last term on line 1675 is printed as $-F_{xx}(0, y, t)$ instead of $-F_{xx}(\pi, y, t)$.
- **Lean counterexample**: `Papers.arxiv_2407_03338.dirichlet2D_uxxxx_pi_literal_counterexample` in `Papers/arxiv_2407_03338/MultiDim.lean`, using the smooth polynomial solution $u(x, y, t) = x^5 / 120$ with forcing $F(x, y, t) = -x^3 / 6$ satisfying $u_t = u_{xx} + u_{yy} + F$ everywhere on $\mathbb{R}^3$, showing that the printed formula evaluates to $0$ while $u_{xxxx}(\pi, y, t) = \pi \ne 0$.
- **Amended formalization**: `dirichlet2D_uxxxx_pi_x` in `Papers/arxiv_2407_03338/MultiDim.lean`, using $-F_{xx}(\pi, y, t)$.

### 5. Sign Convention in 1D Dirichlet Boundary Truncation Error Expansions (Section 2.3.1, lines 1179–1192)

- **Source location**: `16_05_2024.tex` (`arXiv:2407.03338v1`), Section 2.3.1, lines 1179–1192, compared with `\eqref{Intro_30}` (Section 1, line 246).
- **Description**: In Eq. `\eqref{Intro_30}` (line 246), the local truncation error is defined as $\mathbf{T}_e := P(\nabla^2 w) - Q\mathbf{w}$, whereas the four boundary truncation expansions on lines 1179–1192 display the negated quantity $Q u - u'' = -\mathbf{T}_e$ (with opposite signs on the $h^3 u^{(5)}$ and $h^4 u^{(6)}$ terms; line 1191 also omits the letter `x` inside `T_e(_{N+1/4})`).
- **Lean counterexample**: `Papers.arxiv_2407_03338.dirichletStencilLeftMinus_literal_sign_counterexample` in `Papers/arxiv_2407_03338/DirichletStencil.lean`, evaluated on $p(x) = x^5$ with $c = 1$ and $h = 1$, showing that $u''(h/4) - Q u(h/4) = 5/4$ while the printed expansion evaluates to $-5/4$.
- **Amended formalization**: `dirichletStencilLeftMinus_truncation_polynomial`, `dirichletStencilLeftPlus_truncation_polynomial`, `dirichletStencilRightMinus_truncation_polynomial`, `dirichletStencilRightPlus_truncation_polynomial`, and the corresponding `*_truncation_leading_isBigO` theorems in `Papers/arxiv_2407_03338/DirichletStencil.lean` are stated consistently using the `\eqref{Intro_30}` convention `u'' - Q u`.

## Source & Attribution

- **Title**: *Error Inhibiting Methods for Finite Elements*
- **Author(s)**: Adi Ditkowski, Anne Le Blanc, Chi-Wang Shu
- **Copyright**: Copyright © 2024 Adi Ditkowski, Anne Le Blanc, Chi-Wang Shu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.03338 (`arXiv:2407.03338v1`, submitted 2024-05-16); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live strictly inside `namespace Papers.arxiv_2407_03338` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems.

The formalization covers all analytical, algebraic, spectral, stability, convergence-order, and post-processing constructions and theorems in the compiled source `16_05_2024.tex` (`arXiv:2407.03338v1`, lines 1–2253 ending at `\end{document}`):
- Semi-discrete Grönwall / Lax–Richtmyer error bounds and matrix-to-operator semiboundedness equivalence (§1);
- 1D periodic two-point Block Finite Difference (BFD) operator, third-order Taylor consistency, equivalence and coefficient uniqueness with a penalized nodal $P_1$ Discontinuous Galerkin (DG) formulation, interface quadratic form $\Theta_{j-1/2}$, Sylvester congruence inertia proof, and global energy dissipativity for $|c| \le 1$ (§2.1–2.2);
- 1D Dirichlet ghost-point extrapolations ($O(h^6)$), PDE boundary compatibility identities ($u_{xx}, u_{xxxx}$ at $0, \pi$), boundary stencils and truncation error asymptotics, first-cell DG equivalence and 8-parameter uniqueness, boundary quadratic form $\Theta_{3/2}$ with strict negative definiteness of $36 h M$ on $[-1, 1]$, and global strict Dirichlet energy dissipativity (§2.3.1–2.3.2);
- Multi-dimensional extensions via Kronecker products and Kronecker sums in 2D and 3D (periodic and Dirichlet), Gauss–Legendre edge and face $\Theta$ quadrature identities, 2D Dirichlet ghost extrapolations, and 2D PDE boundary compatibility (§2.5–2.6);
- Pseudo-Fourier eigenanalysis on `ZMod N × Fin 2 → ℂ`: partner frequency coupling $\nu(\omega)$, exact block eigenvalues $\hat{Q}_1, \hat{Q}_2$ and normalized eigenvectors $\psi_1, \psi_2$, Von Neumann stability for $|c| \le 1$, global $2N$-mode eigenbasis completeness, Taylor symbol expansions ($O(h^8)$ and $O(h^4)$), uniqueness of the optimal parameter $c = -4/13$, semi-discrete mode evolution via the matrix exponential, 4th-order uniform convergence ($|c| \le 1$), 5th-order optimal convergence and 6th-order low-frequency convergence ($c = -4/13$), and 2D tensor-product plane-wave convergence (§2.5.1, Appendix A);
- Post-processing filters: 1D and 2D periodic spectral low-pass filters (`ZMod.dft` and `ZMod.dft2D`) recovering 6th-order accuracy at $c = -4/13$, Savitzky–Golay ($n = 6, m = 5$) local least-squares optimality and alternating-mode response $-639/2431$, the 12-node $(7, 5)$ smooth-oscillatory filter matrix, and first/second Dirichlet interpolation filters achieving 7th-order accuracy for smooth solutions with $O(h^5)$ oscillatory error (Appendix B).

The figure files (`./Figures/*.eps`, `./Figures/2d_scheme`, `./Figures/2D_stability`, `./Figures/grid_1`, `./Figures/1D_pp_1`, `./Figures/1D_pp_2`) referenced in the source TeX are absent from the source archive, and the empirical Runge–Kutta numerical experiment plots (§§2.3.3, 2.5.3, 2.5.5, B.2.2) are not part of the analytical theorems. All mathematical grid coordinates, ghost-point layouts, and stencil structures illustrated by the missing schematic diagrams are explicitly defined in the compiled text equations (`\eqref{2D_grid}`, `\eqref{dir11}`, `\eqref{dir22}`). Five typographical statement discrepancies in `arXiv:2407.03338v1` are recorded in `## Formalization Notes` together with verified counterexamples and amended statements.

## Module-to-Section Map

| Module | Source Section (`16_05_2024.tex`) | Key Formalized Results |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2407_03338/Defs.lean) | §1, §2.1 | `IsSemiboundedOp`, `norm_err_le_of_isSemiboundedOp`, `tendsto_semiDiscreteGlobalError_zero`, `IsMatrixSemibounded`, `bfdBlockA`, `bfdBlockB`, `bfdBlockC`, `bfdPeriodicMatrix` |
| [`LagrangeMass.lean`](Papers/arxiv_2407_03338/LagrangeMass.lean) | §2.2, §2.3 | `dgLagrangeBasis`, `dgCellInterp`, `bfdCellMass_posDef`, `intervalIntegral_dgLagrangeBasis_mul`, `bfdPeriodicMass_posDef`, `bfdDirichletMass_posDef` |
| [`PeriodicDG.lean`](Papers/arxiv_2407_03338/PeriodicDG.lean) | §2.1, §2.2 | `bfdNodeStencil`, `iteratedDeriv_two_sub_bfdNodeStencil_isBigO`, `dgPenalized_bfd_coeff_unique`, `dgPenalized_weakForm_bfd_iff`, `thetaPeriodicCongr_eq`, `isSemiboundedOp_bfdPeriodicMatrix`, `bfdPeriodicMatrix_not_dissipative_at_three` |
| [`DirichletStencil.lean`](Papers/arxiv_2407_03338/DirichletStencil.lean) | §2.3.1 | `ghostLeftOuter`, `abs_ghostLeftOuter_sub_le`, `dirichlet1D_boundary_compatibility`, `dirichletStencilLeftMinus`, `dirichletStencils_exact_polynomial_deg4`, `dirichletStencilLeftMinus_truncation_isBigO` |
| [`DirichletDG.lean`](Papers/arxiv_2407_03338/DirichletDG.lean) | §2.3.2 | `bfdDirichletMatrix`, `dirichletCell1_dg_iff_bfd`, `dirichletCell1_penalty_unique`, `thetaDirichlet32`, `eigenvalues_thirtySix_mul_thetaDirichletMatrix_neg`, `bfdDirichletMatrix_energy_neg`, `isSemiboundedOp_bfdDirichletMatrix` |
| [`PseudoFourier.lean`](Papers/arxiv_2407_03338/PseudoFourier.lean) | Appendix A (lines 1778–1965) | `bfdPartnerFreq`, `pseudoFourierStencil`, `bfdRatio_bfdSymbol_eigenvalue_system`, `bfdSymbol1_nonpos`, `bfdSymbol2_nonpos`, `pseudoFourierStencil_eigenvec1`, `pseudoFourierStencil_eigenvec2`, `pseudoFourier_complete_eigenbasis` |
| [`MultiDim.lean`](Papers/arxiv_2407_03338/MultiDim.lean) | §2.5, §2.6 | `bfdPeriodicMass2D_posDef`, `isMatrixSemibounded_kroneckerSum`, `isMatrixSemibounded_kroneckerSum3`, `bfdPeriodicMatrix2D`, `bfdDirichletMatrix2D`, `bfdPeriodicMatrix3D`, `bfdDirichletMatrix3D`, `thetaEdgeIntegral_eq_gaussLegendre2`, `thetaFaceIntegral_eq_gaussLegendre4`, `dirichlet2D_uxxxx_pi_x` |
| [`ModeEvolution.lean`](Papers/arxiv_2407_03338/ModeEvolution.lean) | Appendix A (lines 1967–1991) | `bfdSymbol1_taylor_isBigO`, `bfdSymbol2_taylor_isBigO`, `bfdSymbol1_sixth_order_at_optimal`, `bfdSymbol1_fifth_order_iff`, `pseudoFourierModeSol`, `eq_pseudoFourierModeSol_of_hasDerivAt`, `pseudoFourierModeSol_eq_eigen_decomp`, `pseudoFourierModeSol_eq_modal_decomp` |
| [`ConvergenceOrder.lean`](Papers/arxiv_2407_03338/ConvergenceOrder.lean) | §2.5.1, Appendix A (lines 1984–2005) | `pseudoFourierModeSol_asymptotic_decomp`, `pseudoFourierModeSol_nodewise_asymptotic`, `pseudoFourierModeSol_error_fourth_order`, `pseudoFourierModeSol_optimal_fifth_order`, `pseudoFourierModeSol2D_four_mode_decomp`, `pseudoFourierModeSol2D_optimal_isBigO` |
| [`PostProcessing.lean`](Papers/arxiv_2407_03338/PostProcessing.lean) | Appendix B (lines 2053–2252) | `bfdSpectralLowPass1D_optimal_sixth_order`, `bfdSpectralLowPass2D_optimal_sixth_order`, `sgWeights65_normal_eq`, `sgWeights65_min_norm`, `sgWeights65_alternating_response`, `smoothOsc_decomp_exists_unique`, `smoothOscFilterMatrix_spec`, `interpFilterFirst_seventh_order_isBigO`, `interpFilterSecond_seventh_order_isBigO` |
