# Efficient Pseudometrics for Data-Driven Comparisons of Nonlinear Dynamical Systems

## Formalization Notes

Source paper: Bryan Glaz, *Efficient pseudometrics for data-driven comparisons of nonlinear dynamical systems* (`arXiv:2409.18681`, *Nonlinear Dynamics*, 2025, DOI `10.1007/s11071-025-11085-4`).

### 1. Triangle Inequality for Cross-Evaluated Bounds $d_{\max}$ and $d_{\mathrm{avg}}$ (Remark 7, `metrics_paper_arxiv.tex:649-651`)

#### Note

Remark 7 (`metrics_paper_arxiv.tex`, lines 649–651) states that all three deviations from conjugacy $d_{\min}$, $d_{\max}$, and $d_{\mathrm{avg}}$ defined in Eqs. (29)–(31) are pseudometrics—specifically, that each satisfies the triangle inequality $d(a,b) \le d(a,c) + d(b,c)$—on the grounds that $r_1$ and $r_2$ are pseudometrics over $U(N_\Psi)$ and $d_{\min}$, $d_{\max}$, and $d_{\mathrm{avg}}$ are Euclidean norms of two-component residual vectors.

While the optimal single-objective residuals
$$r_1^*(a,b) = \inf_{C \in U(N_\Psi)} \|\Phi_b - C \Phi_a\|_F, \qquad r_2^*(a,b) = \inf_{C \in U(N_\Psi)} \|\Lambda_a - C^* \Lambda_b C\|_F$$
and the lower corner bound
$$d_{\min}(a,b) = \sqrt{r_1^*(a,b)^2 + r_2^*(a,b)^2}$$
are indeed genuine pseudometrics, $d_{\max}(a,b) = \sqrt{r_1(C_{r_2}(a,b))^2 + r_2(C_{r_1}(a,b))^2}$ and $d_{\mathrm{avg}}(a,b)$ evaluate each objective at the *other* objective's minimizer. Because the cross-residual $(a,b) \mapsto r_1(C_{r_2}(a,b))$ does not satisfy the triangle inequality when the optimal eigenvalue permutation $C_{r_2}$ jumps across triples of systems, $d_{\max}$ and $d_{\mathrm{avg}}$ violate the triangle inequality in general.

#### Counterexample (`Papers.arxiv_2409_18681.dmax_triangle_counterexample`)

Take $N_\Psi = 2$ and three systems $a, c, b$ sharing identical trajectory matrices
$$\Phi_a = \Phi_b = \Phi_c = \begin{pmatrix} 100 & 0 \\ 0 & 0 \end{pmatrix}$$
and diagonal eigenvalue matrices
$$\Lambda_a = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \qquad \Lambda_c = \begin{pmatrix} e^{i\pi/3} & 0 \\ 0 & 0 \end{pmatrix}, \qquad \Lambda_b = \begin{pmatrix} e^{i 2\pi/3} & 0 \\ 0 & 0 \end{pmatrix}.$$

1. For every pair, $C_{r_1} = I_2$ is a global minimizer of $r_1$ with $r_1(I_2) = 0$.
2. For $(a, c)$ and $(c, b)$, the nonzero eigenvalues are separated by $\pi/3$, so $|e^{i\theta_1} - e^{i\theta_2}|^2 = 1 < 2 = |e^{i\theta_1} - 0|^2 + |0 - e^{i\theta_2}|^2$; thus $C_{r_2}(a,c) = C_{r_2}(c,b) = I_2$ is the unique minimizer of $r_2$, giving $r_1(C_{r_2}(a,c)) = r_1(C_{r_2}(c,b)) = 0$ and
   $$d_{\max}(a, c) = 1, \qquad d_{\max}(c, b) = 1.$$
3. For $(a, b)$, the nonzero eigenvalues are separated by $2\pi/3$, so $|1 - e^{i 2\pi/3}|^2 = 3 > 2$; hence the swap permutation matrix $P = \left(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\right)$ is the unique minimizer of $r_2$, giving $r_1(P) = \|\Phi - P\Phi\|_F = 100\sqrt{2}$ and
   $$d_{\max}(a, b) = \sqrt{20000 + 3} = \sqrt{20003} > 2 = d_{\max}(a, c) + d_{\max}(c, b).$$

#### Sharp resolution

- `Papers.arxiv_2409_18681.dminResidual_nonneg`, `dminResidual_self`, `dminResidual_symm`, and `dminResidual_triangle` prove that $d_{\min}$ satisfies all pseudometric axioms unconditionally.
- `Papers.arxiv_2409_18681.dmax_triangle_counterexample` (in `Papers/arxiv_2409_18681/ParetoGeometry.lean`) constructs the $2 \times 2$ complex matrix witness above and proves $d_{\max}(a,c) + d_{\max}(c,b) < d_{\max}(a,b)$.

## Source & Attribution

- **Title**: *Efficient pseudometrics for data-driven comparisons of nonlinear dynamical systems*
- **Author(s)**: Bryan Glaz
- **Copyright**: Copyright © 2025 Bryan Glaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.18681 (`arXiv:2409.18681`); DOI: https://doi.org/10.1007/s11071-025-11085-4; Nonlinear Dynamics (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Bryan Glaz's paper *Efficient pseudometrics for data-driven comparisons of nonlinear dynamical systems* (`arXiv:2409.18681`). Every formalized definition, proposition, theorem, analytical optimization formula, and dynamical example is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2409_18681`.

## Modules

| Module | Source section(s) | Main contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2409_18681.lean` | Umbrella | Re-exports all formalized modules for `arXiv:2409.18681`. |
| `Papers/arxiv_2409_18681/Basic.lean` | Sections 2–3 | Discrete-time Koopman pullback `koopmanPullback`, eigenfunction invariance under topological conjugacy (`IsKoopmanEigenfunction.comp_conjugacy`), observable-space and eigenfunction-space Frobenius residuals (`obsSystemResidual`, `obsTrajResidual`, `eigSystemResidual`, `unitaryEigSystemResidual`, `eigTrajResidual`, `normEigTrajResidual`, `normEigSystemResidual`), and Proposition 1 (`obsSystemResidual_eq_zero_iff_eigSystemResidual_eq_zero`, `obsTrajResidual_eq_zero_iff_eigTrajResidual_eq_zero`). |
| `Papers/arxiv_2409_18681/UnitaryConjugacy.lean` | Sections 4.1–4.2.1 | Left/right unitary invariance of the Frobenius norm, permutation and diagonal unitary matrix characterization, trace expansion (`unitaryEigSystemResidual_sq_eq`), harmonic trajectory matrix (`harmonicTrajectoryMatrix`), Theorem 1 (`unitary_opt_soln_eq_zero`, `exists_unitary_eig_residuals_eq_zero`), Remark 2 scalar normalization, and Remark 4 diagonal-unitary invariance of $r_2(C)$ (`unitaryEigSystemResidual_diag_mul`). |
| `Papers/arxiv_2409_18681/ParetoGeometry.lean` | Section 4.1 & Section 4.2.2 (Theorem 2, Eqs. (29)–(31)) | Euclidean deviation from conjugacy (`deviationFromConjugacy`), Pareto front bounding rectangle (`pareto_point_mem_boundingRect`, `dminBound`, `dmaxBound`), Stone's (1991) exact 2D integral identity for `davgBound` (`davgBound_eq_double_integral`), pseudometric axioms for `dminResidual` (`dminResidual_triangle`), and a $2 \times 2$ complex counterexample to the triangle inequality for `dmax` (`dmax_triangle_counterexample`). |
| `Papers/arxiv_2409_18681/AnalyticalSolutions.lean` | Sections 4.3–4.4 | Unitary Procrustes optimality of $C_{r_1} = U_\phi V_\phi^*$ (`unitaryProcrustes_isMin`, `exists_unitaryProcrustes_minimizer`), Birkhoff/Hoffman–Wielandt permutation assignment (`unitaryDiagConj_ge_perm_sum_sq`), polar diagonal phase alignment (`polarDiagUnitary`, `polarDiagUnitary_isMin`, `phaseAlignedPerm_dominates_perm`), and $\Psi$-space recovery $T_C = (\Omega W_g)^{-1} C W_f$ (`recoverObsTransform`, `recoverObsTransform_conjugate_of_unitary`). |
| `Papers/arxiv_2409_18681/Examples.lean` | Section 5 | Section 5.1 two-parameter nonlinear benchmarking ODE systems (`benchFieldF`, `benchFieldG`), linear topological conjugacy at $\alpha = \beta = 1$ (`benchHomeo_isTopologicalConjugacy`), exact three-observable Koopman generator closures (`benchKoopmanF_closure`, `benchKoopmanG_closure`), similarity at $\alpha = \beta = 1$ (`benchKoopman_similar_at_one`), non-unitarity of the observable similarity transform (`benchObsLiftMat_not_unitary`), and Section 5.2 piecewise hopping acceleration (`hoppingAccel`), discrete mutual information (`discreteMutualInfo`), and state-dependent morphological computation (`morphologicalComputation`). |

## Scope and Formalization Notes

- **Mathematical results**: All analytical propositions, theorems, optimization solutions, and dynamical system models in Sections 2–5 are formalized under standard Lean axioms. Empirical MATLAB grid simulations and actuator trajectory plots (Figures 2–11 and Table 1) are numerical experiments rather than mathematical theorems and are not hardcoded.
- **Remark 7 (`## Formalization Notes`)**: Remark 7 claims that $d_{\min}$, $d_{\max}$, and $d_{\mathrm{avg}}$ all satisfy the triangle inequality. We prove that $d_{\min}$ is an unconditional pseudometric (`dminResidual_triangle`) and provide an explicit $2 \times 2$ complex matrix counterexample (`dmax_triangle_counterexample`) showing that $d_{\max}$ violates the triangle inequality when the optimal eigenvalue permutation jumps. See `## Formalization Notes` for full details.
