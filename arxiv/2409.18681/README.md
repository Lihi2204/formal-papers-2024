# Efficient Pseudometrics for Data-Driven Comparisons of Nonlinear Dynamical Systems

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source paper: Bryan Glaz, *Efficient pseudometrics for data-driven comparisons of nonlinear dynamical systems* (`arXiv:2409.18681v6`, *Nonlinear Dynamics*, 2025, DOI `10.1007/s11071-025-11085-4`).

### 1. Triangle Inequality for Cross-Evaluated Bounds $d_{\max}$ and $d_{\mathrm{avg}}$ (Remark 7, `metrics_paper_arxiv.tex:649-651`)

#### Note

Remark 7 (`metrics_paper_arxiv.tex`, lines 649–651) states that all three deviations from conjugacy $d_{\min}$, $d_{\max}$, and $d_{\mathrm{avg}}$ defined in Eqs. (29)–(31) are pseudometrics—specifically, that each satisfies the triangle inequality $d(a,b) \le d(a,c) + d(b,c)$—on the grounds that $r_1$ and $r_2$ are pseudometrics over $U(N_\Psi)$ and $d_{\min}$, $d_{\max}$, and $d_{\mathrm{avg}}$ are Euclidean norms of two-component residual vectors.

While the optimal single-objective residuals
$$r_1^*(a,b) = \inf_{C \in U(N_\Psi)} \|\Phi_b - C \Phi_a\|_F, \qquad r_2^*(a,b) = \inf_{C \in U(N_\Psi)} \|\Lambda_a - C^* \Lambda_b C\|_F$$
and the lower corner bound
$$d_{\min}(a,b) = \sqrt{r_1^*(a,b)^2 + r_2^*(a,b)^2}$$
are indeed genuine pseudometrics, $d_{\max}(a,b) = \sqrt{r_1(C_{r_2}(a,b))^2 + r_2(C_{r_1}(a,b))^2}$ and $d_{\mathrm{avg}}(a,b)$ evaluate each objective at the *other* objective's minimizer. Because the cross-residual $(a,b) \mapsto r_1(C_{r_2}(a,b))$ does not satisfy the triangle inequality when the optimal eigenvalue permutation $C_{r_2}$ jumps across triples of systems, $d_{\max}$ and $d_{\mathrm{avg}}$ violate the triangle inequality in general.

#### Counterexample (`Papers.arxiv_2409_18681.dmax_triangle_counterexample`)

Take $N_\Psi = 2$, $T = 144$, and three discrete-time Koopman systems $a, c, b$ with diagonal eigenvalue matrices
$$\Lambda_a = \mathrm{diag}\!\left(1,\; \frac{3}{4} + i\frac{\sqrt{3}}{4}\right), \qquad \Lambda_c = \mathrm{diag}\!\left(1,\; \frac{1}{2}\right), \qquad \Lambda_b = \mathrm{diag}\!\left(1,\; \frac{3}{4} - i\frac{\sqrt{3}}{4}\right)$$
and initial eigenfunction amplitudes $\phi_{0,a} = \phi_{0,b} = (1, 2/\sqrt{3})^T$, $\phi_{0,c} = (1, 2)^T$. The resulting harmonic trajectory matrices $\Phi_{x,i,t} = \phi_{0,x,i} \lambda_{x,i}^{t+1}$ ($0 \le t < 144$) satisfy the row-maximum normalization $\max_t |\Phi_{x,i,t}| = 1$ for all $x \in \{a, c, b\}$ and $i \in \{0, 1\}$, with row $0$ identically equal to $1$ (Euclidean norm $\sqrt{144} = 12$) and row $1$ bounded in Euclidean norm by $\sqrt{4} = 2$ across all three systems.

Writing $p = |C_{00}|^2 \in [0, 1]$ for any unitary matrix $C \in U(2)$, the diagonal-eigenvalue Frobenius identity (`unitaryEigSystemResidual_diagonal_sq_eq`) yields:

1. For $(a, c)$ and $(c, b)$, $r_2(C)^2 = \tfrac{1}{2} - \tfrac{1}{4} p$, so the optimal *permutation* (support pattern up to diagonal unitary phase $\Gamma$) is uniquely the identity $I_2$ ($p = 1$). Consistent with Remark 4 (`unitaryEigSystemResidual_diag_mul`), the global minimizers of $r_2$ are precisely the diagonal unitary matrices $C_{r_2} = \Gamma = \mathrm{diag}(\gamma_0, \gamma_1)$ with $|\gamma_0| = |\gamma_1| = 1$. By Pareto optimality (`IsUnitaryParetoOptimal`), every Pareto-optimal $r_2$-minimizer satisfies $r_1(C_{r_2}) \le r_1(I_2) < 4$ (because row $0$ of $\Phi_c - \Phi_a$ and $\Phi_b - \Phi_c$ vanishes identically), while every $C \in U(2)$ satisfies $r_2(C) \le 1/\sqrt{2} < 1$. Hence for *every* pair of Pareto-optimal single-objective minimizers $(C_{r_1}, C_{r_2})$,
   $$d_{\max}(a, c) < \sqrt{4^2 + 1^2} < 5, \qquad d_{\max}(c, b) < \sqrt{4^2 + 1^2} < 5.$$
2. For $(a, b)$, $r_2(C)^2 = \tfrac{1}{2} + \tfrac{1}{4} p$, so the optimal *permutation* is uniquely the swap $P_{\mathrm{swap}} = \left(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\right)$ ($p = 0$), and the global minimizers of $r_2$ are precisely the antidiagonal unitary matrices $C_{r_2} = \Gamma P_{\mathrm{swap}}$ with $|\gamma_0| = |\gamma_1| = 1$. Every such $r_2$-minimizer swaps row $0$ of $\Phi_a$ into row $1$ and row $1$ into row $0$, giving
   $$r_1(\Gamma P_{\mathrm{swap}}) > 10 \qquad \text{and hence} \qquad d_{\max}(a, b) > 10 > d_{\max}(a, c) + d_{\max}(c, b)$$
   uniformly over *all* Pareto-optimal single-objective minimizers $(C_{r_1}, C_{r_2})$.

#### Sharp resolution

- `Papers.arxiv_2409_18681.dminResidual_nonneg`, `dminResidual_self`, `dminResidual_symm`, and `dminResidual_triangle` prove that $d_{\min}$ satisfies all pseudometric axioms unconditionally.
- `Papers.arxiv_2409_18681.exists_unitaryParetoOptimal_r1_min` and `exists_unitaryParetoOptimal_r2_min` prove by compactness of $U(\iota)$ that Pareto-optimal single-objective minimizers always exist.
- `Papers.arxiv_2409_18681.dmax_triangle_counterexample` (in `Papers/arxiv_2409_18681/ParetoGeometry.lean`) constructs the normalized harmonic-trajectory witness above and proves that $d_{\max}(a,c) + d_{\max}(c,b) < d_{\max}(a,b)$ holds universally across all Pareto-optimal single-objective minimizers $(C_{r_1}, C_{r_2})$.

### 2. Diagonal Phase Alignment $\Gamma$ in Section 4.3 (Eqs. (39)–(40), `metrics_paper_arxiv.tex:677-693`)

#### Note

In Section 4.3 (`metrics_paper_arxiv.tex`, lines 677–693), given an eigenvalue-aligning permutation matrix $P$, the paper seeks a diagonal unitary matrix $\Gamma$ minimizing $r_1(\Gamma P) = \|\Phi_g - \Gamma P \Phi_f\|_F$. Equations (39)–(40) form $\tilde{\Gamma} = \Phi_g (P \Phi_f)^\dagger$ using the Moore–Penrose pseudoinverse $(P \Phi_f)^\dagger$, take its diagonal $\Delta_{\tilde{\Gamma}} = \mathrm{Diag}(\tilde{\Gamma})$, and set $\Gamma = U_{\Delta_{\tilde{\Gamma}}} V_{\Delta_{\tilde{\Gamma}}}^*$. When the rows of $P \Phi_f$ are not mutually orthogonal, $\mathrm{Diag}(\Phi_g (P \Phi_f)^\dagger)$ need not agree in phase with $\mathrm{Diag}(\Phi_g (P \Phi_f)^*)$, so the Moore–Penrose formula is suboptimal in general and can perform strictly worse than $\Gamma = I$ (failing the dominance claim $r_1(C_{r_2}) \le r_1(P)$ at line 693).

#### Counterexample (`Papers.arxiv_2409_18681.moorePenrose_diagPhase_suboptimal`)

Take $N_\Psi = 2$, $P = I_2$, and
$$\Phi_f = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \qquad \Phi_g = \begin{pmatrix} -1 & 2 \\ 0 & 1 \end{pmatrix}.$$
Here $P \Phi_f$ is invertible with $(P \Phi_f)^\dagger = (P \Phi_f)^{-1} = \left(\begin{smallmatrix} 1 & -1 \\ 0 & 1 \end{smallmatrix}\right)$, giving $\Delta_{\tilde{\Gamma}} = \mathrm{Diag}(\Phi_g (P \Phi_f)^{-1}) = \mathrm{diag}(-1, 1)$. Because $\Delta_{\tilde{\Gamma}}$ is already unitary, every singular value decomposition yields $\Gamma_{\mathrm{MP}} = \mathrm{diag}(-1, 1)$ and $r_1(\Gamma_{\mathrm{MP}} P) = 3 > \sqrt{5} = r_1(P)$.

#### Sharp resolution

Expanding $\|\Phi_g - \Gamma (P \Phi_f)\|_F^2$ shows that the exact global minimizer over diagonal unitary matrices $\Gamma$ is obtained by replacing $(P \Phi_f)^\dagger$ with the conjugate transpose $(P \Phi_f)^*$, i.e., `polarDiagUnitary` applied to $d_i = (\Phi_g (P \Phi_f)^*)_{ii}$ (`polarDiagUnitary_isMin`). With this exact phase alignment, `phaseAlignedPerm_dominates_perm` establishes $r_2(\Gamma P) = r_2(P)$ and $r_1(\Gamma P) \le r_1(P)$ unconditionally, while `moorePenrose_diagPhase_suboptimal` proves the counterexample above.

### 3. Eigenfunction Normalization (Theorem 4.1) and Continuous-Time ODE Benchmark (Section 5.1)

- **Theorem 4.1 (`metrics_paper_arxiv.tex:376,481`)**: The statement writes $\max(\Phi_{f,i}) = \max(\Phi_{g,i}) = 1$, whereas the proof (line 481) assumes initial-amplitude normalization $|\phi_{0,f,i}| = |\phi_{0,g,i}| = 1$ so that $D_{\phi,f}$ and $D_{\phi,g}$ are individually unitary. In `Papers/arxiv_2409_18681/UnitaryConjugacy.lean`, we formalize both the initial-amplitude version (`unitary_opt_soln_eq_zero`, `exists_unitary_eig_residuals_eq_zero`) and the row-maximum version (`unitary_opt_soln_eq_zero_of_row_max_eq_one`, `exists_unitary_eig_residuals_eq_zero_of_row_max_eq_one`), showing that under $\max_t |\Phi_{i,t}| = 1$ ($T > 0$) matched eigenvalues $\lambda_{g,i} = \lambda_{f,\sigma(i)}$ still force $|\phi_{0,g,i}| = |\phi_{0,f,\sigma(i)}| > 0$ so $\Theta = D_{\phi,g} D_{\phi,f}^{-1}$ remains unitary.
- **Eq. (26) (`metrics_paper_arxiv.tex:486-488`)**: The displayed trace expansion omits the square on $\|\Lambda_f - C^* \Lambda_g C\|_F$ and the real part $\mathrm{Re}$ on $2\mathrm{Tr}(C^* \Lambda_g C \Lambda_f^*)$; `unitaryEigSystemResidual_sq_eq` states and proves the exact identity $\|\Lambda_f - C^* \Lambda_g C\|_F^2 = \|\Lambda_f\|_F^2 + \|\Lambda_g\|_F^2 - 2\,\mathrm{Re}\,\mathrm{Tr}(C^* \Lambda_g C \Lambda_f^*)$.
- **Section 5.1 (`metrics_paper_arxiv.tex:754-795`)**: In `Papers/arxiv_2409_18681/Examples.lean`, topological conjugacy of the benchmark nonlinear systems at $\alpha = \beta = 1$ is established for continuous-time ODE solution curves (`benchHomeo_maps_ode_solutions`) and the explicit 1-parameter continuous-time ODE flows (`benchFlowF`, `benchFlowG`, `benchFlowF_hasDerivAt`, `benchFlowG_hasDerivAt`, `benchHomeo_isTopologicalConjugacy_flow`), as well as for discrete-time forward-Euler steps (`benchHomeo_isTopologicalConjugacy`).

## Source & Attribution

- **Title**: *Efficient pseudometrics for data-driven comparisons of nonlinear dynamical systems*
- **Author(s)**: Bryan Glaz
- **Copyright**: Copyright © 2025 Bryan Glaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.18681 (`arXiv:2409.18681v6`); DOI: https://doi.org/10.1007/s11071-025-11085-4; Nonlinear Dynamics (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Bryan Glaz's paper *Efficient pseudometrics for data-driven comparisons of nonlinear dynamical systems* (`arXiv:2409.18681v6`). Every formalized definition, proposition, theorem, analytical optimization formula, and dynamical example is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2409_18681`.

## Modules

| Module | Source section(s) | Main contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2409_18681/Basic.lean` | Sections 2–3 | Discrete-time Koopman pullback `koopmanPullback`, eigenfunction invariance under topological conjugacy (`IsKoopmanEigenfunction.comp_conjugacy`), observable-space and eigenfunction-space Frobenius residuals (`obsSystemResidual`, `obsTrajResidual`, `eigSystemResidual`, `unitaryEigSystemResidual`, `eigTrajResidual`, `normEigTrajResidual`, `normEigSystemResidual`), and Proposition 1 (`obsSystemResidual_eq_zero_iff_eigSystemResidual_eq_zero`, `obsTrajResidual_eq_zero_iff_eigTrajResidual_eq_zero`). |
| `Papers/arxiv_2409_18681/UnitaryConjugacy.lean` | Sections 4.1–4.2.1 | Left/right unitary invariance of the Frobenius norm, diagonal unitary matrix characterization, trace expansion (`unitaryEigSystemResidual_sq_eq`), harmonic trajectory matrix (`harmonicTrajectoryMatrix`), Theorem 4.1 under initial-amplitude and row-maximum normalizations (`unitary_opt_soln_eq_zero`, `exists_unitary_eig_residuals_eq_zero`, `unitary_opt_soln_eq_zero_of_row_max_eq_one`, `exists_unitary_eig_residuals_eq_zero_of_row_max_eq_one`), Remark 2 scalar normalization, and Remark 4 diagonal-unitary invariance of $r_2(C)$ (`unitaryEigSystemResidual_diag_mul`). |
| `Papers/arxiv_2409_18681/ParetoGeometry.lean` | Section 4.1 & Section 4.2.2 (Theorem 4.2, Eqs. (29)–(31)) | Euclidean deviation from conjugacy (`deviationFromConjugacy`), Pareto front bounding rectangle (`pareto_point_mem_boundingRect`, `dminBound`, `dmaxBound`), compactness-based existence of Pareto-optimal single-objective minimizers (`exists_unitaryParetoOptimal_r1_min`, `exists_unitaryParetoOptimal_r2_min`), Stone's (1991) exact 2D integral identity for `davgBound` (`davgBound_eq_double_integral`), pseudometric axioms for `dminResidual` (`dminResidual_triangle`), and a normalized $2 \times 2$ harmonic-trajectory counterexample to the triangle inequality for `dmax` across all Pareto-optimal minimizers (`dmax_triangle_counterexample`). |
| `Papers/arxiv_2409_18681/AnalyticalSolutions.lean` | Sections 4.3–4.4 | Unitary Procrustes optimality of $C_{r_1} = U_\phi V_\phi^*$ (`unitaryProcrustes_isMin`, `exists_unitaryProcrustes_minimizer`), Birkhoff/Hoffman–Wielandt permutation assignment (`unitaryDiagConj_ge_perm_sum_sq`), polar diagonal phase alignment (`polarDiagUnitary`, `polarDiagUnitary_isMin`, `phaseAlignedPerm_dominates_perm`), suboptimality counterexample for the Moore–Penrose formula (`moorePenrose_diagPhase_suboptimal`), and $\Psi$-space recovery $T_C = (\Omega W_g)^{-1} C W_f$ (`recoverObsTransform`, `recoverObsTransform_conjugate_of_unitary`). |
| `Papers/arxiv_2409_18681/Examples.lean` | Section 5 | Section 5.1 two-parameter nonlinear benchmarking ODE systems (`benchFieldF`, `benchFieldG`), linear topological conjugacy of continuous-time ODE solutions and flows (`benchHomeo_maps_ode_solutions`, `benchFlowF`, `benchFlowG`, `benchHomeo_isTopologicalConjugacy_flow`) and forward-Euler steps (`benchHomeo_isTopologicalConjugacy`), exact three-observable Koopman generator closures (`benchKoopmanF_closure`, `benchKoopmanG_closure`), similarity at $\alpha = \beta = 1$ (`benchKoopman_similar_at_one`), non-unitarity of the observable similarity transform (`benchObsLiftMat_not_unitary`), and Section 5.2 piecewise hopping acceleration (`hoppingAccel`), discrete mutual information (`discreteMutualInfo`), and state-dependent morphological computation (`morphologicalComputation`). |

## Scope and Formalization Notes

- **Mathematical results**: All analytical propositions, theorems, optimization solutions, and dynamical system models in Sections 2–5 are formalized under standard Lean axioms. Empirical MATLAB grid simulations and actuator trajectory plots (Figures 2–11 and Table 1) are numerical experiments rather than mathematical theorems and are not hardcoded.
- **Discrepancies and resolutions (`## Formalization Notes`)**: See Sections 1–3 under `## Formalization Notes` above for full details on (1) the Remark 7 triangle-inequality counterexample `dmax_triangle_counterexample`, (2) the Section 4.3 Moore–Penrose vs. conjugate-transpose diagonal phase correction (`moorePenrose_diagPhase_suboptimal` and `polarDiagUnitary_isMin`), and (3) the Theorem 4.1 normalization and Section 5.1 continuous-time ODE flow conjugacy.
