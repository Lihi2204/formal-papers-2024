# Formalization of *A Multi-fidelity Adaptive Dynamical Low-Rank Based Optimization Algorithm for Fission Criticality Problems*

## Formalization Notes

Formalization notes for Carmela Scalone, Lukas Einkemmer, Jonas Kusch, and Ryan G. McClarren, *A multi-fidelity adaptive dynamical low-rank based optimization algorithm for fission criticality problems* (`arXiv:2409.14938v1`, compiled source `template.tex`). All counterexamples and amended statements below are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2409_14938`.

### 1. Material Interface Harmonic Mean Expansion (`§1`, Eq. `(1.3)`, lines 288–293)

- **Compiled statement**: Starting from $D_{g,j} = \sum_{\ell=1}^{N_m} \rho_j^{(\ell)} D_g^{(\ell)}$ and the interface harmonic mean $D_{g,j+1/2} = 2 D_{g,j} D_{g,j+1} / (D_{g,j} + D_{g,j+1})$, Eq. (1.3) writes
  $$D_{g,j+1/2} = \sum_{\ell,k=1}^{N_m} \rho_j^{(\ell)} \rho_{j+1}^{(k)} (\rho_j^{(\ell)} + \rho_{j+1}^{(k)}) \frac{D_g^{(\ell)} D_g^{(k)}}{D_g^{(\ell)} + D_g^{(k)}}$$
  under the remark that "only two terms in the sums can be non-zero".
- **Note**: The algebraic identity holds only when each spatial cell $j$ contains a single pure material with indicator density $\rho_j^{(\ell_j)} = 1$ and $\rho_j^{(\ell)} = 0$ for $\ell \neq \ell_j$ (`IsPureCellIndicator`). On mixed cells with unit-sum densities $\sum_\ell \rho_j^{(\ell)} = 1$, or on unnormalized densities, the cubic-in-$\rho$ sum differs from the true harmonic mean of the cell-averaged diffusion coefficients.
- **Lean counterexamples & repair (`Papers/arxiv_2409_14938/MultigroupDiffusion.lean`)**:
  - `erratum1_mixed_cell_counterexample`: on $N_x = 2$, $N_m = 2$ with $D_g^{(1)} = D_g^{(2)} = 1$ and $\rho_j^{(\ell)} = 1/2$, the true harmonic mean is $1$ whereas `paperBilinearInterfaceCoeff` evaluates to $1/2$.
  - `erratum1_nonunit_density_counterexample`: on $N_x = 1$, $N_m = 1$ with $D_g^{(1)} = 1$ and $\rho_0^{(1)} = 2$, the true harmonic mean is $2$ whereas `paperBilinearInterfaceCoeff` evaluates to $8$.
  - `interfaceHarmonicCoeff_materialCoeffExpansion_eq_paperBilinear`: proves exact equality and positivity under `IsPureCellIndicator ρ` and positive material coefficients $D_g^{(\ell)} > 0$.

### 2. One-Dimensional Finite-Volume Subdiagonal Sign (`§1`, lines 300 and 311)

- **Compiled statement**: The off-diagonal entries of $\mathbf{D}(g)$ and $\mathbf{D}^{(\ell,k)}$ are written with $\pm$:
  $$D_{j,j\pm 1}(g) = \pm \frac{1}{\Delta r \cdot V_j} D_{g,j\pm 1/2} S_{j\pm 1/2}, \qquad D_{j,j}(g) = -\frac{1}{\Delta r \cdot V_j}\left[D_{g,j+1/2}S_{j+1/2} + D_{g,j-1/2}S_{j-1/2}\right].$$
- **Note**: Expanding $\pm$ literally assigns a minus sign to the subdiagonal entry $D_{j,j-1}(g) = -D_{g,j-1/2} S_{j-1/2} / (\Delta r \cdot V_j)$, which destroys symmetry of $-\mathrm{diag}(V)\mathbf{D}(g)$, violates the Z-matrix and M-matrix sign pattern of $-\mathbf{D}(g)$, and prevents interior rows from annihilating constant vectors ($\sum_k D_{j,k}(g) \neq 0$).
- **Lean counterexample & repair (`Papers/arxiv_2409_14938/MultigroupDiffusion.lean`)**:
  - `erratum2_raw_diffusion_counterexample`: on $N_x = 3$ with $\Delta r = V_j = (DS)_{e} = 1$, `(-fvDiffusionMatrixRaw dr V edgeDS) 1 0 = 1 > 0` (failing `Matrix.IsZMatrix`) and `(fvDiffusionMatrixRaw dr V edgeDS *ᵥ (fun _ ↦ 1)) 1 = -2 ≠ 0`.
  - `fvDiffusionMatrix` and `fvMaterialPairMatrix` use $+$ on both off-diagonals $j \pm 1$, restoring symmetry (`isSymm_neg_diagonal_mul_fvDiffusionMatrix`), interior constant kernel (`fvDiffusionMatrix_interior_mulVec_ones`), Stieltjes structure (`isStieltjes_neg_diagonal_mul_fvDiffusionMatrix`), and nonsingular M-matrix monotonicity (`isNonsingularMMatrix_neg_fvDiffusionMatrix`, `isMonotone_neg_fvDiffusionMatrix`).

### 3. Multigroup Matrix System & DLRP Step Equations (`§1` & `§1.1`, lines 326, 367, 371)

#### 3a. Fission Matrix Transposition (`§1`, line 326)
- **Compiled statement**: Defines $\widetilde{\mathbf{\Sigma}}_f^{(\ell)} = (\chi_g \nu \Sigma_{f,g'}^{(\ell)})_{g,g'=1}^G$ and writes the fission source term in matrix form as $\mathbf{\rho}^{(\ell)} \mathbf{\phi} \widetilde{\mathbf{\Sigma}}_f^{(\ell)}$.
- **Note**: For $\mathbf{\phi} \in \mathbb{R}^{N_x \times G}$, entry $(j, g)$ of $\mathbf{\phi} \widetilde{\mathbf{\Sigma}}_f^{(\ell)}$ sums over $g'$ of $\phi_{j,g'} (\widetilde{\Sigma}_f^{(\ell)})_{g',g}$, so $(\widetilde{\Sigma}_f^{(\ell)})_{g',g}$ must equal $\nu \Sigma_{f,g'}^{(\ell)} \chi_g$ (the transpose of the formula printed at line 326).
- **Lean counterexample & repair (`Papers/arxiv_2409_14938/MultigroupDiffusion.lean`)**:
  - `erratum3a_fissionProdMat_counterexample`: for $G = 2$, $\chi = (1, 0)$, $\nu = 1$, $\Sigma_f = (0, 1)$, and $\Phi = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$, `(Φ * fissionProdMatPaper χ ν sigmaF) 0 0 = 0 ≠ 1`.
  - `fissionProdMat` defines entry $(g', g)$ as $\nu \Sigma_{f,g'} \chi_g$, proved exact in `mul_fissionProdMat_apply`.

#### 3b. Swapped Cross-Section Projections in the K-Step (`§1.1`, line 367)
- **Compiled statement**: In Step 1 (K-step) of the dynamical low-rank power method, the reduced $G \times G$ operators are listed as $\widehat{\Sigma}_{f,n}^{(\ell)} = W^{n,T} \Sigma_{(\ell)} W^n$ and $\widehat{\Sigma}_n^{(\ell)} = W^{n,T} \widetilde{\Sigma}_f^{(\ell)} W^n$.
- **Note**: The definitions of $\widehat{\Sigma}_{f,n}^{(\ell)}$ and $\widehat{\Sigma}_n^{(\ell)}$ are swapped: the left-hand loss operator acts via $\widehat{\Sigma}_n^{(\ell)} = W^{n,T} \Sigma_{(\ell)} W^n$, while the right-hand fission source acts via $\widehat{\Sigma}_{f,n}^{(\ell)} = W^{n,T} \widetilde{\Sigma}_f^{(\ell)} W^n$.
- **Lean counterexample & repair (`Papers/arxiv_2409_14938/LowRankPower.lean`)**:
  - `erratum3b_swapped_kStep_false`: on $N_x = G = 2$, $r = 1$ with $\widetilde{\Sigma}_f = 0$, $\Sigma = I$, $D = 0$, $\rho = I$, $W = (1, 0)^T$, and $K^n = (1, 1)^T$, `IsKStepSwappedSol` has no solution, whereas the repaired K-step `IsKStepSol` has unique solution $K^{n+1} = 0$.

#### 3c. Untransposed L-Step Matrix Equation (`§1.1`, line 371)
- **Compiled statement**: With $L^n = W^n S^{n,T} \in \mathbb{R}^{G \times r}$, Step 2 (L-step) writes
  $$-\sum_{\ell,k} \widehat{D}_n^{(\ell,k)} L^{n+1} M^{(\ell,k)} + \sum_\ell \widehat{\rho}_n^{(\ell)} L^{n+1} \Sigma^{(\ell)} = \sum_\ell \widehat{\rho}_n^{(\ell)} L^n \widetilde{\Sigma}_f^{(\ell)}.$$
- **Note**: Since $\widehat{D}_n^{(\ell,k)}, \widehat{\rho}_n^{(\ell)} \in \mathbb{R}^{r \times r}$ and $M^{(\ell,k)}, \Sigma^{(\ell)}, \widetilde{\Sigma}_f^{(\ell)} \in \mathbb{R}^{G \times G}$, the products $\widehat{D}_n^{(\ell,k)} L^{n+1} M^{(\ell,k)}$ are dimensionally incompatible whenever $r \neq G$, and even when $r = N_x = G$ the factors act on the wrong sides unless the equation is transposed: $-\sum_{\ell,k} M^{(\ell,k)T} L^{n+1} \widehat{D}_n^{(\ell,k)T} + \sum_\ell \Sigma^{(\ell)T} L^{n+1} \widehat{\rho}_n^{(\ell)T} = \sum_\ell \widetilde{\Sigma}_f^{(\ell)T} L^n \widehat{\rho}_n^{(\ell)T}$.
- **Lean counterexample & repair (`Papers/arxiv_2409_14938/LowRankPower.lean`)**:
  - `erratum3c_untransposed_lStep_false`: on $r = N_x = G = 2$ with non-symmetric $\Sigma = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$ and $X = S = W = I$, `lStepUntransposedEq` yields $L_{\mathrm{paper}} = \begin{pmatrix} 1 & -2 \\ 0 & 1 \end{pmatrix}$ which fails the full system, whereas `IsLStepSol` yields $L_{\mathrm{paper}}^T$ and recovers the exact solution.

### 4. Optimization Loop Guard, Parameter Warm-Start, and Orthant Feasibility (`§4`, Algorithms 2 & 3, lines 599, 605, 626, 629, 632)

#### 4a. Inverted `while` Loop Guard in Algorithm 3 (`§4`, line 626)
- **Compiled statement**: Algorithm 3 specifies the outer adaptive loop condition `while` $f < \mathrm{tol}$.
- **Note**: In Algorithm 2 (line 597) and the prose of Section 4 (lines 616–618), the algorithm continues while the criticality residual $f$ exceeds the tolerance `tol` and terminates once $f \le \mathrm{tol}$. Under the inverted guard $f < \mathrm{tol}$, any initial state far from criticality ($f \ge \mathrm{tol}$) exits in zero outer steps without increasing the rank or reducing `tol`.
- **Lean counterexample (`Papers/arxiv_2409_14938/Optimization.lean`)**:
  - `erratum4a_inverted_while_guard_false`: on $f(\alpha) = |\alpha - 1|$ at $\alpha_0 = 0$ with $\mathrm{tol} = 10^{-2}$, `paperAlg3Guard (critUnitObjective kEff α₀) (1 / 100)` is `False` despite $f(\alpha_0) = 1 > 10^{-2}$.

#### 4b. Parameter Re-initialization in Algorithm 3 and Unprojected Gradient Step in Algorithm 2 (`§4`, lines 599, 605, 629, 632)
- **Compiled statement**: In Algorithm 3, after computing $(\alpha_1, \dots, \alpha_n, f, \phi_r) \leftarrow \mathrm{optimize}(\alpha_1^0, \dots, \alpha_n^0, \dots)$, line 629 sets $\alpha_i = \alpha_i^0$ (`Re-initialization`) and line 632 calls $\mathrm{optimize}(\alpha_1^0, \dots, \alpha_n^0, \phi_0, tol_f, r)$. In Algorithm 2, lines 599 and 605 update $\alpha_i = \alpha_i^0 - h \nabla_{\alpha_i} f_0$ without projecting onto the constraint $\alpha_1, \dots, \alpha_n \ge 0$ of Eq. (4.1) (line 579).
- **Note**: Re-initializing to $\alpha^0$ discards the parameter iterate computed at the previous rank stage (contrary to line 617, *"we use the computed values of the parameters to start a new optimization step with a higher rank $r$"*), and unprojected gradient steps can exit the nonnegative orthant $[0, \infty)^n$.
- **Lean counterexamples & repairs (`Papers/arxiv_2409_14938/Optimization.lean`)**:
  - `erratum4b_reinit_and_unprojected_false`: demonstrates both (i) `paperAlg3StageReset` reverting stage-1 optimal $\alpha_1 = 1$ ($f(1) = 0$) back to $\alpha_0 = 0$ ($f(0) = 1$), and (ii) `unprojectedGradStep` exiting `nonnegOrthant 1` from $\alpha_0 = 0$ on $f(\alpha) = |\alpha + 1|$.
  - `projectedGradStep` and `projectedArmijoStep` enforce feasibility in `nonnegOrthant n` via Euclidean box projection (`projNonnegOrthant`), and `rankAdaptiveOptStage` / `rankAdaptiveOptIter` use the corrected guard `tol < fVal` and warm-start each rank stage from the previous stage's parameter iterate (`rankAdaptiveOptIter_mem`, `exists_rankAdaptiveOpt_terminates`).

## Source & Attribution

- **Title**: *A Multi-fidelity Adaptive Dynamical Low-Rank Based Optimization Algorithm for Fission Criticality Problems*
- **Author(s)**: Carmela Scalone, Lukas Einkemmer, Jonas Kusch, Ryan G. McClarren
- **Copyright**: Copyright © 2024–2025 Carmela Scalone, Lukas Einkemmer, Jonas Kusch, Ryan G. McClarren (2024 `arXiv:2409.14938v1` preprint; 2025 *Journal of Scientific Computing* publication; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.14938 (`arXiv:2409.14938v1`, submitted 2024-09-23); published in *Journal of Scientific Computing* (2025), DOI: https://doi.org/10.1007/s10915-025-02907-z
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions, algorithms, structural properties, convergence guarantees, and numerical benchmark models in Scalone, Einkemmer, Kusch, and McClarren (`arXiv:2409.14938v1`, compiled source `template.tex`). All declarations live inside `namespace Papers.arxiv_2409_14938` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Mathematical scope**: Covers Sections 1–5 of the paper, including the continuous multigroup neutron diffusion criticality PDE (Eq. (1.1)), material mixture expansion and harmonic interface diffusion (Eqs. (1.2)–(1.3)), 1D spherical finite-volume discretization, multigroup Kronecker/M-matrix solvability (Eq. (1.4)), Perron–Frobenius normalized inverse-power convergence, fixed-rank dynamical low-rank power iteration (DLRP) with Galerkin variational optimality and full-rank exact recovery, rank-adaptive DLRP (`Algorithm 1`) with range-preserving thin-QR enrichment and Eckart–Young SVD tail truncation (Eq. (2.1)), criticality distance optimization (Eq. (4.1)), finite-difference gradient error bounds, Armijo backtracking, nonnegative orthant box projection, repaired `Algorithms 2` and `3`, and the Section 3 & Section 5 benchmark configurations and tables (Tables 1–2).
- **Experimental plots**: The paper's floating-point simulation trajectories (`Figures 1–7`) are empirical solver outputs rather than mathematical theorems; their problem parameters, geometric invariants, rank-weighted iteration cost models, reported tables, and concrete finite-dimensional matrix/optimization executions are formalized in `Benchmarks.lean`.
- **Compiled source discrepancies**: Seven mathematical or algorithmic discrepancies in `arXiv:2409.14938v1` are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2409_14938.lean`](Papers/arxiv_2409_14938/): Root umbrella importing all five modules below.
- [`MultigroupDiffusion.lean`](Papers/arxiv_2409_14938/MultigroupDiffusion.lean): Continuous multigroup diffusion operators and criticality regimes (`IsCritical`, `IsSupercritical`, `IsSubcritical`), material expansion and harmonic interface theorem (`Erratum 1`), spherical shell geometry and repaired 1D finite-volume Stieltjes/M-matrix diffusion (`Erratum 2`), multigroup Kronecker solvability (`Erratum 3a`), Perron–Frobenius inverse-power convergence (`tendsto_invPower_of_isPrimitive`), and a `2 × 2` fissile reactor witness.
- [`LowRankPower.lean`](Papers/arxiv_2409_14938/LowRankPower.lean): Rank-`r` DLRP factorization `X * S * Wᵀ`, Frobenius normalization, projected multiterm Sylvester commutation, K-step (`Erratum 3b`), L-step (`Erratum 3c`), and S-step equations, four-way Galerkin TFAE optimality (`isKStepSol_tfae`, `isLStepSol_tfae`, `isSStepSol_tfae`), Pythagorean energy decompositions, unique solvability, thin-QR basis extraction, full-rank exact recovery (`dlrpStep_fullRank_exact_recovery`), Remark 2 dimension counts, and a non-symmetric `2 × 2` DLRP witness.
- [`RankAdaptive.lean`](Papers/arxiv_2409_14938/RankAdaptive.lean): Column concatenation `[K^{n+1}, X^n]` and range-preserving thin-QR lifting (`crBasisX_mul_crOverlapM`, `crBasisW_mul_crOverlapN`, `lowRankEval_crBasis_lift`), augmented `2r × 2r` S-step (`existsUnique_crSStepSol`), Eckart–Young SVD truncation under the singular-value tail criterion (`SatisfiesSingularTailTol`, `frobeniusNorm_sq_sub_crTrunc_le_of_tailTol`), `Algorithm 1` geometric tolerance decay (`exists_adaptiveTol_le_target`) and monotone rank growth, and a `4 × 4` change-of-rank witness.
- [`Optimization.lean`](Papers/arxiv_2409_14938/Optimization.lean): Criticality distance objective (`critObjective`, `critUnitObjective`), first-order forward finite-difference gradient error bounds (`abs_fdPartialDeriv_sub_le`, `norm_fdGrad_sub_le`), Armijo backtracking termination and step-length bounds (`exists_armijo_backtrack_step`, `armijo_quad_step_lower_bound`), Euclidean box projection onto `[0, ∞)^n` (`projNonnegOrthant`, `projNonnegOrthant_step_eq_self_iff_kkt`), counterexamples for `Errata 4a` and `4b`, repaired projected Armijo gradient descent (`projectedArmijoStep`) and warm-started rank-adaptive optimization (`rankAdaptiveOptIter`, `exists_rankAdaptiveOpt_terminates`), and a two-parameter witness.
- [`Benchmarks.lean`](Papers/arxiv_2409_14938/Benchmarks.lean): Section 3.1 plutonium sphere (`plutonium_benchmark_properties`), Section 3.2 IEU-MET-FAST-005 and rank-weighted cost (`ieuMetFast_benchmark_properties`, `rankWeightedCost_le_of_rank_le`), Section 3.3 LWR SHEM-361 (`lwrShem_benchmark_properties`), Section 5 four-layer concentric spherical reactor geometry (`fourLayerRadii_strictMono`, `fourLayer_total_volume`) and Tables 1–2 (`sec5_table_consistency_and_savings`), and an end-to-end joint criticality-DLRP-optimization witness (`exists_end_to_end_dlrp_optimization_witness`).
- `## Formalization Notes`: Detailed record of all 7 verified compiled discrepancies, Lean counterexamples, and amended statements.
