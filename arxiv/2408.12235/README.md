# Synchronization in Adaptive Higher-Order Networks

Formalization in Lean 4 of **Md Sayeed Anwar, S. Nirmala Jenifer, Paulsamy Muruganandam, Dibakar Ghosh, and Timoteo Carletti**, *"Synchronization in adaptive higher-order networks"*, `arXiv:2408.12235v1`.

## Formalization Notes

The following discrepancies in the compiled source `CarlettiEtAl.tex` (`arXiv:2408.12235v1`) were identified and resolved during formalization.

### 1. Triadic Incidence–Laplacian Identity (`CarlettiEtAl.tex`, line 1043)

- **Source statement**: In Appendix B.2 (`CarlettiEtAl.tex`, line 1043), the text states that $\mathbf{B}^{(2)}$ and $\mathbf{C}^{(2)} = 2\mathbf{B}^{(2)\top} - \mathbf{D}^{(2)}_1 - \mathbf{D}^{(2)}_2$ satisfy $\mathbf{B}^{(2)} \mathbf{C}^{(2)} = \mathbf{L}^{(2)}$.
- **Exact identity**: For a binary loopless symmetric triadic adjacency tensor $a^{(2)}_{ijp} \in \{0, 1\}$, both $\mathbf{B}^{(2)} \mathbf{D}^{(2)}_1$ and $\mathbf{B}^{(2)} \mathbf{D}^{(2)}_2$ contribute $-\mathbf{L}^{(2)}$ off the diagonal while $2 \mathbf{B}^{(2)} \mathbf{B}^{(2)\top}$ contributes $2 \mathbf{L}^{(2)}$ on the diagonal, yielding
  $$\mathbf{B}^{(2)} \mathbf{C}^{(2)} = 2 \mathbf{L}^{(2)}$$
  (`Defs.triadicIncidenceB_mul_diffC`). Consequently, the $(3,1)$ master-block entry in Eq. (B41) (`CarlettiEtAl.tex`, line 1110) is $-2\epsilon \mathbf{L}^{(2)} \otimes Dh^{(2)}(0)$ (`HigherOrderAdaptive.fullAdaptiveQ2_conj`), and the third MSE equation (lines 410, 441, 1197) carries a factor of $2$ in front of $\sum_j \tilde{L}^{(2)}_{ij} Dh^{(2)}(0) \hat{\xi}_j$ (`HigherOrderAdaptive.fullAdaptiveMSEBlock_mulVec`).

### 2. All-to-All Triadic Laplacian Scaling (`CarlettiEtAl.tex`, line 180)

- **Source statement**: Section 2.1.1 (`CarlettiEtAl.tex`, line 180) states that for all-to-all connections involving $N$ nodes, $\mathbf{L}^{(2)} = (N - 1)\mathbf{L}^{(1)}$.
- **Exact identity**: When $a^{(2)}_{ijp} = 1$ on simple triangles ($i, j, p$ pairwise distinct) and $0$ whenever any two indices coincide, each off-diagonal entry is $-(N - 2)$ and each diagonal entry is $(N - 1)(N - 2)$, so $\mathbf{L}^{(2)} = (N - 2)\mathbf{L}^{(1)}$ (`Defs.triadicLaplacian_allToAllTriad_eq`). The relation $\mathbf{L}^{(2)} = (N - 1)\mathbf{L}^{(1)}$ holds instead for the degenerate-diagonal tensor $a^{(2)}_{ijp} = 1$ iff $i \neq j$ and $i \neq p$, allowing $j = p \neq i$ (`Defs.triadicLaplacian_allToAllTriadDegenerate_eq`), which is the convention used in the Kuramoto all-to-all formulas in Sections 2.2.1–2.2.2 and 3.1.

### 3. Nonlocal Kuramoto Characteristic Polynomial (`CarlettiEtAl.tex`, line 327)

- **Source statement**: In Section 2.2.3 (`CarlettiEtAl.tex`, line 327), the constant term of the $i$-th transverse block characteristic equation for Kuramoto Model I on a nonlocal ring topology is written as
  $$-\epsilon_1 \mu_i^{(1)} \left(\frac{\sigma_1}{N}\sin(\alpha_1 + \beta_1) - 2\frac{\sigma_2}{N^2}(N - 1)\cos\alpha_2\right),$$
  repeating the all-to-all factor $\mu_i^{(1)}(N - 1)$ in the second term.
- **Exact identity & counterexample**: Taking the determinant of the $i$-th block (`KuramotoApplications.kuramotoModelIModeMatrix`) gives
  $$-\epsilon_1 \left(\frac{\sigma_1}{N}\mu_i^{(1)}\sin(\alpha_1 + \beta_1) - 2\frac{\sigma_2}{N^2}\mu_i^{(2)}\cos\alpha_2\right)$$
  (`KuramotoApplications.kuramotoNonlocalModeMatrix_charpoly`), where $\mu_i^{(2)}$ is the corresponding eigenvalue of $\mathbf{L}^{(2)}$. For $N = 4$, $\mu_1 = 2$, $\mu_2 = 3$, $\sigma_1 = 0$, $\sigma_2 = 1$, $\epsilon_1 = 1$, $\alpha_1 = \alpha_2 = \beta_1 = 0$, the exact constant term is $3/8$ whereas the printed expression evaluates to $3/4$ (`KuramotoApplications.kuramotoNonlocal_charpoly_erratum_counterexample`).

### 4. Sign, Factor, and Notation Typos in Appendices A–B and Section 3

- **Appendix B.1 (`CarlettiEtAl.tex`, lines 642, 676)**: The adaptation linearization writes $Dh(0)(\xi_j - \xi_i)$ instead of $Dh(0)(\xi_i - \xi_j)$ (compare Eq. (7), line 105); line 671 writes $D_1 g^{(2)} + D_2 g^{(2)}$ instead of $D_2 g^{(2)} + D_3 g^{(2)}$; Eq. (B16) (line 766) omits the transpose on $\mathbf{R}^{(1)}$ in $\mathbf{Q}^{(1)-1}$ (compare Eq. (B20), line 827); Eq. (11) (lines 155–165, 862–875) writes $(\mathbf{U} \otimes \mathbf{I}_d, \mathbf{U})$ where the coordinate map $(\pmb{\zeta}, \pmb{\eta}) = (\mathbf{U}^\top \otimes \mathbf{I}_d, \mathbf{U}^\top)(\pmb{\xi}, \pmb{\chi}_M)$ uses $\mathbf{U}^\top$ (`PairwiseAdaptive.pairwiseMSE_of_orthogonal_diag`); Eqs. (12), (15) write $D g^{(1)}$ in place of $D_2 g^{(1)}$ (and line 189 substitutes $(N - 1)$ where $\mu_i^{(1)} = N$); Eqs. (14)–(16), (B27) omit the factor $\sigma_2$ in front of $\sum_j \tilde{L}^{(2)}_{ij} D_s g^{(2)} \zeta_j$.
- **Section 3 & Appendix B.2 (`CarlettiEtAl.tex`, lines 397, 1040)**: In $\mathbf{S}_2$, $2\sigma_2 h^{(1)}(0)$ is a typographical slip for $2\sigma_2 h^{(2)}(0)$ (`HigherOrderAdaptive.fullAdaptiveS2`); Eqs. (B37)–(B43) (lines 1050–1152) omit the pairwise kernel block $\mathbf{R}^{(1)}$ / $\mathbf{R}^{(1)\top}$ in $\mathbf{Q}^{(2)}$ and $\mathbf{Q}^{(2)-1}$, omit the factor $1/2$ in $(1/(2r^{(2)}))\mathbf{B}^{(2)\top}$, and omit the transpose on $\mathbf{R}^{(2)}$ in $\mathbf{Q}^{(2)-1}$ (`HigherOrderAdaptive.fullAdaptiveQ2`, `fullAdaptiveQ2Inv`); Eqs. (30), (31), (B46) (lines 406, 410, 429, 437, 1194, 1197) write $+\sigma_1 h^{(1)}(0) \mu_i^{(1)} D_s g^{(1)}$ instead of $-\sigma_1 h^{(1)}(0) \mu_i^{(1)} D_2 g^{(1)}$, write $\hat{\xi}_i$ inside $\sum_j \tilde{L}^{(2)}_{ij} Dh^{(2)}(0) \hat{\xi}_j$, and line 429 writes $\tilde{\mathbf{L}}^{(2)} = \mathbf{U}^\top \mathbf{L}^{(1)} \mathbf{U}$ instead of $\mathbf{U}^\top \mathbf{L}^{(2)} \mathbf{U}$.
- **Appendix A.2 (`CarlettiEtAl.tex`, line 601)**: States "$N^3$ numbers of $\epsilon_2$ eigenvalues" without the minus sign on $-\epsilon_2$ (compare $-\epsilon_2 \mathbf{I}_{N^3}$ on line 588 and $\epsilon_2 > 0$ on line 602); the exact characteristic polynomial factor is $(X + C\,\epsilon_2)^{N^3}$ (`NoninvasiveCoupling.fullNoninvasiveVariationalMatrix_charpoly`).

## Source & Attribution

- **Title**: *Synchronization in adaptive higher-order networks*
- **Author(s)**: Md Sayeed Anwar, S. Nirmala Jenifer, Paulsamy Muruganandam, Dibakar Ghosh, Timoteo Carletti
- **Copyright**: Copyright © 2024 Md Sayeed Anwar, S. Nirmala Jenifer, Paulsamy Muruganandam, Dibakar Ghosh, Timoteo Carletti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.12235 (`arXiv:2408.12235v1`); arXiv nlin.AO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical results in `arXiv:2408.12235v1` (Sections 2–3 and Appendices A–B) are formalized and proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- Existence of global synchronous manifolds for pairwise-adaptive/static-triadic networks (Section 2.1), full pairwise-and-triadic adaptive networks (Section 3), and non-invasive couplings on arbitrary non-regular topologies (Appendix A).
- Exact Fréchet linearization around synchronous trajectories and matrix-Kronecker representations via row-stacking incidence operators $B^{(1)}, D^{(1)}, C^{(1)}$ and $B^{(2)}, D^{(2)}_1, D^{(2)}_2, C^{(2)}$ (Appendices B.1–B.2).
- Coordinate transformations $Q^{(1)}$ and $Q^{(2)}$ separating the $(N^2 - N)$ and $(N^3 + N^2 - 2N)$ slave eigenvalues $-\epsilon$ from the $(Nd + N)$ and $(Nd + 2N)$ master stability equations (Sections 2.1, 3, and Appendices B.1–B.2).
- Orthogonal eigenbasis projection to the Master Stability Equation (MSE), parallel/transverse mode separation, and full block-diagonal decoupling for scalar-multiple ($L^{(2)} = \nu L^{(1)}$) and commuting ($L^{(1)} L^{(2)} = L^{(2)} L^{(1)}$) Laplacians, including simultaneous orthogonal diagonalization under repeated eigenvalues.
- Block lower-triangular variational reductions for non-invasive couplings with arbitrary distinct timescales $\epsilon_1 \neq \epsilon_2$ (Appendix A).
- Cluster order parameter $R_c$ bounds ($0 \le R_c \le 1$, $R_c = 1$ at synchronization, $R_c = 1/2$ for two-cluster states), synchronous frequencies, characteristic polynomials, and Routh–Hurwitz Hurwitz-stability criteria for Kuramoto Models I, II, III, and the full adaptive higher-order Kuramoto model (Sections 2.2, 3.1, and Appendix A.2).

Numerical fourth-order Runge–Kutta (RK4) trajectory integrations and parameter-plane phase diagrams (Figures 1–6) are simulation experiments rather than deductive mathematical claims and are outside the formal scope.

## Module Map

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2408_12235.lean` | Umbrella | Re-exports all formalized modules under `Papers.arxiv_2408_12235`. |
| `Papers/arxiv_2408_12235/Defs.lean` | Secs. 2–3, Apps. A–B | Pairwise/triadic adjacency, regular degrees, non-invasive couplings, Laplacians $L^{(1)}, L^{(2)}$, incidence matrices $B^{(1)}, D^{(1)}, C^{(1)}, B^{(2)}, D^{(2)}_1, D^{(2)}_2, C^{(2)}$, and all-to-all identities. |
| `Papers/arxiv_2408_12235/PairwiseAdaptive.lean` | Sec. 2.1, App. B.1 | Synchronous solution, Fréchet variational operator, $Q^{(1)}$ master/slave reduction, orthogonal MSE projection, parallel/transverse split, and proportional/commuting decoupling. |
| `Papers/arxiv_2408_12235/HigherOrderAdaptive.lean` | Sec. 3, App. B.2 | Full adaptive synchronous manifold, Fréchet linearization, $Q^{(2)}$ master/slave reduction for $\epsilon_1 = \epsilon_2 = \epsilon$, orthogonal MSE reduction, and decoupling theorems. |
| `Papers/arxiv_2408_12235/NoninvasiveCoupling.lean` | App. A | Non-invasive synchronization on non-regular topologies, chain-rule tangent identities, lower-triangular reductions for arbitrary $\epsilon_1, \epsilon_2$, and $d$-dimensional mode blocks. |
| `Papers/arxiv_2408_12235/KuramotoApplications.lean` | Secs. 2.2, 3.1, App. A.2 | Cluster order parameter $R_c$, Kuramoto Models I–III and full adaptive Kuramoto model characteristic polynomials, Routh–Hurwitz criteria, and formalization note counterexamples. |
| `## Formalization Notes` | Compiled `CarlettiEtAl.tex` | Formalization notes and verified discrepancies in `arXiv:2408.12235v1`. |
