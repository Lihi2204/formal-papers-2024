# Anisotropic Ising Model in $d+s$ Dimensions (`arXiv:2404.07079v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Anisotropic Ising model in $d+s$ dimensions* (`arXiv:2404.07079v2`), establishing finiteness of the $(d+s)$-dimensional anisotropic ferromagnetic Ising susceptibility $\chi_{d+s}(J_d, J_s) < +\infty$ whenever the $d$-dimensional slice susceptibility $\chi_d(J_d)$ is finite and $\tanh(J_s) < \frac{1}{2s \chi_d(J_d)}$, together with the resulting lower bound on the critical vertical coupling $J_s^c(J_d)$ via the Aizenman–Fernández random-current backbone expansion.

## Source & Attribution

- **Title**: *Anisotropic Ising model in d+s dimensions*
- **Author(s)**: Estevão F. Borel, Aldo Procacci, Rémy Sanchis, Roger W. C. Silva
- **Copyright**: Copyright © 2024 Estevão F. Borel, Aldo Procacci, Rémy Sanchis, Roger W. C. Silva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07079 (`arXiv:2404.07079v2`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in this formalization are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external megatheorems or conditional hypotheses:

1. **Anisotropic lattice geometry and Ising observables** (`Papers/arxiv_2404_07079/LatticeIsing.lean`):
   - Product cubic lattice $\mathbb{Z}^{d+s} = \mathbb{Z}^d \times \mathbb{Z}^s$, graph $\ell_1$ distance, isomorphism with `SimpleGraph.intLatticeGraph (d + s)`, finite hypercubes $\Lambda_N = \bar{\Lambda}_N \times \hat{\Lambda}_N$, hyperplane slices $\Lambda_N^w$, and planar vs. vertical nearest-neighbor edges with ferromagnetic couplings $J_d, J_s \ge 0$.
   - Edge-restricted Hamiltonians $H_U$, normalized partition functions $Z_U(J_d, J_s)$, two-point spin correlations $\langle \sigma_x \sigma_y \rangle_U$, First and Second Griffiths (GKS) inequalities, finite-volume susceptibilities $\chi_{\Lambda_N}(J_d, J_s)$ and $\chi_{\Lambda_N^t}(J_d)$, hyperplane translation invariance $\chi_{\Lambda_N^t}(J_d) = \chi_{\Lambda_N^0}(J_d)$, monotonicity in volume $N$, and thermodynamic-limit susceptibilities $\chi_{d+s}(J_d, J_s)$ and $\chi_d(J_d)$.
2. **Random-current representation and consistent paths** (`Papers/arxiv_2404_07079/ConsistentPaths.lean`):
   - Edge-restricted current weights $W_U(\eta)$, source sets $\partial\eta$, partition functions $Z_U^A(J_d, J_s)$, spin-to-current identities $Z_U(J_d, J_s) = Z_U^\emptyset(J_d, J_s)$ and $\langle \sigma_x \sigma_y \rangle_U = Z_U^{\{x\} \triangle \{y\}} / Z_U^\emptyset$, step ordering $\preceq$, canceled edge sets $\Gamma_{(x, z)}$, and consistent paths $C_{xy}(U)$.
3. **Greedy backbone extraction and fiber bijection** (`Papers/arxiv_2404_07079/GreedyBackbone.lean`):
   - Odd-current edge set $\Gamma_\eta$, deterministic greedy backbone extraction $\Omega(\eta) \in C_{xy}(U)$ for currents with $\partial\eta = \{x\} \triangle \{y\}$, and exact parity characterization of the fibers $\{\eta : \Omega(\eta) = p\}$.
4. **Backbone weights and factorization properties** (`Papers/arxiv_2404_07079/BackboneWeights.lean`):
   - Backbone weights $\rho_U(\omega)$, the hyperbolic product identity, the consistent-path expansion $\langle \sigma_x \sigma_y \rangle_U = \sum_{\omega \in C_{xy}(U)} \rho_U(\omega)$, the $\tanh$ product upper bound $\rho_U(\omega) \le \prod_{b \in \omega} \tanh(J_b)$, edge-restriction monotonicity $\rho_U(\omega) \le \rho_W(\omega)$, and path-concatenation factorization $\rho_U(\omega_1 \circ \omega_2) = \rho_U(\omega_1) \rho_{U \setminus \omega_1^*}(\omega_2)$.
5. **Planar-vertical path decomposition and finite-volume bound** (`Papers/arxiv_2404_07079/PathDecomposition.lean`):
   - Decomposition of consistent paths into planar segments $\omega_1, \dots, \omega_{n+1}$ separated by $n$ vertical jumps $s_1, \dots, s_n$, factorized weight bound, and finite-volume susceptibility bound $\chi_{\Lambda_N}(J_d, J_s) \le \sum_{n=0}^{|E_N|} (2s \tanh J_s)^n (\chi_{\Lambda_N^0}(J_d))^{n+1}$.
6. **Dimensional crossover theorem and critical vertical coupling** (`Papers/arxiv_2404_07079/CrossoverTheorem.lean`):
   - Geometric-series bound $\chi_{d+s}(J_d, J_s) \le \frac{\chi_d(J_d)}{1 - 2s \tanh(J_s) \chi_d(J_d)}$, Main Theorem 1 (`anisoSusceptibility_lt_top`), critical vertical coupling $J_s^c(J_d)$, lower bound $\mathrm{artanh}\!\left(\frac{1}{2s \chi_d(J_d)}\right) \le J_s^c(J_d)$ (`artanh_inv_le_criticalVerticalCoupling`), and a concrete $(d = 1, s = 1)$ non-vacuity witness (`exists_nondegenerate_subcritical_anisoIsing`).

## Source-to-Module Correspondence

| Paper Location (`BPSS-07-04-2024.tex`) | Formalized Module | Key Declarations |
| --- | --- | --- |
| Section 2, `\label{kid}` | `Papers/arxiv_2404_07079/LatticeIsing.lean` | `Site`, `box`, `BoxSite`, `Edge`, `IsPlanar`, `IsVertical`, `anisoCoupling`, `subPartition`, `subTwoPointCorr`, `finiteSusceptibility`, `sliceFiniteSusceptibility`, `sliceFiniteSusceptibility_eq_zero`, `anisoSusceptibility`, `planarSusceptibility` |
| Section 3 | `Papers/arxiv_2404_07079/ConsistentPaths.lean` | `subCurrentWeight`, `subCurrentSources`, `subCurrentPartition`, `subPartition_eq_subCurrentPartition`, `subTwoPointCorr_eq_div_subCurrentPartition`, `canceledBy`, `pathEdges`, `pathCanceled`, `IsConsistentPath`, `consistentPaths` |
| Section 3 | `Papers/arxiv_2404_07079/GreedyBackbone.lean` | `oddEdges`, `greedyStep`, `backbone`, `backbone_mem_consistentPaths`, `backbone_eq_iff` |
| Section 3 & Section 4 | `Papers/arxiv_2404_07079/BackboneWeights.lean` | `backboneWeight`, `backboneWeight_le_prod_tanh`, `backboneWeight_eq_prod_tanh_cosh_mul_div`, `subTwoPointCorr_eq_sum_backboneWeight`, `backboneWeight_le_of_subset`, `backboneWeight_append` |
| Section 4 (`\label{ospli}`–`\label{eq:boundchi1}`) | `Papers/arxiv_2404_07079/PathDecomposition.lean` | `VerticalDir`, `DecompPath`, `DecompPath.toList`, `DecompPath.decompWeight`, `backboneWeight_le_decompWeight`, `sum_decompWeight_le`, `finiteSusceptibility_le_sum` |
| Section 2 & Section 4 | `Papers/arxiv_2404_07079/CrossoverTheorem.lean` | `anisoSusceptibility_le_geometric`, `anisoSusceptibility_lt_top`, `criticalVerticalCoupling`, `artanh_inv_le_criticalVerticalCoupling`, `exists_nondegenerate_subcritical_anisoIsing` |
| Umbrella export | `Papers/arxiv_2404_07079.lean` | Public re-export of all six modules |
