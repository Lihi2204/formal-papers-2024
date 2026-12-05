# A Fuzzy Decomposition Method to Establish Functional Inequalities (`arXiv:2410.17301`)

Formalization in Lean 4 of Suei-Wen Chen, *"A Fuzzy Decomposition Method to Establish Functional Inequalities"* (`arXiv:2410.17301`, `main.tex`).

## Formalization Notes

1. **Log-Sobolev projection threshold in Example 2.1 (`main.tex`, Section 2, lines 257–261)**:
   - **Compiled source statement**: For the continuous-time simple random walk $(Q, \pi)$ on the glued two-copy graph $\mathcal{G} = (G \times \{1, 2\}) / {\equiv}$ along an independent vertex subset $H \subseteq G$, Example 2.1 states:
     $$\lambda(Q) \ge \min \left\{\frac{2}{\max_{v \in G \setminus H} d_G(v) + 1}, \lambda(Q_i)\right\}$$
     and adds "and similarly for $\alpha(Q)$ and $\rho(Q)$," implying $\rho(Q) \ge \min\left\{\frac{2}{\max_{v \in G \setminus H} d_G(v) + 1}, \min_{i} \rho(Q_i)\right\}$.
   - **Note**: By Theorem 1.1, the projection contribution to $\lambda(Q)$, $\alpha(Q)$, and $\rho(Q)$ is $\chi \lambda(\hat{Q})$, $\chi \alpha(\hat{Q})$, and $\chi \rho(\hat{Q})$ respectively, where $\hat{Q}$ is the symmetric two-state generator on $\{1, 2\}$ with off-diagonal jump rate $q = \hat{Q}(1, 2) = \hat{Q}(2, 1)$ and coupling quality $\chi = \frac{1}{q(\max_{v \in G \setminus H} d_G(v) + 1)}$. For this symmetric two-state chain, $\lambda(\hat{Q}) = 2q$ and $\alpha(\hat{Q}) = 4q$ (so $\chi \lambda(\hat{Q}) = \frac{2}{\max_{v \in G \setminus H} d_G(v) + 1}$ and $\chi \alpha(\hat{Q}) = \frac{4}{\max_{v \in G \setminus H} d_G(v) + 1} \ge \frac{2}{\max_{v \in G \setminus H} d_G(v) + 1}$), whereas the sharp Gross log-Sobolev constant of the symmetric two-state chain is $\rho(\hat{Q}) = q$ (not $2q$). Hence $\chi \rho(\hat{Q}) = \frac{1}{\max_{v \in G \setminus H} d_G(v) + 1}$.
   - **Counterexample**: Take the complete graph $G = K_{120}$ (`⊤ : SimpleGraph (Fin 120)`) with independent glued set $H = \{0\}$, so $\max_{v \in V \setminus H} d_G(v) + 1 = 120$. In `Papers.arxiv_2410_17301.erratum_lsi_factor_two_counterexample` (`Papers/arxiv_2410_17301/GluedGraphExamples.lean`), both restriction chains satisfy $\rho(Q_i) \ge \frac{100793}{5299200} > \frac{2}{120}$ ($i \in \{0, 1\}$), whereas testing the odd function $g(0) = 0$, $g((x, 0)) = 1$, $g((x, 1)) = -1$ ($x \ne 0$) yields $\lambda(Q) \le \frac{1}{40}$ and hence $\rho(Q) \le \frac{1}{4}\alpha(Q) \le \frac{1}{2}\lambda(Q) \le \frac{1}{80} < \frac{2}{120}$.
   - **Formalized statement**: `Papers.arxiv_2410_17301.gluedGraph_lsi_bound` (`Papers/arxiv_2410_17301/GluedGraphBounds.lean`) establishes the sharp bound
     $$\rho(Q) \ge \min \left\{\frac{1}{\max_{v \in V \setminus H} d_G(v) + 1}, \min_{i \in \{0, 1\}} \rho(Q_i)\right\}.$$

## Source & Attribution

- **Title**: *A Fuzzy Decomposition Method to Establish Functional Inequalities*
- **Author(s)**: Suei-Wen Chen
- **Copyright**: Copyright © 2024 Suei-Wen Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.17301 (`arXiv:2410.17301`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate decompositions, the main fuzzy decomposition theorem (Theorem 1.1), and the glued two-copy graph application (Example 2.1, including the 5-vertex graph of Figure 1) are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or unproved external hypotheses.

- **Exact functional constants on the two-state projection chain**: In Section 2, Example 2.1 (`main.tex`, lines 257–261), the paper states that the projection chain $\hat{Q}$ yields $\lambda(Q) \ge \min\{2 / (\max_{v \in G \setminus H} d_G(v) + 1), \min_i \lambda(Q_i)\}$ "and similarly for $\alpha(Q)$ and $\rho(Q)$." While the Poincaré and modified log-Sobolev bounds hold with numerator $2$ (in fact $4$ for MLSI), the symmetric two-state chain with jump rate $q$ has log-Sobolev constant $\rho(\hat{Q}) = q$ rather than $2q$. Consequently, the true log-Sobolev projection threshold is $1 / (\max_{v \in V \setminus H} d_G(v) + 1)$ (`gluedGraph_lsi_bound`), and the factor-of-$2$ claim fails for $G = K_{120}$, $H = \{0\}$ (`erratum_lsi_factor_two_counterexample`). See `## Formalization Notes` for details.

## Module Map

- [Papers/arxiv_2410_17301.lean](Papers/arxiv_2410_17301/) — Umbrella module re-exporting all formalization files.
- [FunctionalInequalities.lean](Papers/arxiv_2410_17301/FunctionalInequalities.lean) — Reversible continuous-time Markov generators (`IsMarkovGenerator`), stationary expectation/variance/entropy, Dirichlet form pairwise identity (`dirichletForm_eq_half_sum`), Poincaré/MLSI/LSI constants (`poincareConstant`, `mlsiConstant`, `lsiConstant`), and the comparison inequalities $4\rho(Q) \le \alpha(Q) \le 2\lambda(Q)$.
- [JensenAndTwoState.lean](Papers/arxiv_2410_17301/JensenAndTwoState.lean) — Finite Jensen inequalities (`jensen_sq_sub`, `jensen_sub_mul_log_sub`, `jensen_sqrt_sub_sq`) for the three convex Dirichlet kernels and exact constants $\lambda = 2q$, $\alpha = 4q$, $\rho = q$ for the symmetric two-state chain on `Fin 2`.
- [FuzzyDecomposition.lean](Papers/arxiv_2410_17301/FuzzyDecomposition.lean) — Fuzzy partitions (`IsFuzzyPartition`), positive-membership classes (`fuzzyClass`, `FuzzyBlock`), projected stationary measure $\hat{\pi}$ and class measures $\pi_i$, projection generator $\hat{Q}$ and restriction generators $Q_i$, block couplings $\kappa_{ij}$ and coupling quality $\chi$, variance/entropy/Dirichlet decompositions, and Theorem 1.1 (`fuzzy_partition`).
- [GluedGraph.lean](Papers/arxiv_2410_17301/GluedGraph.lean) — Glued two-copy graph $\mathcal{G} = (G \times \{0, 1\}) / {\equiv}$ (`GluedVertex`, `gluedGraph`), degree formulas (`degree_gluedGraph`, `sum_degree_gluedGraph`), connectivity (`gluedGraph_connected`), continuous-time simple random walk (`srwGen`, `srwStationaryDist`), and the 5-vertex graph of Figure 1 (`fiveVertexGraph`, `fiveVertexGluedSet`).
- [GluedGraphBounds.lean](Papers/arxiv_2410_17301/GluedGraphBounds.lean) — Symmetric two-class fuzzy partition (`gluedFuzzyPart`), block coupling (`gluedBlockCoupling`), exact projected rate $\hat{Q}(0, 1)$ and coupling quality $\chi$ (`couplingQuality_gluedBlockCoupling`), and the Poincaré, MLSI, and corrected LSI bounds on $\mathcal{G}$ (`gluedGraph_poincare_bound`, `gluedGraph_mlsi_bound`, `gluedGraph_lsi_bound`).
- [GluedGraphExamples.lean](Papers/arxiv_2410_17301/GluedGraphExamples.lean) — Concrete bounds on the 5-vertex graph of Figure 1 (`fiveVertexGluedGraph_bounds`) and the $G = K_{120}$, $H = \{0\}$ counterexample to the factor-of-$2$ log-Sobolev threshold (`erratum_lsi_factor_two_counterexample`).
- `## Formalization Notes` — Statement discrepancy record and counterexample documentation.
