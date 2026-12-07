# Dirac-type Theorems for Inhomogenous Random Graphs (`arXiv:2404.02267`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Dirac-type Theorems for Inhomogenous Random Graphs* by
Ghurumuruhan Ganesan (`arXiv:2404.02267`), proved under standard Lean axioms.

## Formalization Notes

- **Author**: Ghurumuruhan Ganesan
- **Preprint**: https://arxiv.org/abs/2404.02267 (`arXiv:2404.02267v1`)

## Source & Attribution

- **Title**: *Dirac-type Theorems for Inhomogenous Random Graphs*
- **Author(s)**: Ghurumuruhan Ganesan
- **Copyright**: Copyright © 2024 Ghurumuruhan Ganesan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02267 (`arXiv:2404.02267`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Main Formalized Results

The paper studies sufficient edge-probability sum conditions on an inhomogeneous random graph on $n$
vertices (`SimpleGraph.inhomogeneousRandomMeasure (Fin n) prob`) guaranteeing Hamiltonian paths and
near-perfect / perfect matchings with high probability as $n \to \infty$, together with an
application to wireless user-to-channel assignment.

1. **Definitions, Structural Implications, and Non-Vacuity (`Defs.lean`)**:
   - `Papers.arxiv_2404_02267.HasHamiltonianPath`: existence of a Hamiltonian path (bridged to
     `SimpleGraph.Walk.IsHamiltonian`).
   - `Papers.arxiv_2404_02267.IsGoodProbAssignment`: two-sided $(\alpha, c_1, c_2, p)$-good
     condition (Equation (2.2)), instantiated on homogeneous and genuinely inhomogeneous witnesses
     (`isGoodProbAssignment_const`, `exists_inhomogeneous_isGoodProbAssignment`).
   - `Papers.arxiv_2404_02267.IsNearPerfectMatching`,
     `Papers.arxiv_2404_02267.HasNearPerfectMatching`: matchings saturating all vertices except at
     most one, shown equivalent to `SimpleGraph.Subgraph.IsPerfectMatching` when `Even (Fintype.card V)`
     (`isNearPerfectMatching_iff_isPerfectMatching_of_even`,
     `hasNearPerfectMatching_iff_exists_isPerfectMatching`).
   - `Papers.arxiv_2404_02267.HasHamiltonianPath.hasNearPerfectMatching` and
     `Papers.arxiv_2404_02267.exists_hasNearPerfectMatching_and_not_hasHamiltonianPath`: every
     Hamiltonian path yields a near-perfect matching by selecting alternate edges, while the
     converse fails on `Fin 4`.
   - `Papers.arxiv_2404_02267.IsNiceProbAssignment`: one-sided $(\beta, d_1, d_2, p)$-nice
     condition (Equation (2.15)), with homogeneous and genuinely inhomogeneous witnesses
     (`isNiceProbAssignment_const`, `exists_inhomogeneous_isNiceProbAssignment`).

2. **Bernoulli Concentration and Step 1 Expansion (`Concentration.lean`)**:
   - `Papers.arxiv_2404_02267.bernoulli_sum_two_sided_chernoff`: two-sided multiplicative
     Chernoff bound $\mathbb{P}(|W_t - \mu_t| \ge \eta \mu_t) \le 2 \exp(-(\eta^2 / 4)\mu_t)$ for
     mutually independent $[0, 1]$-valued random variables and $0 < \eta < 1/2$ (Equation (2.5)).
   - `Papers.arxiv_2404_02267.outNeighborFinset`, `Papers.arxiv_2404_02267.outNeighborCount`,
     `Papers.arxiv_2404_02267.outNeighborCount_expectation_bounds`: inductive expectation bounds
     $\frac{3}{4} c_1 n p |S| \le \mathbb{E}[N_{\mathrm{out}}(S)] \le c_2 n p |S|$ for
     $1 \le |S| \le \frac{1}{10 c_2 p}$ (Equation (2.6)).
   - `Papers.arxiv_2404_02267.IsGoodExpansion`,
     `Papers.arxiv_2404_02267.measureReal_isGoodExpansion_ge`: simultaneous concentration of
     $N_{\mathrm{out}}(S)$ across all permissible subsets with probability at least
     $1 - 2 \exp(-C_1 n p)$ (Equation (2.9)).

3. **Pósa Rotations and Step 2 Iterative Pivot Bounds (`PosaRotation.lean`)**:
   - `Papers.arxiv_2404_02267.IsPathVec`, `Papers.arxiv_2404_02267.IsMaxPathVec`,
     `Papers.arxiv_2404_02267.posaRotate`: path-vector representation, Pósa rotations, and
     longest-path neighbor containment `maxPathVec_endpoint_neighbors_mem_range` (`(p1)`).
   - `Papers.arxiv_2404_02267.pivotGen`, `Papers.arxiv_2404_02267.pivotGen_neighbors_mem_range`
     (`(p2)`), `Papers.arxiv_2404_02267.pivotGen_card_bounds`, and
     `Papers.arxiv_2404_02267.pivotGen_linear_lower_bound`: recursive $l$-th generation pivot
     sets $P_l$ in $G - \{j\}$ satisfying $(c_1 n p / 8)^l \le \#P_l \le (8 c_2 n p)^l$ for
     $1 \le l \le k$ (Equation (2.10)) and $\#P_{k+1} \ge ((C c_1 / 8)^{k+1}) n$.

4. **Theorem 1: Hamiltonian Paths and Homogeneous Coupling (`HamiltonianPath.lean`)**:
   - `Papers.arxiv_2404_02267.thm_hamiltonian_path` (**Theorem 1**, Equations (2.3)–(2.4)): for
     $k \ge 1$, $C \le \frac{1}{10 c_2}$, $\alpha \le \min(\frac{7}{8}, (C c_1 / 8)^{k+1})$, and
     $p_n = C n^{-k/(k+1)}$, every $(\alpha, c_1, c_2, p_n)$-good edge-probability assignment yields
     $\mathbb{P}(E_{\mathrm{HAM}}) \ge 1 - \exp(-\theta n p_n)$ for all large $n$.
   - `Papers.arxiv_2404_02267.tendsto_hamiltonian_path_one`,
     `Papers.arxiv_2404_02267.inhomogeneousRandomMeasure_real_mono_of_le`, and
     `Papers.arxiv_2404_02267.homogeneous_hamiltonian_path_whp`: convergence to $1$ as
     $n \to \infty$, stochastic monotonicity in edge probabilities, and the homogeneous random graph
     deduction for $p_{\mathrm{hom}}(n) \ge n^{-\beta}$ ($0 < \beta < 1$).

5. **Theorem 2: Perfect Matchings and Section 3 Channel Assignment (`PerfectMatching.lean`)**:
   - `Papers.arxiv_2404_02267.bipartiteEmptyCrossing`,
     `Papers.arxiv_2404_02267.measureReal_bipartiteEmptyCrossing_le`: exponential upper bound on
     empty-crossing events $E(\mathcal{L}, \mathcal{R})$ (Equation (2.17)).
   - `Papers.arxiv_2404_02267.thm_perfect_matching` (**Theorem 2**, Equation (2.16)),
     `Papers.arxiv_2404_02267.thm_perfect_matching_even`, and
     `Papers.arxiv_2404_02267.tendsto_perfect_matching_one`: for $0 < \beta \le 1/4$, $d_1 > 0$,
     and $p \ge \frac{\log n}{\sqrt{n}}$, every $(\beta, d_1, d_2, p)$-nice assignment yields a
     near-perfect matching (and a spanning perfect matching when `Even n`) with probability at least
     $1 - \exp(-D (\log n)^2)$.
   - `Papers.arxiv_2404_02267.exceedanceProb`, `Papers.arxiv_2404_02267.IsNiceChannelProb`,
     `Papers.arxiv_2404_02267.HasValidChannelAssignment`,
     `Papers.arxiv_2404_02267.channel_assignment_prob_ge`, and
     `Papers.arxiv_2404_02267.tendsto_channel_assignment_one`: Section 3 application to wireless
     user-to-channel assignment for independent fading gains $\{Z(u, v)\}_{1 \le u, v \le n}$.

## Module Layout

- `Papers/arxiv_2404_02267.lean`: Umbrella module re-exporting all leaf modules.
- `Papers/arxiv_2404_02267/Defs.lean`: Core definitions, matching/path implications, and
  inhomogeneous non-vacuity witnesses.
- `Papers/arxiv_2404_02267/Concentration.lean`: Two-sided multiplicative Chernoff bound and Step 1
  external-neighborhood concentration.
- `Papers/arxiv_2404_02267/PosaRotation.lean`: Longest-path representation, Pósa rotations, and
  Step 2 iterative pivot cardinality bounds.
- `Papers/arxiv_2404_02267/HamiltonianPath.lean`: Step 3 single-vertex exclusion, Theorem 1,
  stochastic monotonicity, and homogeneous coupling.
- `Papers/arxiv_2404_02267/PerfectMatching.lean`: Empty-crossing bounds, Theorem 2, and Section 3
  wireless channel assignment.
- `## Formalization Notes`: Formalization notes log (`None.`).
