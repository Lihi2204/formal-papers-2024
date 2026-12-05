# Finding a Shortest $M$-link Path in a Monge Directed Acyclic Graph

This directory contains a complete, `sorry`-free Lean 4 formalization of Joy Z. Wan,
*Finding a Shortest $M$-link Path in a Monge Directed Acyclic Graph* (`arXiv:2408.00227`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero additional axioms or megatheorems.

## Source & Attribution

- **Title**: *Finding a Shortest $M$-link Path in a Monge Directed Acyclic Graph*
- **Author(s)**: Joy Z. Wan
- **Copyright**: Copyright © 2024 Joy Z. Wan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.00227 (`arXiv:2408.00227`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Cost Model

All declarations live in `namespace Papers.arxiv_2408_00227` and are re-exported by
`Papers/arxiv_2408_00227.lean`.

To formalize both the **time** and **linear working-space** complexity bounds of every algorithm
in the paper (SMAWK, Wilber's 1D concave DP, Parsimonious Bellman-Ford `PBF`, the three-phase
`Probe` procedure, linear-time path reconstruction, and the iterative Contract-and-Conquer
algorithm `C&C`), computations are written in a resource-tracked monad
`CostM α := Cslib.Algorithms.Lean.TimeM ResourceCost α` built on `Cslib.Algorithms.Lean.TimeM`,
where `ResourceCost` tracks additive step counts (`steps`) and peak live working memory (`space`).
Asymptotic space bounds are exported using `Cslib.CostIsBigO` from
`CslibFrontier.Foundations.Analysis.Asymptotics.CostBound`, and lattice submodularity on the edge
and link lattices is formally linked to `TauCeti.IsSubmodular` from
`TauCeti.Combinatorics.Submodular.Basic`.

All external algorithmic subroutines cited by the paper — Aggarwal–Klawe–Moran–Shor–Wilber
(1987) **SMAWK** and Wilber (1988) **linear-time 1D concave dynamic programming** — are fully
implemented and verified from first principles under standard Lean axioms.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2408_00227/Defs.lean` | `ResourceCost`, `CostM`, lattices & submodularity (`TauCeti.IsSubmodular` equivalence), `MongeDAG`, `DAGPath`, path-count symmetry $\binom{N-2}{m-1}$, shortest-path functions $f_s, F_s$, SPT parents/depths, and parametric quantities $d_s^{\min}(\lambda, n)$, $d_s^{\max}(\lambda, n)$, $\delta_s(m, n)$, $\Lambda_s(m, n)$. |
| `Papers/arxiv_2408_00227/ShortestPathTrees.lean` | Path swapping $Q \oplus_m P$, $Q \ominus_m P$, **Lemma 3.2**, **Lemma 3.3**, **Lemma 3.4**, and **Theorem 3.1**. |
| `Papers/arxiv_2408_00227/ParametricSearch.lean` | **Theorem 4.1**, **Lemma 4.2**, **Lemma 4.3**, **Corollary 4.4**, and path reconstruction from $\lambda \in \Lambda_s(M, N)$. |
| `Papers/arxiv_2408_00227/SMAWK.lean` | Verified SMAWK column-minima algorithm (`smawkColMin`) on upper-triangular/rectangular Monge matrices for both leftmost and rightmost tie-breaking, in $O(m + n)$ time and $O(m + n)$ space. |
| `Papers/arxiv_2408_00227/LinearDP.lean` | Verified Wilber (1988) 1D concave DP (`wilberDist`), optimal parent selection (`computeOptParents`), parametric depth queries (`computeParamDMin`, `computeParamDMax`), and linear-time path reconstruction (`reconstructPathCostM`). |
| `Papers/arxiv_2408_00227/PBF.lean` | Parsimonious Bellman-Ford (`pbf`, Section 2, Table 1) with both lower and upper $\Theta(m(n - s + 1 - m))$ time bounds and $O(n - s + 1 - m)$ space. |
| `Papers/arxiv_2408_00227/Probe.lean` | The $m$-probe (`mProbe`), graph contraction (`contractEdge`, `contractDAG`), **Theorem 5.1**, three-phase `probe` (Tables 2–4), and **Lemma 5.2**. |
| `Papers/arxiv_2408_00227/ContractAndConquer.lean` | Iterative Contract-and-Conquer algorithm (`contractAndConquerLambda`, `contractAndConquer`), **Theorem 6.1** (explicit constants, `Cslib.CostIsBigO`, `Asymptotics.IsBigO`), polylogarithmic regime corollaries, and non-degenerate witnesses. |

## Correspondence with `arXiv:2408.00227`

Every compiled claim in `main.tex` (all 11 numbered results plus
Section 1–2 algorithmic and combinatorial statements and Section 7 corollaries) is formalized
under `namespace Papers.arxiv_2408_00227`:

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 1 path-count symmetry (`main.tex:158–162`) | `DAGPath.ncard_stPaths_eq_choose` |
| Section 2 **PBF** algorithm & $\Theta(m(n - s + 1 - m))$ time / $O(n - s + 1 - m)$ space (`main.tex:245–383`, Table 1) | `pbf`, `pbf_spec` |
| **Theorem 3.1** (`t_depth`, `main.tex:457–462`) | `MongeDAG.sptDepth_minParent_eq_dMin`, `MongeDAG.sptDepth_maxParent_eq_dMax`, `MongeDAG.sptDepth_minParent_consecutive`, `MongeDAG.sptDepth_maxParent_consecutive` |
| **Lemma 3.2** (`l_SPexchange`, `main.tex:536–544`) | `MongeDAG.shortestPath_exchange`, `MongeDAG.shortestLinkSet_eq_Icc` |
| **Lemma 3.3** (`l_bimontone`, `main.tex:555–564`) | `MongeDAG.minLinkLen_bimonotone`, `MongeDAG.minLinkLen_submodular`, `MongeDAG.minLinkLen_tauCeti_isSubmodular` |
| **Lemma 3.4** (`l_depthmonotone`, `main.tex:577–580`) | `MongeDAG.dMin_mono`, `MongeDAG.dMax_mono` |
| **Theorem 4.1** (`t_window`, `main.tex:721–732`) | `MongeDAG.paramDMin_le_iff`, `MongeDAG.paramDMax_ge_iff`, `MongeDAG.mem_paramLinkSet_iff_mem_lambdaInterval` |
| **Lemma 4.2** (`l_monotone_lambda`, `main.tex:828–832`) | `MongeDAG.paramDMax_le_paramDMin_of_lt`, `MongeDAG.paramDMin_mono_lambda`, `MongeDAG.paramDMax_mono_lambda` |
| **Lemma 4.3** (`l_vertical`, `main.tex:864–873`) | `MongeDAG.lambdaInterval_step_subset`, `MongeDAG.lambdaInterval_antitone_along_shortestPath` |
| **Corollary 4.4** (`c_probebound`, `main.tex:892–897`) | `MongeDAG.probe_bound_of_shortestPath` |
| Section 4 linear-time path reconstruction (`main.tex:678–696`) | `MongeDAG.reconstructFromLambda`, `MongeDAG.reconstructFromLambda_mem`, `reconstructPathCostM`, `reconstructPathCostM_spec` |
| **Theorem 5.1** (`t_probe`, `main.tex:942–947`) | `MongeDAG.contractDAG_monge`, `MongeDAG.minLinkLen_contractDAG_eq`, `MongeDAG.lambdaInterval_contractDAG_eq` |
| **Lemma 5.2** (`l_HoC`, `main.tex:1198–1205`) | `probe`, `probe_spec`, `probe_complexity` |
| Section 6 threshold & stage partition (`main.tex:1293–1338`, eq. `eq_stages`) | `LargeRegime`, `stageCount`, `stageSize`, `largeRegime_bounds`, `stageCount_bounds`, `sum_stageSize_eq` |
| **Theorem 6.1** (`main.tex:1409–1412`) & linear space (`main.tex:1392–1401`) | `contractAndConquerLambda`, `contractAndConquerLambda_mem`, `contractAndConquerLambda_complexity`, `contractAndConquer`, `contractAndConquer_mem_shortestLinkPaths`, `contractAndConquer_complexity`, `contractAndConquer_space_isBigO`, `contractAndConquer_time_isBigO` |
| Sections 1 & 7 $O(N \cdot \mathrm{poly}(\log N))$ regimes (`main.tex:172–176, 1511–1514`) | `contractAndConquer_polylog_low`, `contractAndConquer_polylog_high` |
| Unconditional non-degenerate joint-hypothesis witnesses | `quadMongeDAG`, `witness_largeRegime_100_50`, `witness_smallRegime_10_4` |
