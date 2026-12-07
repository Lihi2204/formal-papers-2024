# Improved FPT Approximation for Non-metric TSP (`arXiv:2407.08392`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Evripidis Bampis, Bruno Escoffier, and Michalis Xefteris, *"Improved FPT Approximation for Non-metric TSP"* (`arXiv:2407.08392`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Improved FPT Approximation for Non-metric TSP*
- **Author(s)**: Evripidis Bampis, Bruno Escoffier, Michalis Xefteris
- **Copyright**: Copyright (c) 2024 Evripidis Bampis, Bruno Escoffier, and Michalis Xefteris
- **Source**: https://arxiv.org/abs/2407.08392 (`arXiv:2407.08392v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given an undirected complete graph on $n$ vertices with symmetric, nonnegative, zero-diagonal edge costs $c : \mathrm{Fin}\,n \to \mathrm{Fin}\,n \to \mathbb{R}$, let $k = \text{numViolatingTriangles}(c)$ denote the number of $3$-vertex subsets (triangles) violating the triangle inequality, $V^b$ the set of *bad vertices* belonging to at least one violating triangle ($|V^b| \le 3k$), and $V^g = V \setminus V^b$ the set of *good vertices*.

This formalization implements Algorithm 1 (`fptTSPAlgo`) and Algorithm 2 (`shortCut`) explicitly in `Cslib.Algorithms.Lean.TimeM ℕ`, including fully self-contained, verified polynomial-time implementations of every algorithmic subroutine referenced by the paper:

- **Step 1 (`computeBadVertices`)**: $O(n^3)$-time identification of $V^b$ and $V^g$.
- **Step 2(b) (`primRootedMSF`)**: $O(|V|^2)$-time Prim algorithm for minimum spanning forests rooted at $R$ (Lemma 1 in Zhou et al.).
- **Step 2(d) (`edmondsMinWeightPerfectMatching`)**: full $O(n^4)$-time Edmonds blossom algorithm for minimum-weight perfect matching on general complete graphs, certified optimal via LP weak duality and complementary slackness.
- **Step 2(f) (`shortCut`)**: linear-time $O(|H|)$ bad-bad double-edge elimination (`removeBadDoubleEdges`), linear-time Zipper Hierholzer Eulerian circuit construction (`zipperEulerCircuit`), and linear-time bad- and good-vertex shortcutting (`shortcutBadVertices`, `shortcutGoodVertices`).
- **Metric base case (`metricChristofides`)**: Christofides' $3/2$-approximation in $O(n^4)$ time when $V^b = \emptyset$ ($k = 0$), and exact optimal enumeration when $V^g = \emptyset$ ($|V^b| = n \le 3k$).

All declarations live in `namespace Papers.arxiv_2407_08392` and are re-exported by `Papers/arxiv_2407_08392.lean`.

## Upstream Declarations Reused

- `Cslib.Algorithms.Lean.TimeM` (`TimeM`, `TimeM.tick`, `TimeM.ret`, `TimeM.time`) — explicit step-counting complexity monad.
- `Cslib.Algorithms.Lean.TSP.cycleCost` — bridged 1:1 to `tourCost` on $\mathbb{N}$-valued costs via `tourCost_natCast_eq_cycleCost`.
- `Cslib.Algorithms.Lean.Euler` (`IsEulerCircuit`, `undirected`, `degree`, `ends`, `touches`, `mem_of_isEulerCircuit`, `sum_map_consecutivePairs_eq`, `consecutivePairs_append_append`, `head?_append_append`, `getLast?_append_append`, `eq_nil_of_forall_not_touches`, `degree_eq_of_perm`, `degree_consecutivePairs_cons`) — Eulerian multigraph circuit interface and core lemmas.
- `Cslib.Algorithms.Lean.VertexCover.endpoints` — matching endpoint list carrier.

## Source-to-Lean Correspondence (`main.tex`)

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2407_08392`) | Module |
| :--- | :--- | :--- |
| Violating triangles, $k$, $V^b$, $V^g$, $\|V^b\| \le 3k$ (§2, lines 142–158) | `IsViolatingTriangle`, `violatingTriangles`, `numViolatingTriangles`, `badVertices`, `goodVertices`, `card_badVertices_le_three_mul`, `triangle_ineq_of_good` | `Defs.lean` |
| Tour cost, $\mathrm{OPT}$, Step 1 $O(n^3)$ computation (§2, §3.1, line 171) | `IsTour`, `tourCost`, `optTourCost`, `computeBadVertices`, `computeBadVertices_spec`, `computeBadVertices_time` | `Defs.lean` |
| Alternating decomposition of $\mathrm{OPT}$ into $q_i^{opt}, p_i^{opt}$ (§3, line 163) | `TourDecomp`, `exists_tourDecomp`, `TourDecomp.tourCost_eq_sum`, `orderedPartitions`, `length_orderedPartitions`, `mem_orderedPartitions_iff` | `TourDecomp.lean` |
| Equation (1): $c(C) = \sum c(q_i^{opt}) + \sum c(b_e(q_i^{opt}), b_s(q_{i+1}^{opt}))$ (line 242) | `edgeListCost_badCycleEdges_eq` | `TourDecomp.lean` |
| Lemma 1 in [zhou]: $O(\|V\|^2)$ rooted MSF (lines 224–226) | `IsRootedSpanningForest`, `IsMinRootedSpanningForest`, `primRootedMSF`, `primRootedMSF_isMinRootedSpanningForest`, `primRootedMSF_time_le` | `RootedMSF.lean` |
| Lemma 3 in [zhou] (`lemma_a`): $c(b_e(q_i^{opt}), b_s(q_{i+1}^{opt})) \le c(p_i^{opt})$ (lines 248–250) | `cost_closing_edge_le_goodPathCost` | `RootedMSF.lean` |
| Bad-cycle upper bound $c(C) \le c(\mathrm{OPT})$ (line 262) | `edgeListCost_badCycleEdges_le_opt` | `RootedMSF.lean` |
| Lemma 5 in [zhou] (`lemma_b`): $c(F) \le c(\mathrm{OPT})$ (lines 268–270) | `cost_rootedMSF_le_opt` | `RootedMSF.lean` |
| Edmonds $O(n^4)$ min-weight perfect matching (§3.1, line 233) | `edmondsMinWeightPerfectMatching`, `edmondsMinWeightPerfectMatching_perm`, `edmondsMinWeightPerfectMatching_le`, `edmondsMinWeightPerfectMatching_time_le` | `BlossomDefs.lean` – `BlossomAlgo.lean` |
| Matching Lemma: $c(M) \le c(\mathrm{OPT})/2$ & $c(H) \le 2.5 \cdot c(\mathrm{OPT})$ (§3.2, lines 281–307) | `computeOddDegreeVerts`, `cost_minPerfectMatching_le_half_opt`, `cost_multigraph_H_le` | `MatchingBound.lean` |
| Linear-time Eulerian circuit (§3.2, Algorithm 2 Step 2) | `zipperEulerCircuit`, `zipperEulerCircuit_isEulerCircuit`, `zipperEulerCircuit_time_le` | `EulerLinear.lean` |
| Algorithm 2 Step 1: bad-bad double-edge removal (lines 199–208, 331–340) | `removeBadDoubleEdges`, `removeBadDoubleEdges_time`, `removeBadDoubleEdges_spec` | `ShortCutStep1.lean` |
| Lemma `lemma_bad`: adjacent good vertex for repeated bad vertex (lines 344–357) | `exists_adj_good_of_two_bad_occurrences` | `ShortCut.lean` |
| Algorithm 2 (`ShortCut`): Steps 1–4 in $O(\|H\|)$ time (lines 196–219, 359) | `shortcutBadVertices`, `shortcutGoodVertices`, `shortCut`, `shortCut_spec_and_time`, `metricChristofides`, `metricChristofides_spec_and_time` | `ShortCut.lean` |
| Algorithm 1 (lines 168–193) | `fptTSPAlgo` | `Main.lean` |
| Theorem 1: $O((3k)!\, 8^k \cdot n^4)$ running time (lines 229–234) | `fptTSPAlgo_time_le_badVertices`, `fptTSPAlgo_time_le` | `Main.lean` |
| Theorem 2: $2.5$-approximation ratio (lines 361–363) | `fptTSPAlgo_isTour`, `fptTSPAlgo_approx_ratio`, `fptTSPAlgo_approx_optTourCost`, `main_fpt_approx_tsp` | `Main.lean` |
| Non-degenerate joint-hypothesis witness ($n = 5, k = 1, \|V^b\| = 3, \|V^g\| = 2$) | `witness_nonmetric_5` | `Main.lean` |

## Module Structure

1. `Papers/arxiv_2407_08392/Defs.lean` — TSP tours, violating triangles, $V^b/V^g$, `computeBadVertices`, and `Cslib.Algorithms.Lean.TSP.cycleCost` bridge.
2. `Papers/arxiv_2407_08392/TourDecomp.lean` — Ordered bad-chain partitions, Equation (1), and alternating optimal tour decomposition `TourDecomp`.
3. `Papers/arxiv_2407_08392/RootedMSF.lean` — Rooted spanning forests, Prim's $O(|V|^2)$ algorithm, Lemma 3, $c(C) \le c(\mathrm{OPT})$, and Lemma 5.
4. `Papers/arxiv_2407_08392/BlossomDefs.lean` — Matching LP weak duality, complementary slackness, nested blossoms, and $O(|B|^2)$ blossom rerooting.
5. `Papers/arxiv_2407_08392/BlossomState.lean` — Alternating-forest state, `BlossomInv`, optimality certificate, and ownership/effective-dual tables.
6. `Papers/arxiv_2407_08392/BlossomDualGrow.lean` — Dual update (`dualUpdateOp`) and tree growth (`growOp`) operations.
7. `Papers/arxiv_2407_08392/BlossomExpand.lean` — Zero-dual inner blossom expansion (`expandOp`).
8. `Papers/arxiv_2407_08392/BlossomChain.lean` — Root-to-blossom chain tracing and lowest common ancestor (`LCA`) decomposition.
9. `Papers/arxiv_2407_08392/BlossomShrink.lean` — Odd-cycle contraction into a new outer blossom (`shrinkOp`).
10. `Papers/arxiv_2407_08392/BlossomAugment.lean` — Augmenting-path flipping across nested blossoms (`augmentOp`).
11. `Papers/arxiv_2407_08392/BlossomAlgo.lean` — Top-level $O(n^4)$ Edmonds minimum-weight perfect matching (`edmondsMinWeightPerfectMatching`).
12. `Papers/arxiv_2407_08392/MatchingBound.lean` — Handshaking parity, `computeOddDegreeVerts`, the Matching Lemma ($c(M) \le c(\mathrm{OPT})/2$), and $c(H) \le 2.5 \cdot c(\mathrm{OPT})$.
13. `Papers/arxiv_2407_08392/EulerLinear.lean` — Linear-time $O(|H|)$ Zipper Hierholzer Eulerian circuit algorithm (`zipperEulerCircuit`).
14. `Papers/arxiv_2407_08392/ShortCutStep1.lean` — Linear-time Step 1 of Algorithm 2 (`removeBadDoubleEdges`).
15. `Papers/arxiv_2407_08392/ShortCut.lean` — Lemma `lemma_bad`, Steps 3–4, Algorithm 2 (`shortCut`), and metric Christofides (`metricChristofides`).
16. `Papers/arxiv_2407_08392/Main.lean` — Algorithm 1 (`fptTSPAlgo`), Theorem 1, Theorem 2, and non-degenerate 5-vertex witness (`witness_nonmetric_5`).
17. `Papers/arxiv_2407_08392.lean` — Top-level package re-export.
