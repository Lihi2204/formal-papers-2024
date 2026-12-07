# Hexagons in Strongly Regular Graphs with Parameters $\lambda = 1$ and $\mu = 2$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Reimbay Reimbayev, *"The Lower Bound for Number of Hexagons in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$"* (`arXiv:2409.10620v1`).

## Source & Attribution

- **Title**: *The Lower Bound for Number of Hexagons in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$*
- **Author(s)**: Reimbay Reimbayev
- **Copyright**: Copyright © 2024 Reimbay Reimbayev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.10620 (`arXiv:2409.10620v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2409_10620.HexagonLowerBoundConjecture` (`Prop` definition in `MainTheorem.lean` formalizing the concluding conjecture of `arXiv:2409.10620v1`, line 412; not asserted as a kernel axiom).

## Scope & Main Results

Every compiled definition, proposition, theorem, corollary, equation, table identity, and figure classification in `lower_bound_for_hexagons.tex` (`arXiv:2409.10620v1`) is formalized in `namespace Papers.arxiv_2409_10620` and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.

- **Main results proved**: Conditions I and II (`IsUniqueTriangleQuad`), Proposition 1 (`IsRegularOfDegree`, `Even` valency, `Connected`, `IsSRGWith n k 1 2`, `isUniqueTriangleQuad_iff_exists_isSRGWith`), Proposition 2 (`2 * n = k^2 + 2`, with `[Nonempty V]` and `Empty` boundary check `isUniqueTriangleQuad_empty` / `not_prop2_empty`), Proposition 3 ($p_3$ and $p_4$), Theorem 1 ($p_5$), Corollary 1 (pentagons on a fixed edge), Proposition 4 ($e_4$ and $e_5$), classification of all $2^{15}$ six-vertex graphs satisfying `λ ≤ 1, μ ≤ 2` (`IsUpperTriQuad.det_add_cover_eq_sum_fig6`), Equations (1)--(2), all seven relations of Proposition 5, binomial and closed-form characteristic polynomial coefficient $c_6$ with Table 3 verification (`table3_checks`, `table3_binomial_checks`, `charpoly_coeff_six_paley9`), and **Theorem 2** (`IsUniqueTriangleQuad.hexagonLowerBound`, `hexagonLowerBound_of_isSRGWith`: $p_6 \ge \frac{1}{12}nk(k-2)(2k^2-21k+53)$).
- **Concluding conjecture**: The paper's open conjecture is formalized as `HexagonLowerBoundConjecture` (`Prop`), proved equivalent to the Conditions I--II formulation and Makhnev's condition $n_3 = 0$ (`hexagonLowerBoundConjecture_iff_fig6Count_two_eq_zero`, `IsUniqueTriangleQuad.polyCount_six_eq_lowerBound_iff_fig6Count_two_eq_zero`, `IsUniqueTriangleQuad.fig6Count_two_eq_zero_iff`), and verified with exact equality on $K_3$ (`polyCount_six_completeGraph_three_eq_lowerBound`) and Paley 9 (`polyCount_six_paley9`, `polyCount_six_paley9_eq_lowerBound`).

## Module Architecture

- [Papers/arxiv-2409.10620.lean](Papers/arxiv_2409_10620/): Root export module.
- [`Basic.lean`](Papers/arxiv_2409_10620/Basic.lean): Conditions I--II (`IsUniqueTriangleQuad`, `IsUpperTriQuad`), Propositions 1--2, neighborhood matching bijection (`neighborEquivOfAdj`), and non-degenerate witnesses ($K_3$, `paley9 := K₃ □ K₃`).
- [`SmallCycles.lean`](Papers/arxiv_2409_10620/SmallCycles.lean): `polyCount`, Proposition 3 ($p_3, p_4$), the $2nk(k-2)^2$ closed walks `walks012210` coded `0 1 2 2 1 0`, and Figure 2 patterns `houseGraph` ($T_1$, `t1Count`) and `pawGraph` ($T_2$, `t2Count`).
- [`Pentagons.lean`](Papers/arxiv_2409_10620/Pentagons.lean) & [`PentagonCount.lean`](Papers/arxiv_2409_10620/PentagonCount.lean): Figure 2 walk characterizations (`houseGraph_walks_iff`, `pawGraph_walks_iff`), walk fiber decomposition (`t1Count_eq`, `t2Count_eq`, `walks012210_decomp`), and Theorem 1 ($p_5$).
- [`EdgeTriples.lean`](Papers/arxiv_2409_10620/EdgeTriples.lean), [`EdgeTripleCounts.lean`](Papers/arxiv_2409_10620/EdgeTripleCounts.lean), & [`EdgeTripleFiveCounts.lean`](Papers/arxiv_2409_10620/EdgeTripleFiveCounts.lean): Corollary 1 (`edgePentagons`, `card_edgePentagons`) and Proposition 4 ($e_4, e_5$).
- [`SixVertexGraphs.lean`](Papers/arxiv_2409_10620/SixVertexGraphs.lean): The 14 Figure 6 subgraphs (`fig6Graph 0 .. 13`), pairwise non-isomorphism, $G_{12} \cong C_6$, determinants, and 3-edge cover counts (`sixVertexCoverCount = matchingCount 6`).
- [`SixVertexClassify.lean`](Papers/arxiv_2409_10620/SixVertexClassify.lean): Exhaustive cancellation across Tables 1--2 (`IsUpperTriQuad.det_add_cover_eq_sum_fig6`) and Equations (1)--(2).
- [`RelationsPart1.lean`](Papers/arxiv_2409_10620/RelationsPart1.lean), [`RelationsPart2.lean`](Papers/arxiv_2409_10620/RelationsPart2.lean), [`RelationsPart3.lean`](Papers/arxiv_2409_10620/RelationsPart3.lean), & [`Relations.lean`](Papers/arxiv_2409_10620/Relations.lean): Local 6-vertex motif counts, isomorphism invariance, all seven relations of Proposition 5, and linear elimination to $p_6 = F(n,k) + n_3$.
- [`MainTheorem.lean`](Papers/arxiv_2409_10620/MainTheorem.lean): Binomial and closed-form $c_6$, Table 3 checks, Theorem 2 (`hexagonLowerBound`, `hexagonLowerBound_of_isSRGWith`), Makhnev's condition (`fig6Count_two_eq_zero_iff`), and `HexagonLowerBoundConjecture`.

## Formalization Notes

- In the prose proof of Corollary 1 (`lower_bound_for_hexagons.tex:182`, `arXiv:2409.10620v1`), $p_5/|E(G)|$ omits a factor of $5$ (while $5p_5/|E(G)| = 2(k-2)(k-4)$); the formal proof establishes the exact statement of Corollary 1 directly via `neighborEquivOfAdj`.
- At `lower_bound_for_hexagons.tex:285` (`arXiv:2409.10620v1`), the text writes "twelve" uncancelled six-vertex subgraphs (`1 \le i \le 12`) before listing all 14 terms ($n_1, \dots, n_{14}$) in Equation `(2)`, Tables 1--2, and Figure 6; all 14 terms are formalized (`Fin 14`).
