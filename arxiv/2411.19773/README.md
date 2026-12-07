# Complete tripartite subgraphs of balanced tripartite graphs with large minimum degree

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Complete tripartite subgraphs of balanced tripartite graphs with large minimum degree* (`arXiv:2411.19773v3`; originally posted November 2024; compiled LaTeX source `revised_mindegree_triangles.tex`, 2026-10-13; original paper written in English).

All declarations live inside `namespace Papers.arxiv_2411_19773`, built on `SimpleGraph.completeEquipartiteGraph`, `SimpleGraph.IsContained` (`⊑`), `SimpleGraph.Free`, `SimpleGraph.zarankiewicz` from Mathlib and `SimpleGraph.zarankiewicz_le` / `Finset.IsRectFree.card_le_mul_sqrt_add` from `PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound`. Every theorem, lemma, proposition, construction, and claim in the compiled manuscript (Sections 1–3 and Appendix A) is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom pillars.

## Source & Attribution

- **Title**: *Complete tripartite subgraphs of balanced tripartite graphs with large minimum degree*
- **Author(s)**: Yihan Chen, Jialin He, Allan Lo, Cong Luo, Jie Ma, Yi Zhao
- **Copyright**: Copyright © 2024–2026 Yihan Chen, Jialin He, Allan Lo, Cong Luo, Jie Ma, Yi Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19773v3 (`arXiv:2411.19773v3`); arXiv math.CO (originally posted November 2024; revised 2026-10-13)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2411_19773.lean`](Papers/arxiv_2411_19773/): Root umbrella exporting all eight submodules.
- [`Defs.lean`](Papers/arxiv_2411_19773/Defs.lean): `ZMod 3` tripartitions (`IsTripartiteWith`, `IsBalancedTripartiteWith`, `IsBalancedTripartite`), oriented neighborhoods and degrees (`outDegree`, `inDegree`, `minOutDegree`, `minInDegree`, `minPartialDegree`), tripartition reversal/shift (`reverseTripartition`, `shiftTripartition`), balanced vertex deletion (`deletedVerts`, `inducedTripartition`), per-edge triangle multiplicity `edgeTriangleCount`, extremal triangle count `minTrianglesBalancedTripartite` ($f(n,t)$), heavy oriented neighborhoods `heavyOutNeighbors` / `heavyInNeighbors`, and `K_3(s)` containment (`completeEquipartiteGraph 3 s ⊑ G`).
- [`MinDegreeThreshold.lean`](Papers/arxiv_2411_19773/MinDegreeThreshold.lean): Symmetric Zarankiewicz bound (Lemma 2.1), oriented double-counting and Bollobás–Erdős–Szemerédi bound $f(n, t) \ge t^3$, Graver's triangle theorem ($\delta(G) \ge n + 1$) with sharpness, Theorem 1.4 ($K_3(s)$ and $K_3(2)$ minimum-degree thresholds), Theorem 1.3 (Bhalkikar–Zhao corollary), and intended-domain non-vacuity/boundary witnesses.
- [`TriangleSupersaturation.lean`](Papers/arxiv_2411_19773/TriangleSupersaturation.lean): Tripartite complement triangle identity and Proposition 1.5 ($f(n, t) \ge n^2 (3t - n) / 2$ for $1 \le t \le n$, with equality via `extremalBalancedTripartiteGraph` when $n$ is even and $t \ge n / 2$), plus small exact benchmarks $f(4, 2) = 16$ and $f(4, 3) = 40$.
- [`Constructions.lean`](Papers/arxiv_2411_19773/Constructions.lean): Construction 3.1 + Figure 1 (`besOctahedronFreeGraph`) achieving $\delta(G) = n + t$ with $K_3(2)$-freeness and $\delta(G) \ge n + (1 - \varepsilon)\sqrt{n}$, Construction 3.2 (`tripartiteGlue` $G \odot G'$) preserving $K_3(s)$-freeness with $\delta(G \odot G') = n + \min\{\delta(G), \delta(G')\}$, and self-gluing specialization `gluedBesOctahedronFreeGraph`.
- [`HeavyNeighborhoods.lean`](Papers/arxiv_2411_19773/HeavyNeighborhoods.lean): Appendix A Proposition A.5 (`exists_subset_degreeIn_ge_of_forall_degreeIn_ge`) and Lemma A.2 (`completeEquipartiteGraph_three_two_isContained_of_heavyOutNeighbors`, symmetric in-neighborhood and contrapositive forms), plus non-vacuity benchmarks.
- [`BlowupStructure.lean`](Papers/arxiv_2411_19773/BlowupStructure.lean): Appendix A length-12 directed path (`exists_directedPath12`), inner neighborhood Claim A.6 (`c6PathNeighborhoods_claim`), Lemma A.3 (`exists_c6BlowupPartition`, `eventually_c6BlowupPartition`), and non-vacuity witness (`blowupStructure_nonvacuity`).
- [`CloseBlowup.lean`](Papers/arxiv_2411_19773/CloseBlowup.lean): Appendix A blow-up extension Claim A.7 (`exists_expanded_c6Blowup`) and Lemma A.4 + Figure 2 (`completeEquipartiteGraph_three_two_isContained_of_two_c6Blowups`).
- [`PartialDegreeThreshold.lean`](Papers/arxiv_2411_19773/PartialDegreeThreshold.lean): Appendix A Theorem A.1 (`eventually_completeEquipartiteGraph_three_two_isContained_of_minPartialDegree`), its stronger weighted oriented-degree form Eq. (A.1) (`completeEquipartiteGraph_three_two_isContained_of_weighted_orientedDegree` and `eventually_completeEquipartiteGraph_three_two_isContained_of_weighted_orientedDegree`), and non-vacuity witnesses (`closeBlowup_nonvacuity`, `partialDegreeThreshold_nonvacuity`).

## Source Correspondence

| Source item | Location | Lean declaration(s) |
| :--- | :--- | :--- |
| Graver's theorem & sharpness | Sec. 1 | `not_cliqueFree_three_of_isBalancedTripartite`, `completeEquipartiteGraph_three_one_isContained_of_isBalancedTripartite`, `exists_isBalancedTripartite_minDegree_eq_cliqueFree_three` |
| Theorem 1.3 (Bhalkikar–Zhao) | Sec. 1, Theorem 1.3 | `eventually_completeEquipartiteGraph_three_isContained_bhalkikar_zhao`, `eventually_completeEquipartiteGraph_three_two_isContained_bhalkikar_zhao` |
| Theorem 1.4 | Sec. 1, Theorem 1.4 | `completeEquipartiteGraph_three_isContained_of_minDegree`, `eventually_completeEquipartiteGraph_three_isContained_of_minDegree`, `completeEquipartiteGraph_three_two_isContained_of_minDegree`, `eventually_completeEquipartiteGraph_three_two_isContained_of_minDegree` |
| BES bound $f(n, t) \ge t^3$ | Sec. 1 | `pow_three_le_card_cliqueFinset_three_of_isBalancedTripartite`, `pow_three_le_minTrianglesBalancedTripartite` |
| Proposition 1.5 | Sec. 1, Proposition 1.5 | `card_cliqueFinset_three_ge_of_isBalancedTripartite`, `minTrianglesBalancedTripartite_ge`, `extremalBalancedTripartiteGraph`, `minTrianglesBalancedTripartite_eq_of_even`, `minTrianglesBalancedTripartite_ge_and_eq_of_even` |
| Lemma 2.1 (Kővári–Sós–Turán) | Sec. 2, Lemma 2.1 | `zarankiewicz_symm_le`, `card_edgeFinset_le_of_free_completeBipartiteGraph_symm` |
| Construction 3.1 & Figure 1 | Sec. 3, Construction 3.1 & Figure 1 | `besOctahedronFreeGraph`, `isBalancedTripartite_besOctahedronFreeGraph`, `minDegree_besOctahedronFreeGraph`, `free_completeEquipartiteGraph_three_two_besOctahedronFreeGraph`, `eventually_besOctahedronFreeGraph` |
| Construction 3.2 & $G_1 \odot G_1$ | Sec. 3, Construction 3.2 | `gluedTripartition`, `tripartiteGlue`, `IsBalancedTripartiteWith.tripartiteGlue`, `minDegree_tripartiteGlue`, `edgeTriangleCount_tripartiteGlue_inl_inr_eq_zero`, `free_completeEquipartiteGraph_three_two_tripartiteGlue`, `gluedBesOctahedronFreeGraph`, `eventually_gluedBesOctahedronFreeGraph` |
| Theorem A.1 & Eq. (A.1) | Appendix A, Theorem A.1 & Eq. (A.1) | `partialDegreeThresholdN0`, `completeEquipartiteGraph_three_two_isContained_of_weighted_orientedDegree`, `eventually_completeEquipartiteGraph_three_two_isContained_of_weighted_orientedDegree`, `eventually_completeEquipartiteGraph_three_two_isContained_of_minPartialDegree` |
| Lemma A.2 | Appendix A, Lemma A.2 | `completeEquipartiteGraph_three_two_isContained_of_heavyOutNeighbors`, `completeEquipartiteGraph_three_two_isContained_of_heavyInNeighbors`, `completeEquipartiteGraph_three_two_isContained_of_heavyNeighbors`, `card_heavyOutNeighbors_subset_lt_of_free`, `card_heavyInNeighbors_subset_lt_of_free` |
| Lemma A.3 & Claim A.6 | Appendix A, Lemma A.3 & Sec. A.1, Claim A.6 | `exists_directedPath12`, `c6PathNeighborhoods_claim`, `exists_c6BlowupPartition`, `c6BlowupPartition_sdiff_le`, `eventually_c6BlowupPartition` |
| Lemma A.4, Claim A.7 & Figure 2 | Appendix A, Lemma A.4, Figure 2 & Sec. A.2, Claim A.7 (i')–(iii') | `exists_expanded_c6Blowup`, `completeEquipartiteGraph_three_two_isContained_of_two_c6Blowups` |
| Proposition A.5 | Appendix A.1, Proposition A.5 | `exists_subset_degreeIn_ge_of_forall_degreeIn_ge` |

## Formalization Notes

None.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2411_19773
```
