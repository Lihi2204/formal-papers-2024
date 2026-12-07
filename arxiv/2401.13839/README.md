# Edge-Coloring Sparse Graphs with $\Delta$ Colors in Quasilinear Time

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all 19 compiled claims and Appendix A of Łukasz Kowalik,
*Edge-coloring sparse graphs with $\Delta$ colors in quasilinear time* (`arXiv:2401.13839`).
All definitions, algorithms, lemmas, and theorems are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, and
zero custom or megatheorem axioms.

## Source & Attribution

- **Title**: *Edge-coloring sparse graphs with $\Delta$ colors in quasilinear time*
- **Author(s)**: Lukasz Kowalik
- **Copyright**: Copyright © 2024 Lukasz Kowalik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.13839 (`arXiv:2401.13839v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Operational Complexity Model and Upstream Reuse

Canonical graph-theoretic and algorithmic carriers are reused directly from upstream libraries:

- **Mathlib**: `SimpleGraph`, `SimpleGraph.maxDegree`, `SimpleGraph.degree`, `SimpleGraph.edgeFinset`, `MeasureTheory`, `ProbabilityTheory.Filtration`.
- **TauCeti**: `SimpleGraph.EdgeColoring`, `SimpleGraph.EdgeColorable`, `SimpleGraph.chromaticIndex` (`TauCeti.Combinatorics.SimpleGraph.Coloring.Edge`).
- **PaperLib**: `SimpleGraph.averageDegree`, `SimpleGraph.maxAverageDegree`, `SimpleGraph.degeneracy`, `SimpleGraph.IsDegeneracyOrdering` (`PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree`, `PaperLib.Combinatorics.SimpleGraph.Degeneracy`).
- **Cslib & CslibFrontier**: `Cslib.Algorithms.Lean.TimeM` (unit-cost RAM operation-count monad), `Cslib.ProbComp` / `Cslib.ProbComp.uniform` / `Cslib.ProbComp.expect` (randomized computation and expectation), and `Cslib.Probability.PMF.seqProcess` (sequential adaptive discrete processes for the Multiplicative Azuma Inequality).

Deterministic algorithms return `TimeM ℕ α` charging unit ticks for each primitive RAM step (edge/vertex inspections, color-table lookups and updates, bucket transitions, fan rotations, and Kempe-path traversals); randomized Las Vegas algorithms return `ProbComp (TimeM ℕ α)` so that correctness holds on 100% of execution paths while expected and high-probability running times are proved against `ProbComp.eval` and `ProbComp.expect`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2401_13839.Defs` | Weak/strong edges and vertices, `PartialEdgeColoring`, `AltType`, `IsAdjList` |
| `Papers.arxiv_2401_13839.WeakEdges` | Section 2 discharging, Claims 1–3, Theorems 3 and 4 |
| `Papers.arxiv_2401_13839.KempePaths` | Maximal alternating Kempe paths, swaps, and disjointness |
| `Papers.arxiv_2401_13839.Fans` | Fans, Algorithm 1 (`rotateFanM`), fan extension, and $O(\Delta)$ minimal active fan construction |
| `Papers.arxiv_2401_13839.AlgorithmicVAL` | Algorithmic VAL (`(V1)`–`(V5)`), Theorem 2 (VAL), and Vizing's theorem |
| `Papers.arxiv_2401_13839.SinnamonAndAzuma` | Lemma 10 (Sinnamon) and Multiplicative Azuma (Corollary 6 of Kuszmaul and Qi) |
| `Papers.arxiv_2401_13839.ConflictGraphs` | Non-interaction claim and 2-hop conflict graph $Q$ maximal independent set |
| `Papers.arxiv_2401_13839.ChrobakNishizeki` | Endpoint conflict graph $Q'$ and Lemma 11 (Chrobak–Nishizeki deterministic batch coloring) |
| `Papers.arxiv_2401_13839.Partition` | Linear-time Matula–Beck degeneracy ordering and Lemma 12 ($(\Delta, c)$-partition) |
| `Papers.arxiv_2401_13839.MainDet` | Deterministic parts of Lemma 13 and Theorem 1, plus Class 1 chromatic-index corollary |
| `Papers.arxiv_2401_13839.RandLevel` | Timed probabilistic combinators, single-level randomized coloring, and Azuma coupling |
| `Papers.arxiv_2401_13839.MainRand` | Randomized parts of Lemma 13, Theorem 1, and Appendix A high-probability bounds |
| `Papers.arxiv_2401_13839.Witnesses` | Non-degenerate intended-domain joint-hypothesis witnesses on a 9-vertex non-bipartite graph |

## Result Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2401_13839` |
| :--- | :--- |
| Theorem 1 (`thm:main`, `main.tex:193-200`) | `mainColorRandM`, `mainColorRandM_expectedTime_le`, `mainColorRandM_whp`, `mainColorDetM`, `mainColorDetM_time_le`, `edgeColorable_maxDegree_of_two_mul_mad_le`, `chromaticIndex_eq_maxDegree_of_two_mul_mad_le` |
| Theorem 2 (`th:VAL`, `main.tex:216-220`) | `vizing_adjacency_lemma`, `vizing_edgeColorable_succ` |
| Theorem 3 (`thm:lower-bound-weak`, `main.tex:275-280`) | `card_weakEdgeFinset_ge` |
| Claim 1 (`claim:deg2`, `main.tex:299-302`) | `degree_ge_two_of_receives_charge` |
| Claim 2 (`claim:big-vertices`, `main.tex:315-318`) | `finalCharge_ge_half_of_large_degree` |
| Claim 3 (`claim:small-vertices`, `main.tex:334-337`) | `finalCharge_ge_three_halves_of_strong_small_degree` |
| Theorem 4 (`thm:best`, `main.tex:357-360`) | `bestGraph`, `exists_large_graph_no_weak_edges` |
| Algorithm 1 (`alg:rotate`, `main.tex:452-468`) & Lemma (`main.tex:471-473`) | `rotateFanM`, `rotateFanM_spec` |
| Lemma (`lem:total-free`, `main.tex:495-499`) | `card_biUnion_freeColors_ge` |
| Lemma (`lem:extend`, `main.tex:508-512`) | `exists_extend_fan` |
| Lemma (`lem:fan-building-x`, `main.tex:531-534`) | `findMinimalActiveFanM`, `findMinimalActiveFanM_spec`, `findMinimalActiveFanM_congr` |
| Theorem (Algorithmic VAL, `th:weak-edge-coloring`, `main.tex:567-579`) | `algorithmicVALTypeM`, `algorithmicVALTypeM_time_le`, `algorithmicVALTypeM_congr`, `algorithmicVALM`, `algorithmicVALM_spec` |
| Lemma 10 (Sinnamon, `lem:expected-length`, `main.tex:608-615`) | `sinnamon_expected_altPath_length`, `sinnamon_expected_altPath_length_probComp` |
| Claim (Non-interaction, `main.tex:638-644`) | `no_interaction_of_disjoint_closedNhd_and_endpoints` |
| Lemma 11 (Chrobak–Nishizeki, `lem:chrobak-nishizeki`, `main.tex:621-625`) | `chrobakNishizekiM`, `chrobakNishizekiM_spec` |
| Lemma 12 (`lem:partition`, `main.tex:695-698`) | `degeneracyOrderingListM_spec`, `deltaCPartitionM`, `deltaCPartitionM_spec` |
| Lemma 13 (`lem:main`, `main.tex:724-731`) | `recursiveColorRandM`, `recursiveColorRandM_spec`, `recursiveColorRandM_whp`, `recursiveColorDetM`, `recursiveColorDetM_spec` |
| Appendix A (`sec:whp`, `main.tex:819-842`) & Theorem (`th:azuma`, `main.tex:831-835`) | `multiplicative_azuma_seqProcess`, `multiplicative_azuma_measure`, `randColorRemainingM_whp`, `recursiveColorRandM_whp`, `mainColorRandM_whp` |

## Formalization Notes

1. **Domain bounds on `c` in Lemma 12 (`lem:partition`, `main.tex:695-698`, `arXiv:2401.13839`)**:
   The statement of Lemma 12 quantifies over every integer `c ≥ k` (where `k` is the degeneracy of
   `G`) without explicitly stating `1 ≤ c ≤ Δ(G)`. When `c > Δ(G)`, no $(\Delta, c)$-partition
   exists because condition `(P2)` requires the final part $G[E_s]$ to have maximum degree at least
   `c`, whereas $\Delta(G[E_s]) \le \Delta(G) < c$. This boundary case is witnessed by
   `Papers.arxiv_2401_13839.not_exists_deltaCPartition_K2_two` on $K_2$ ($k = 1$, $\Delta = 1$,
   $c = 2$). The formalization adds the sharp hypotheses `1 ≤ c` and `c ≤ G.maxDegree` in
   `deltaCPartitionM_spec`, which are automatically satisfied in Theorem 1 when
   $c = \lceil 2 \cdot \mathrm{mad}(G) \rceil$ on any graph with at least one edge and
   $\Delta(G) \ge 2 \cdot \mathrm{mad}(G)$.

2. **Color-set notation in Lemma 10 (`lem:expected-length`, `main.tex:611`, `arXiv:2401.13839`)**:
   Line 611 of `main.tex` states "let $c_0$ be a random color of $\pi(x)$" rather than
   $\bar{\pi}(x)$ (the free colors at $x$), whereas the proof of Lemma 13 (`main.tex:748`)
   explicitly samples uniformly from the list of free colors at $x$, matching Lemma 10 of
   Sinnamon. Sampling from $\pi(x)$ is not well-defined when $\pi(x) = \emptyset$, as witnessed by
   `Papers.arxiv_2401_13839.sinnamon_usedColor_typo_counterexample` on $K_2$ with the empty
   partial coloring. Both `sinnamon_expected_altPath_length` and
   `sinnamon_expected_altPath_length_probComp` formalize the intended sampling over
   `π.freeColors (ep e)`.
