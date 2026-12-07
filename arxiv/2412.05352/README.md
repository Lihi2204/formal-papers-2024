# Formalization of *Vertex-Distinguishing and Sum-Distinguishing Edge Coloring of Regular Graphs* (`arXiv:2412.05352v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuping Gao, Songling Shan, and Guanghui Wang, *"Vertex-distinguishing and sum-distinguishing edge coloring of regular graphs"*, `arXiv:2412.05352v2` (*Journal of Graph Theory*, 2026).

## Source & Attribution

- **Title**: *Vertex‐Distinguishing and Sum‐Distinguishing Edge Coloring of Regular Graphs*
- **Author(s)**: Yuping Gao, Songling Shan, Guanghui Wang
- **Copyright**: Copyright © 2026 Yuping Gao, Songling Shan, Guanghui Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.05352 (`arXiv:2412.05352v2`); DOI: https://doi.org/10.1002/jgt.70049; *Journal of Graph Theory*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, claims, theorems, and proofs in `arXiv:2412.05352v2` are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom assumptions:

- **Main Theorem (Theorem 1.2)**:
  - **(i) Vertex-distinguishing chromatic index**: For every $0 < \varepsilon < 1$, there exists $n_0 \in \mathbb{N}$ such that every $d$-regular simple graph $G$ on an even number $n \ge n_0$ of vertices with $d \ge \frac{(1 + \varepsilon)n}{2}$ satisfies $\chi'_{\mathrm{vd}}(G) = d + 2$ (`exists_threshold_vdChromaticIndex_eq_add_two` and `vdChromaticIndex_eq_add_two_of_dense_regular`), confirming the Burris–Schelp conjecture (`burrisSchelpConjectureFor_of_dense_regular`) for this class of graphs.
  - **(ii) Sum-distinguishing chromatic index**: There exists $n_0 \in \mathbb{N}$ such that every $d$-regular simple graph $G$ on an even number $n \ge n_0$ of vertices with $d \ge \frac{2n}{3}$ satisfies $\chi'_{\mathrm{sd}}(G) = d + 2$ (`exists_threshold_sdChromaticIndex_eq_add_two` and `sdChromaticIndex_eq_add_two_of_two_thirds_regular`).
  - **Combined statement**: `vdChromaticIndex_and_sdChromaticIndex_regular` in `Papers/arxiv-2412.05352/MainTheorem.lean`, accompanied by the non-complete $(2m - 2)$-regular cocktail party graph witness `cocktailPartyGraph_vd_and_sd`.
- **Open Conjecture & Algorithmic Remark Scope**:
  - Conjecture 1.1 (Burris and Schelp, 1997) is formalized as a `Prop` predicate (`SimpleGraph.BurrisSchelpConjecture` and `SimpleGraph.BurrisSchelpConjectureFor`) and proved unconditionally on complete graphs and on the dense even-order regular graphs of Theorem 1.2(i).
  - In Lemma 5 (cited from Shan, 2022), all structural vertex-bipartition properties (i)–(iii) are proved unconditionally via the eighth-moment Rademacher/Khintchine method in `Partition.lean`; the concluding imperative RAM running-time remark $O(2n^3 \log_2(2n^3))$ lies outside the declarative graph-theoretic model.
- **Boundary Note**: See [Formalization Notes](#formalization-notes) for the $m = 0$ parity boundary of Lemma 2 on $P_3$ (`partialEC_unamended_false_at_zero`) and its sharp $\max(4m, 2)$ formulation for all $m \ge 0$ (which specializes to $\le 4m + 1$ for all $m \ge 1$, including $m = 4$ in Section 3).

## Module Map

### Reusable `PaperLib` Edge-Coloring Modules

- `PaperLib/Combinatorics/EdgeColoring/Distinguishing.lean`: Canonical definitions and API for `[1, k]` proper edge colorings (`SimpleGraph.IsEdgeKColoring`), incident color sets and vertex weights, vertex-distinguishing and sum-distinguishing edge colorings (`SimpleGraph.IsVDEdgeKColoring`, `SimpleGraph.IsSDEdgeKColoring`), chromatic indices $\chi'_{\mathrm{vd}}(G)$ and $\chi'_{\mathrm{sd}}(G)$ (`SimpleGraph.vdChromaticIndex`, `SimpleGraph.sdChromaticIndex`), and distinguishing admissibility (`SimpleGraph.IsDistinguishingAdmissible`).
- `PaperLib/Combinatorics/EdgeColoring/BurrisSchelp.lean`: The Burris–Schelp combinatorial lower bound $\pi(G)$ (`SimpleGraph.burrisSchelpBound`) built on `SimpleGraph.degreeMultiplicity`, unconditional lower bounds $\pi(G) \le \chi'_{\mathrm{vd}}(G)$ and $d + 2 \le \pi(G) \le \chi'_{\mathrm{vd}}(G) \le \chi'_{\mathrm{sd}}(G)$ for $d$-regular non-complete graphs, and `SimpleGraph.BurrisSchelpConjectureFor` / `SimpleGraph.BurrisSchelpConjecture`.
- `PaperLib/Combinatorics/EdgeColoring/CompleteDistinguishing.lean`: Mahéo–Saclé theorem (Theorem 1.3, `SimpleGraph.vdChromaticIndex_top` and `SimpleGraph.sdChromaticIndex_top`) evaluating $\chi'_{\mathrm{vd}}(K_n) = \chi'_{\mathrm{sd}}(K_n)$ for all $n \ge 3$, unconditional confirmation of `SimpleGraph.burrisSchelpConjectureFor_top`, and concrete evaluations on $K_2$, $K_3$, $K_4$, and $C_4$.

### Paper Modules (`namespace Papers.arxiv_2412_05352`)

- `Papers/arxiv-2412.05352/Partition.lean`: Eighth-moment Rademacher/Khintchine proof of Shan's balanced bipartition lemma (Lemma 5) for bounded weight kernels, simple graphs (`exists_equitable_bipartition`), and bounded-multiplicity multigraphs (`exists_multigraph_equitable_bipartition`).
- `Papers/arxiv-2412.05352/BipartiteParity.lean`: Bipartite perfect-matching criteria (Lemma 1), missing-color vertex counts and parity (Lemma 4), König's theorem (Theorem 2.2), and McDiarmid's equitable edge-$k$-coloring theorem with matched color-class cardinalities (Theorem 2.3).
- `Papers/arxiv-2412.05352/KempeBalance.lean`: Kempe-chain missing-color balancing preserving bounded precolorings (Lemma 2) for multigraphs and simple graphs, plus the $m = 0$ counterexample on $P_3$ (`partialEC_unamended_false_at_zero`).
- `Papers/arxiv-2412.05352/MultifanShift.lean`: Precoloring-preserving multifans, linear-sequence shifting, Claim 2.4 (`claim1_not_both_free`), and Claim 2.5 (`claim2_card_filter_free_le`).
- `Papers/arxiv-2412.05352/MultifanExtension.lean`: Multifan double-counting proof of the precoloring extension theorem (Lemma 3) for multigraphs simple outside $E_Q$ and for simple graphs $Q \subseteq G$.
- `Papers/arxiv-2412.05352/InitialStepVD.lean`: Explicit $(9, 12, 4, 3, 1)$ affine-plane BIBD construction on $AG(2, 3)$, vertex-distinguishing precoloring of the $2$-regular cycle union $Q$, $(d + 2)$-regular augmented multigraph $G^* = G \oplus Q$, and Step 6(i) complementation (`exists_vd_augmented_setup`).
- `Papers/arxiv-2412.05352/SpanningSubgraphSD.lean`: Hajnal–Szemerédi equitable vertex coloring interface (Theorem 2.1) and Claim 3.1 constructing the spanning star / subdivided-star forest $Q \subseteq G$ (`exists_sd_spanning_subgraph`).
- `Papers/arxiv-2412.05352/RecoloringSD.lean`: Initial precoloring $\varphi_0$ (Figure 1) and Step 6(ii) recoloring $\varphi_0' \to \psi$ establishing pairwise distinct vertex color-sums across all $(q \bmod 2, r \in \{0, 1, 2\})$ regimes (`exists_sd_precoloring_setup`).
- `Papers/arxiv-2412.05352/EngineStep12.lean`: Asymptotic sixth-root threshold arithmetic (`engineThreshold`), Step 1 balanced multigraph bipartition (`exists_step1_equitable_bipartition`), and Step 2 multifan extension and Kempe balancing (`exists_step2_balanced_extension`).
- `Papers/arxiv-2412.05352/EngineStep3.lean`: Step 3 alternating-path completion (Figure 2(a)–(b), 5-edge and 7-edge $E_Q$-avoiding switches for MCC-pairs) turning all $k$ Step-2 colors into perfect matchings while maintaining `(C1)`–`(C3)` (`exists_step3_perfect_matchings`).
- `Papers/arxiv-2412.05352/EngineStep45.lean`: Step 4 Vizing–McDiarmid equitable coloring of $R_A, R_B$ and Hall extension of $\ell = \lceil m^{5/6} \rceil + 1$ new colors into perfect matchings (`exists_step4_extend_new_colors`), followed by Step 5 König completion on the remaining bipartite subgraph (`exists_step4_and_step5_completion`).
- `Papers/arxiv-2412.05352/MainTheorem.lean`: Assembly of Theorem 1.2(i) and (ii), complete-graph and bipartite benchmarks, Burris–Schelp confirmation on dense even-order regular graphs, and the non-complete cocktail-party witness (`cocktailPartyGraph_vd_and_sd`).
- `Papers/arxiv-2412.05352.lean`: Top-level umbrella module exporting the complete formalization.

## Formalization Notes

Paper: Yuping Gao, Songling Shan, and Guanghui Wang, *"Vertex-distinguishing and sum-distinguishing edge coloring of regular graphs"*, `arXiv:2412.05352v2` (*Journal of Graph Theory*, 2026, DOI: `10.1002/jgt.70049`).

### 1. Boundary Case `m = 0` in Lemma 2

- **Compiled source location**: `arxiv.tex`, Section 2, Lemma 2 (lines 264–270).
- **Source statement**: For any graph $G$, edge-$k$-coloring $\varphi_0$ of $G$, integer $m \ge 0$, and edge subset $E_0 \subseteq E(G)$ in which each color in $[1, k]$ is used on at most $m$ edges of $E_0$, $G$ admits an edge-$k$-coloring $\varphi$ agreeing with $\varphi_0$ on $E_0$ such that
  $$\bigl||\overline{\varphi}^{-1}(i)| - |\overline{\varphi}^{-1}(j)|\bigr| \le 4m + 1$$
  for all $i, j \in [1, k]$.
- **Boundary discrepancy at $m = 0$**: By Lemma 4 (`arxiv.tex:381–382`), $|\overline{\varphi}^{-1}(i)| \equiv |V(G)| \pmod{2}$ for every color $i \in [1, k]$, so any two unequal missing-color counts differ by an even integer $\ge 2$. When $m = 0$ and $E_0 = \emptyset$, $4m + 1 = 1$, which cannot be achieved whenever $|E(G)|$ is not a multiple of $k$. Concretely, on $G = P_3$ (`Fin 3`, two incident edges) with $k = 3$ and $E_0 = \emptyset$, any proper edge-$3$-coloring $\varphi$ assigns two distinct colors $a, b \in \{1, 2, 3\}$ to the two edges and leaves the third color $c$ unused; then $|\overline{\varphi}^{-1}(c)| = 3$ while $|\overline{\varphi}^{-1}(a)| = 1$, giving $\bigl||\overline{\varphi}^{-1}(c)| - |\overline{\varphi}^{-1}(a)|\bigr| = 2 > 1 = 4 \cdot 0 + 1$.
  (In the proof on lines 284–285, when $m = 0$ and $|\overline{\varphi}^{-1}(\alpha)| - |\overline{\varphi}^{-1}(\beta)| = 2$, the pigeonhole step requires $|\overline{\varphi}^{-1}(\alpha)| > |\overline{\varphi}^{-1}(\beta)| + 4m$ strictly—i.e., difference $\ge 3$, hence $\ge 4$ by parity—to guarantee an $(\alpha, \beta)$-path with both endpoints in $\overline{\varphi}^{-1}(\alpha)$.)
- **Verified counterexample**: `Papers.arxiv_2412_05352.partialEC_unamended_false_at_zero` in `Papers/arxiv-2412.05352/KempeBalance.lean`.
- **Sharp formulation**: Replacing $4m + 1$ by $\max(4m, 2)$ holds unconditionally for all $m \ge 0$ (`exists_kempeMissingBalanced_edgeColoring` and `exists_kempeMissingBalanced_edgeKColoring`), and for every $m \ge 1$ one has $\max(4m, 2) = 4m \le 4m + 1$, recovering the exact stated bound $4m + 1$ (`exists_kempeMissingBalanced_edgeColoring_of_pos` and `exists_kempeMissingBalanced_edgeKColoring_of_pos`). Section 3, Step 2 invokes Lemma 2 exclusively at $m = 4 \ge 1$ (`4m = 16 \le 17`), so all downstream arguments and Theorem 1.2 are completely unaffected.
