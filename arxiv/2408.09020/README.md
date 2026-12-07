# Formalization of `arXiv:2408.09020`: On the Edge-Connectivity of the Square of a Graph

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Camino Balbuena and Peter Dankelmann, *"On the Edge-Connectivity of the Square of a Graph"* (`arXiv:2408.09020`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record compiled-source statement discrepancies identified during the formalization of Camino Balbuena and Peter Dankelmann, *"On the Edge-Connectivity of the Square of a Graph"* (`arXiv:2408.09020`, `main.tex`).

### 1. Hamidoune's Interior-Vertex Lemma (Lemma 1, `main.tex` lines 212–217)

- **Source statement (`arXiv:2408.09020`, `main.tex` L212–217)**:
  > Let $G$ be a connected graph. If $S \subseteq E(G)$ is an edge-cut with $|S| < \delta(G)$, then every component of $G - S$ has an interior vertex.

- **Note**: As stated for an arbitrary edge-cut $S \subseteq E(G)$ (without requiring $S$ to be *minimal* or *minimum*, or requiring that no edge in $S$ has both endpoints in the same component of $G - S$), the conclusion can fail: extra edges in $S$ lying within a single component of $G - S$ can cover all vertices of that component even while $|S| < \delta(G)$.

- **Compiled counterexample**: `Papers.arxiv_2408_09020.la_hamidoune_counterexample` (wrapping `SimpleGraph.exists_isEdgeCut_no_interior_vertex_fin10` in `PaperLib/Combinatorics/EdgeConnectivity/MaximalEdgeConnectivity.lean`) constructs the connected $10$-vertex graph consisting of two disjoint $K_5$'s (on $\{0,1,2,3,4\}$ and $\{5,6,7,8,9\}$) joined by the single bridge $\{4, 5\}$, which has $\delta(G) = 4$, together with the non-minimal edge-cut
  $$S = \{\{0, 1\}, \{2, 3\}, \{4, 5\}\}$$
  of cardinality $|S| = 3 < 4 = \delta(G)$, for which the component $\{0, 1, 2, 3, 4\}$ of $G - S$ contains zero interior vertices.

- **Formalization**: Requiring $S$ to be a minimal edge-cut (`G.IsMinimalEdgeCut`, or equivalently ensuring no edge in $S$ has both endpoints inside the component) yields a true statement, formalized in `SimpleGraph.Connected.exists_interior_vertex_of_isMinimalEdgeCut_lt_minDegree` (and `Papers.arxiv_2408_09020.la_hamidoune_repaired`). Every application of Lemma 1 in `arXiv:2408.09020` applies it to a minimum (hence minimal) edge-cut $S$ of $G^2$, so all downstream proofs go through unchanged under the repaired minimal-cut form.

## Source & Attribution

- **Title**: *On the Edge-Connectivity of the Square of a Graph*
- **Author(s)**: Camino Balbuena, Peter Dankelmann
- **Copyright**: Copyright © 2024 Camino Balbuena, Peter Dankelmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.09020 (`arXiv:2408.09020v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations compile with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Every numbered theorem, lemma, corollary, claim, and sharpness construction in `main.tex` is formalized:

- **Section 1 (Theorem 1)**: Chartrand's theorem (`δ(G) ≥ (n - 1) / 2` implies maximal edge-connectivity), formalized generally in `PaperLib.Combinatorics.EdgeConnectivity.MaximalEdgeConnectivity` and exposed in `Defs.lean`.
- **Section 3 (Lemma 1, Theorem 2, family `G_n`)**:
  - Repaired minimal-cut version of Hamidoune's interior-vertex lemma (`la_hamidoune_repaired`) along with a compiling `Fin 10` counterexample showing raw non-minimal cuts fail (`la_hamidoune_counterexample`, detailed in `## Formalization Notes`).
  - Claims 1–3 (`minDegree_cut_claim1`, `minDegree_cut_claim2`, `minDegree_cut_claim3`) and the main minimum-degree theorem (`δ(G) ≥ ⌊(n + 2) / 4⌋` implies `G²` is maximally edge-connected: `theo_minDegree_square_maxEdgeConnected`).
  - Sharpness family `G_n` (`sharpMinDegreeGraph n` for all `n ≥ 10`), proving order `n`, connectedness, `δ(G_n) = ⌊(n + 2) / 4⌋ - 1`, `δ(G_n²) = ⌊n / 2⌋ - 1`, and `λ(G_n²) = δ(G_n²) - 1`.
- **Section 4 (Theorem 3, Corollary 1, Corollary 2, sharpness families)**:
  - `theo_kappa_delta` (Theorem 3): either `G²` is maximally edge-connected or `λ(G²) ≥ κ(G)(δ(G) + 1)`. Formalized for all finite connected graphs without needing the paper's redundant `2 ≤ δ(G)` hypothesis (which the paper's own Corollary 2 already omits when invoking Theorem 3).
  - `coro_bound_in_terms_of_kappa` (Corollary 1): for `κ`-vertex-connected graphs (`κ ≥ 2`), either `G²` is maximally edge-connected or `λ(G²) ≥ κ(κ + 1)`.
  - Even-`κ` and odd-`κ` 6-block constructions `evenKappaSharpGraph` and `oddKappaSharpGraph` (Figures 1 and 2), proving `κ`-vertex-connectivity, non-maximal edge-connectivity of the square, exact sharpness `λ(G(κ)²) = κ(κ + 1)` for even `κ ≥ 2`, and `λ(G(κ)²) = κ(κ + 1) + 1` for odd `κ ≥ 3`.
  - Corollary 2 (`coro_not_complete_square_edgeConnectivity_ge`) and its sharpness family `coroSharpGraph` (`K_1 + K_δ + K_1 + K_δ` for `δ ≥ 1`, `coro_not_complete_sharp`).
- **Section 5 (Theorem 4, family `G_λ`)**:
  - `theo_lambda`: for any finite `λ`-edge-connected graph `G`, either `G²` is maximally edge-connected or `λ(G²) ≥ (1 / 2) λ^{3/2} - (1 / 2) λ`.
  - Square-`λ` sharpness family `sharpLambdaGraph` (`G_λ` for `λ = k² ≥ 4`), proving `λ`-edge-connectivity, `δ(G_λ²) = k⁴ + k² - 1`, `λ(G_λ²) = 2k³ - k²`, non-maximal edge-connectivity of `G_λ²`, and optimality of the exponent `3 / 2` (`sharpLambdaGraph_exponent_sharp`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib.Combinatorics.EdgeConnectivity.MaximalEdgeConnectivity` | General definitions of `IsMaximallyEdgeConnected`, `IsEdgeCut`, `IsMinimalEdgeCut`, `IsMinEdgeCut`, two-component cut decomposition, Chartrand's theorem, minimal-cut Hamidoune lemma, and `Fin 6` / `Fin 10` witnesses |
| `Papers.arxiv_2408_09020.Defs` | `theo_chartrand*`, `la_hamidoune_repaired`, `la_hamidoune_counterexample`, `G²` adjacency/clique helpers, `boundaryIncident`, `inc`, and `exists_square_minCut_decomp` |
| `Papers.arxiv_2408_09020.CliqueSeq` | Sequential sums `sequentialSum` / `cliqueSeq`, exact degrees in `G` and `G²`, edge-connectivity lower bounds, and `twoCliqueCut_edgeConnectivity_eq` |
| `Papers.arxiv_2408_09020.MinDegreeBound` | Section 3 floor equivalences, Claims 1–3, `theo_minDegree_square_maxEdgeConnected`, and sharpness family `G_n` (`n ≥ 10`) |
| `Papers.arxiv_2408_09020.KappaBound` | Section 4 lower bounds `theo_kappa_delta`, `coro_bound_in_terms_of_kappa`, and `coro_not_complete_square_edgeConnectivity_ge` |
| `Papers.arxiv_2408_09020.KappaSharpness` | Section 4 sharpness families `evenKappaSharpGraph`, `oddKappaSharpGraph`, and `coroSharpGraph` (`K_1 + K_δ + K_1 + K_δ`) |
| `Papers.arxiv_2408_09020.LambdaBound` | Section 5 `theo_lambda`, sharpness family `sharpLambdaGraph` (`λ = k² ≥ 4`), and `sharpLambdaGraph_exponent_sharp` |
| `Papers.arxiv_2408_09020` | Root module re-exporting the formalization |
