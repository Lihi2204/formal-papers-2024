# On the Spread of Graph-Related Matrices (`arXiv:2412.14789`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (proved under standard Lean axioms) of:

> Lele Liu, Yi-Zheng Fan, Yi Wang, and Wenyan Wang, *On the Spread of Graph-Related Matrices*, `arXiv:2412.14789` (`arXiv math.CO (2025)`).

## Formalization Notes

The notes below record statement discrepancies observed during the Lean 4 formalization of:

> Lele Liu, Yi-Zheng Fan, Yi Wang, and Wenyan Wang, *On the Spread of Graph-Related Matrices*, `arXiv:2412.14789` (`arXiv math.CO (2025)`).

---

### 1. Minimum-Degree Strict Upper Bound on $\lambda_n^{(\alpha)}(G)$ (Proposition 2.2, Item (2))

- **Source location**: `On_the_spread_of_graph-related_matrices.tex`, line 267 (Proposition 2.2, item `(2)`, citing Nikiforov 2017, in `arXiv:2412.14789`).
- **Source statement**: For a graph $G$ of order $n$ and $0 \le \alpha < 1$, item `(2)` states the strict inequality
  \[
    \lambda_n^{(\alpha)}(G) < \alpha \cdot \delta(G),
  \]
  where $\delta(G)$ is the minimum vertex degree of $G$.
- **Note**: In Section 2.3, $G$ is an arbitrary graph of order $n$ without a positive-minimum-degree hypothesis. When $\delta(G) = 0$ — which occurs whenever $G$ has an isolated vertex (including the connected $1$-vertex graph $K_1$ and any disconnected graph with an isolated vertex) — the right-hand side equals $\alpha \cdot 0 = 0$, whereas $\lambda_n^{(\alpha)}(G) = 0$ on edgeless graphs and on any graph with $\alpha \ge 1/2$ and an isolated vertex (since $A_\alpha(G)$ is positive semidefinite for $\alpha \ge 1/2$ by item `(1)`). Consequently, equality $\lambda_n^{(\alpha)}(G) = 0 = \alpha \cdot \delta(G)$ holds rather than strict inequality. (In Nikiforov, *Appl. Anal. Discrete Math.* 11 (2017), Proposition 11, the strict inequality is stated under the hypothesis $\delta(G) \ge 1$, i.e. no isolated vertices.)
- **Verified Lean counterexamples**:
  - `Papers.arxiv_2412_14789.minAlphaEig_eq_mul_minDegree_bot_fin_two` (`Papers/arxiv_2412_14789/Preliminaries.lean`): on the $2$-vertex edgeless graph `⊥ : SimpleGraph (Fin 2)`, for every $\alpha \in \mathbb{R}$, `minAlphaEig (⊥ : SimpleGraph (Fin 2)) α = α * ((⊥ : SimpleGraph (Fin 2)).minDegree : ℝ)` (both sides equal `0`).
  - `Papers.arxiv_2412_14789.minAlphaEig_eq_mul_minDegree_top_fin_one` (`Papers/arxiv_2412_14789/Preliminaries.lean`): on the connected $1$-vertex graph `⊤ : SimpleGraph (Fin 1)`, for every $\alpha \in \mathbb{R}$, `minAlphaEig (⊤ : SimpleGraph (Fin 1)) α = α * ((⊤ : SimpleGraph (Fin 1)).minDegree : ℝ)` (both sides equal `0`).
- **Amended formalization and impact on main results**:
  In `Papers/arxiv_2412_14789/Preliminaries.lean`, we formalize:
  1. the unconditional non-strict inequality `Papers.arxiv_2412_14789.minAlphaEig_le_mul_minDegree` ($\lambda_n^{(\alpha)}(G) \le \alpha \cdot \delta(G)$ for every nonempty finite simple graph $G$ and every $\alpha \in \mathbb{R}$),
  2. the sharp strict inequality `Papers.arxiv_2412_14789.minAlphaEig_lt_mul_minDegree` under `0 < G.minDegree` and `α < 1`, and
  3. the connected-graph specialization `Papers.arxiv_2412_14789.Connected.minAlphaEig_lt_mul_minDegree` for connected graphs with `2 ≤ Fintype.card V` and `α < 1`.

  In Section 3.1 (Lemma 3.1, line 312), item `(2)` is applied only to the kite graph $Ki_{n, n - 1}$ for $n \ge 2$, which satisfies $\delta(Ki_{n, n - 1}) = 1 > 0$. Thus Lemma 3.1, Theorem 1.1, and Corollaries 1.1–1.2 hold as stated without modification.

## Source & Attribution

- **Title**: *On the Spread of Graph-Related Matrices*
- **Author(s)**: Lele Liu, Yi-Zheng Fan, Yi Wang, Wenyan Wang
- **Copyright**: Copyright © 2025 Lele Liu, Yi-Zheng Fan, Yi Wang, Wenyan Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.14789 (`arXiv:2412.14789v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Complete compiled coverage**: All formalizable definitions, propositions, lemmas, theorems, and corollaries of the source paper (`On_the_spread_of_graph-related_matrices.tex`, `arXiv:2412.14789`) are formalized and proved cleanly in Lean 4 using only the three standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and no extra axioms or unproved assumptions.
- **Open conjecture predicate**: The general finite-order Lin–Miao–Guo Conjecture (Conjecture 1.1, for all orders $n \ge 5$) is defined as a canonical `Prop` predicate `SimpleGraph.LinMiaoGuoSpreadConjecture` in `PaperLib.Combinatorics.SpectralGraph.ConvexAdjSpread`, together with a concrete $n = 4$ counterexample (`SimpleGraph.not_linMiaoGuoSpreadAt_completeGraphMinusEdge_four_half`) demonstrating sharpness of the threshold $n \ge 5$. Its asymptotic confirmation for sufficiently large $n$ is proved unconditionally in `Papers.arxiv_2412_14789.exists_threshold_linMiaoGuoSpreadAt`.
- **Statement discrepancy noted**: Proposition 2.2(2) (Section 2.3, line 267) requires $\delta(G) \ge 1$ for strict inequality $\lambda_n^{(\alpha)}(G) < \alpha \cdot \delta(G)$; see `## Formalization Notes` for verified counterexamples when $\delta(G) = 0$ and the amended statements.

## Module Architecture & Source Correspondence

The umbrella module [Papers/arxiv_2412_14789.lean](Papers/arxiv_2412_14789/) (`Papers.arxiv_2412_14789`) re-exports four paper modules built atop reusable spectral graph infrastructure in `PaperLib.Combinatorics.SpectralGraph.ConvexAdjSpread`.

| Module | Source Sections & Results | Key Declarations (`Papers.arxiv_2412_14789`) |
|:--- |:--- |:--- |
| [Preliminaries.lean](Papers/arxiv_2412_14789/Preliminaries.lean) | Sec. 1 (lines 150–156); Sec. 2 (Eqs. (2.1)–(2.4), Propositions 2.1–2.2, Lemma 2.1); Sec. 3.1 (Lemmas 3.1–3.3) | `maxAlphaEig`, `minAlphaEig`, `alphaBetaGammaObj`, `IsConnectedMaximizer`, `exists_isConnectedMaximizer`, `convexAdjMatrix_eigenvector_eq`, `dotProduct_convexAdjMatrix_mulVec_eq_sum_edgeFinset`, `dotProduct_convexAdjMatrix_mulVec_eq_deg_add_sum_sq`, `maxAlphaEig_eq_sSup_unitSphere`, `minAlphaEig_eq_sInf_unitSphere`, `minAlphaEig_lt_mul_minDegree`, `maxAlphaEig_le_huangLinXue`, `alphaBetaGammaObj_gt_card_sub_two_sub`, `maxAlphaEig_gt_and_minAlphaEig_bounds`, `two_mul_card_edgeFinset_gt`, `pairSwitchVal`, `adj_of_pairSwitchVal_pos`, `not_adj_of_pairSwitchVal_lt` |
| [VertexSets.lean](Papers/arxiv_2412_14789/VertexSets.lean) | Sec. 3.2 (lines 388–548: sets $S, T, L, B, C$; Lemmas 3.4–3.9) | `smallZFinset`, `largeZFinset`, `posLargeZFinset`, `negLargeZFinset`, `smallXFinset`, `card_largeZFinset_le_mul_sqrt`, `forall_pos_exists_card_largeZFinset_lt`, `exists_vertex_degree_lt`, `eigenvector_max_entry_lt`, `card_smallXFinset_le_div`, `eigenvector_max_bounds_of_degree_ge`, `abs_eigenvector_min_lt_of_degree_ge` |
| [UniqueSmallDegree.lean](Papers/arxiv_2412_14789/UniqueSmallDegree.lean) | Sec. 3.2 (lines 550–646: Lemma 3.10) | `smallDegFinset`, `card_smallDegFinset_lt_div`, `maxAlphaEig_le_card_sub_card_smallDegFinset`, `minAlphaEig_gt_of_card_smallDegFinset_eq_two`, `smallDegConst`, `card_smallDegFinset_eq_one_of_le_smallDegConst`, `exists_unique_small_degree_vertex`, `exists_unique_vertex_degree_o_n` |
| [MainTheorem.lean](Papers/arxiv_2412_14789/MainTheorem.lean) | Sec. 3.3 (lines 648–667); Sec. 1 (Theorem 1.1, Conjecture 1.1, Corollaries 1.1–1.2, lines 166–201) | `exists_threshold_nonempty_iso_kiteGraph_of_isConnectedMaximizer`, `exists_threshold_alphaBetaGammaObj_max_iff_iso_kiteGraph`, `exists_threshold_isConnectedMaximizer_iff_iso_kiteGraph`, `exists_threshold_fin_alphaBetaGammaObj_max_iff_iso_kiteGraph`, `exists_threshold_linMiaoGuoSpreadAt`, `exists_threshold_signlessLapSpread_max_iff_iso_kiteGraph`, `exists_threshold_signlessLapSpectralRadius_sub_min_max_iff_iso_kiteGraph`, `exists_threshold_adjSpectralRadius_sub_signlessLapMin_max_iff_iso_kiteGraph`, `joint_intended_domain_witness_alphaBetaGamma`, `joint_intended_domain_witness_adjSpectralRadius_sub_signlessLapMin` |
