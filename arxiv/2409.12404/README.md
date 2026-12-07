# Formalization of `arXiv:2409.12404`

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Houshan Fu, *Polynomials counting group colorings in graphs* (`arXiv:2409.12404`, DOI `10.1016/j.ejc.2026.104348`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

All definitions, intermediate lemmas, propositions, theorems, corollaries, examples, and proof arguments from `Manuscript.tex` (with a repaired formulation and formal counterexample for the second displayed equation of Corollary 3.6 documented in `## Formalization Notes`, and Conjecture 5.3 stated faithfully as explicit `Prop` definitions accompanied by the proof that log-concavity implies unimodality as well as unconditional tree and cycle cases) are formalized inside `namespace Papers.arxiv_2409_12404` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The note below records a mathematical discrepancy identified during the formalization of Houshan Fu, *Polynomials counting group colorings in graphs* (`arXiv:2409.12404`, DOI `10.1016/j.ejc.2026.104348`) against `Manuscript.tex`.

### Corollary 3.6 (Dual-order-compatible expression for $P(G, \alpha; k)$)

- **Printed claim**: For an admissible assigning $\alpha$ of a multigraph $G$ and a linear ordering $\prec$ on $E(G)$, the second displayed equation of Corollary 3.6 (`Manuscript.tex`, lines 699–701, derived at line 714) states:
  $$P(G, \alpha; k) = \sum_{X \in \mathcal{E}(G, \prec)} \delta(G, \alpha; X) (-1)^{|X|} (k - 1)^{c(G|X)}.$$
- **Analysis**: Substituting $r(G) - r(X) = (|V(G)| - c(G)) - (|V(G)| - c(G|X)) = c(G|X) - c(G)$ into the first formula of Corollary 3.6 (`Manuscript.tex`, line 696),
  $$\tau(G, \alpha; k) = \sum_{X \in \mathcal{E}(G, \prec)} \delta(G, \alpha; X) (-1)^{|X|} (k - 1)^{r(G) - r(X)},$$
  and multiplying by $k^{c(G)}$ via $P(G, \alpha; k) = k^{c(G)} \tau(G, \alpha; k)$ requires retaining both the prefactor $k^{c(G)}$ and the $-c(G)$ shift in the exponent of $(k - 1)$.
- **Formal counterexample**: Proved in `Papers.arxiv_2409_12404.exists_counterexample_otherExpression_cycleAssigningPoly` (`Papers/arxiv_2409_12404/TensionsAndChains.lean`) under standard Lean axioms. For the single-bridge graph $G = K_2$ (`Graph.banana false true {()}`) with the admissible zero assigning $\alpha = 0$, we have $c(G) = 1$ and $\mathcal{E}(G, \prec) = \{\emptyset\}$ with $c(G|\emptyset) = 2$. Thus $P(G, 0; X) = X(X - 1)$, whereas the unshifted formula evaluates to $(X - 1)^2$ (disagreeing at $X = 0$: $0 \neq 1$).
- **Formalized repair**: Proved in `Papers.arxiv_2409_12404.cycleAssigningPoly_eq_sum_dualOrderCompatible` (`Papers/arxiv_2409_12404/TensionsAndChains.lean`):
  $$P(G, \alpha; k) = k^{c(G)} \sum_{X \in \mathcal{E}(G, \prec)} \delta(G, \alpha; X) (-1)^{|X|} (k - 1)^{c(G|X) - c(G)}.$$
  The companion formula for $\tau(G, \alpha; k)$ (`Manuscript.tex`, line 696) holds verbatim and is proved in `Papers.arxiv_2409_12404.tensionAssigningPoly_eq_sum_dualOrderCompatible`.

## Source & Attribution

- **Title**: *Polynomials counting group colorings in graphs*
- **Author(s)**: Houshan Fu
- **Copyright**: Copyright © 2026 Houshan Fu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.12404 (`arXiv:2409.12404v5`); DOI: https://doi.org/10.1016/j.ejc.2026.104348; European Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Reusable `PaperLib` Theory (`PaperLib/Combinatorics/Matroid/`)

| Module | Contents |
|:--- |:--- |
| `PaperLib.Combinatorics.Matroid.RegularChainGroup` | Integer/row-span/orthogonal chain groups, TU basis reduction, Tutte primitive-chain circuit theorem, Arrowsmith–Jaeger orthogonality criterion, minor permanence |
| `PaperLib.Combinatorics.Matroid.AssigningPolynomial` | Matroid circuit assignings, homogeneous and proper assignings, Kochol's $\alpha$-assigning polynomial $p(M, \alpha; X)$, Kochol (2024) Theorems 1 & 3 |
| `PaperLib.Combinatorics.Matroid.AssigningPolynomialOrder` | Order-compatible and dual-order-compatible subsets, Kochol (2024) Theorem 2 linear-ordering formula, non-vacuity and sharpness witnesses |

### Paper Modules (`Papers/arxiv_2409_12404/`)

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2409_12404` | Root umbrella re-exporting all seven paper modules |
| `Papers.arxiv_2409_12404.Defs` | Cycle subgraphs, graphic circuit equivalence, assignings, $P(G, \alpha; k)$, $\tau(G, \alpha; k)$, $(A, f)$-colorings, incidence entries, cycle chains, admissibility (Sections 1–2) |
| `Papers.arxiv_2409_12404.CountingFormula` | Walk potentials, coboundary characterization, Möbius inversion, Theorems 2.1–2.2, Corollary 2.3, Lemma 2.4 |
| `Papers.arxiv_2409_12404.DeletionContraction` | Admissibility under deletion/contraction and deletion–contraction formulas (Theorem 2.5) |
| `Papers.arxiv_2409_12404.DecompositionAndExamples` | Connected-component decomposition (Theorem 2.6) and empty-graph, forest, tree, and cycle examples (Example 2.7) |
| `Papers.arxiv_2409_12404.TensionsAndChains` | Coboundaries, $(A, f)$-tensions, graphic chain groups, Kochol Theorems 1 & 2 bridges (Theorems 3.1 & 3.5), Corollary 3.2, Lemmas 3.3–3.4, Corollary 3.6 with counterexample & repair |
| `Papers.arxiv_2409_12404.BrokenCycleTheorem` | Broken $\alpha$-compatible cycles (Definition 4.1), Generalized Broken Cycle Theorem (Theorem 4.2), oriented theta-graph and edge-addition lemma (Lemma 4.3 & Figure 1), evaluation at $-1$ (Corollary 4.4), Whitney's theorem (Theorem 4.5) |
| `Papers.arxiv_2409_12404.CoefficientComparison` | Coefficient monotonicity (Theorem 5.1), positivity and sign alternation (Corollary 5.2), log-concavity/unimodality conjecture and special cases (Conjecture 5.3), group colorability (Corollary 5.4) |

## Source-to-Lean Correspondence

Item numbers below follow the compiled `Manuscript.tex` numbering, in which all theorem-like environments (theorems, lemmas, corollaries, definitions, conjectures, and examples) share a single within-section counter via `aliascnt` (for example, Section 3 is numbered Theorem 3.1, Corollary 3.2, Lemma 3.3, Lemma 3.4, Theorem 3.5, Corollary 3.6, and Section 4 is numbered Definition 4.1, Theorem 4.2, Lemma 4.3, Corollary 4.4, Theorem 4.5).

| Source Item (`Manuscript.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Sections 1–2 Definitions (Definitions 1.1–1.2, primitive cycle chains, admissibility) | `IsCycleSubgraph`, `CycleSubgraph`, `Assigning`, `IsAlphaCompatible`, `cycleAssigningPoly`, `tensionAssigningPoly`, `IsGroupColoring`, `groupColoringCount`, `IsGroupColorable`, `incidenceEntry`, `cycleChain`, `inducedAssigning`, `IsAdmissibleFor`, `IsAdmissible` |
| Section 2, Subset Möbius Inversion | `mobiusInversion_subset`, `mobiusInversion_empty` |
| Theorem 2.1 (Counting Formula) | `groupColoringCount_eq_eval_cycleAssigningPoly`, `groupColoringCount_eq_finsum` |
| Theorem 2.2 (Cycle-assigning polynomial evaluation) | `cycleAssigningPoly_eval_eq_groupColoringCount` |
| Corollary 2.3 (Invariance of group coloring counts) | `groupColoringCount_eq_of_inducedAssigning_eq`, `isAdmissible_iff_exists` |
| Lemma 2.4 (Spanning-forest extension of admissible assignings) | `exists_inducedAssigning_eq_and_eqOn_spanningForest` |
| Theorem 2.5 (Deletion–Contraction Formula) | `IsAdmissible.deleteEdgeAssigning`, `IsAdmissible.contractEdgeAssigning`, `cycleAssigningPoly_of_edgeSet_eq_empty`, `X_mul_cycleAssigningPoly_of_isBridge`, `cycleAssigningPoly_of_isLoopAt`, `cycleAssigningPoly_eq_delete_sub_contract` |
| Theorem 2.6 (Connected-component decomposition) | `cycleAssigningPoly_eq_prod_of_closedPartition`, `cycleAssigningPoly_eq_prod_connectedComponents`, `cycleAssigningPoly_eq_mul_of_closedDisjoint` |
| Example 2.7 (Empty graphs, trees, and cycles) | `cycleAssigningPoly_noEdge`, `cycleAssigningPoly_of_isTree`, `cycleAssigningPoly_of_isTree_eq_sum`, `cycleAssigningPoly_of_isCycleSubgraph` |
| Theorem 3.1 (Kochol 2024, Theorem 1) | `Matroid.assigningPoly_eval_eq_ncard_properHomChainSet`, `Matroid.IsProperAssigning.natDegree_assigningPoly`, `kochol_assigningPoly_thm1_eval`, `kochol_assigningPoly_thm1` |
| Corollary 3.2 (Assigning polynomial for $(A, f)$-tensions) | `groupColoringCount_eq_card_pow_mul_fTensionCount`, `tensionAssigningPoly_eq_assigningPoly`, `tensionAssigningPoly_eval_eq_fTensionCount`, `natDegree_tensionAssigningPoly_eq_graphRank`, `tensionAssigningPoly_eq_delete_sub_contract` |
| Lemma 3.3 (Bijection between $\Delta_f(G, A)$ and $A_f[G]$) | `properTensionDiffSet`, `fTensionEquiv` |
| Lemma 3.4 (Identification $A_\psi[\Gamma(G)] = A_f[G]$) | `mem_properHomChainSet_graphicChainGroup_iff`, `properHomChainSet_graphicChainGroup_equiv` |
| Theorem 3.5 (Kochol 2024, Theorem 2: dual-order-compatible expansion) | `Matroid.IsHomogeneousAssigning.assigningPoly_eq_sum_isDualOrderCompatible`, `kochol_assigningPoly_linearOrdering_thm2` |
| Corollary 3.6 (Dual-order-compatible expressions for $\tau(G, \alpha; k)$ and $P(G, \alpha; k)$) | `dualOrderCompatibleSubsets`, `tensionAssigningPoly_eq_sum_dualOrderCompatible`, `cycleAssigningPoly_eq_sum_dualOrderCompatible`, `exists_counterexample_otherExpression_cycleAssigningPoly` |
| Definition 4.1 ($\alpha$-compatible and broken $\alpha$-compatible cycles) | `IsAlphaCompatibleCycle`, `IsBrokenAlphaCycle`, `IsNBCAlphaSpanning`, `nbcAlphaCount`, `nbcAlphaTotalCount`, `IsNBCAlphaSpanning.isForest` |
| Theorem 4.2 (Generalized Whitney's Broken Cycle Theorem) | `unsignedCoeff`, `cycleAssigningPoly_eq_sum_nbcAlphaCount`, `unsignedCoeff_eq_nbcAlphaCount`, `nbcAlphaCount_eq_of_linearOrder`, `cycleAssigningPoly_eq_sum_unsignedCoeff` |
| Lemma 4.3 & Figure 1 (No-broken-circuit edge-addition lemma & oriented theta-graph) | `ThetaGraph`, `ThetaGraph.inducedAssigning_cycle₁_eq_zero`, `isAlphaCompatibleSubgraph_addEdge_of_brokenCycle` |
| Corollary 4.4 (Evaluation at $k = -1$) | `eval_neg_one_cycleAssigningPoly` |
| Theorem 4.5 (Whitney's Broken Cycle Theorem, 1932) | `properColoringCount_eq_eval_cycleAssigningPoly_zero`, `cycleAssigningPoly_zero_eq_sum_nbcCount`, `properColoringCount_eq_sum_nbcCount` |
| Theorem 5.1 (Comparison of Coefficients) | `isNBCAlphaSpanning_of_le`, `nbcAlphaCount_le_of_le`, `unsignedCoeff_le_of_le`, `unsignedCoeff_zero_le` |
| Corollary 5.2 (Positivity, sign alternation, and leading coefficient) | `unsignedCoeff_pos_of_forall_loop_eq_one`, `signed_coeff_pos_of_forall_loop_eq_one`, `unsignedCoeff_eq_zero_of_isLoopAt_eq_zero`, `unsignedCoeff_zero_eq_one_of_ne_zero` |
| Conjecture 5.3 (Unimodality and log-concavity) | `unsignedCoeffSeq`, `CycleAssigningUnimodalConjecture`, `CycleAssigningLogConcaveConjecture`, `cycleAssigningLogConcaveConjecture_imp_unimodal`, `isLogConcaveFin_unsignedCoeffSeq_of_isTree`, `isLogConcaveFin_unsignedCoeffSeq_of_isCycleSubgraph` |
| Corollary 5.4 (Group colorability transfer) | `exists_card_le_isGroupColorable_of_loopless`, `isGroupColorable_of_admissible_subset` |
