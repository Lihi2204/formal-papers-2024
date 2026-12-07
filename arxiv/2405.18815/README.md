# Formalization of `arXiv:2405.18815v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Number of Independent Sets in Regular and Irregular Graphs: A 31 Year Journey* (`arXiv:2405.18815v2`) by Dev Chheda, Ram Goel, and Eddie Qiao.

## Source & Attribution

- **Title**: *Number of Independent Sets in Regular and Irregular Graphs: A 31 Year Journey*
- **Author(s)**: Dev Chheda, Ram Goel, Eddie Qiao
- **Copyright**: Copyright © 2024 Dev Chheda, Ram Goel, Eddie Qiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18815 (`arXiv:2405.18815v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2405.18815v2` (`main.tex`).
- **Scope**: Every theorem, conjecture, lemma, definition, proof construction, and remark in the compiled paper is formalized inside `namespace Papers.arxiv_2405_18815`, including Kahn's entropy proof for bipartite regular graphs, Zhao's bipartite-swapping bijection and regular-graph theorem (with full $K_{d,d}$ equality characterization), and the complete Sah–Sawhney–Stoner–Zhao upper and lower bounds (unweighted $i(G)$, single-fugacity $P_G(\lambda)$, and biweighted bigraph $P_G(\lambda, \mu)$ forms) together with concrete non-vacuity and strictness witnesses. Three minor typographical omissions in intermediate proof displays in Section 4 (`main.tex:413-415, 435`, self-corrected by the paper at `main.tex:442`) and an isolated-vertex remark in Section 5.1 (`main.tex:507`) are clarified and handled accurately in the formalization, with concrete illustrating examples in `MainTheorems.lean` (see [Formalization Notes](#formalization-notes)).
- **Shared library carriers**: Built directly over `Mathlib`'s `SimpleGraph`, `completeBipartiteGraph`, `pathGraph`, `bipartiteDoubleCover`, `deleteVertex`, `deleteClosedNeighborhood`, `IndependencePolynomial`, and `PaperLib` carriers for `SimpleGraph.indepFinsets`, `SimpleGraph.merrifieldSimmonsIndex`, `SimpleGraph.independencePolynomial`, `SimpleGraph.biweightedIndepSum`, `SimpleGraph.IsBipartiteIndepPair`, `InformationTheory.binEntropy2`, `InformationTheory.shannonEntropyReal`, `InformationTheory.condEntropyRVReal`, and Shearer's submodular entropy inequality.

## Module Structure

- `Papers/arxiv_2405_18815.lean` — Root entry point importing all nine submodules.
- `Papers/arxiv_2405_18815/Basic.lean` — Isolated-vertex counting (`isolatedCount`, `isolatedCountIn`), component classifications (`IsDisjointUnionOfCompleteBipartite`, `IsDisjointUnionOfCompleteBipartiteOrIsolated`, `IsDisjointUnionOfKdd`, `IsDisjointUnionOfCliques`), and unbalanced $K_{a,b}$ partition evaluations.
- `Papers/arxiv_2405_18815/BoundFunctionals.lean` — Sah upper/lower bound product functionals (`sahUpperProd`, `sahUpperWithIso`, `bigraphUpperProd`, `bigraphUpperWithIso`, `sahLowerProd`), isomorphism invariance, and $j(G \times K_2) = j(G)^2$.
- `Papers/arxiv_2405_18815/KahnEntropy.lean` — Base-2 entropy in bits (`shannonEntropy2`, `condEntropyRV2`), Shearer's lemma (`shearer_lemma_bits`), binary-entropy optimization (`binEntropy2_add_mul_log2_le` over `InformationTheory.binEntropy2`), uniform independent-set chains, and Kahn's bipartite regular theorem (`kahn_bipartite_regular_le`, `kahn_bipartite_regular_eq_of_isDisjointUnionOfKdd`).
- `Papers/arxiv_2405_18815/GraphDecomp.lean` — Connected-component factorizations, vertex- and neighborhood-deletion recurrences, degree drops, BFS distance layers ($V_k, E_k, I_1, I_2, d_u^+$), and the layer cancellation identity (`bigraphUpperWithIso_layer_le_iff`).
- `Papers/arxiv_2405_18815/SahAnalytic.lean` — Analytic monotonicity for $\phi_\lambda(x) = (1 + x\lambda)^{1/x}$, weighted AM-GM, submodularity of $\log F_{\mathrm{edge}}$, and two-term Hölder edge inequalities (`edge_local_ineq_le`, `edge_local_ineq_eq_one_iff`).
- `Papers/arxiv_2405_18815/ZhaoDoubleCover.lean` — Zhao's bijection `bipartiteSwapEquiv`, four-cell bipartition analysis, $i(G)^2 \le i(G \times K_2)$ and $P_G(\lambda)^2 \le P_{G \times K_2}(\lambda)$, Alon–Kahn conjecture resolution (`alonKahnRegularConjecture_holds`), and Zhao's regular-graph theorem (`zhao_regular_le`, `isBipartite_of_zhao_regular_eq`).
- `Papers/arxiv_2405_18815/SahLowerBound.lean` — Inductive proof and equality characterization of the weighted and unweighted lower bounds (`sah_lower_general_prod_degree`, `sah_lower_prod_degree`).
- `Papers/arxiv_2405_18815/SahUpperBound.lean` — BFS layer inequality step (`bigraph_layer_ineq_step`) and full inductive proof of `bigraph_upper_with_iso`, `sah_general`, `sah_main`, `sah_main_general`, and `sah_main_no_iso`.
- `Papers/arxiv_2405_18815/MainTheorems.lean` — Top-level paper-facing theorems, concrete witnesses (`witness_*`), and illustrating examples for the Section 4 intermediate display omissions and the Section 5.1 isolated-vertex remark (`errata_main_tex_*_counterexample`).

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2405_18815` |
| :--- | :--- |
| Conjecture 1.1 (`main.tex:92-98`) | `AlonKahnRegularConjecture`, `alonKahnRegularConjecture_holds` |
| Theorem 1.2 (`main.tex:103-108`) | `thm_main`, `sah_main_no_iso` |
| Theorem 1.3 (`main.tex:116-120`) | `thm_main_general`, `sah_main_general` |
| Theorem 2.1 (`main.tex:129-134`) | `thm_kahn`, `kahn_bipartite_regular_le`, `kahn_bipartite_regular_pow_le`, `kahn_bipartite_regular_eq_of_isDisjointUnionOfKdd` |
| Section 2.2 entropy inequalities (1)–(2) & Lemma 2.2 (`main.tex:141-165`) | `shannonEntropy2_le_log2_card`, `condEntropyRV2_le_shannonEntropyRV2`, `condEntropyRV2_le_comp_right`, `shearer_lemma_bits` |
| Section 2.3 uniform model, entropy chains, & calculus bound (`main.tex:170-210`) | `shannonEntropyRV2_id_indepUniformMeasure`, `condEntropyRV2_indV_noNeighborInd`, `kahn_entropy_chain_one`, `kahn_entropy_chain_two`, `InformationTheory.binEntropy2`, `binEntropy2_add_mul_log2_le` |
| Theorem 3.1 (`main.tex:217-224`) | `thm_regular`, `zhao_regular_le`, `zhao_regular_pow_le`, `zhao_regular_eq_of_isDisjointUnionOfKdd`, `isBipartite_of_zhao_regular_eq` |
| Lemma 3.2 & Figure 1 (`main.tex:229-300`) | `bipartiteSwapEquiv`, `card_bipartiteSwapEquiv`, `bipartitePairSwap_eq_union_cells`, `bipartitePairSwap_edges_only_cross_cells`, `bipartitePairSwap_edges_only_within_parts` |
| Section 3.2 double-cover inequality (`main.tex:302-321`) | `merrifieldSimmonsIndex_bipartiteDoubleCover_ge_sq`, `merrifieldSimmonsIndex_bipartiteDoubleCover_eq_sq_iff`, `aeval_independencePolynomial_bipartiteDoubleCover_ge_sq` |
| Theorem 4.1 (`main.tex:331-339`) | `thm_sah_main`, `sah_main` |
| Section 4 reductions, Equation (3), & Figure 2 (`main.tex:353-449`; display clarifications at `main.tex:413-415, 435`) | `sahUpperWithIso_bipartiteDoubleCover`, `merrifieldSimmonsIndex_eq_prod_connectedComponent`, `merrifieldSimmonsIndex_eq_deleteVertex_add_deleteClosedNeighborhood`, `bigraphUpperWithIso_layer_le_iff`, `bigraph_layer_ineq_step`, `errata_main_tex_413_counterexample`, `errata_main_tex_414_435_counterexample`, `errata_main_tex_415_counterexample` |
| Theorem 5.1 (`main.tex:461-467`) | `thm_sah_lower`, `sah_lower_prod_degree`, `sah_lower_prod_degree_eq_iff` |
| Theorem 5.2 (`main.tex:476-484`) | `thm_sah_lower_general`, `sah_lower_general_prod_degree`, `sah_lower_general_prod_degree_eq_iff` |
| Definition 5.3 (Bigraph, `main.tex:488-492`) | `SimpleGraph.IsBipartiteWith`, `SimpleGraph.biweightedIndepSum` |
| Theorem 5.4 & isolated-vertex extension (`main.tex:497-508`; weighted isolated-vertex factor at `main.tex:507`) | `thm_sah_general`, `thm_sah_general_with_iso`, `sah_general`, `bigraph_upper_with_iso`, `errata_main_tex_507_counterexample` |
| Non-vacuity & strictness witnesses | `witness_regular_strict_k3`, `witness_regular_eq_k22`, `witness_irregular_p4`, `witness_bigraph_k23`, `witness_with_isolated_k12_sum_k1`, `witness_cliques_k3_sum_k2` |

## Formalization Notes

All main theorems of `arXiv:2405.18815v2` (*Number of Independent Sets in Regular and Irregular Graphs: A 31 Year Journey*, Dev Chheda, Ram Goel, and Eddie Qiao) hold as intended and are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2405_18815`. During formalization, we noted three minor typographical omissions in intermediate proof displays in Section 4 (which the paper itself resolves in the subsequent display at `main.tex:442`) as well as a remark after Theorem 5.4 in Section 5.1 whose isolated-vertex factor applies to the unweighted case. Each is handled accurately in the formalization and illustrated by concrete examples in `Papers/arxiv_2405_18815/MainTheorems.lean`:

1. **Omitted exponent in the intermediate display for $j(G)$ (Section 4, `main.tex:413`)**
   - *Context*: The intermediate display at `main.tex:413` writes $j(G) = 2^{\mathrm{iso}(G)} \prod_{(u,v) \in E} i(K_{d_u, d_v})$, omitting the exponent $1 / (d_u d_v)$ that is present in the paper's definition of $j(G)$ at `main.tex:354` and in the later displays.
   - *Illustration*: `Papers.arxiv_2405_18815.errata_main_tex_413_counterexample` checks on the connected bipartite graph $K_{1,2}$ (zero isolated vertices) that $j(K_{1,2}) = 5$, whereas the un-exponentiated product evaluates to $5 \cdot 5 = 25 \neq 5$.
   - *Formalization*: `Papers.arxiv_2405_18815.bigraphUpperWithIso_eq_layer_prod` (and `sahUpperWithIso_def`) retain the exact exponent $1 / (d_u d_v)$ from `main.tex:354`.

2. **Omitted `- 1` on $d_v$ ($v \in V_1$) in intermediate displays for $j(G - w)$ (Section 4, `main.tex:414` and `main.tex:435`)**
   - *Context*: The intermediate display at `main.tex:414` writes the $E_2$ factor of $j(G - w)$ as $i(K_{d_u, d_v})^{1 / (d_u d_v)}$ for $(u,v) \in E_2$ with $v \in V_1$, omitting the degree shift $d_v \mapsto d_v - 1$ caused by deleting $w$. The next display at `main.tex:435` introduces $d_v - 1$ in the exponent denominator $\frac{1}{d_u (d_v - 1)}$ while keeping $i(K_{d_u, d_v})$ in the base, and the paper itself corrects both to $2^{d_u} + 2^{d_v - 1} - 1$ in the immediately following display at `main.tex:442`.
   - *Illustration*: `Papers.arxiv_2405_18815.errata_main_tex_414_435_counterexample` checks on the 4-vertex path $P_4$ with maximum-degree root $w = 1$ that the true functional satisfies $j(P_4 - 1) = 6$, whereas the unshifted expression at `main.tex:414` evaluates to $2\sqrt{5} < 6$, and the literal left-hand side at `main.tex:435` evaluates to $2^1 \cdot 5 + 2^1 \cdot 1 = 12$, exceeding the right-hand side $5 \cdot 7^{1/4} < 10$.
   - *Formalization*: `Papers.arxiv_2405_18815.bigraphUpperWithIso_deleteVertex_eq_layer_prod` and `Papers.arxiv_2405_18815.bigraphUpperWithIso_layer_le_iff` use the reduced degree $d_v - 1$ in both base and exponent, matching `main.tex:442`.

3. **Misplaced `+` superscript in the intermediate display for $j(G - w - N(w))$ (Section 4, `main.tex:415`)**
   - *Context*: The intermediate display at `main.tex:415` writes the $E_3$ factor of $j(G - w - N(w))$ as $\prod_{(u,v) \in E_3, v \in V_2} i(K_{d_u^+, d_v})^{1 / (d_u d_v)}$, placing the forward-degree superscript `+` on $d_u$ ($u \in V_3$) rather than on $d_v$ ($v \in V_2$) and omitting `+` in the denominator $d_u d_v$. The subsequent displays at `main.tex:435, 442` self-correct this by using the orientation $u \in V_2, v \in V_3$ with $d_u^+$ in both base and denominator.
   - *Illustration*: `Papers.arxiv_2405_18815.errata_main_tex_415_counterexample` checks on the 6-vertex path $P_6$ with maximum-degree root $w = 1$ (where $d_4^+ = 1 > 0$) that $j(P_6 - 1 - N(1)) = 5$, whereas the literal expression at `main.tex:415` evaluates to $5^{1/4} \cdot 5^{1/2} = 5^{3/4} < 5$.
   - *Formalization*: `Papers.arxiv_2405_18815.bigraphUpperWithIso_deleteClosedNeighborhood_eq_layer_prod` and `Papers.arxiv_2405_18815.bigraphUpperWithIso_layer_le_iff` apply the forward degree $d_u^+$ to the $V_2$ endpoint in both base and exponent, matching `main.tex:435, 442`.

4. **Isolated-vertex factor in the post-Theorem 5.4 remark (Section 5.1, `main.tex:507`)**
   - *Context*: Immediately after Theorem 5.4, the remark at `main.tex:507` states that the bound extends to all bigraphs "by adding a factor of $2^{\mathrm{iso}(G)}$". That factor corresponds to the unweighted case $\lambda = \mu = 1$; for general fugacities $(\lambda, \mu) > (0, 0)$, each isolated vertex in part $A$ contributes a factor of $1 + \lambda$ and each isolated vertex in part $B$ contributes a factor of $1 + \mu$.
   - *Illustration*: `Papers.arxiv_2405_18815.errata_main_tex_507_counterexample` evaluates $G = K_{1,2} \oplus K_1$ (with the isolated vertex in part $A$) at fugacities $(\lambda, \mu) = (2, 1)$: here $\mathrm{iso}(G) = 1$, the edge product is $6$, and the unweighted factor gives $2 \cdot 6 = 12 < 18 = 3 \cdot 6 = P_G(2, 1)$.
   - *Formalization*: `Papers.arxiv_2405_18815.thm_sah_general_with_iso` (via `bigraph_upper_with_iso` and `bigraphUpperWithIso`) uses the weighted isolated-vertex factor $(1 + \lambda)^{\mathrm{iso}_A(G)} (1 + \mu)^{\mathrm{iso}_B(G)}$, achieving equality $18 = 18$ on $K_{1,2} \oplus K_1$ at $(\lambda, \mu) = (2, 1)$ and specializing to $2^{\mathrm{iso}(G)}$ at $\lambda = \mu = 1$ (`bigraphUpperWithIso_same`).
