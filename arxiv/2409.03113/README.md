# Paths, Ends and The Separation Problem for Infinite Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Paths, Ends and The Separation Problem for Infinite Graphs* by Nicanor
Carrasco-Vargas, Valentino Delle Rose, and Cristóbal Rojas (`arXiv:2409.03113v2`, published in
*Discrete Applied Mathematics*, Vol. 386, 2026, pp. 139–155).

All definitions, constructions, lemmas, propositions, theorems, corollaries, examples, and remarks
from `main.tex` are formalized inside `namespace Papers.arxiv_2409_03113` on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers with zero `sorry`s and strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Paths, Ends and The Separation Problem for Infinite Graphs*
- **Author(s)**: Nicanor Carrasco-Vargas, Valentino Delle Rose, Cristóbal Rojas
- **Copyright**: Copyright © 2024 Nicanor Carrasco-Vargas, Valentino Delle Rose, Cristóbal Rojas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.03113 (`arXiv:2409.03113v2`); DOI: https://doi.org/10.1016/j.dam.2026.02.004
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Layout

### Paper Modules (`Papers/arxiv_2409_03113/`)

| Module | Scope |
|---|---|
| `Defs.lean` | Core graph/multigraph carriers (`SubNatSimpleGraph`, `NatMultiGraph`), codes (`NatGraphCode`, `NatMultiGraphCode`), high computability (Definition 2.2), Shoenfield's Limit Lemma (Theorem 2.1), `ExtensiblePaths`, `IsGeodesicRay`. |
| `GraphCoding.lean` | Primitive-recursive finite-set, `Sym2`, list, and BFS/union-find coding infrastructure. |
| `SeparationFixedDefs.lean` | Basic `comp`/`sep`/`sepmax` identities (Definition 3.1, Remark 3.2), `compApprox`, and bounded graph evaluators (`tryCompApprox`, `compApproxCode`). |
| `SeparationFixedEval.lean` | Soundness and readiness theorems for bounded evaluators (`compApproxCode_eq`). |
| `SeparationFixed.lean` | Upper computability of `comp_G` (Proposition 3.3), Remark 3.4, $\Pi^0_1$-ness of $\mathbf{Sep}(G)$ (Proposition 3.5), and the $\mathbf{0}'$-complete comb graph (Proposition 3.6). |
| `SeparationMagicCode.lean` | Bounded and partial-recursive "magic function" evaluator (`magicCompCode`) and existence of elements in $\mathbf{Sepmax}(G)$ for finitely many ends. |
| `SeparationFixedResults.lean` | Soundness of `magicCompCode` and decidability of $\mathbf{Comp}_G$, $\mathbf{Sep}(G)$, and $\mathbf{Sepmax}(G)$ for finitely-ended graphs (Theorem 3.7, Corollary 3.8). |
| `SeparationMulti.lean`, `SeparationMultiEval.lean`, `SeparationMultiMagic.lean`, `SeparationMultiResults.lean` | Multigraph extensions of `compApprox`, `sepMultiUniformPred`, `endsAtMostMultiUniformPred`, `magicCompMultiCode`, Theorem 3.7, Corollary 3.8, and the $\Delta^0_2$ upper bound of Theorem 5.5. |
| `SeparationFamilyBase.lean`, `SeparationTailFamilies.lean`, `SeparationCycleFamilies.lean`, `SeparationAttachFamilies.lean` | Uniformly highly computable graph families (`tailTree`, `cycleGraph`, `haltAttachTree`, `kleeneBoxProd`) supporting Subsections 3.2, 3.3, and Section 4. |
| `SeparationUniform.lean` | Uniform complexity and Turing-degree lower bounds for $\mathbf{Sep}(G)$, $\mathbf{Sepmax}(G)$, and $\mathbf{Ends}(G) \le k$ (Examples 3.9, 3.12; Propositions 3.10, 3.11, 3.13, 3.14, 3.15). |
| `EndsAndSepmax.lean` | Metric spheres $V_r, E_r$, Lemma 3.17 (disproof of unguarded part (3) on `natRayGraph` + sharp repairs), and Propositions 3.18–3.19 (incomparability of $\mathbf{Ends}$ and $\mathbf{Sep}$ on trees). |
| `EndsSepSepmaxHelpers.lean`, `EndsSepSepmaxEquiv.lean` | Uniform oracle algorithms proving the equivalence between $\mathbf{Sepmax}(G)$ and $(\mathbf{Sep}(G), \mathbf{Ends}(G))$ (Theorem 3.16). |
| `InfinitePathsHelpers.lean`, `InfinitePaths.lean`, `InfinitePathsCut.lean`, `InfiniteGeodesicPaths.lean` | Section 4: counterexample to the `main.tex:650` criterion on $\mathbb{Z}$, unrestricted uniform oracle reduction for Lemma 4.3 (`InfinitePathsCut.lean`), uniform reductions $\mathbf{Path}(G) \le_T \mathbf{Sep}(G)$ and tree equivalence (Theorem 4.1), decidability for finitely many ends (Theorem 4.2), and the 1-ended Kleene box product with no computable geodesic ray (Proposition 4.4 and Remark 4.5). |
| `EulerianGeneral.lean` | Erdős–Grünwald–Vázsonyi theorem recall (Theorem 5.1) and $\Pi^0_2$-completeness of the general one-way and two-way Eulerian path problems, even with $\le 2$ ends (Theorem 5.2). |
| `EulerianOneEndAutomataBase.lean`, `EulerianOneEndAutomataProj.lean`, `EulerianOneEndAutomata.lean` | Primitive-recursive DFA constructions and uniform decidability of FO + $\{\exists^{\text{even}}, \exists^{\text{odd}}, \exists^{\infty}\}$ sentences on automatic presentations (Lemma 5.4). |
| `EulerianOneEnd.lean` | Complexity of one-way ($2$-c.e. complete), two-way ($\Pi^0_1$ complete), and automatic (decidable) infinite Eulerian trails on connected one-ended graphs (Theorem 5.3). |
| `EulerianTwoEnds.lean` | $\Delta^0_2$-realization construction and full characterization of the two-way infinite Eulerian trail problem on connected two-ended multigraphs (Theorem 5.5). |

### Supporting `PaperLib` Modules

- `PaperLib/Combinatorics/Graph/EdgeEnds.lean` — Edge-separation ends (`Graph.infCompCount`, `Graph.edgeEndCount`, `Graph.sepSet`, `Graph.sepmaxSet`) on arbitrary `Graph α β`.
- `PaperLib/Combinatorics/Graph/InfiniteEulerian/{Basic,Absorption,Characterization}.lean` — One-way and two-way infinite Eulerian trails and the full Erdős–Grünwald–Vázsonyi characterization theorem.
- `PaperLib/Computability/Approximation/ErshovCompleteness.lean` — Ershov $n$-c.e. hierarchy and $2$-c.e. (d.c.e.) completeness.
- `PaperLib/Computability/Automata/{AutomaticStructure,CountingQuantifiers}.lean` — Automatic graph presentations and FO + counting quantifier semantics and automata compilation.
- `PaperLib/Computability/BushyTree/KleeneTree.lean` — Computable infinite binary tree with no computable infinite path (`kleeneTreeNatGraph`).

## Main Results & Source Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2409_03113`) |
|---|---|
| Theorem 2.1 (Shoenfield's Limit Lemma) | `shoenfield_limit_lemma` (`Defs.lean`) |
| Definition 2.2 (computable/highly computable) & Definition 3.1 (`comp`, `sep`, `ends`, `sepmax`) | `IsComputableGraph`, `IsHighlyComputable`, `SubNatSimpleGraph.{comp,sep,ends,sepmax}` (`Defs.lean`) |
| Remark 3.2 | `sepmax_subset_sep_of_one_lt_ends`, `Connected.sepmax_eq_empty_of_ends_eq_top`, `Connected.sepmax_eq_of_ends_eq_one`, `sep_eq_empty_of_ends_eq_one` (`SeparationFixedDefs.lean`) |
| Proposition 3.3 | `compApproxCode_eq`, `compApprox_antitone`, `comp_le_compApprox`, `exists_compApprox_eq_comp` (`SeparationFixedEval.lean`, `SeparationFixed.lean`) |
| Remark 3.4 | `infinite_component_iff_exists_edist_eq_of_compApprox_eq`, `walkEdgeSet_ne_iff_infinite_component_of_compApprox_eq`, `reachable_iff_walk_near_of_compApprox_eq` (`SeparationFixed.lean`) |
| Proposition 3.5 | `isPi_empty_one_sep`, `isPi_empty_one_sepUniform` (`SeparationFixed.lean`) |
| Proposition 3.6 | `combGraph`, `connected_combGraph`, `isHighlyComputable_combGraph`, `ends_combGraph_eq_top`, `isPiManyOneComplete_combGraph_sep` (`SeparationFixed.lean`) |
| Theorem 3.7 | `magicCompCode_eq`, `computable_comp_of_finite_ends` (`SeparationFixedResults.lean`) |
| Corollary 3.8 | `computablePred_sep_of_finite_ends`, `computablePred_sepmax_of_finite_ends` (`SeparationFixedResults.lean`) |
| Example 3.9 | `tailTree`, `isPiManyOneComplete_tailTree_sep` (`SeparationTailFamilies.lean`, `SeparationUniform.lean`) |
| Proposition 3.10 | `isPiManyOneComplete_sepUniform` (`SeparationUniform.lean`) |
| Proposition 3.11 | `diagonalHaltingSet_turingReducible_of_sep_selector`, `jump_empty_turingReducible_of_sep_selector` (`SeparationUniform.lean`) |
| Example 3.12 | `cycleGraph`, `isPiManyOneComplete_cycleGraph_ends_eq_one` (`SeparationCycleFamilies.lean`, `SeparationUniform.lean`) |
| Proposition 3.13 | `isPiManyOneComplete_sepmaxUniform` (`SeparationUniform.lean`) |
| Proposition 3.14 | `iterate_jump_two_turingReducible_of_sepmax_selector`, `jump_jump_empty_turingReducible_of_sepmax_selector` (`SeparationUniform.lean`) |
| Proposition 3.15 ($\mathbf{Ends}(G) \le k$ is $\Pi^0_2$-complete) | `isPiManyOneComplete_endsAtMostUniform` (`SeparationUniform.lean`) |
| Theorem 3.16 | `theorem_3_14_part1`, `theorem_3_14_part2`, `theorem_3_14` (`EndsSepSepmaxEquiv.lean`) |
| Lemma 3.17 | `not_lemma_3_15_part3_literal`, `lemma_3_15_part1`, `lemma_3_15_part2`, `lemma_3_15_part3`, `lemma_3_15_part3_ends_eq_one` (`EndsAndSepmax.lean`) |
| Propositions 3.18 & 3.19 | `prop_3_17_uniform_ends_computable_sep_not`, `prop_3_18_uniform_sep_computable_ends_not` (`EndsAndSepmax.lean`) |
| Theorem 4.1 | `theorem_4_1`, `theorem_4_1_graph_isTree` (`InfinitePaths.lean`) |
| Theorem 4.2 | `theorem_4_2` (`InfinitePaths.lean`) |
| Lemma 4.3 | `lemma_4_3`, `incidentPairAlgo_eq`, `turingReducible_incidentPair_sep`, `mem_incidentPairSet_iff_exists_ball_cut`, `not_infinite_comp_iff_exists_ballEdges_mem_sep_on_z`, `infCompAtIncident_of_not_sep`, `infCompAtIncident_of_connected_cut` (`InfinitePathsHelpers.lean`, `InfinitePaths.lean`, `InfinitePathsCut.lean`) |
| Proposition 4.4 & Remark 4.5 | `proposition_4_4`, `no_computable_geodesic_ray_kleeneBoxProd`, `exists_computable_ray_kleeneBoxProd` (`InfiniteGeodesicPaths.lean`) |
| Theorem 5.1 (Erdős–Grünwald–Vázsonyi) | `erdos_grunwald_vazsonyi_oneWay`, `erdos_grunwald_vazsonyi_twoWay` (`EulerianGeneral.lean`) |
| Theorem 5.2 | `isPiManyOneComplete_oneWayEulerianMultiUniform`, `isPiManyOneComplete_eulerOneCycleMulti`, `isPiManyOneComplete_twoWayEulerianMultiUniform`, `isPiManyOneComplete_eulerTwoCycleMulti` (`EulerianGeneral.lean`) |
| Theorem 5.3 | `theorem_5_2_one_end` (`EulerianOneEnd.lean`) |
| Lemma 5.4 | `lemma_5_4_automatic` (`EulerianOneEndAutomata.lean`) |
| Theorem 5.5 | `theorem_5_5_two_way_eulerian_two_ends`, `isDelta_two_twoWayEulerian_of_ends_eq_two`, `exists_twoEnded_twoWayEulerian_iff_mem_of_isDelta_two` (`SeparationMultiResults.lean`, `EulerianTwoEnds.lean`) |

## Formalization Notes

Two localized technical gaps in `main.tex` (`arXiv:2409.03113v2`)
were encountered, verified by explicit counterexamples under standard Lean axioms, and sharply
repaired without affecting any downstream theorem:

1. **Lemma 3.17 (`main.tex:573–587`, `arXiv:2409.03113v2`)**:
   - Part (3) asserts without restricting $\mathbf{Ends}(G)$ that $E_r \in \mathbf{Sepmax}(G)$ if
     and only if $E_r$ contains $\mathbf{Ends}(G)$ pairwise disjoint inclusion-minimal elements of
     $\mathbf{Sep}(G)$. When $\mathbf{Ends}(G) = 1$, every $E_r$ belongs to $\mathbf{Sepmax}(G)$
     while $\mathbf{Sep}(G) = \emptyset$, so the forward direction fails. This is formalized by the
     counterexample `Papers.arxiv_2409_03113.not_lemma_3_15_part3_literal` on the infinite ray
     `natRayGraph` at $w_0 = 0, r = 1$. The sharp repair adds $2 \le \mathbf{Ends}(G)$
     (`Papers.arxiv_2409_03113.lemma_3_15_part3`) and records the $1$-ended case separately
     (`Papers.arxiv_2409_03113.lemma_3_15_part3_ends_eq_one`), which gives a complete uniform
     algorithm for Theorem 3.16 (`Papers.arxiv_2409_03113.theorem_3_14`) across all finite
     $\mathbf{Ends}(G) \ge 1$.
   - Part (1) states that inclusion-minimal elements of $\mathbf{Sepmax}(G)$ contained in $E_r$
     consist of the edges of $E_r$ incident to a single infinite component of $G \smallsetminus E$
     (rather than $G \smallsetminus E_r$); `Papers.arxiv_2409_03113.lemma_3_15_part1` proves the
     intended characterization using the infinite components of $G \smallsetminus E_r$.

2. **Proof of Lemma 4.3 (`main.tex:642–651`, `arXiv:2409.03113v2`)**:
   - Line 650 of `main.tex` claims that for an arbitrary finite edge set $E \in \mathbf{Sep}(G)$
     and vertex $v$ incident to $E$, the component $C_v$ of $v$ in $G \smallsetminus E$ is infinite
     if and only if there exists $r \in \mathbb{N}$ such that $E_{v,r} \in \mathbf{Sep}(G)$ (where
     $E_{v,r}$ consists of edges on paths in $G \smallsetminus E$ of length at most $r$ visiting
     $v$). This equivalence fails for disconnected edge cuts: on the two-way infinite line
     $\mathbb{Z}$ with $E = \{\{-1, 0\}, \{1, 2\}\} \in \mathbf{Sep}(\mathbb{Z})$ and $v = 0$, the
     component $C_0 = \{0, 1\}$ is finite, yet $E_{0,1} = \{\{0, 1\}\} \in \mathbf{Sep}(\mathbb{Z})$.
     This counterexample is formalized in
     `Papers.arxiv_2409_03113.not_infinite_comp_iff_exists_ballEdges_mem_sep_on_z`.
   - The criterion holds unconditionally whenever $E$ is the cut of all edges incident to a
     nonempty finite connected vertex set $S \subseteq V(G)$ with $v \in V(G) \setminus S$ adjacent
     to $S$ (`Papers.arxiv_2409_03113.infCompAtIncident_of_connected_cut`,
     `Papers.arxiv_2409_03113.incidentPairCutAlgo_eq`). Moreover, the **full unrestricted
     statement** of Lemma 4.3 for arbitrary finite $E \subseteq E(G)$ and
     incident $v$ remains true and is proved by enclosing $V(E)$ in a finite connected ball
     $S = B_R^G(v)$ and reducing via the connected cut $E_S$
     (`Papers.arxiv_2409_03113.mem_incidentPairSet_iff_exists_ball_cut`,
     `Papers.arxiv_2409_03113.incidentPairAlgo_eq`,
     `Papers.arxiv_2409_03113.turingReducible_incidentPair_sep`, and
     `Papers.arxiv_2409_03113.lemma_4_3`). All downstream results
     (`Papers.arxiv_2409_03113.theorem_4_1`, `theorem_4_2`, `proposition_4_4`, and
     `exists_computable_ray_kleeneBoxProd`) follow cleanly.
