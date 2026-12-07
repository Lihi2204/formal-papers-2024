# Distance Critical Graphs (`arXiv:2405.09656`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Distance Critical Graphs* by Joshua Cooper and Gabrielle Tauscheck.

## Formalization Notes

All proposition, lemma, corollary, and theorem statements in `arXiv:2405.09656` (*Distance Critical Graphs*, by Joshua Cooper and Gabrielle Tauscheck) hold as stated. One proof-step construction discrepancy in Section 5 is recorded below with a formal counterexample and replacement construction.

### 1. Proof of Lemma `\label{lem:regular}`, Case $4 \mid n$ (`main.tex`, line 433)

- **Source passage**: In the tightness construction for Lemma `\label{lem:regular}` when $4$ divides $n$ (`main.tex`, line 433), the proof starts from the cycle power $G^{(n-4)/4}$ for $G = C_n$ and adjoins the antipodal matching $\{i, i + n/2 \pmod{n}\}$, stating that $\{i + (n-4)/4, i - (n-4)/4\}$ remains a determining pair for each vertex $i$.
- **Discrepancy for $n \ge 12$**: While this graph is distance critical for $n = 8$ (`maxCycleEightGraph` in `MaxDegree.lean`), for $n = 12$ (where $(n - 4)/4 = 2$ and $n / 2 = 6$) the pair $\{2, 10\}$ around $i = 0$ gains two additional common neighbors $4$ and $8$: in $C_{12}^2$ with antipodal chords, $4$ is at cyclic distance $2$ from $2$ and antipodal to $10$ ($10 - 4 = 6$), and symmetrically $8$ is antipodal to $2$ ($8 - 2 = 6$) and at cyclic distance $2$ from $10$. Moreover, exhaustive verification over all neighbor pairs shows that no vertex of this $5$-regular graph on $12$ vertices admits any determining pair.
- **Formal counterexample**: `Papers.arxiv_2405_09656.antipodalCyclePowerTwelve`, `Papers.arxiv_2405_09656.isRegularOfDegree_antipodalCyclePowerTwelve`, and `Papers.arxiv_2405_09656.not_isDistanceCritical_antipodalCyclePowerTwelve` in `Papers/arxiv_2405_09656/RegularGraphs.lean`.
- **Resolution**: The statement of Lemma `\label{lem:regular}` itself holds without modification for every $n \ge 5$. For all $n = 4m + 8$ ($m \ge 0$), tightness of the bound $\lfloor (n - 1)/4 \rfloor + \lfloor n/4 \rfloor = 2m + 3$ is established in `Papers/arxiv_2405_09656/RegularGraphs.lean` via the $(2m + 3)$-regular dihedral Cayley graph `Papers.arxiv_2405_09656.dihCayleyGraph m` (`SimpleGraph.mulCayley` on `DihedralGroup (2 * m + 4)`, proved regular and distance critical in `ncard_neighborSet_dihCayleyGraph`, `isRegularOfDegree_dihCayleyGraph`, and `isDistanceCritical_dihCayleyGraph`), yielding `exists_isDistanceCritical_isRegularOfDegree_regularBound` and `isGreatest_isRegularOfDegree_isDistanceCritical`.

## Source & Attribution

- **Title**: *Distance Critical Graphs*
- **Author(s)**: Joshua Cooper, Gabrielle Tauscheck
- **Copyright**: Copyright © 2025 Joshua Cooper, Gabrielle Tauscheck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09656 (`arXiv:2405.09656v1`); DOI: https://doi.org/10.1007/s00373-025-02943-4; *Graphs and Combinatorics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, proposition, lemma, corollary, theorem, figure construction, and tightness example in Sections 2–5 of `arXiv:2405.09656` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional conjecture hypotheses.

Tables 1 and 2 in the source paper record SageMath / OEIS computer enumerations (`A349402` and `A371674`) for $1 \le n \le 11$ (the impossibility for $1 \le n \le 4$ and the $n = 5$ witness $C_5$ are proved formally in `Basic.lean`), and Section 6 states three open problems without theorem claims. One proof-step construction note in Lemma `\label{lem:regular}` for $4 \mid n$ is documented in `## Formalization Notes`, while Lemma `\label{lem:regular}` itself holds in full generality for all $n \ge 5$.

## Module Map

All declarations reside in `namespace Papers.arxiv_2405_09656` and are exported via `Papers/arxiv_2405_09656.lean`:

- **`Papers/arxiv_2405_09656/Basic.lean`** — Section 2:
  - `vertexDelete`, `IsDistanceCritical`, `IsDeterminingPair`, `HasDeterminingPair`, `involvedInDetPair`, `IsEdgeMaximalDistanceCritical`.
  - Proposition `\label{prop:detpair}` (`isDistanceCritical_iff_forall_hasDeterminingPair`), Corollary `\label{cor:degatleast2}` (`IsDistanceCritical.two_le_degree`, `IsDistanceCritical.two_le_minDegree`, `IsDistanceCritical.two_le_encard_neighborSet`), and Corollary `\label{cor: disconnected}` (`isDistanceCritical_iff_forall_connectedComponent`).
  - Small-order impossibility for $1 \le n \le 4$ (`not_isDistanceCritical_of_card_le_four`), uniqueness of $C_5$ on $5$ vertices (`IsDistanceCritical.nonempty_iso_cycleGraph_five`), cycle graphs $C_n$ for $n \ge 5$ (`isDistanceCritical_cycleGraph`), and Figure `\label{fig:dodecahedron}` (`isDistanceCritical_dodecahedronGraph` on `SimpleGraph.dodecahedronGraph`).
- **`Papers/arxiv_2405_09656/Structural.lean`** — Section 3 and edge-maximal corollaries:
  - Lemma `\label{lem:girth}` (`isDistanceCritical_of_two_le_encard_of_four_lt_egirth`, `isDistanceCritical_of_two_le_minDegree_of_four_lt_girth`).
  - Lemma `\label{lem:cycle}` (`IsDistanceCritical.exists_isCycle_five_le_length_of_isVertexConnected_two` on `SimpleGraph.IsVertexConnected 2`).
  - Lemma `\label{nodominatingvtx}` (`IsDistanceCritical.not_isUniversal`, `IsDistanceCritical.universalVerts_eq_empty`).
  - Lemma `\label{lem:diameter}` (`IsDistanceCritical.sup_edge_of_three_lt_edist`).
  - Neighborhood antichain observation (`IsDistanceCritical.isAntichain_range_neighborSet`) and Lemma `\label{prop:deg3}` (`IsDistanceCritical.mem_involvedInDetPair_of_vertexDelete_of_degree_le_three`).
  - Determining-set cardinality bound $|S| > \sqrt{2n}$ (`IsDistanceCritical.sqrt_two_mul_card_lt_card_involvedInDetPair`) and Lemma `\label{lemma:dpstar}` (`IsDistanceCritical.unique_detPair_or_forall_intersects_sup_edge`).
  - Edge-maximal corollaries (`IsEdgeMaximalDistanceCritical.connected`, `IsEdgeMaximalDistanceCritical.mem_involvedInDetPair_of_not_adj`, `IsEdgeMaximalDistanceCritical.isClique_compl_involvedInDetPair`).
- **`Papers/arxiv_2405_09656/Products.lean`** — Section 4:
  - Lemmas `\label{cartesianprod}` (`IsDistanceCritical.boxProd_left`, `IsDistanceCritical.boxProd_right`), `\label{tensorprod}` (`IsDistanceCritical.tensorProd`), and `\label{strongprod}` (`IsDistanceCritical.strongProd`), together with sharpness counterexamples $C_5 \times C_4$ and $C_5 \boxtimes C_4$.
- **`Papers/arxiv_2405_09656/MaxDegree.lean`** — Section 5, Part 1 (`\label{sec:extremal}`, lines 296–418):
  - Figure `\label{fig:maxC8}` (`maxCycleEightGraph`, `isEdgeMaximalDistanceCritical_maxCycleEightGraph`).
  - Lemma `\label{lem:minedges}` (`IsDistanceCritical.card_le_card_edgeFinset`, `card_edgeFinset_cycleGraph_of_five_le`).
  - Lemma `\label{lem:maxdegree}` and Figure `\label{fig:maxdegree}` (`IsDistanceCritical.maxDegree_le_card_sub_four`, `exists_isDistanceCritical_maxDegree_eq_sub_four`, `IsDistanceCritical.maxDegree_eq_two_of_card_eq_five`).
- **`Papers/arxiv_2405_09656/RegularGraphs.lean`** — Section 5, Part 2 (`\label{sec:extremal}`, lines 419–435):
  - Lemma `\label{lem:regular}` (`IsDistanceCritical.le_regularBound_of_isRegularOfDegree`, `exists_isDistanceCritical_isRegularOfDegree_regularBound`, `isGreatest_isRegularOfDegree_isDistanceCritical`), using `SimpleGraph.mulCayley` on `DihedralGroup (2 * m + 4)` (`dihCayleyGraph`) and `SimpleGraph.graphPower` on `cycleGraph`, plus `antipodalCyclePowerTwelve` (`not_isDistanceCritical_antipodalCyclePowerTwelve`).
- **`Papers/arxiv_2405_09656/GammaConstruction.lean`** — Section 5, Part 3 (`\label{sec:extremal}`, lines 484–622, 640–642):
  - Construction of $\Gamma'_m(G)$ (`gammaPrimeGraph`) and $\Gamma_m$ (`gammaGraph`, Figure `\label{fig:G5}`), distance criticality (`isDistanceCritical_gammaPrimeGraph`, `isDistanceCritical_gammaGraph`), clique number $\binom{m}{2}$ (`cliqueNum_gammaGraph`), and exact edge count (`card_edgeFinset_gammaGraph`).
- **`Papers/arxiv_2405_09656/ExtremalDensity.lean`** — Section 5, Part 4 (`\label{sec:extremal}`, lines 614–653):
  - Theorem `\label{thm:clique_density}` (`IsDistanceCritical.sqrt_two_mul_cliqueNum_add_one_sub_one_le`, `isTheta_sub_maxCliqueNumDC`).
  - Theorem `\label{thm:embed_any_G}` (`exists_gammaPrime_isDistanceCritical_embedding`, `exists_isDistanceCritical_isIndContained`).
  - Theorem `\label{thm:edge-density}` (`IsDistanceCritical.card_le_card_edgeFinset_compl`, `IsDistanceCritical.graphEdgeDensity_le_one_sub`, `isBigO_one_sub_maxEdgeDensityDC_inv_sqrt`, `isBigO_inv_one_sub_maxEdgeDensityDC`, `edge_density_bounds_maxEdgeDensityDC`).
