# Simplicial Complexes in Network Intrusion Profiling (`arXiv:2408.09788v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Simplicial complexes in network intrusion profiling* (`main.tex`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) without custom axioms or external axiomatized theorems.

## Source & Attribution

- **Title**: *Simplicial complexes in network intrusion profiling*
- **Author(s)**: Mandala von Westenholz, Martin Atzmueller, Tim Römer
- **Copyright**: Copyright © 2024 Mandala von Westenholz, Martin Atzmueller, Tim Römer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.09788v1 (`arXiv:2408.09788v1`, published 2024-08-19); arXiv math.AC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Complete coverage under standard Lean axioms**: Every compiled definition, lemma, proposition, theorem, corollary, continuous SI differential equation, discrete synthetic-data construction step, worked example, empirical centrality table calculation, and Outlook feature in `main.tex` is formalized in `namespace Papers.arxiv_2408_09788`.
- **Repaired source statements**: Several claims and calculations in `main.tex` do not hold literally as printed under the paper's standing assumptions (Section 3 Lemma 3.6(ii) for $\deg_L^0(v)$, Section 4 Lemma 4.5 and Theorem 4.6 on $(p,p)$-degree anti-monotonicity and the maximal degree centrality bound, Example 4.7, Example 4.12 on closeness centrality, Example 4.19 swapped adjacency matrices, Section 5 Equation (11) susceptible closed form, and Section 5 Tables 1–3 arithmetic/column entries). The main modules prove faithful repairs (including sharp LYM/Sperner and exponential bounds for maximal degree centrality), while `ErrataCounterexamples.lean` ships compiling counterexamples on canonical carriers for every discrepancy; see [Formalization Notes](#formalization-notes).
- **Reduced 20-vertex congress network**: Section 5 visualizes the 20-vertex graph in `20vertices_wo_attackers.jpg` and `20vertices.jpg` without a tabulated edge list in the LaTeX source. Accordingly, `SIModel.lean` and `Preliminaries.lean` formalize the general discrete SI step (`IsSIAlgStep`) and the $d_5$ Vietoris–Rips clique equivalence (`closedVietorisRips_distExchangeIndicator_eq_cliqueComplex`), and `Patterns.lean` formalizes the full tabular data, threshold feature definitions, printed indicator column discrepancies, and exact `gainQuality` values of Tables 1–3.

## Module Map

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| [`Preliminaries.lean`](Papers/arxiv_2408_09788/Preliminaries.lean) | Sec. 2 | `IsKSimplex`, `simplicialDim` + `AbstractSimplicialComplex.dimension` bridge, `thresholdGraph`, `closedVietorisRips`, `closedVietorisRips_eq_cliqueComplex`, metrics `distEuclid` ($d_1$) through `distExchangeIndicator` ($d_5$), and `exampleComplex` with its $\mathbb{R}^2$ Vietoris–Rips realization |
| [`Adjacency.lean`](Papers/arxiv_2408_09788/Adjacency.lean) | Sec. 3 | `UpperAdj`, `StrictUpperAdj`, `upperDeg`, `hpUpperDeg`, `strictHpUpperDeg`, `maxUpperDeg`, `pUpperAdjGraph`, `LowerAdj`, `StrictLowerAdj`, `lowerDeg`, `SimplicialAdj`, `adjDeg`, `MaxSimplicialAdj`, `maxAdjDeg`, `maxSimplicialDeg`, Examples 3.2 & 3.4, `graphAdj_iff_upperAdj_one`, and vertex lemmas (`lowerDeg_vertex_zero_eq`, `adjDeg_vertex_zero`, `maxSimplicialDeg_vertex_eq`) |
| [`DegreeClosenessCentrality.lean`](Papers/arxiv_2408_09788/DegreeClosenessCentrality.lean) | Sec. 4 (degree & closeness) | `degreeCentrality`, `maxDegreeCentrality`, `ppDegreeCentrality`, `strictPpDegreeCentrality`, `degreeCentrality_le_sum_choose`, `degreeCentrality_le_ppDegreeCentrality_mul` + `remarkComplex`, repaired `ppDegreeCentrality_mul_choose_le`, Sperner/LYM bound `maxDegreeCentrality_le_choose_half`, `IsPConnected`, `pDist`, `MixedPWalk`, `mixedPDist`, `closenessCentrality`, `maxClosenessCentrality`, `maxClosenessCentrality_le`, and worked examples `exaDegreeLeft`, `exaDegreeRight`, `exaDegreeRightPlusLeaf` |
| [`EigenvectorCentrality.lean`](Papers/arxiv_2408_09788/EigenvectorCentrality.lean) | Sec. 4 (eigenvector) | `isIrreducible_adjMatrix_iff_connected`, `existsUnique_unit_nonneg_eigenvector_adjSpectralRadius`, `IsPUpperConnected`, `pAdjacencyMatrix`, `existsUnique_unit_nonneg_eigenvector_pAdjacencyMatrix`, `eigenvectorCentrality`, `maxEigenvectorCentrality`, `eigenvectorCentrality_eq_inv_mul_sum`, `eigenvectorCentrality_cliqueComplex_one`, and `exaEigComplex` ranking reversal |
| [`SIModel.lean`](Papers/arxiv_2408_09788/SIModel.lean) | Sec. 5 (SI model) | `siRate`, `avgVertexDegree`, `siInfected`, repaired `siSusceptible`, `siInfected_add_siSusceptible_eq`, `hasDerivAt_siInfected`, `hasDerivAt_siSusceptible`, `siInfected_eq_of_hasDerivAt`, `tendsto_siInfected_atTop`, `tendsto_siSusceptible_atTop`, `siFrontier`, `IsSIAlgStep`, and congress-20 constants |
| [`Patterns.lean`](Papers/arxiv_2408_09788/Patterns.lean) | Sec. 5 (patterns & Tables 1–3), Sec. 6 | `featureIndicator`, `IsPatternTrue`, `patternSupport`, `vertexDataset`, `targetShare`, `baseTargetShare`, `paramQuality` (`gainQuality`, `binomialQuality`, `piatetskyShapiroQuality`), threshold features, Tables 1–3 (`congressTable1_gainQuality`, `congressTable2_gainQuality`, `congressTable3_gainQuality`, `congressTable3_table_errata`), and Section 6 Outlook features (`maxVertexFacetDim`, `maxVertexSimplexCentrality`, `outlookFacetDimFeature`, `outlookMaxClosenessFeature`, `outlookMaxEigenvectorFeature`) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2408_09788/ErrataCounterexamples.lean) | All | Canonical-carrier counterexamples `erratum_exampleComplex_dist_d1` through `erratum_tables_1_to_3` verifying every discrepancy under standing assumptions |
| [Formalization Notes](#formalization-notes) | All | Detailed record of source statement discrepancies, Lean counterexamples, and repaired theorems |

## Upstream Carriers Reused

- `AbstractSimplicialComplex` (`Mathlib.AlgebraicTopology.SimplicialComplex.Basic`)
- `AbstractSimplicialComplex.dimension` (`TauCeti.AlgebraicTopology.SimplicialComplex.Dimension`)
- `AbstractSimplicialComplex.oneSkeleton`, `SimpleGraph.cliqueComplex`, `AbstractSimplicialComplex.vietorisRipsComplex` (`PaperLib.AlgebraicTopology.SimplicialComplex.{CliqueComplex,MetricComplex}`)
- `SimpleGraph.edist` (`Mathlib.Combinatorics.SimpleGraph.Metric`) and `Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose` (`Mathlib.Combinatorics.SetFamily.LYM`)
- `Matrix.IsIrreducible.exists_pos_eq_smul_of_mulVec_eq_smul` (`TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible`) and `SimpleGraph.Connected.exists_pos_unit_eigenvector_adjSpectralRadius` (`PaperLib.Combinatorics.SpectralGraph.SpectralRadius`)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2408_09788
lake exe axioms --module Papers.arxiv_2408_09788
```

## Formalization Notes

This document records mathematical and computational discrepancies identified while formalizing Mandala von Westenholz, Martin Atzmueller, and Tim Römer, *Simplicial complexes in network intrusion profiling* (`main.tex`, `arXiv:2408.09788v1`). Every item below fails under the paper's standing assumptions, is witnessed by a compiling counterexample on canonical carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2408_09788/ErrataCounterexamples.lean) under standard Lean axioms, and has a sharp or corrected counterpart proved in the corresponding section module.

### 1. Euclidean Distance in Example 2.6 (`main.tex:442`)

- **Compiled claim (`main.tex:440–443`)**: Reconsidering Example 2.2 (`main.tex:306–384`, whose TikZ embedding at `main.tex:327–331` assigns $x_1 = (1, 0)$ and $x_2 = (2.5, 0.5)$), the source writes $d_1(x_1, x_2) = \sqrt{10}/4$.
- **Discrepancy**: For $x_1 = (1, 0)$ and $x_2 = (2.5, 0.5)$ (the same coordinates giving the printed $d_2(x_1, x_2) = 3/2$ and $d_3(x_1, x_2) = 2$), $\|x_2 - x_1\|_2 = \sqrt{1.5^2 + 0.5^2} = \sqrt{10}/2 \neq \sqrt{10}/4$.
- **Counterexample & repair**: `erratum_exampleComplex_dist_d1` (`ErrataCounterexamples.lean`) and `exampleComplex_dist_d1` (`Preliminaries.lean`).

### 2. Zeroth Lower Degree of a Vertex in Lemma 3.6(ii) (`main.tex:571, 580`)

- **Compiled claim (Lemma 3.6(ii), `main.tex:571`)**: For any vertex $v \in \Delta$, $\deg_L^0(v) = 0 = \deg_A^0(v)$, arguing at `main.tex:580` that $v$ is not $0$-lower adjacent to itself.
- **Discrepancy**: By Definition 3.3 (`main.tex:496–508`), $\deg_L^0(\{v\})$ counts all simplices $\sigma \in \Delta$ with $\sigma \neq \{v\}$ sharing a $0$-face with $\{v\}$, i.e., every higher-dimensional simplex $\sigma \in \Delta$ containing $v$. Whenever $v$ is not isolated (even with $0 \le 0 \le \dim \Delta - 1$), $\deg_L^0(\{v\}) > 0$. Specifically, on `(⊤ : AbstractSimplicialComplex (Fin 2))` ($\dim = 1$), $\deg_L^0(\{0\}) = 1 \neq 0$, and on `exampleComplex` ($\dim = 2$), $\deg_L^0(\{1\}) = 6 \neq 0$. Note that $\deg_A^0(\{v\}) = 0$ and $\deg^*(\{v\}) = \deg_U^*(\{v\})$ remain true unconditionally.
- **Counterexample & repair**: `erratum_lem_properties_vertex_ii` (`ErrataCounterexamples.lean`) and `lowerDeg_vertex_zero_eq`, `adjDeg_vertex_zero`, `maxSimplicialDeg_vertex_eq` (`Adjacency.lean`).

### 3. Anti-Monotonicity of $(p,p)$-Degree Centrality in Lemma 4.5 (`main.tex:655–662`)

- **Compiled claim (Lemma 4.5, `main.tex:657`)**: $c_\sigma^{D^{(p,p)}} \le c_\sigma^{D^{(q,q)}}$ for all $1 \le q \le p$ and every vertex $\sigma \in \Delta$.
- **Discrepancy**: Although each $p$-simplex containing $\sigma$ has a $q$-face containing $\sigma$, that map is not injective: distinct $p$-simplices can share the same $q$-face. On the $4$-simplex `(⊤ : AbstractSimplicialComplex (Fin 5))` ($\dim = 4$, $1 \le 1 \le 2 \le 4$), vertex $0$ satisfies $c_0^{D^{(1,1)}} = \binom{4}{1} = 4 < 6 = \binom{4}{2} = c_0^{D^{(2,2)}}$.
- **Counterexample & repair**: `erratum_lem_degree_centrality` (`ErrataCounterexamples.lean`) and the double-counting/binomial bounds `ppDegreeCentrality_mul_choose_le`, `ppDegreeCentrality_le_choose`, and `ppDegreeCentrality_pos_of_le` (`DegreeClosenessCentrality.lean`).

### 4. Maximal Degree Centrality Upper Bound in Theorem 4.6 (`main.tex:666–689`)

- **Compiled claim (Theorem 4.6, Equation (4), `main.tex:669`)**: For every vertex $\sigma \in \Delta$, $c_\sigma^{D^*} \le c_\sigma^{D^{(1,1)}} \cdot \dim \Delta$.
- **Discrepancy**: The final step at `main.tex:682` relies on Lemma 4.5 above. On `((⊤ : AbstractSimplicialComplex (Fin 7)).skeleton 2)` (the $2$-skeleton of the $6$-simplex, $\dim \Delta = 2$), vertex $0$ has $6$ incident edges, $0$ maximal edges, and $\binom{6}{2} = 15$ maximal triangles, giving $c_0^{D^*} = 15 > 12 = 6 \cdot 2 = c_0^{D^{(1,1)}} \cdot \dim \Delta$.
- **Counterexample & repair**: `erratum_eq_computational_efford_degree_centrality` (`ErrataCounterexamples.lean`); `DegreeClosenessCentrality.lean` proves the conditional repair `maxDegreeCentrality_le_mul_of_le` (when $c_v^{D^{(p,p)}} \le c_v^{D^{(1,1)}}$) together with the unconditional Sperner/LYM bound `maxDegreeCentrality_le_choose_half` ($c_v^{D^*} \le \binom{c_v^{D^{(1,1)}}}{\lfloor c_v^{D^{(1,1)}}/2 \rfloor}$) and `maxDegreeCentrality_le_two_pow_sub_one` ($c_v^{D^*} \le 2^{c_v^{D^{(1,1)}}} - 1$).

### 5. Degree Bound Arithmetic in Example 4.7 (`main.tex:704`)

- **Compiled claim (Example 4.7, `main.tex:704`)**: For the right simplicial complex `exaDegreeRight` in Figure 2 (`main.tex:708–790`), the text writes $c_{\sigma_2}^{D^*} \le 2 \cdot c_{\sigma_1}^{D^{(1,1)}} = 12$.
- **Discrepancy**: Vertex $\sigma_2$ has $8$ incident edges in the right complex (while $\sigma_1$ in the left tetrahedron has $3$ incident edges), so $2 \cdot c_{\sigma_2}^{D^{(1,1)}} = 2 \cdot 8 = 16 \neq 12$ and $2 \cdot c_{\sigma_1}^{D^{(1,1)}} = 2 \cdot 3 = 6 \neq 12$.
- **Counterexample & repair**: `erratum_exa_degree_centrality_bound` (`ErrataCounterexamples.lean`) and `exaDegree_comparison` (`DegreeClosenessCentrality.lean`).

### 6. Closeness Centrality Formula and Leaf Extension in Example 4.12 (`main.tex:853–864`)

- **Compiled claim (Example 4.12, `main.tex:850–866`)**: Evaluating Definition 4.10 (`main.tex:818–822`, $c_\sigma^{C^p} = \bigl(\sum_{\tilde{\sigma} \neq \sigma} d_p(\sigma, \tilde{\sigma})\bigr)^{-1}$) on vertex $\sigma_3$ of the right complex from Example 4.7, `main.tex:853` prints $c_3^{C^1} = 2\frac{1}{1} + 6\frac{1}{2} = c_3^{C^2}$ ($= 5$), and `main.tex:855–861` states that after attaching a new leaf vertex to $\sigma_3$ by an edge to form $\Delta_1$, "$c_3^{C^2}$ still equals to its old value."
- **Discrepancy**: First, `main.tex:853` computes the harmonic closeness sum $\sum_{\tilde{\sigma} \neq \sigma} 1/d_p(\sigma, \tilde{\sigma}) = 5$ rather than Definition 4.10, under which $c_3^{C^1} = c_3^{C^2} = 1/14$. Second, the new leaf vertex in $\Delta_1$ lies in no $2$-simplex, so $d_2(\sigma_3, v_{\mathrm{leaf}}) = \infty$ under $p$-upper-adjacency walks and $c_3^{C^2} = 0 \neq 1/14$ in $\Delta_1$ (and under the mixed-walk convention `MixedPWalk`, a detour through the $2$-connected component increases the denominator, lowering $c_3^{C^2}$ as well).
- **Counterexample & repair**: `erratum_exa_closeness_centrality_formula` (`ErrataCounterexamples.lean`), together with `closenessCentrality_exaDegreeRight_one`, `harmonicCloseness_exaDegreeRight`, `closenessCentrality_exaDegreeRightPlusLeaf_two`, and `maxClosenessCentrality_exaDegreeRightPlusLeaf_lt` (`DegreeClosenessCentrality.lean`).

### 7. Swapped Adjacency Matrices and TikZ Graph in Example 4.19 (`main.tex:969–1053`)

- **Compiled claim (Example 4.19, `main.tex:973–1053`)**: The paper displays Figure 3, prints $A_1$ (`main.tex:1028–1036`, without entry $(1,6)$) as the $1$-adjacency matrix and $A_2$ (`main.tex:1037–1045`, with entry $(1,6) = 1$) as the $2$-adjacency matrix, and lists $v_1 \approx (1.33, 1.70, 1, 1.70, 1.12, 1.33, 1)$ for $A_1$ and $v_2 \approx (1, 1.81, 1, 1.81, 1.29, 1, 1)$ for $A_2$.
- **Discrepancy**: Every $2$-simplex containing two vertices provides a $1$-face containing them, so $A_2 \le A_1$ entrywise must hold for any simplicial complex; here `exaEigMatA2 0 5 = 1 > 0 = exaEigMatA1 0 5`. The matrix labels $A_1$ and $A_2$ are swapped relative to $(p = 1, p = 2)$ and to the corresponding minimum-entry-normalized Perron eigenvectors $(v_1, v_2)$ (`v_1` is the eigenvector of `exaEigMatA2` for $p = 1$ with $\lambda \approx 3.031$, and `v_2` is the eigenvector of `exaEigMatA1` for $p = 2$ with $\mu \approx 2.814$, consistent with $c_6^{E^1} > c_6^{E^2}$ and $c_4^{E^2} > c_4^{E^1}$ at `main.tex:1052`). In addition, the TikZ drawing (`main.tex:1009–1020`) draws $\{\sigma_1, \sigma_6\}$ (`(A) to (J)`), draws a spurious edge $\{\sigma_1, \sigma_4\}$ (`(A) to (G)`), and omits $\{\sigma_1, \sigma_2\}$ (commented out at `main.tex:1010`) and $\{\sigma_2, \sigma_4\}$.
- **Counterexample & repair**: `erratum_exa_eigenvector_centrality_matrices` (`ErrataCounterexamples.lean`), and `exaEigComplex`, `pAdjacencyMatrix_exaEigComplex_one`, `pAdjacencyMatrix_exaEigComplex_two`, `exaEigComplex_eigenvectorCentrality_witness` (`EigenvectorCentrality.lean`).

### 8. Susceptibles Closed Form in the SI Model (`main.tex:1243, 1248`)

- **Compiled claim (Equation (11), `main.tex:1243`)**: Following $g(t) = N / (1 + (N/g(0) - 1)e^{-rt})$, the paper writes $f(t) = N / (1 + (N/g(0) - 1)e^{rt})$.
- **Discrepancy**: Reusing the infected coefficient $(N/g(0) - 1) = (N - g(0))/g(0)$ instead of its reciprocal $g(0)/(N - g(0)) = N/f(0) - 1$ makes $f_{\mathrm{paper}}(0) = g(0)$ rather than $N - g(0)$, violating conservation Equation (7) ($f(t) + g(t) = N$) whenever $2g(0) \neq N$. For the paper's congress-20 parameters $N = 20, g(0) = 4$, `siSusceptiblePaper 20 4 1 0 = 4 ≠ 16` and `siInfected 20 4 1 0 + siSusceptiblePaper 20 4 1 0 = 8 ≠ 20`.
- **Counterexample & repair**: `erratum_si_susceptibles_formula` (`ErrataCounterexamples.lean`), and `siSusceptible`, `siInfected_add_siSusceptible_eq`, `hasDerivAt_siSusceptible`, `siSusceptible_eq_of_hasDerivAt`, `siSusceptiblePaper_counterexample` (`SIModel.lean`).

### 9. Tables 1–3 Quality Calculations and Column Entries (`main.tex:1296, 1350, 1375, 1415, 1440–1482`)

- **Compiled claims & discrepancies**:
  - **Table 1 (`main.tex:1296, 1350`)**: `main.tex:1296` mislabels the $t_2$-patterns as $p_3, p_4, p_5$ instead of $p_4, p_5, p_6$. At `main.tex:1350`, $q_{t_1}^0(p_3) = 9^0 \cdot (5/9 - 13/20) = -17/180$, whereas the source prints $+17/180$ without the minus sign.
  - **Table 2 (`main.tex:1375, 1415`)**: Row `0` prints $p_5 = 1$ even though $c^{(E^2)}(0) = 1.279 \le 2.5$. At `main.tex:1415`, the pattern $p_3 = (c^{(E^3)} < 2)$ excludes rows `8, 13, 17` (`2` non-attackers and `1` attacker), leaving `11` non-attackers among `17` support vertices, so $q_{t_1}^0(p_3) = 17^0 \cdot (11/17 - 13/20) = -1/340$ rather than $12/17 - 13/20 = 19/340$.
  - **Table 3 (`main.tex:1440–1482`)**: The printed `attacker?` / `non-attacker?` columns (`14` / `6`) conflict with Tables 1–2 (`7` / `13`) and with the `13/20` and `7/20` base shares used at `main.tex:1481–1482` (`gainQuality` on Table 3's own printed target columns would yield `-3/10` and `-1/5`). The printed `p_1` and `p_2` columns are swapped relative to `main.tex:1429, 1433`, with printed `p_1` placing `1` at vertices `9` ($0.027$) and `19` ($0.025$). Using Table 1's target partition, strict $p_2 = (c^{C^1} > 0.027)$ has support `12` with `5` attackers (`gainQuality = 5/12 - 7/20 = 1/15`), whereas `main.tex:1482` reports `13^0 \cdot (6/13 - 7/20) = 29/260` (which corresponds to non-strict $c^{C^1} \ge 0.027$).
- **Counterexamples & verified values**: `erratum_tables_1_to_3` (`ErrataCounterexamples.lean`) and `congressTable1_gainQuality`, `congressTable2_row0_p5_erratum`, `congressTable2_gainQuality`, `congressTable3_gainQuality`, `congressTable3_table_errata` (`Patterns.lean`).

*(Editorial note: In Section 6 Outlook item (iii), `main.tex:1502–1503` writes "Maximal eigenvector-centrality of a vertex $\sigma$ is higher than $k$" beside the symbol $c_\sigma^{C^*}$ instead of $c_\sigma^{E^*}$; `Patterns.lean` formalizes both `outlookMaxClosenessFeature` and `outlookMaxEigenvectorFeature`. At `main.tex:1481–1482`, $i_p$ is written without the superscript $0$ on the left of $3^0 \cdot (\dots)$ and $13^0 \cdot (\dots)$.)*
