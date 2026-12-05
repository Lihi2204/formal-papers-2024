# Formalization of `arXiv:2407.07424`: Further Results and Questions on $S$-Packing Coloring of Subcubic Graphs

## Formalization Notes

The notes below record two localized discrepancies identified while formalizing the proof of Theorem 1 in Maidoun Mortada and Olivier Togni, *Further results and questions on $S$-packing coloring of subcubic graphs* (`arXiv:2407.07424v1`, compiled source `main.tex`), together with a verified counterexample and adjusted formulations preserving Theorem 1.

### 1. Claim 2 (Section 2, `main.tex` lines 327–340)

- **Source statement (`arXiv:2407.07424`, Section 2, Claim 2)**:
  > Each bad mid vertex has no bad sibling. Besides, each bad $2$-vertex and weak bad $3$-vertex has at most one bad sibling.

- **Note**:
  The first sentence holds (`midBadThree_no_badSibling` in `Papers/arxiv_2407_07424/OneSaturatedClaim12.lean`), and every bad $2$-vertex or weak bad $3$-vertex has at most one *non-adjacent* bad sibling (`badTwo_at_most_one_nonadj_badSibling` and `weakBadThree_badSiblings_adj`). However, a weak bad $3$-vertex $u$ (or a bad $2$-vertex $u$) can have **two adjacent bad siblings** $v$ and $w$ ($vw \in E(G)$) with distinct common fathers $x \ne y$ in $S$. In the proof of Claim 2 (`main.tex` lines 338–339), the set $S' = (S \setminus (N(v) \cup N(w))) \cup \{u, v, w\}$ is claimed to be independent, which fails when $vw \in E(G)$.

- **Counterexample (`errata_claim12_counterexample`)**:
  In `Papers/arxiv_2407_07424/Defs.lean` (`errataClaim12Graph`) and `Papers/arxiv_2407_07424/OneSaturatedClaim12.lean` (`errataClaim12IndepSet`, `errata_claim12_counterexample`), consider the $6$-vertex $1$-saturated subcubic graph $G$ on $\{0, 1, 2, 3, 4, 5\}$ with edges
  $$\{01, 02, 03, 23, 14, 15, 45\}$$
  (two triangles $\{0, 2, 3\}$ and $\{1, 4, 5\}$ joined by the bridge $01$) and minimum degree $\delta(G) = 2$. The independent set $S = \{1, 2\}$ has scaled weight $20\phi(S) = 20 + 7 = 27$ (i.e., $\phi(S) = 1 + 0.35 = 1.35$, since vertex $1$ is a $3$-vertex adjacent to the $3$-vertex $0$ and vertex $2$ has degree $2$), which is maximum among all independent sets of $G$, and minimizes $\theta(S) = 1$ (since $G[\overline{S}]$ consists of the single maximal $\mathcal{P}_2$ path $3 - 0$ and the maximal $\mathcal{P}_1$ path $4 - 5$). Here:
  - Vertex $0 \in \overline{S}$ has degree $3$ and lies on the $\mathcal{P}_2$ path $3 - 0$, so $0$ is a weak bad $3$-vertex.
  - Vertex $2 \in S$ is a common father of $0$ and $3$, and vertex $1 \in S$ is a common father of $0$, $4$, and $5$.
  - Vertices $4$ and $5$ are adjacent bad $2$-vertices on the $\mathcal{P}_1$ path $4 - 5$, and neither is adjacent to $0$; hence $4$ and $5$ are two distinct bad siblings of the weak bad $3$-vertex $0$.

- **Adjusted formulation (`badSibling_adj_of_ne`)**:
  Any two distinct bad siblings $v \ne w$ of a bad vertex $u$ on a maximal path of type $\mathcal{P}_1$ or $\mathcal{P}_2$ are adjacent ($vw \in E(G)$); in particular, they form the two endpoints of a common $\mathcal{P}_1$ path (`badSibling_adj_of_ne` in `Papers/arxiv_2407_07424/OneSaturatedClaim12.lean`). Moreover, every bad $2$-vertex has at most one bad sibling overall unless it is adjacent to a mid bad $3$-vertex on a $\mathcal{P}_3$ path (`badTwo_badSibling_adj_of_ne`), and a weak bad $3$-vertex has at most two bad siblings (at most one per father in $S$).

### 2. Claim 4(3) (Section 2, `main.tex` lines 365, 374)

- **Source statement (`arXiv:2407.07424`, Section 2, Claim 4(3))**:
  > We have $\operatorname{dist}(u, v) > 3$ whenever $u$ and $v$ satisfy one of the following: ... (3) $u$ is a bad mid vertex and $v$ is a sib of $B'$.

- **Note**:
  The proof of Claim 4(3) (`main.tex` line 374) invokes Claim 2 to deduce that a father of a sib $v$ of $B'$ cannot be adjacent to a bad neighbor $w$ of a mid bad $3$-vertex $u$. Because Claim 2 does not rule out adjacent bad siblings, a $3$-sib $v$ of $B'$ can share a father $f \in S$ with a bad $2$-vertex $w$ adjacent to $u$ on a $\mathcal{P}_3$ path, placing $v$ at distance $3$ from $u$ via the path $u - w - f - v$.

- **Adjusted formulation (`claim14_dist_gt_three` and Theorem 1 partition in `OneSaturated1133.lean`)**:
  - For every mid bad $3$-vertex $u$ and every **$2$-sib** $v$ of $B'$, $\operatorname{dist}_G(u, v) > 3$ holds unconditionally (`claim14_dist_gt_three` Part 3 in `Papers/arxiv_2407_07424/OneSaturatedClaims13to15.lean`).
  - For a **$3$-sib** $v$ of $B'$ at distance $\le 3$ from a mid bad $3$-vertex $u$ (via $u - w - f - v$), in the $(1, 1, 3, 3)$-packing coloring partition $(C_1, C_2, C_3, C_4)$ constructed in `Papers/arxiv_2407_07424/OneSaturated1133.lean`, such a $3$-sib $v$ is either placed in $C_1$ (when $v$ is at distance $> 3$ from every lonely vertex of $B'$) or handled as a swapped sib (`isSwappedSib v`): $v$ moves into $C_3$, its bad neighbor $\operatorname{badNbr}(v)$ (`badNbr G S v`, via `isSwappedNbr`) enters $C_2$, and its sibling $v' = \operatorname{sibOf}(v) \in B'$ enters $C_1$ (at distance $> 3$ from every lonely vertex of $B'$ and from every mid bad $3$-vertex, via `sib_near_midBadThree_other_far`). This restores $\operatorname{dist}_G(x, y) > 3$ for all distinct $x, y \in C_2$ and completes the proof of Theorem 1 (`isPackingColorable_one_one_three_three_of_isSaturatedSubcubic_one`).

## Source & Attribution

- **Title**: *Further results and questions on S-packing coloring of subcubic graphs*
- **Author(s)**: Maidoun Mortada, Olivier Togni
- **Copyright**: Copyright © 2025 Maidoun Mortada, Olivier Togni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07424 (`arXiv:2407.07424v1`, sole arXiv version); DOI: https://doi.org/10.1016/j.disc.2024.114376; *Discrete Mathematics* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, structural claims, lemmas, theorems, sharpness constructions, and open problems of Maidoun Mortada and Olivier Togni, *Further results and questions on $S$-packing coloring of subcubic graphs* (`arXiv:2407.07424v1`, compiled LaTeX source `main.tex`). Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Two localized proof-claim issues in the proof of Theorem 1 (Claim 2 and Claim 4(3)) are documented in `## Formalization Notes` together with a verified counterexample (`errata_claim12_counterexample`) and adjusted formulations that preserve Theorem 1.

## Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_2407_07424` and build on canonical `SimpleGraph` carriers (`SimpleGraph.IsPackingColoring`, `SimpleGraph.IsPackingColorable`, `SimpleGraph.packingChromaticNumber` in `PaperLib.Combinatorics.SimpleGraph.PackingColoring`, `SimpleGraph.graphPower` in `PaperLib.Combinatorics.SimpleGraph.DistancePower`, Brooks' theorem in `PaperLib.Combinatorics.SimpleGraph.Brooks`, degeneracy in `PaperLib.Combinatorics.SimpleGraph.Degeneracy`, and maximum average degree in `PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree`):

- [`Papers/arxiv_2407_07424.lean`](Papers/arxiv_2407_07424/): Root umbrella importing all modules of the formalization.
- [`Papers/arxiv_2407_07424/Defs.lean`](Papers/arxiv_2407_07424/Defs.lean): Section 1 definitions (`IsSecondNeighbor`, `IsSubcubic`, `IsKVertex`, `IsHeavyVertex`, `IsSaturatedSubcubic`, `IsHeavySaturatedSubcubic`, `subdivisionGraph`), open problems (`SubcubicPacking1122Problem`, `SubcubicPacking122222Problem`, `SubcubicSubdivisionPackingFiveProblem`, `OneSaturatedPacking1134Problem`), and named graphs (`subdividedPrismGraph`, `fig2LeftGraph`, `fig2RightGraph`, `fig3Graph`, `fig4LeftGraph`, `fig4RightGraph`, `twoK3BridgeGraph`, `errataClaim12Graph`).
- [`Papers/arxiv_2407_07424/OneSaturatedWeights.lean`](Papers/arxiv_2407_07424/OneSaturatedWeights.lean): Section 2 weight function $\phi$, maximum weighted independent sets (`IsMaxWeightIndepSet`), $\mathcal{P}_1/\mathcal{P}_2/\mathcal{P}_3$ path-vertex characterizations (`IsBadTwo`, `IsWeakBadThree`, `IsMidBadThree`, `IsBadVertex`, `IsP12Vertex`), $\theta$-minimality (`IsOptimalIndepSet`), and father/sibling relations (`IsFather`, `AreSiblings`, `IsBadSibling`).
- [`Papers/arxiv_2407_07424/OneSaturatedClaim12.lean`](Papers/arxiv_2407_07424/OneSaturatedClaim12.lean): Section 2 Claim 1 (`claim11_no_adj_three_vertices_in_compl`), the verified counterexample to Claim 2 (`errata_claim12_counterexample`), and the amended Claim 2 (`midBadThree_no_badSibling`, `badTwo_at_most_one_nonadj_badSibling`, `weakBadThree_badSiblings_adj`, `badSibling_adj_of_ne`).
- [`Papers/arxiv_2407_07424/OneSaturatedClaims13to15.lean`](Papers/arxiv_2407_07424/OneSaturatedClaims13to15.lean): Section 2 bad sets (`IsBadSet`), lonely vertices and sibs (`IsLonelyIn`, `IsSibIn`, `gammaCount`), Claim 3 (`claim13_lonely_dist`), the $B \mapsto B'$ replacement (`replaceLonelyThree`, `replaceLonelyThree_spec`), Claim 4 (`claim14_dist_gt_three`), and Claim 5 (`claim15_twin_dist_lonely`).
- [`Papers/arxiv_2407_07424/OneSaturated1133.lean`](Papers/arxiv_2407_07424/OneSaturated1133.lean): Section 2 minimum-degree-two case via Brooks' theorem on $G^3$ and the $(1, 1, 3, 3)$-packing coloring partition proof of **Theorem 1** (`isPackingColorable_one_one_three_three_of_isSaturatedSubcubic_one`).
- [`Papers/arxiv_2407_07424/OneSaturated12222.lean`](Papers/arxiv_2407_07424/OneSaturated12222.lean): Section 3 $2$-vertex suppression (`suppressTwoVertex`), **Lemma 1** (`no_adj_two_vertices_of_min_counterexample_12222`), degeneracy of $3$-vertices in $G^2$ (`isSubgraphDegenerate_three_vertices_graphPower_two`), and **Theorem 2** (`isPackingColorable_one_two_four_of_isSaturatedSubcubic_one`).
- [`Papers/arxiv_2407_07424/HeavyZeroSaturatedLemma2.lean`](Papers/arxiv_2407_07424/HeavyZeroSaturatedLemma2.lean): Section 3 minimum-order `(3, 0)`-saturated subcubic counterexample definition (`IsMinCounterexample122222`), structural preservation under deletion and $2$-vertex suppression, and **Lemma 2** (`no_adj_two_vertices_of_min_counterexample_122222`).
- [`Papers/arxiv_2407_07424/HeavyZeroSaturated.lean`](Papers/arxiv_2407_07424/HeavyZeroSaturated.lean): Section 3 **Claim 6** (`three_vertex_at_most_one_two_neighbor_of_min_counterexample_122222`), Figure 4 $(1, 2^5)$-packing colorings, and **Theorem 3** (`isPackingColorable_one_two_five_of_isHeavySaturatedSubcubic_zero`).
- [`Papers/arxiv_2407_07424/Witnesses.lean`](Papers/arxiv_2407_07424/Witnesses.lean): Section 1 & Section 4 subdivision link (`isPackingColorable_subdivisionGraph_of_one_one_two_two`, `packingChromaticNumber_subdivisionGraph_le_five_of_one_one_two_two`), subdivided prism maximum average degree (`thirty_div_eleven_lt_maxAverageDegree_subdividedPrismGraph`), and sharpness witnesses for Figures 1–4 and Table 1.
