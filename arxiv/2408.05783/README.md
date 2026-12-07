# Exact Double Domination in Subdivision, Mycielskian and Middle Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ali Behtoei** and **Rozhin Zarifian**, *"Exact double domination in subdivision, Mycielskian and middle graphs"*, `arXiv:2408.05783v1` (2024).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Ali Behtoei and Rozhin Zarifian, *Exact double domination in subdivision, Mycielskian and middle graphs*, `arXiv:2408.05783v1` (2024).

### 1. Simple-Graph Edge Contraction in the Converse of Theorem 5 (`\label{S(G)}`, `main.tex`, lines 199–213 and 254–255)

#### Source Statement (`arXiv:2408.05783v1`)

In Definition 4 (`main.tex`, lines 199–207), $\Gamma$ is defined as *the family of all finite and simple graphs containing a perfect matching*, for $H \in \Gamma$ and a perfect matching $M \subseteq E(H)$ the graph $S_M(H)$ is obtained from $H$ by $1$-subdividing each edge of $M$, and
\[
\mathcal{G} = \{ S_M(H): H \in \Gamma \text{ and } M \text{ is a perfect matching for } H \}.
\]
Theorem 5 (`\label{S(G)}`, `main.tex`, lines 209–213) states:
> Let $G$ be a graph. Then, there exists an exact doubly dominating set $D$ for $S(G)$ if and only if $G \in \mathcal{G}$. In this case we have $|D| = \frac{4 |V(G)|}{3}$.

In the proof of the necessity direction (`main.tex`, lines 254–255), given an exact doubly dominating set $D$ of $S(G)$ and $\Omega = V(G) \setminus D$, the authors contract one of the two incident edges of each $v_i \in \Omega$ in $G$ to form $H$ with $|V(H)| = 2|\Omega|$ and $|E(H)| = |E(G)| - |\Omega|$, taking $M \subseteq E(H)$ to be the set of remaining incident edges of $\Omega$, and conclude $H \in \Gamma$ with $S_M(H) = G$.

#### Discrepancy on Simple Graphs Containing Triangles

The forward direction ($G \in \mathcal{G} \implies S(G)$ has an exact doubly dominating set) and the cardinality identity $|D| = 4 |V(G)| / 3$ hold for every finite simple graph, as does the structural partition established in lines 243–253 of the proof: $\Omega = V(G) \setminus D$ is an independent set of degree-$2$ vertices whose open neighborhoods in $G$ are pairwise disjoint and cover $V(G) \setminus \Omega$ (noting even in Lemma 3, `main.tex`, lines 178–180, that $G = C_3$ is one of the two extremal graphs attaining $|D \cap V(G)| = |V(G)| - 1$).

However, if a vertex $u \in \Omega$ has two neighbors $x, y \in V(G) \setminus \Omega$ that are already adjacent in $G$ (so $\{u, x, y\}$ forms a triangle in $G$), contracting the edge $ux$ creates a second edge parallel to $xy$, yielding a multigraph with $|E(H)| = |E(G)| - |\Omega|$ rather than a simple graph $H \in \Gamma$; if parallel edges are instead merged to keep $H$ simple, then $1$-subdividing the edge $xy \in M$ removes the direct edge $xy$ and produces $P_3$ rather than the triangle $\{u, x, y\}$.

Concretely, for $G = C_3$ (`SimpleGraph.cycleGraph 3`), a finite connected simple graph on $3$ vertices:
- $S(C_3) \cong C_6$ admits an exact doubly dominating set of size $4 = 4 \cdot 3 / 3$, formalized in `Papers.arxiv_2408_05783.isExactDoubleDominatingSet_subdivision_cycleGraph_three` (`Papers/arxiv_2408_05783/SubdivisionVertexBound.lean`).
- Yet $C_3 \notin \mathcal{G}$: any $H \in \Gamma$ with $|V(S_M(H))| = 3$ satisfies $3 |M| = 3$, hence $|M| = 1$ and $|V(H)| = 2$, so the simple graph $H$ has $|E(H)| \le \binom{2}{2} = 1$, giving $|E(S_M(H))| = |E(H)| + |M| \le 2 < 3 = |E(C_3)|$. This disproof is formalized in `Papers.arxiv_2408_05783.not_inSubdivisionFamily_cycleGraph_three` (`Papers/arxiv_2408_05783/SubdivisionDomination.lean`).

#### Formalized Statements

In `Papers/arxiv_2408_05783/SubdivisionDomination.lean`, we formalize both the forward implication on $\mathcal{G}$ and three sharp characterizations capturing the paper's structural partition and contraction argument:

1. **Sufficiency of $G \in \mathcal{G}$ and size formula**:
   - `Papers.arxiv_2408_05783.inSubdivisionFamily_imp_exists_isExactDoubleDominatingSet_subdivision` proves $G \in \mathcal{G} \implies \exists D,\, \mathrm{IsExactDoubleDominatingSet}\,(S(G))\,D$.
   - `Papers.arxiv_2408_05783.three_mul_ncard_of_isExactDoubleDominatingSet_subdivision` and `Papers.arxiv_2408_05783.ncard_of_isExactDoubleDominatingSet_subdivision` prove $3|D| = 4|V(G)|$ and $|D| = 4|V(G)|/3$ for every exact doubly dominating set $D$ of $S(G)$.
2. **Exact characterization for all finite simple graphs via subdivision partitions and chorded subdivisions**:
   - `Papers.arxiv_2408_05783.exists_isExactDoubleDominatingSet_subdivision_iff_hasSubdivisionPartition` proves that $S(G)$ admits an exact doubly dominating set if and only if $G$ admits a subdivision partition $\Omega \subseteq V(G)$ (`IsSubdivisionPartition G Ω`, capturing the independent degree-$2$ neighborhood-partition structure of $\Omega$ established in `main.tex`, lines 217–223 and 243–250).
   - `Papers.arxiv_2408_05783.exists_isExactDoubleDominatingSet_subdivision_iff_exists_chordedSubdivision` proves equivalence with $G \cong S_{M, C}(H)$ (`chordedSubdivision H M C`) for a finite simple graph $H$, a perfect matching $M$ of $H$, and a chord subgraph $C \le M$ recording the parallel chords arising when an $\Omega$-vertex lies in a triangle.
3. **Exact characterization of $\mathcal{G}$ and equivalence on triangle-free graphs**:
   - `Papers.arxiv_2408_05783.inSubdivisionFamily_iff_exists_isSubdivisionPartition_triangleFree` proves $G \in \mathcal{G}$ if and only if $G$ admits a subdivision partition $\Omega$ in which no vertex of $\Omega$ has adjacent neighbors.
   - `Papers.arxiv_2408_05783.exists_isExactDoubleDominatingSet_subdivision_iff_inSubdivisionFamily_of_cliqueFree` proves that for every triangle-free finite simple graph (`G.CliqueFree 3`), $S(G)$ admits an exact doubly dominating set if and only if $G \in \mathcal{G}$.

## Source & Attribution

- **Title**: *Exact double domination in subdivision, Mycielskian and middle graphs*
- **Author(s)**: Ali Behtoei, Rozhin Zarifian
- **Copyright**: Copyright © 2024 Ali Behtoei, Rozhin Zarifian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05783 (`arXiv:2408.05783v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

Every definition, observation, lemma, and theorem in the compiled LaTeX source of `arXiv:2408.05783v1` (`main.tex` through `\end{document}`) is formalized and proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems, zero unproven hypotheses, and zero `sorry`s.

All graph-theoretic statements are formulated on Mathlib's canonical `SimpleGraph V` carrier, reusing `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.completeBipartiteGraph`, `SimpleGraph.lineGraph`, `SimpleGraph.Subgraph.IsMatching`, `SimpleGraph.Subgraph.IsPerfectMatching`, `SimpleGraph.IsIsolated`, and `SimpleGraph.IsUniversal`, together with `SimpleGraph.closedNeighborSet`, `SimpleGraph.IsDominatingSet`, and `SimpleGraph.dominationNumber` from `PaperLib.Combinatorics.Domination.Basic`.

In line with the paper's standing convention (`main.tex`, line 76) that a graph $G = (V, E)$ is a finite nonempty simple graph, theorems whose conclusions exclude the empty vertex set $V = \emptyset$ (on which $D = \emptyset$ vacuously satisfies $|N_G[v] \cap D| = 2$ for all $v \in V$) carry explicit `[Finite V]` and `[Nonempty V]` typeclass hypotheses.

One statement discrepancy in the necessity proof of Theorem 5 concerning edge contraction on simple graphs containing triangles (witnessed by $G = C_3$) is documented with a verified counterexample and sharp repaired equivalences in `## Formalization Notes`.

## Section-to-Module Mapping

All declarations reside in `namespace Papers.arxiv_2408_05783` and are exported by [`Papers/arxiv_2408_05783.lean`](Papers/arxiv_2408_05783/).

| Paper Section / Result (`arXiv:2408.05783v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| **Section 1** (`main.tex`, lines 83–97): $k$-domination, $\gamma_k(G)$, perfect $k$-domination (and uniqueness of $V(K_{1,t})$ for $1 < k < t$), paired-domination, double domination vs. $2$-domination, perfect and efficient domination (perfect codes) | [`DominationHierarchy.lean`](Papers/arxiv_2408_05783/DominationHierarchy.lean) | `IsKDominatingSet`, `kDominationNumber`, `kDominationNumber_one_eq_dominationNumber`, `IsPerfectKDominatingSet`, `isPerfectKDominatingSet_univ`, `isPerfectKDominatingSet_completeBipartiteGraph_unit_iff`, `IsPairedDominatingSet`, `IsDoubleDominatingSet`, `exists_isKDominatingSet_two_not_isDoubleDominatingSet`, `IsPerfectDominatingSet`, `IsEfficientDominatingSet`, `isEfficientDominatingSet_iff_closedNeighborSet` |
| **Section 1, Theorems 1–2** (`\label{Matching}`, `main.tex`, lines 98–116): exact double domination, induced matching & equal size, nonexistence for $C_4$ and stars $K_{1,t}$ ($t \ge 2$), characterizations and sizes for paths $P_n$ and cycles $C_n$ | [`ExactDoubleDomination.lean`](Papers/arxiv_2408_05783/ExactDoubleDomination.lean) | `IsExactDoubleDominatingSet`, `IsExactDoubleDominatingSet.isMatching_induce`, `ncard_eq_of_isExactDoubleDominatingSet`, `not_exists_isExactDoubleDominatingSet_cycleGraph_four`, `not_exists_isExactDoubleDominatingSet_completeBipartiteGraph_unit`, `exists_isExactDoubleDominatingSet_pathGraph_iff`, `ncard_of_isExactDoubleDominatingSet_pathGraph`, `exists_isExactDoubleDominatingSet_cycleGraph_iff`, `ncard_of_isExactDoubleDominatingSet_cycleGraph` |
| **Section 2, Subdivision & Definition 4** (`main.tex`, lines 125–133, 199–207): $1$-subdivision $S(G)$, partial subdivision $S_M(H)$, chorded subdivision $S_{M,C}(H)$, families $\Gamma$ and $\mathcal{G}$, subdivision partitions $\Omega$, order & size identities | [`Subdivision.lean`](Papers/arxiv_2408_05783/Subdivision.lean) | `subdivision`, `subdivisionIso`, `natCard_subdivision_verts`, `ncard_edgeSet_subdivision`, `partialSubdivision`, `chordedSubdivision`, `HasPerfectMatching`, `InSubdivisionFamily`, `IsSubdivisionPartition`, `HasSubdivisionPartition`, `natCard_partialSubdivision_verts`, `two_mul_natCard_partialSubdivision_verts`, `three_dvd_natCard_partialSubdivision_verts`, `ncard_edgeSet_partialSubdivision` |
| **Section 2, Lemma 3 & Figure 1** (`\label{NotV(G)}`, `main.tex`, lines 137–196): $|D \cap V(G)| \le n - 1$ with equality iff $G \in \{P_3, C_3\}$, and $S(P_5) \cong P_9$ | [`SubdivisionVertexBound.lean`](Papers/arxiv_2408_05783/SubdivisionVertexBound.lean) | `ncard_inter_range_inl_le_of_isExactDoubleDominatingSet_subdivision`, `ncard_inter_range_inl_eq_iff_of_isExactDoubleDominatingSet_subdivision`, `isExactDoubleDominatingSet_subdivision_pathGraph_three`, `isExactDoubleDominatingSet_subdivision_cycleGraph_three`, `subdivisionPathGraphFiveIsoPathGraphNine`, `not_exists_isExactDoubleDominatingSet_subdivision_pathGraph_five` |
| **Section 2, Theorem 5** (`\label{S(G)}`, `main.tex`, lines 209–256): exact double domination in $S(G)$, $|D| = 4|V(G)|/3$, sufficiency of $G \in \mathcal{G}$, exact `HasSubdivisionPartition` / `chordedSubdivision` characterizations, triangle-free equivalence, and $C_3 \notin \mathcal{G}$ | [`SubdivisionDomination.lean`](Papers/arxiv_2408_05783/SubdivisionDomination.lean) | `three_mul_ncard_of_isExactDoubleDominatingSet_subdivision`, `ncard_of_isExactDoubleDominatingSet_subdivision`, `exists_isExactDoubleDominatingSet_subdivision_iff_hasSubdivisionPartition`, `inSubdivisionFamily_imp_exists_isExactDoubleDominatingSet_subdivision`, `exists_isExactDoubleDominatingSet_subdivision_iff_exists_chordedSubdivision`, `exists_isExactDoubleDominatingSet_subdivision_iff_inSubdivisionFamily_of_cliqueFree`, `not_inSubdivisionFamily_cycleGraph_three` |
| **Section 2, Theorem 6** (`\label{BarS(G)}`, `main.tex`, lines 260–281): exact double domination in $\overline{S(G)}$ iff $D$ consists of two isolated vertices of $G$ | [`SubdivisionComplement.lean`](Papers/arxiv_2408_05783/SubdivisionComplement.lean) | `isExactDoubleDominatingSet_compl_subdivision_iff`, `exists_isExactDoubleDominatingSet_compl_subdivision_iff` |
| **Section 2, Theorems 7–8** (`main.tex`, lines 286–324): Mycielskian $\mu(G)$ of order $2n+1$, nonexistence of exact doubly dominating sets in $\mu(G)$, and characterization in $\overline{\mu(G)}$ via two isolated vertices of $G$ | [`Mycielskian.lean`](Papers/arxiv_2408_05783/Mycielskian.lean) | `MycielskianVert`, `mycielskian`, `card_mycielskianVert`, `not_isExactDoubleDominatingSet_mycielskian`, `not_exists_isExactDoubleDominatingSet_mycielskian`, `isExactDoubleDominatingSet_compl_mycielskian_iff`, `exists_isExactDoubleDominatingSet_compl_mycielskian_iff` |
| **Section 2, Theorem 9** (`main.tex`, lines 330–393): middle graph $M(G)$, Hamada–Yoshimura intersection-graph characterization, induced $L(G)$, order & size formulas, and nonexistence of exact doubly dominating sets in $M(G)$ | [`MiddleGraph.lean`](Papers/arxiv_2408_05783/MiddleGraph.lean) | `middleGraph`, `middleGraph_adj_iff_nonempty_inter`, `isIndContained_lineGraph_middleGraph`, `natCard_middleGraph_verts`, `ncard_edgeSet_middleGraph`, `not_isExactDoubleDominatingSet_middleGraph`, `not_exists_isExactDoubleDominatingSet_middleGraph` |
| **Section 2, Theorem 10 & Figure 2** (`\label{middle}`, `main.tex`, lines 340–375, 395–431): exact double domination in $\overline{M(G)}$ iff either $D$ consists of two isolated vertices of $G$ or $G \cong C_4$ and $D = E(C_4)$ | [`MiddleGraphComplement.lean`](Papers/arxiv_2408_05783/MiddleGraphComplement.lean) | `isExactDoubleDominatingSet_compl_middleGraph_cycleGraph_four`, `isExactDoubleDominatingSet_compl_middleGraph_iff`, `exists_isExactDoubleDominatingSet_compl_middleGraph_iff` |
