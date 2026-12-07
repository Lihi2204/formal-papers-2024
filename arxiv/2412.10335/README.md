# Regular Edges, Matchings and Hilbert Series (`arXiv:2412.10335`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Regular Edges, Matchings and Hilbert Series* by Joseph Brennan and
Susan Morey (`arXiv:2412.10335v1`, published in *Journal of Algebraic Combinatorics*,
DOI `10.1007/s10801-025-01495-3`).

## Source & Attribution

- **Title**: *Regular Edges, Matchings and Hilbert Series*
- **Author(s)**: Joseph Brennan, Susan Morey
- **Copyright**: Copyright © 2024 Joseph Brennan, Susan Morey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.10335 (`arXiv:2412.10335v1`); DOI: https://doi.org/10.1007/s10801-025-01495-3; *Journal of Algebraic Combinatorics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, remark, and worked example of
`BrennanMorey_Nov_2024.tex` is formalized in Lean 4 inside
`namespace Papers.arxiv_2412_10335`. All proofs rely exclusively on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

Five source-paper statements that are false as printed under the paper's standing assumptions are
documented in [Formalization Notes](#formalization-notes), each accompanied by a formal counterexample and (where
applicable) a formal proof of the sharp repaired statement.

## Module Map

- [`Papers/arxiv_2412_10335.lean`](Papers/arxiv_2412_10335/) — Root umbrella re-exporting all nine
  submodules.
- [`Defs.lean`](Papers/arxiv_2412_10335/Defs.lean) — Graphs potentially with loops (`LoopGraph`), edge ideals and graded
  edge rings (`LoopGraph.edgeIdeal`, `LoopGraph.EdgeRing`, `LoopGraph.edgeRingGrading`), Hilbert
  series and `h`-vectors (`LoopGraph.edgeRingHilbertSeries`, `LoopGraph.hSeries`,
  `LoopGraph.hVector`, `edgeRingHVector`), Property `P` (`HasPropertyP`, `LoopGraph.HasPropertyP`),
  regular edges (`IsRegularEdge`, `LoopGraph.IsRegularEdge`), edge contraction and partial
  polarization (`LoopGraph.contractEdge`, `LoopGraph.polarizeEdge`, `LoopGraph.contractEdges`,
  `LoopGraph.polarizeEdges`), well-covered and very well-covered graphs, and induced matching
  number (`indMatchNum`).
- [`WellCovered.lean`](Papers/arxiv_2412_10335/WellCovered.lean) — Section 2 background theorems and Section 5 descent:
  induced 4-cycle characterization of Property `P` (Lemma 3.1), Ravindra–Staples
  and Favaron–Staples characterizations of well-covered bipartite and very well-covered graphs
  (Theorems 2.2 and 2.3), repaired Rautenbach–Volkmann criterion (Proposition 2.6) with $C_4$
  counterexample, $K_2$ counterexample to the misquoted Levit–Mandrescu identity (Theorem 2.4),
  descent of Property `P` under contraction and polarization (Lemma 5.3), and Krull-dimension
  change under contraction/polarization.
- [`AssociatedPrimes.lean`](Papers/arxiv_2412_10335/AssociatedPrimes.lean) — Associated primes of edge ideals of graphs
  with loops (`LoopGraph.mem_associatedPrimes_edgeRing_iff`) and simple graphs
  (`SimpleGraph.mem_associatedPrimes_edgeRing_iff`), linear-binomial regularity equivalence
  (Lemma 3.3, `isRegularEdge_tfae`), and graded quotient isomorphisms for
  single and iterated edge contraction and partial polarization (`quotientContractEdgeEquiv`,
  `quotientPolarizeEdgeEquiv`, `quotientContractEdgesEquiv`).
- [`RegularEdges.lean`](Papers/arxiv_2412_10335/RegularEdges.lean) — Sections 3, 4, and 6: triangle-freeness, induced
  4-cycles, and the equivalence of regularity with Property `P` for simple graphs (Lemmas
  3.4 and 3.5, Theorem 3.6, Corollary 3.7, Example 3.8 on star graphs); sharp loop-graph
  regularity equivalence (Theorem 4.5, Corollary 4.6) and 4-cycle two-loop
  counterexample (`loopFourCycle_counterexample`); and the seven-way classification of regular
  linear binomials on non-edges (Theorem 6.1, `linear_binomial_regular_tfae`).
- [`RegularSequences.lean`](Papers/arxiv_2412_10335/RegularSequences.lean) — Section 5: sharp two-edge regularity criteria
  for contraction and partial polarization (Lemma 5.4,
  `LoopGraph.isRegularEdge_contractEdge_iff`, `LoopGraph.isRegularEdge_polarizeEdge_iff`,
  `LoopGraph.two_edges_of_separable`), Remark 5.5 graph and counterexample
  (`remark55Graph_counterexample`), Corollary 5.6, iterated regular sequences from
  separable regular edge lists (Theorem 5.7,
  `isRegular_edgeSums_of_isSeparableEdgeList`), and Remarks 5.8–5.9.
- [`HilbertSeries.lean`](Papers/arxiv_2412_10335/HilbertSeries.lean) — Section 7 core theory: monomial basis and master
  `h`-series formula for `LoopGraph`, Stanley's `h`-vector formula (Theorem 7.1), Hilbert series
  invariance under regular edge contraction and polarization (Lemma 7.2,
  Proposition 7.3), Cohen–Macaulay and perfect-matching `h`-vector formulas in terms of
  independent sets and induced matchings (Corollary 7.4, Theorem 7.5), and the
  induced-matching lower bound (Corollary 7.6).
- [`HerzogHibi.lean`](Papers/arxiv_2412_10335/HerzogHibi.lean) — Graded Cohen–Macaulay permanence criterion via linear
  regular sequences with Artinian quotient (`isCohenMacaulay_of_linear_regular_artinian`,
  `isCohenMacaulay_of_perfectMatching_separable`), unmixedness of Cohen–Macaulay edge rings, and
  the Herzog–Hibi classification of Cohen–Macaulay bipartite graphs (Theorem 2.5,
  `herzog_hibi_theorem`).
- [`Examples.lean`](Papers/arxiv_2412_10335/Examples.lean) — Cohen–Macaulay bipartite `h`-vector bridge and worked
  Examples 7.7 (8-vertex Cohen–Macaulay bipartite graph, proving `h = (1, 4, 1)` and `h_2 ≠ 2`)
  and 7.8 (7-vertex non-Cohen–Macaulay graph, proving `h = (1, 3, -2, -1)`).
- [`Example79.lean`](Papers/arxiv_2412_10335/Example79.lean) — Worked Example 7.9 (6-vertex tree with a linear-binomial
  regular sequence involving a non-edge pair `x_3 + x_5`, its contracted and polarized graphs, and
  `h = (1, 2, -2)`).

## Formalization Notes

Source paper: Joseph Brennan and Susan Morey, *Regular Edges, Matchings and Hilbert Series*
(`arXiv:2412.10335v1`, compiled TeX file `BrennanMorey_Nov_2024.tex`;
published in *Journal of Algebraic Combinatorics*, DOI `10.1007/s10801-025-01495-3`).

This section records statements in the compiled TeX source of `arXiv:2412.10335v1` that are
mathematically false under the paper's standing assumptions, together with the verified
counterexamples and sharp repairs formalized in `Papers/arxiv_2412_10335/`.

---

### 1. Section 2 — Misquoted Levit–Mandrescu Criterion (Theorem 2.4)

- **Source location**: Section 2 (*Background and Property $P$*), Theorem 2.4 citing `[Levit]`
  (`BrennanMorey_Nov_2024.tex`, lines 165–167).
- **Printed statement**: "A graph without isolated vertices is well covered if and only if
  $|V(G)| - \operatorname{ht}(G) = |E(G)| - \operatorname{mat}(G)$."
- **Issue**: As stated, the identity fails even for the single edge $G = K_2$: $K_2$ has no
  isolated vertices and is (very) well-covered, with $|V(K_2)| = 2$,
  $\operatorname{ht}(K_2) = 1$, $|E(K_2)| = 1$, and $\operatorname{mat}(K_2) = 1$, giving
  $|V(K_2)| - \operatorname{ht}(K_2) = 1 \ne 0 = |E(K_2)| - \operatorname{mat}(K_2)$.
  (This theorem is cited as background and is not used in any subsequent proof.)
- **Formal counterexample**: `Papers.arxiv_2412_10335.not_levit_formula_completeGraph_two` in
  `Papers/arxiv_2412_10335/WellCovered.lean`.

---

### 2. Section 2 — Missing Independence Hypothesis in Rautenbach–Volkmann Criterion (Proposition 2.6)

- **Source location**: Section 2 (*Background and Property $P$*), Proposition 2.6 citing
  `[R-V, Corollary 18]` (`BrennanMorey_Nov_2024.tex`, lines 196–202).
- **Printed statement**: Condition (2) requires that for every edge $e = \{x, y\} \in F$, if
  $S \subset V(G) \setminus \{x, y\}$ with $|S| \le 2$, then $\{x, y\} \not\subseteq N_G(S)$.
- **Issue**: Without requiring $S$ to be an *independent* set of $G$, the forward direction fails
  on the $4$-cycle $C_4$. Indeed, $C_4$ has no isolated vertices and is very well-covered, yet for
  every perfect matching $F$ of $C_4$ and every edge $\{x, y\} \in F$, the complementary edge
  $S = V(C_4) \setminus \{x, y\}$ satisfies $|S| = 2$ and $\{x, y\} \subseteq N_{C_4}(S)$.
- **Formal counterexample**: `Papers.arxiv_2412_10335.not_randerath_vestergaard_without_isIndepSet`
  in `Papers/arxiv_2412_10335/WellCovered.lean`.
- **Sharp repair**: Requiring `G.IsIndepSet S` restores the equivalence; proved in
  `Papers.arxiv_2412_10335.isVeryWellCovered_iff_randerath_vestergaard` in
  `Papers/arxiv_2412_10335/WellCovered.lean`.

---

### 3. Section 4 — Overstated Loop-Neighbor Restriction in Lemmas 4.2 and 4.4 and Theorem 4.5

- **Source location**: Section 4 (*Property $P$ and Graphs with Loops*), Lemma 4.2
  (lines 379–385), Lemma 4.4 (lines 402–418), and Theorem 4.5 (lines 422–439) in
  `BrennanMorey_Nov_2024.tex`.
- **Printed statement**: Lemma 4.2 asserts that if $e = \{x, y\}$ is a
  regular edge of a graph $G$ potentially with loops, then at most one of $N_G(x)$ and $N_G(y)$
  contains vertices with loops; Lemma 4.4 concludes that the induced
  $4$-cycle on $\{a, x, y, b\}$ has at most one loop; and Theorem 4.5 states
  that $e$ is regular if and only if $e$ satisfies Property $P$ *and* at most one of $N_G(x)$,
  $N_G(y)$ contains vertices with loops.
- **Issue**: The proof of Lemma 4.2 invokes `[MV, Corollary 4.14]` on two
  looped vertices $a \in N_G(x)$ and $b \in N_G(y)$ to obtain an associated prime containing
  $N_G[a] \cup N_G[b]$. However, the associated-prime characterization for graphs with loops
  requires the set $S$ of loops whose closed neighborhoods are united to be *independent* in the
  underlying simple graph of $G$. When $a$ and $b$ are adjacent (as Property $P$ forces whenever
  $a \in N_G(x)$ and $b \in N_G(y)$), no associated prime need contain both $N_G[a]$ and $N_G[b]$.
  Specifically, on the $4$-cycle $0 - 1 - 2 - 3 - 0$ with loops at the adjacent vertices $0$ and
  $3$, the edge $\{1, 2\}$ is regular over every field $k$ and satisfies Property $P$, and
  $\{0, 1, 2, 3\}$ induces a $4$-cycle with *two* loops, with $0 \in N_G(1)$ and $3 \in N_G(2)$
  both looped.
- **Formal counterexample**: `Papers.arxiv_2412_10335.loopFourCycle` and
  `Papers.arxiv_2412_10335.loopFourCycle_counterexample` in
  `Papers/arxiv_2412_10335/RegularEdges.lean`.
- **Sharp repair**: For every finite graph $G$ potentially with loops and every field $k$, an edge
  $e = \{x, y\}$ is regular if and only if $e$ satisfies Property $P$ (Definition 4.1
  already excludes loops at $x$ and $y$, and no extra condition on loops in $N_G(x)$ and $N_G(y)$
  is needed). Proved in `Papers.arxiv_2412_10335.LoopGraph.isRegularEdge_iff_hasPropertyP` (and
  the sharp $4$-cycle lemma `LoopGraph.induced_four_cycle_of_isRegularEdge`) in
  `Papers/arxiv_2412_10335/RegularEdges.lean`.

---

### 4. Section 5 — Overstated Necessary Condition in Lemma 5.4 (and Remark 5.5)

- **Source location**: Section 5 (*Matchings and Regular sequences of edges*), Lemma 5.4
  (`BrennanMorey_Nov_2024.tex`, lines 509–529) and Remark 5.5 (lines 533–560).
- **Printed statement**: For disjoint regular edges $\{x_1, y_1\}$ and $\{x_2, y_2\}$ of $G$
  (with loop set $L$), Lemma 5.4 asserts that $\{x_2, y_2\}$ is a regular edge of
  $H = G_{\{x_1, y_1\}}$ if and only if:
  - $N_G(x_2) \cap \{x_1, y_1\} \ne \emptyset \implies N_G(y_2) \cap (\{x_1, y_1\} \cup L) = \emptyset$, and
  - $N_G(y_2) \cap \{x_1, y_1\} \ne \emptyset \implies N_G(x_2) \cap (\{x_1, y_1\} \cup L) = \emptyset$.
- **Issue**: The "only if" direction relies on the overstated loop-neighbor condition from
  Theorem 4.5 (Note 3 above). In fact, the five-vertex graph with one loop
  given in the paper's own Remark 5.5 (lines 535–560: vertices $x_1, y_1, x_2, y_2, a$, edges
  $\{x_1, y_1\}, \{x_1, x_2\}, \{x_2, y_2\}, \{y_2, a\}, \{a, x_1\}$, and loop at $a$) refutes the
  "only if" direction of Lemma 5.4 itself: $\{x_1, y_1\}$ and $\{x_2, y_2\}$ are
  disjoint regular edges of $G$, and $\{x_2, y_2\}$ remains regular in *both* the polarized graph
  $G^{\{x_1, y_1\}}$ and the contracted graph $G_{\{x_1, y_1\}}$ (so $x_1 + y_1, x_2 + y_2$ is a
  regular sequence), even though $x_1 \in N_G(x_2) \cap \{x_1, y_1\}$ and
  $a \in N_G(y_2) \cap (\{x_1, y_1\} \cup L)$.
- **Formal counterexample**: `Papers.arxiv_2412_10335.remark55Graph` and
  `Papers.arxiv_2412_10335.remark55Graph_counterexample` in
  `Papers/arxiv_2412_10335/RegularSequences.lean`.
- **Sharp repair**: Removing $\cup L$ gives the exact equivalence: $\{x_2, y_2\}$ is a regular edge
  of $G_{\{x_1, y_1\}}$ (and equivalently of $G^{\{x_1, y_1\}}$) if and only if at least one of
  $N_G(x_2) \cap \{x_1, y_1\}$ or $N_G(y_2) \cap \{x_1, y_1\}$ is empty (equivalently,
  $\{x_1, y_1, x_2, y_2\}$ does not induce a $4$-cycle in the underlying simple graph of $G$).
  Proved in `LoopGraph.isRegularEdge_contractEdge_iff`,
  `LoopGraph.isRegularEdge_contractEdge_iff_not_four_cycle`,
  `LoopGraph.isRegularEdge_polarizeEdge_iff`, and `LoopGraph.two_edges_of_separable` in
  `Papers/arxiv_2412_10335/RegularSequences.lean`.

---

### 5. Section 7 — Incorrect $h_2$ Entry in Example 7.7

- **Source location**: Section 7 (*Application to Hilbert Series of Edge Ideals of Graphs*),
  Example 7.7 (`BrennanMorey_Nov_2024.tex`, line 744 and TikZ diagram lines 749–838).
- **Printed statement**: For the $8$-vertex Cohen–Macaulay bipartite graph on
  $\{x_1, x_2, x_3, x_4, y_1, y_2, y_3, y_4\}$ with edges $\{x_i, y_j\}$ for $i \le j$ except
  $\{x_3, y_4\}$ (whose contracted graph on $\{x_1, x_2, x_3, x_4\}$ has all edges of $K_4$ except
  $\{x_3, x_4\}$), the text states that the $h$-vector is $(1, 4, 2)$.
- **Issue**: By Theorem 7.5 and Corollary 7.4, $h_s$ counts the independent
  sets of cardinality $s$ in the underlying simple graph of the contracted graph on
  $\{x_1, x_2, x_3, x_4\}$ (equivalently, $s$-subsets of the perfect matching forming an induced
  matching of $G$). Because the contracted graph is $K_4$ minus the single edge $\{x_3, x_4\}$, the
  *unique* independent set of size $2$ is $\{x_3, x_4\}$ (corresponding to the unique induced
  matching $\{\{x_3, y_3\}, \{x_4, y_4\}\}$ of size $2$). Hence $h_2 = 1 \ne 2$, and the true
  $h$-vector is $(1, 4, 1)$.
- **Formal verification**: `Papers.arxiv_2412_10335.example77Graph`,
  `Papers.arxiv_2412_10335.example77Graph_isCohenMacaulay`, and
  `Papers.arxiv_2412_10335.example77Graph_hVector` (which explicitly proves
  `edgeRingHVector k example77Graph 2 = 1` and `edgeRingHVector k example77Graph 2 ≠ 2`) in
  `Papers/arxiv_2412_10335/Examples.lean`.
