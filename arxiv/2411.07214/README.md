# New Matrices for Spectral Hypergraph Theory, I (`arXiv:2411.07214v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of R. Vishnupriya and R. Rajkumar, *New matrices for spectral hypergraph
theory, I* (`arXiv:2411.07214v1`), covering all definitions, lemmas, propositions, theorems,
corollaries, and worked examples from Sections 2–9 of `Part1.tex`,
together with formally verified counterexamples and sharp repairs documented under
[Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *New matrices for spectral hypergraph theory, I*
- **Author(s)**: R. Vishnupriya, R. Rajkumar
- **Copyright**: Copyright © 2024 R. Vishnupriya, R. Rajkumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07214 (`arXiv:2411.07214v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Library Foundations Added

General, paper-independent spectral graph theory prerequisites used by Section 6 build on the
existing canonical Sachs subgraph and coefficient library
`PaperLib.Combinatorics.SimpleGraph.Sachs.Coefficients` (`SimpleGraph.SachsSubgraph`) and add
the following module in `PaperLib` under standard Lean axioms:

- `PaperLib.Combinatorics.SpectralGraph.SachsGirth`: Sachs' adjacency determinant formula
  (`SimpleGraph.det_adjMatrix_eq_sum_sachs`), simple-cycle edge-set helpers, and the
  Cvetković–Doob–Sachs spectral characterizations of odd girth and girth via reversed
  characteristic polynomial coefficients and matching gaps.

## Module Structure

All paper declarations live in `namespace Papers.arxiv_2411_07214` in modules under
`Papers/arxiv_2411_07214/*.lean` and are re-exported from `Papers/arxiv_2411_07214.lean`.

| Paper Section | Module(s) | Main Contents |
|---|---|---|
| §2–§3 | `Basic.lean`, `UnifiedMatrix.lean` | Hypergraph invariants on `MultiHypergraph V E`, $2$-partitions $\tau(S)$, unified index $I(H)$, $e$-index, unified matrix $\mathbf{U}(H)$, characteristic polynomial, spectrum, associated graph `assocGraph H`, simple-graph specialization, and reconstruction |
| §4 | `UnifiedDegree.lean` | Unified degree $d_H(S)$, minimum unified degree $\delta^*(H)$, Lemma 4.1(i)–(iii) (with Lemma 4.1(ii) counterexample and repair), degree-sum identities, and Theorem 4.1 ($2 \times 2$ principal minors) |
| §5.1–§5.4 | `ExactWalks.lean`, `WalksAndDiameter.lean` | Exact walks/trails/paths/cycles, exact girth and odd exact girth, unified paths and cycles, Lemma 5.1, exact connectedness/distance/diameter, semi-metric triangle-inequality counterexample, Lemmas 5.2–5.3, and Theorem 5.1 |
| §5.5–§5.7 | `BipartiteCharacterization.lean` | Chung spectral-gap diameter bound (Theorem 5.2, under Chung's simplicity, connectedness, non-bipartiteness, and Perron-positivity hypotheses), order-$2$ and order-$3$ principal minors (Theorem 5.3), and bipartite / odd-exact-cycle TFAE characterization (Theorem 5.4) |
| §6 | `ElementarySubhypergraphDefs.lean`, `ElementarySubhypergraphErrata.lean`, `ElementarySubhypergraphs.lean` | Definition 6.1 (literal and edge-minimal), counterexamples for Def 6.1(i) and `Part1.tex:451`, Lemma 6.1 bijection with elementary subgraphs of `assocGraph H`, Theorems 6.1–6.2 (determinant and coefficients), and Theorem 6.3 (spectral odd exact girth and exact girth) |
| §7 | `UnifiedCycleSpectrum.lean`, `UnifiedCycleThm.lean`, `UnifiedPathDefs.lean`, `UnifiedPathEmbedding.lean`, `UnifiedPathIso.lean`, `UnifiedPathSpectrum.lean` | Berge paths/cycles (`Part1.tex:86` counterexample and repair), Note 5.1 non-isomorphic unified paths and cycles, associated-graph decompositions, Theorem 7.1 & Corollary 7.1 (unified cycles), Theorem 7.2 & Corollary 7.2 (unified paths), and non-graph witnesses |
| §8 | `Operations.lean`, `OperationsExt.lean`, `OperationsCoalesce.lean`, `OperationsAttachDefs.lean`, `OperationsAttachIdx.lean`, `OperationsAttachIso.lean`, `OperationsAttach.lean` | Principal deletion, disjoint union, $g$-vertices, pendant-edge addition (Theorem 8.1), hypergraph coalescence (Theorem 8.2), edge attachment (Theorem 8.3(i)–(ii)), and formally verified counterexamples and sharp repairs for Theorem 8.3(i)–(ii) |
| §9 | `SpectralBounds.lean`, `ChromaticAndClique.lean` | Spectral radius bounds (Theorems 9.1–9.3), spanning induced $2$-edge subgraph rank-interlacing bound (Theorem 9.4, with non-induced counterexample and repair), induced-subhypergraph interlacing (Theorem 9.5), weak/strong chromatic bounds (Theorems 9.6–9.7), average unified degree, independence inertia bound, complete-clique bound (Theorems 9.8–9.10), and non-degenerate joint non-vacuity witness |
| Examples | `ExamplesBasic.lean`, `Examples.lean` | Worked finite examples from Figures `F12.pdf`, `F10.pdf`, `F14.pdf`, `F1.pdf`, `FIG4.pdf`, and `Determinant1.pdf` (Examples 3.1, 3.2, 5.1, 5.2, 6.1, 6.2, and 6.3), including `ex31_erratum_A1_asymmetry` |

## Formalization Notes

During formalization of `Part1.tex` (`arXiv:2411.07214v1`), nine
compiled statements were found to require minor mathematical adjustments relative to the literal
LaTeX text; each has a formally verified counterexample and a sharp repaired theorem proved under
standard Lean axioms:

1. **Section 2 — Berge cycle closing edge index (`Part1.tex:83–86`, `arXiv:2411.07214v1`)**:
   The compiled definition writes $v_{t-1}, v_0 \in e_1$ instead of $v_{t-1}, v_0 \in e_t$, which
   would force all three vertices of $K_3$ into the $2$-edge $e_1$. Counterexample:
   `Papers.arxiv_2411_07214.bergeCycle_literal_l86_counterexample` (`UnifiedCycleSpectrum.lean`).
   Repair: replace $e_1$ by $e_t$ (`Papers.arxiv_2411_07214.IsBergeCycle`), under which
   `Papers.arxiv_2411_07214.IsUnifiedCycle.isBergeCycle` holds for every unified cycle.

2. **Section 3 — Symmetric entries in Example 3.1 (`Part1.tex:154`, `arXiv:2411.07214v1`)**:
   The support set $A_1$ lists $(4, 14)$ and $(5, 13)$ without $(14, 4)$ and $(13, 5)$, whereas
   $\mathbf{U}(H)$ is symmetric. Counterexample:
   `Papers.arxiv_2411_07214.ex31_erratum_A1_asymmetry` (`ExamplesBasic.lean`). Repair: adjoin
   $(14, 4)$ and $(13, 5)$ to $A_1$; the complete exact entrywise evaluation of $\mathbf{U}(H)$ is
   proved in `Papers.arxiv_2411_07214.ex31_unifiedMatrix_apply`.

3. **Section 4 — Outer sum in Lemma 4.1(ii) (`Part1.tex:199–204`, `arXiv:2411.07214v1`)**:
   The compiled equation writes $\sum_{v \in V(H)} \mathbf{U}_{\{v\}S'} = \sum_{v \in V(H)} d_H(v) = \sum_{e \in E(H)} |e|$
   with a free column index $S' \in I(H)$. On $H = K_2$ with $S' = \{0\}$, the left-hand side is
   $1$ while the right-hand side is $2$. Counterexample:
   `Papers.arxiv_2411_07214.lemma4_1_ii_literal_counterexample` (`UnifiedDegree.lean`). Repair:
   sum over both $v \in V(H)$ and $S' \in I(H)$
   (`Papers.arxiv_2411_07214.sum_verts_sum_unifiedMatrix_singleton_row` and its uniform
   specialization).

4. **Section 5 — Hypotheses of Chung's spectral diameter bound in Theorem 5.2 (`Part1.tex:388–396`, `arXiv:2411.07214v1`)**:
   The literal statement omits the simplicity, connectedness, non-bipartiteness, and
   Perron-positivity hypotheses needed for $\mathbf{U}(H) = A(G_H)$ and Chung's Theorem 2. On the
   loopy $2$-vertex, $5$-edge double-loop $K_2$ with one $2$-edge $\{0, 1\}$ and two loops at each
   vertex, $H$ is exactly connected with $\mathbf{U}(H) = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$,
   $|\lambda_1(H)| = 3 > |\lambda_2(H)| = 1 > 0$, $\log(|\lambda_1(H)| / |\lambda_2(H)|) = \log 3 > 0$,
   and strictly positive unit Perron eigenvector $x = (2^{-1/2}, 2^{-1/2})^\top$, yet
   $\mathrm{ED}(H) = 1 > 0 = \lceil 0 / \log 3 \rceil$ (with zero division-by-zero totalization).
   Counterexample: `Papers.arxiv_2411_07214.exactDiam_chung_literal_counterexample`
   (`BipartiteCharacterization.lean`). Repair: assume $H$ is simple with connected, non-bipartite
   associated graph $G_H$ (`2 ≤ eIndex H`) and a strictly positive unit Perron eigenvector
   (`Papers.arxiv_2411_07214.exactDiam_le_ceil_log_chung`).

5. **Section 6 — Edge-minimality in Definition 6.1(i) (`Part1.tex:444`, `459`, `476`, `arXiv:2411.07214v1`)**:
   Definition 6.1(i) requires $H'$ to contain the edges participating in $\mathcal{C}(H')$ and
   $\mathcal{E}(H')$ without restricting $E(H')$ to those edges. Adjoining unused edges produces
   distinct literal elementary $q$-subhypergraphs mapping to the same elementary subgraph of $G_H$,
   breaking the bijection of Lemma 6.1 (`Part1.tex:483–485`) and inflating the determinant sum of
   Theorem 6.1 (`Part1.tex:531–536`) from $1$ to $2$ (the same occurs in Example 6.1(i) at
   `Part1.tex:459` and Example 6.2 Triplet 2 at `Part1.tex:476`). Counterexample:
   `Papers.arxiv_2411_07214.lemma6_1_literal_counterexample`
   (`ElementarySubhypergraphErrata.lean`). Repair: restrict $H'$ to the minimal edge-induced
   subhypergraph generated by the participating edges
   (`Papers.arxiv_2411_07214.IsElementarySubhypergraph`), under which Lemma 6.1
   (`Papers.arxiv_2411_07214.sachsElemSubgraphsEquivElementarySubhypergraphs`) and
   Theorems 6.1–6.3 hold verbatim.

6. **Section 6 — Cycle-set cardinality remark (`Part1.tex:451`, `arXiv:2411.07214v1`)**:
   The compiled text writes $|\mathcal{C}(H')| = \sum_{i=1}^r l(C_i)$ instead of
   $|\mathcal{C}^*(H')| = \sum_{i=1}^r l(C_i)$ ($1 \neq 3$ on a single exact $3$-cycle).
   Counterexample: `Papers.arxiv_2411_07214.exists_card_cycles_ne_sum_length`
   (`ElementarySubhypergraphErrata.lean`). Repair: replace $|\mathcal{C}(H')|$ by
   $|\mathcal{C}^*(H')|$ (`Papers.arxiv_2411_07214.card_cycleCoverUnion_eq_sum_length`).

7. **Section 8 — Deletion terms in Theorem 8.3(i) (`Part1.tex:803–804`, `840–841`, `849–850`, `arXiv:2411.07214v1`)**:
   When expanding $P_{A(G_H^{(2)} \setminus \{\{u, v\}\})}(x)$, the proof drops the deletion of
   $\{u, v\}$ in the final two terms, yielding $+x P_{\mathbf{U}(H)(\{v\}|\{v\})}(x) - P_{\mathbf{U}(H)(T|T)}(x)$
   in place of $+x P_{\mathbf{U}(H)(T''|T'')}(x) - P_{\mathbf{U}(H)(T'''|T''')}(x)$ for
   $T'' = \{\{v\}, \{u, v\}\}$ and $T''' = \{\{u\}, \{v\}, \{u, v\}\}$. Counterexample and
   universal disproof: `Papers.arxiv_2411_07214.erratum_theorem83i_counterexample` and
   `Papers.arxiv_2411_07214.erratum_theorem83i_literal_false` (`OperationsAttach.lean`). Repair:
   the sharp 8-term identity is proved in
   `Papers.arxiv_2411_07214.unifiedCharpoly_attachEdge_of_pair_mem` and
   `Papers.arxiv_2411_07214.unifiedCharpoly_attachEdge_of_exists_edge`.

8. **Section 8 — Branch $|S| = 1$ for $\alpha_2$ in Theorem 8.3(ii) (`Part1.tex:817–820`, `arXiv:2411.07214v1`)**:
   Equation (8.2) sets $\alpha_2 = 0$ when $|S| = 1$ instead of $\alpha_2 = 2^{|S|+1} - 3 = 1$,
   omitting the isolated $K_2$ component formed by $\{u, v\}$ and $\{w\}$ and giving degree $4$
   instead of $6$ on $H = K_2$. Counterexample and universal disproof:
   `Papers.arxiv_2411_07214.erratum_theorem83ii_counterexample` and
   `Papers.arxiv_2411_07214.erratum_theorem83ii_literal_false` (`OperationsAttach.lean`). Repair:
   use $\alpha_2 = 2^{|S|+1} - 3$ for all $|S| \ge 1$
   (`Papers.arxiv_2411_07214.unifiedCharpoly_attachEdge_of_pair_notMem` and
   `Papers.arxiv_2411_07214.unifiedCharpoly_attachEdge_of_not_exists_edge`).

9. **Section 9 — Spanning induced $2$-edge subgraph in Theorem 9.4 (`Part1.tex:927–938`, `arXiv:2411.07214v1`)**:
   The statement writes "simple spanning subgraph $G$ of $H$" for an arbitrary hypergraph $H$,
   whereas the proof (`Part1.tex:937`) identifies the singleton principal block $M_{11}$ of
   $\mathbf{U}(H)$ with $\mathbf{U}(G)$, which requires three sharp conditions: $G$ is the
   spanning *induced* $2$-edge subgraph (`spanningTwoGraph H`), $H$ is loopless, and every
   unordered pair of distinct vertices has $2$-edge multiplicity at most $1$ (multiple edges of
   size $\ge 3$ remain permitted). Counterexamples witnessing each condition: non-induced
   $\overline{K_3} \subset K_3$ (`Papers.arxiv_2411_07214.thm9_4_non_induced_counterexample`),
   a $2$-vertex hypergraph with loops and simple $2$-edges
   (`Papers.arxiv_2411_07214.thm9_4_loop_counterexample`), and a loopless $2$-vertex hypergraph
   with a double $2$-edge (`Papers.arxiv_2411_07214.thm9_4_multiedge2_counterexample`, all in
   `SpectralBounds.lean`). Repair: under `IsLoopless H`, `edgeMult H {u, v} ≤ 1` for distinct
   `u, v ∈ H.verts`, and `G = spanningTwoGraph H`, the bound holds for all ranks including
   $\mathrm{rank}(H) = 0$
   (`Papers.arxiv_2411_07214.three_sub_maxRank_mul_unifiedSpectralRadius_add_le`).
