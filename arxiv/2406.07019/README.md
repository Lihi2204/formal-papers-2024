# Edge Metric Dimension of Silicate Networks (`arXiv:2406.07019v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Edge Metric Dimension of Silicate Networks* by S. Prabhu and
T. Jenifer Janany (`arXiv:2406.07019v1`).

## Formalization Notes

Source: S. Prabhu and T. Jenifer Janany, *"Edge Metric Dimension of Silicate Networks"*,
`arXiv:2406.07019v1` (`silicate_arxiv.tex`).

### 1. Section 3, Lemma 2 (label `ubd`, `silicate_arxiv.tex:181–188`)

- **Source statement**: In a silicate network $G$, if a vertex subset $S$ satisfies
  (i) $|C \setminus S| \le 1$ for every twin tetrahedron,
  (ii) $|S \cap C| \ge 2$ for every Type I tetrahedron, and
  (iii) $|S \cap C| \ge 1$ for every Type II tetrahedron,
  where $C$ denotes the set of degree-3 vertices, then $S$ is an edge resolving set of $G$.
- **Note**: On an edge-to-tetrahedron silicate network `edgeTetrahedronNetwork H`, conditions
  (i)–(iii) alone do not imply that $S$ resolves all pairs of edges when the base graph $H$ contains
  either a triangle ($K_3$) or an isolated edge:
  1. **Base triangle ($CC_3$, $H = C_3$)**: In $CC_3 = \mathrm{edgeTetrahedronNetwork}(\mathrm{cycleGraph}\,3)$,
     all $3$ tetrahedra are of Type II (each has $2$ private degree-3 vertices and $2$ degree-6 base
     vertices) and there are no Type I tetrahedra. Taking $S$ to be the $5$-element set
     `cyclicBasisSet 3` of private degree-3 vertices (both private vertices of two tetrahedra and
     one private vertex of the third) satisfies (i), (ii), and (iii). However, because every edge of
     $C_3$ shares an endpoint with every other edge of $C_3$, every private degree-3 vertex in
     $CC_3$ has edge distance $1$ to all three base-triangle edges
     $s(\mathrm{inl}\,0, \mathrm{inl}\,1)$, $s(\mathrm{inl}\,1, \mathrm{inl}\,2)$, and
     $s(\mathrm{inl}\,2, \mathrm{inl}\,0)$. Since $S$ contains no base vertices, all three
     base-triangle edges have identical distance vectors $(1, 1, 1, 1, 1)$ with respect to $S$, so
     $S$ is not an edge resolving set.
  2. **Isolated base edge ($CS_1 \cong K_4$, $H = P_2$)**: In
     $CS_1 = \mathrm{edgeTetrahedronNetwork}(\mathrm{pathGraph}\,2)$, all $4$ vertices have degree
     $3$, so the unique tetrahedron has $|C| = 4$ and there are no twin tetrahedra, no Type I
     tetrahedra ($|C| = 3$), and no Type II tetrahedra ($|C| = 2$). Consequently $S = \emptyset$
     satisfies (i), (ii), and (iii) vacuously, while failing to resolve the $6$ edges of $CS_1$
     ($\dim_E(CS_1) = 3$).
- **Counterexamples in Lean**:
  - `Papers.arxiv_2406_07019.cyclicSilicateGraph_three_counterexample_lemma2`
    (`Papers/arxiv_2406_07019/CyclicSilicate.lean`)
  - `Papers.arxiv_2406_07019.chainSilicateGraph_one_counterexample_lemma2`
    (`Papers/arxiv_2406_07019/ChainSilicate.lean`)
- **Formalized statement**: `Papers.arxiv_2406_07019.isEdgeMetricGenerator_of_cubic_conditions`
  (`Papers/arxiv_2406_07019/SilicateGeneratorCriterion.lean`) proves under standard Lean axioms that
  when $H$ is locally finite, triangle-free (`H.CliqueFree 3`), and has no isolated edges (every
  edge of $H$ shares an endpoint with another edge of $H$), any vertex set $S$ satisfying (i)–(iii)
  is an edge resolving set of `edgeTetrahedronNetwork H`.

### 2. Section 3, Theorem 4 (`silicate_arxiv.tex:225–234`, odd cyclic silicate $CC_n$ at $n = 3$)

- **Source statement**: For any odd integer $n \ge 3$, $\dim_E(CC_n) = \frac{3(n+1)}{2} - 1$.
- **Note**: At $n = 3$, the formula evaluates to $\frac{3(3+1)}{2} - 1 = 5$, whereas the
  exact edge metric dimension of $CC_3$ is $\dim_E(CC_3) = 7$. The proof in
  `silicate_arxiv.tex:228–234` constructs a $5$-vertex set of degree-3 vertices with
  $l(w_1) = 1, l(w_2) = 2, l(w_3) = 2$ and appeals to Lemma 2 (label `ubd`), which does not hold
  on $CC_3$ for the reason above. In $CC_3$, no private degree-3 vertex distinguishes any two of the
  three base-triangle edges, so every edge resolving set must contain at least $2$ of the $3$
  degree-6 base vertices in addition to at least $5$ of the $6$ private degree-3 vertices, giving
  $\dim_E(CC_3) \ge 2 + 5 = 7$; conversely, the $7$-vertex set `cyclicThreeBasis` resolves all $18$
  edges of $CC_3$.
- **Counterexample and exact value in Lean**:
  - `Papers.arxiv_2406_07019.edgeMetricDim_cyclicSilicateGraph_three` (`= 7`)
  - `Papers.arxiv_2406_07019.isEdgeMetricBasis_cyclicThreeBasis`
  - `Papers.arxiv_2406_07019.cyclicSilicateGraph_three_ne_paper_formula`
    (`(cyclicSilicateGraph 3).edgeMetricDim ≠ 3 * (3 + 1) / 2 - 1`)
  (`Papers/arxiv_2406_07019/CyclicSilicate.lean`)
- **Formalized statement**: `Papers.arxiv_2406_07019.edgeMetricDim_cyclicSilicateGraph_odd`
  (`Papers/arxiv_2406_07019/CyclicSilicate.lean`) proves under standard Lean axioms that for every
  odd $n \ge 5$, $\dim_E(CC_n) = \frac{3(n+1)}{2} - 1$.

## Source & Attribution

- **Title**: *Edge Metric Dimension of Silicate Networks*
- **Author(s)**: S. Prabhu, T. Jenifer Janany
- **Copyright**: Copyright © 2024 S. Prabhu, T. Jenifer Janany (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07019 (`arXiv:2406.07019v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, structural lemmas, exact edge metric dimension formulas, explicit edge metric
basis constructions, and counterexample analyses in `Papers.arxiv_2406_07019` are proved **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems and no unproved conjecture hypotheses.

Two statement discrepancies in `arXiv:2406.07019v1` are documented in `## Formalization Notes` with
compiling counterexamples and adjusted formulations:

1. **Section 3, Lemma 2 (label `ubd`)**: The cubic-vertex sufficiency conditions require the base
   graph $H$ of `edgeTetrahedronNetwork H` to be triangle-free (`H.CliqueFree 3`) and to have no
   isolated edges. Without these conditions, the 5-vertex cubic set `cyclicBasisSet 3` satisfies
   all three hypotheses on $CC_3$ (`H = cycleGraph 3`) yet fails to resolve the base triangle edges
   (`cyclicSilicateGraph_three_counterexample_lemma2`), and `∅` satisfies all three hypotheses
   vacuously on $CS_1 \cong K_4$ (`H = pathGraph 2`) while failing to resolve its 6 edges
   (`chainSilicateGraph_one_counterexample_lemma2`). The amended criterion
   `isEdgeMetricGenerator_of_cubic_conditions` holds for all locally finite triangle-free base
   graphs without isolated edges.
2. **Section 3, Theorem 4 (odd cyclic silicate $CC_n$ at $n = 3$)**: For $n = 3$, the stated
   formula $\frac{3(n+1)}{2} - 1$ gives $5$, whereas in fact $\dim_E(CC_3) = 7$
   (`edgeMetricDim_cyclicSilicateGraph_three`, `cyclicSilicateGraph_three_ne_paper_formula`). For
   all odd $n \ge 5$, $\dim_E(CC_n) = \frac{3(n+1)}{2} - 1$ holds as stated
   (`edgeMetricDim_cyclicSilicateGraph_odd`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2406_07019/SilicateNetwork.lean` | Silicate tetrahedron $K_4$ (`silicateTetrahedron`, `edgeMetricDim_silicateTetrahedron`), general silicate construction `edgeTetrahedronNetwork H` over `SimpleGraph W`, vertex count $\|W\| + 2\|E(H)\|$ and edge count $6\|E(H)\|$, connectedness, degree formulas, induced tetrahedron and `onePointUnionPair` twin-tetrahedron isomorphisms, and Section 3 predicates (`IsTetrahedron`, `IsTwinTetrahedron`, `IsCubicVertex`, `cubicSet`, `IsTypeITetrahedron`, `IsTypeIITetrahedron`). |
| `Papers/arxiv_2406_07019/SilicateResolving.lean` | Twin-tetrahedron cubic exclusion lower bound (`ncard_cubicSet_sdiff_le_one_of_isTwinTetrahedron`, Lemma 1, label `lbd`), Type I and Type II distance-vector profiles (`typeITetrahedron_edgeEDist_profile`, `typeIITetrahedron_edgeEDist_profile`), and cubic-intersection lower bounds (`two_le_ncard_inter_cubicSet_of_isTypeITetrahedron`, `one_le_ncard_inter_cubicSet_of_isTypeIITetrahedron`, Remark 1, label `k4lbd`). |
| `Papers/arxiv_2406_07019/SilicateGeneratorCriterion.lean` | Twin-tetrahedron and Type I/II tetrahedron classification in `edgeTetrahedronNetwork H` and the repaired edge-resolving sufficiency criterion `isEdgeMetricGenerator_of_cubic_conditions` (amended Lemma 2, label `ubd`). |
| `Papers/arxiv_2406_07019/ChainSilicate.lean` | Chain silicate network `chainSilicateGraph n` ($CS_n = \mathrm{edgeTetrahedronNetwork}(\mathrm{pathGraph}(n+1))$), vertex count $3n+1$, edge count $6n$, connectedness, $CS_1 \cong K_4$ (`edgeMetricDim_chainSilicateGraph_one`), isolated-edge counterexample `chainSilicateGraph_one_counterexample_lemma2`, Theorem 1 (`edgeMetricDim_chainSilicateGraph_even` for even $n \ge 2$), Theorem 2 (`edgeMetricDim_chainSilicateGraph_odd` for odd $n$), and explicit edge metric bases for $CS_1$, $CS_2$, $CS_4$, and $CS_7$. |
| `Papers/arxiv_2406_07019/CyclicSilicate.lean` | Cyclic silicate network `cyclicSilicateGraph n` ($CC_n = \mathrm{edgeTetrahedronNetwork}(\mathrm{cycleGraph}\,n)$), vertex count $3n$ and edge count $6n$ ($n \ge 3$), connectedness ($n \ge 1$), Theorem 3 (`edgeMetricDim_cyclicSilicateGraph_even` for even $n \ge 4$), amended Theorem 4 (`edgeMetricDim_cyclicSilicateGraph_odd` for odd $n \ge 5$), exact value $\dim_E(CC_3) = 7$ (`edgeMetricDim_cyclicSilicateGraph_three`) with counterexamples `cyclicSilicateGraph_three_counterexample_lemma2` and `cyclicSilicateGraph_three_ne_paper_formula`, and explicit edge metric bases for $CC_3$, $CC_4$, $CC_5$, and $CC_8$. |

## Source Correspondence (`arXiv:2406.07019v1`)

| Source item (`silicate_arxiv.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 2, silicate tetrahedron $SiO_4$ (Figure 2, label `silicate`) | `silicateTetrahedron`, `card_silicateTetrahedron_edgeSet`, `edgeMetricDim_silicateTetrahedron`, `edgeTetrahedronNetwork`, `tetrahedron_iso_silicateTetrahedron` |
| Section 2, chain silicate $CS_n$: $3n+1$ vertices, $6n$ edges (Figure 3, label `cs`) | `chainSilicateGraph`, `card_chainSilicateGraph_verts`, `card_chainSilicateGraph_edgeSet`, `chainSilicateGraph_connected` |
| Section 2, cyclic silicate $CC_n$: $3n$ vertices, $6n$ edges (Figure 4, label `cc`) | `cyclicSilicateGraph`, `card_cyclicSilicateGraph_verts`, `card_cyclicSilicateGraph_edgeSet`, `cyclicSilicateGraph_connected` |
| Section 3, twin tetrahedra & cubic sets (Figures 5–6, labels `tt`, `k4`) | `IsTetrahedron`, `IsTwinTetrahedron`, `twinTetrahedron_iso_onePointUnionPair`, `IsCubicVertex`, `cubicSet`, `IsTypeITetrahedron`, `IsTypeIITetrahedron` |
| Section 3, Lemma 1 (label `lbd`) | `ncard_cubicSet_sdiff_le_one_of_isTwinTetrahedron` |
| Section 3, Type I & II distance profiles (lines 157–176) | `typeITetrahedron_edgeEDist_profile`, `typeIITetrahedron_edgeEDist_profile` |
| Section 3, Remark 1 (label `k4lbd`) | `two_le_ncard_inter_cubicSet_of_isTypeITetrahedron`, `one_le_ncard_inter_cubicSet_of_isTypeIITetrahedron` |
| Section 3, Lemma 2 (label `ubd`, repaired) | `isEdgeMetricGenerator_of_cubic_conditions` (with counterexamples `cyclicSilicateGraph_three_counterexample_lemma2` and `chainSilicateGraph_one_counterexample_lemma2`) |
| Section 3, Theorem 1 ($\dim_E(CS_n) = \frac{3n}{2} + 2$ for even $n \ge 2$) | `edgeMetricDim_chainSilicateGraph_even`, `isEdgeMetricBasis_csTwoBasis`, `isEdgeMetricBasis_chainBasis_even` |
| Section 3, Theorem 2 ($\dim_E(CS_n) = \frac{3(n+1)}{2}$ for odd $n \ge 1$) | `edgeMetricDim_chainSilicateGraph_odd`, `isEdgeMetricBasis_csOneBasis`, `isEdgeMetricBasis_chainBasis_odd` |
| Section 3, Theorem 3 ($\dim_E(CC_n) = \frac{3n}{2}$ for even $n \ge 4$) | `edgeMetricDim_cyclicSilicateGraph_even`, `isEdgeMetricBasis_cyclicBasisSet_even` |
| Section 3, Theorem 4 ($\dim_E(CC_n) = \frac{3(n+1)}{2} - 1$, repaired to odd $n \ge 5$; $\dim_E(CC_3) = 7$) | `edgeMetricDim_cyclicSilicateGraph_odd`, `isEdgeMetricBasis_cyclicBasisSet_odd`, `edgeMetricDim_cyclicSilicateGraph_three`, `isEdgeMetricBasis_cyclicThreeBasis`, `cyclicSilicateGraph_three_ne_paper_formula` |
