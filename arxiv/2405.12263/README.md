# On Edge Irregularity Strength of Cycle-Star Graphs (`arXiv:2405.12263v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the paper *On edge irregularity strength of cycle-star
graphs* by Umme Salma, H. M. Nagesh, and Narahari N (`arXiv:2405.12263v1`). All declarations are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero custom axioms or imported megatheorems.

## Source & Attribution

- **Title**: *On edge irregularity strength of cycle-star graphs*
- **Authors**: Umme Salma, H. M. Nagesh, and Narahari N
- **Copyright**: Copyright © 2024 Umme Salma, H. M. Nagesh, and Narahari N (retained under
  CC BY 4.0)
- **Source**: https://arxiv.org/abs/2405.12263v1 (`arXiv:2405.12263v1`, submitted 2024-05-20;
  published in *Proyecciones Journal of Mathematics*, Vol. 43, No. 3, pp. 725–741, June 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code at
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind, as
  set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2405.12263.lean` and
  `Papers/arxiv-2405.12263/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from `arXiv:2405.12263v1`, translating its definitions,
  theorems, proofs, and concluding conjecture into formally verified Lean 4 code. No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For a finite simple graph $G = (V, E)$, a vertex $k$-labeling $\phi : V \to \{1, 2, \dots, k\}$
($k \ge 1$) assigns weight $w_\phi(uv) = \phi(u) + \phi(v)$ to each edge $uv \in E$. Such a
labeling is *edge-irregular* if distinct edges receive distinct weights, and the minimum $k$ for
which $G$ admits an edge-irregular $k$-labeling is its *edge irregularity strength*
$\mathrm{es}(G)$. For $k \ge 3$ and $m = n - k \ge 1$, the *cycle-star graph* $CS_{k, n-k}$ of
order $n$ consists of a $k$-cycle $C_k$ with $n - k$ pendant leaves attached to a single cycle
vertex.

Every formalizable result in `arXiv:2405.12263v1` is formalized on Mathlib's `SimpleGraph` carrier:

1. **General edge-irregularity theory & Theorem 3.1**
   (`PaperLib/Combinatorics/SimpleGraph/EdgeIrregularity.lean`):
   Induced edge weights `SimpleGraph.edgeWeight`, vertex and edge-irregular $k$-labelings
   (`SimpleGraph.IsVertexLabeling`, `SimpleGraph.IsEdgeIrregularLabeling`,
   `SimpleGraph.EdgeIrregularLabelable`), finite attainment of
   `SimpleGraph.edgeIrregularityStrength`, graph-isomorphism invariance, the Ahmad–Al-Mushayt–Bača
   lower bound
   \[
     \mathrm{es}(G) \ge \max\left\{\left\lceil \frac{|E(G)| + 1}{2} \right\rceil, \Delta(G)\right\}
   \]
   (`SimpleGraph.max_ceil_card_edgeFinset_maxDegree_le_edgeIrregularityStrength`), and exact
   values on edgeless graphs, stars, paths (cited in Section 2), $K_3$, and $K_4$ (showing that
   the lower bound can be strict).
2. **Cycle-star graph carriers, indexed presentation, and metric properties**
   (`Papers/arxiv-2405.12263/CycleStar.lean`):
   Canonical cycle-star graph `Papers.arxiv_2405_12263.cycleStarGraph k m` on `Fin k ⊕ Fin m`, the
   explicit $n$-vertex presentation `Papers.arxiv_2405_12263.cycleStarIndexedGraph k n` on `Fin n`
   from Section 1 and its computable graph isomorphism
   `Papers.arxiv_2405_12263.cycleStarIndexedIso` onto `cycleStarGraph k (n - k)`, exact edge count
   $k + m = n$ and maximum degree $m + 2 = n - k + 2$, connectedness, cycle containment,
   eccentricity, radius $\lfloor k / 2 \rfloor$, hub centrality (`hub_mem_center_cycleStarGraph`),
   diameter $\lfloor k / 2 \rfloor + 1$, and the Figure 1 examples $CS_{3,4}$ and $CS_{4,3}$.
3. **Exact formulas for $3 \le k \le 7$ (`Theorems 3.2–3.6`) and Figures 2–10**
   (`Papers/arxiv-2405.12263/SmallCycles.lean`):
   Explicit Section 3 vertex $k$-labelings (`cycleStarLabeling3` through `cycleStarLabeling7`) and
   exact evaluations of $\mathrm{es}(CS_{k, n-k})$ for $k = 3, 4, 5, 6, 7$ and $n - k \ge 1$ on
   both `cycleStarGraph k (n - k)` and `cycleStarIndexedGraph k n`, together with all concrete
   graphs depicted in Figures 1–10.
4. **Concluding conjecture (`Conjecture 3.1`) and unconditional general proof**
   (`Papers/arxiv-2405.12263/GeneralCycleStar.lean`):
   Statement of `Papers.arxiv_2405_12263.CycleStarEdgeIrregularityConjecture` for $k \ge 8$ and
   $n - k \ge 1$:
   \[
     \mathrm{es}(CS_{k, n-k}) = \begin{cases}
       \left\lceil \frac{n + 1}{2} \right\rceil & \text{for } k + 1 \le n \le 2k - 4, \\
       n - k + 2 & \text{for } n \ge 2k - 3,
     \end{cases}
   \]
   together with an explicit closed-form vertex labeling
   `Papers.arxiv_2405_12263.cycleStarGeneralLabeling` valid for all $k \ge 4$ and $m \ge 1$ that
   proves `Papers.arxiv_2405_12263.cycleStarEdgeIrregularityConjecture_holds` unconditionally and
   establishes the unified formula
   $\mathrm{es}(CS_{k, n-k}) = \max\{\lceil (n + 1) / 2 \rceil, n - k + 2\}$ for every $k \ge 3$ and
   $n - k \ge 1$.

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`es(G)`), Section 2 benchmarks, Section 3 Theorem 3.1 | `PaperLib/Combinatorics/SimpleGraph/EdgeIrregularity.lean` | `SimpleGraph.edgeWeight`, `SimpleGraph.IsEdgeIrregularLabeling`, `SimpleGraph.edgeIrregularityStrength`, `SimpleGraph.max_ceil_card_edgeFinset_maxDegree_le_edgeIrregularityStrength`, `SimpleGraph.edgeIrregularityStrength_starGraph`, `SimpleGraph.edgeIrregularityStrength_pathGraph` |
| Section 1 ($CS_{k, n-k}$, Figure 1), Section 3 metric/center definitions | `Papers/arxiv-2405.12263/CycleStar.lean` | `Papers.arxiv_2405_12263.cycleStarGraph`, `Papers.arxiv_2405_12263.cycleStarIndexedGraph`, `Papers.arxiv_2405_12263.cycleStarIndexedIso`, `Papers.arxiv_2405_12263.card_edgeFinset_cycleStarGraph`, `Papers.arxiv_2405_12263.maxDegree_cycleStarGraph`, `Papers.arxiv_2405_12263.radius_cycleStarGraph`, `Papers.arxiv_2405_12263.hub_mem_center_cycleStarGraph`, `Papers.arxiv_2405_12263.diam_cycleStarGraph` |
| Section 3 Theorems 3.2–3.6 ($3 \le k \le 7$), Figures 2–10 | `Papers/arxiv-2405.12263/SmallCycles.lean` | `Papers.arxiv_2405_12263.edgeIrregularityStrength_cycleStarGraph_three`, `Papers.arxiv_2405_12263.edgeIrregularityStrength_cycleStarGraph_four`, `Papers.arxiv_2405_12263.edgeIrregularityStrength_cycleStarGraph_five`, `Papers.arxiv_2405_12263.edgeIrregularityStrength_cycleStarGraph_six`, `Papers.arxiv_2405_12263.edgeIrregularityStrength_cycleStarGraph_seven` |
| Section 3 Conjecture 3.1 ($k \ge 8$) & unified $k \ge 3$ theorem | `Papers/arxiv-2405.12263/GeneralCycleStar.lean` | `Papers.arxiv_2405_12263.CycleStarEdgeIrregularityConjecture`, `Papers.arxiv_2405_12263.cycleStarGeneralLabeling`, `Papers.arxiv_2405_12263.edgeIrregularityStrength_cycleStarGraph`, `Papers.arxiv_2405_12263.edgeIrregularityStrength_cycleStarGraph_of_eight_le`, `Papers.arxiv_2405_12263.cycleStarEdgeIrregularityConjecture_holds` |
| Paper umbrella | `Papers/arxiv-2405.12263.lean` | Re-exports all modules above |

## Verification

```bash
lake build --no-ansi -q PaperLib.Combinatorics.SimpleGraph.EdgeIrregularity 'Papers.arxiv_2405_12263'
lake exe runLinter --no-build PaperLib.Combinatorics.SimpleGraph.EdgeIrregularity 'Papers.arxiv_2405_12263'
lake exe axioms --module 'Papers.arxiv_2405_12263'
lake exe module-system PaperLib Papers
```
