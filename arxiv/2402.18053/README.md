# Note on Vertex Disjoint Rainbow Triangles in Edge-Colored Graphs (`arXiv:2402.18053`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jürgen Kritschgau, tahda queer, Cyrus Young, and Wohua Zhou, *Note on vertex disjoint rainbow triangles in edge-colored graphs* (`arXiv:2402.18053`).

## Source & Attribution

- **Title**: *Note on vertex disjoint rainbow triangles in edge-colored graphs*
- **Author(s)**: Jürgen Kritschgau, tahda queer, Cyrus Young, Wohua Zhou
- **Copyright**: Copyright © 2024 Jürgen Kritschgau, tahda queer, Cyrus Young, Wohua Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.18053 (`arXiv:2402.18053v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The paper's main open conjecture is formalized as the `Prop` predicate `Papers.arxiv_2402_18053.kritschgauQueerYoungZhouConjecture` (`Defs.lean`) without assuming it as an axiom.

## Formalization Notes

Three minor statement discrepancies in the compiled source `paper.tex` (`arXiv:2402.18053`) are documented below, each with a compiling Lean counterexample satisfying all applicable hypotheses of the paper and a proved repaired statement:

1. **Anti-Ramsey number $\mathrm{rb}(K_{n - 3(m - 1)}, K_3)$ (Section 1, `paper.tex:326`)**:
   - Prior to Proposition `\label{thm:main1}`, summarizing Erdős–Simonovits–Sós on $n - k(m - 1)$ vertices, the text writes $\mathrm{rb}(K_{n - 3(m - 1)}, K_3) = n$. For $m \ge 1$ and $n \ge 3m$, the anti-Ramsey number of $K_3$ in $K_N$ is $N$, so $\mathrm{rb}(K_{n - 3(m - 1)}, K_3) = n - 3(m - 1)$ (equality with $n$ holds only when $m = 1$).
   - **Lean counterexample**: `Papers.arxiv_2402_18053.antiRamsey_k3_sub_counterexample` (`Papers/arxiv_2402_18053/DisjointCliques.lean`) proves at $(m, n) = (2, 6)$ that `rainbowNumber (⊤ : SimpleGraph (Fin (6 - 3 * (2 - 1)))) (⊤ : SimpleGraph (Fin 3)) = 3 ∧ 3 ≠ 6`.
   - **Repaired statement**: `Papers.arxiv_2402_18053.antiRamsey_k3_sub_eq` proves `rainbowNumber (⊤ : SimpleGraph (Fin (n - 3 * (m - 1)))) (⊤ : SimpleGraph (Fin 3)) = n - 3 * (m - 1)` for all `1 ≤ m` and `3 * m ≤ n`. Proposition `\label{thm:main1}` writes $\mathrm{rb}(K_{n - k(m - 1)}, K_k)$ symbolically and is unaffected.

2. **Boundary case comparing Construction `\label{con: m>1}` with L. Li–X. Li's construction (Section 2, `paper.tex:454`)**:
   - Justifying why Construction `\label{con: m>1}` exceeds L. Li and X. Li's construction for $m > 1$ and $n \ge 5m$, `paper.tex:454` states $\binom{n}{2} + mn - \binom{m + 1}{2} > \binom{n}{2} + n + 6m - 7$ when $m > 1$ and $n \ge 7 + m/2$. At the boundary $2n = 14 + m$ (even $m \ge 2$), equality holds between the two expressions; strict inequality holds for $2n > 14 + m$ (which still covers all $m \ge 2$, $n \ge 5m$).
   - **Lean counterexample**: At $(m, n) = (2, 8)$ (satisfying $m > 1$, $n \ge 7 + m/2 = 8$, and $n \ge 5m - 4 = 6$), both sides equal $41$, verified by `Papers.arxiv_2402_18053.sharpMK3_eq_liLi_two_eight` and at the graph level by `Papers.arxiv_2402_18053.sharpMK3_eq_liLi_construction_two_eight` (`Papers/arxiv_2402_18053/Constructions.lean`).
   - **Repaired statements**: `sharpMK3_ge_liLi_of_le` proves non-strict inequality for $m \ge 2$ and $14 + m \le 2n$; `sharpMK3_gt_liLi_of_lt` proves strict inequality for $m \ge 2$ and $14 + m < 2n$; and `liLiBound_le_sharpMK3` verifies that Construction `\label{con: m>1}` strictly exceeds L. Li–X. Li's conjectured threshold across all $m \ge 2$, $n \ge 5m$.

3. **Intermediate claim $k \ge 1$ at algorithm termination (Section 4, `paper.tex:639`)**:
   - In the proof of Theorem `\label{thm:main2}`, the color-count lower bound $c(G) > mn - \binom{m + 1}{2}$ is deferred until line 642, so prior to Claim `\label{claim:triangle.sat}` the proof assumes only $m \ge 2$, $G$ complete on $n \ge 9m + 8$ vertices, and $G$ has no proper $mK_3$. Under these assumptions, `paper.tex:639` asserts: "By Theorem `\ref{thm: m=1}`, $k \ge 1$ and $c(G_k) \le n - k - 1$." Without the global color-count lower bound on $G$, a complete proper-$mK_3$-free graph on $n \ge 9m + 8$ vertices may already contain no rainbow triangle and satisfy the termination inequalities at step $0$, giving $k = 0$.
   - **Lean counterexample**: For $m = 2$, $n = 26$, `gallaiTn 26` admits no proper $2K_3$, yet `satStep (gallaiTn 26) 26 2 0 Finset.univ = none` and `algoTermStep (gallaiTn 26) 2 = 0` (`Papers.arxiv_2402_18053.gallaiTn_satStep_zero_none`, `Papers/arxiv_2402_18053/CompleteGraphs.lean`).
   - **Repaired argument**: Because Claim `\label{claim:add.vertex}` establishes $k < m$, we have $k + 1 \le m$ for every $0 \le k < m$ including $k = 0$, so the telescoping sum bound $\sum_{i=1}^k W(G_i) + c(G_k) \le \sum_{i=1}^{k+1} (n - i) \le mn - \binom{m+1}{2}$ holds without needing $k \ge 1$ (`card_colorFinset_le_of_not_hasProperMK3`, `complete_properMK3_of_lt_card_colorFinset`).

## Module Map

### General Edge-Coloring Foundations (`PaperLib`)

- `PaperLib/Combinatorics/EdgeColoring/ColorSaturation.lean`: global color sets, rainbow edge labelings, rainbow subgraphs and cliques (`HasRainbowClique`), finite `ℕ`-palette reindexing, color saturation (`saturatedColorCount`), ideal saturation (`ideallySaturatedColorCount`), sequential ideal saturation (`seqIdealSatCount`), Observation `\label{obs:saturation}`, Lemma `\label{lem1*}`, and Lemma `\label{lem2*}` (rainbow star edge extraction).
- `PaperLib/Combinatorics/EdgeColoring/AntiRamseyClique.lean`: `SimpleGraph.rainbowNumber`, the Gallai construction, Li–Ning–Xu–Zhang's triangle threshold (`hasRainbowClique_three_of_choose_le`), Turán rainbow colorings, Montellano-Ballesteros–Neumann-Lara's exact clique anti-Ramsey numbers, and Xu–Hu–Wang–Zhang's clique threshold (`hasRainbowClique_of_turanNumber_le`, `hasRainbowClique_of_rainbowNumber_le`).

### Paper Formalization (`Papers/arxiv-2402.18053`)

| Paper Section / Labels | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 (`conj:main1`) | `Papers/arxiv_2402_18053/Defs.lean` | `HasVertexDisjointRainbowCliques`, `HasProperMK3`, `kritschgauQueerYoungZhouConjecture`, `kritschgauQueerYoungZhouConjecture_iff_fin`, `exists_hasProperMK3_two_fin_six` |
| Section 1 (`thm: m=1`, `thm:cliques`, `cor:cliques`) & Section 3 (`thm:main1`) | `Papers/arxiv_2402_18053/DisjointCliques.lean` | `hasProperMK3_one_of_turan_lt`, `liNingXuZhang_triangle`, `xuHuWangZhang_clique`, `xuHuWangZhang_rainbowNumber`, `antiRamsey_k_sub_eq`, `antiRamsey_k3_sub_eq`, `antiRamsey_k3_sub_counterexample`, `disjointCliqueThreshold`, `edge_add_color_loss_le_of_isNClique`, `hasVertexDisjointRainbowCliques_of_disjointCliqueThreshold_le`, `hasProperMK3_of_disjointCliqueThreshold_le`, `exists_disjointCliqueThreshold_witness_fin_six` |
| Section 2 (`sec: 2`, `con: m>1`) | `Papers/arxiv_2402_18053/Constructions.lean` | `gallaiTn`, `liLiConjecture`, `liLiConstruction`, `sharpMK3Construction`, `not_hasProperMK3_sharpMK3Construction`, `not_liLiConjecture`, `counterexample_liLiConjecture_ten_two`, `sharpMK3_eq_liLi_construction_two_eight`, `joinTuranRainbowConstruction`, `sharpMK3_lt_joinTuranRainbow` |
| Section 4 (`thm:main2`, `claim:add.vertex`, `claim:triangle.sat`) | `Papers/arxiv_2402_18053/CompleteGraphs.lean` | `induceTopColoring`, `satStep`, `algoSeq`, `algoTermStep`, `hasProperMK3_algoSeq`, `algoTermStep_lt_of_not_hasProperMK3`, `not_hasProperMK3_one_algoTermStep`, `card_colorFinset_algoTermStep_le`, `card_colorFinset_le_of_not_hasProperMK3`, `complete_top_properMK3_of_lt_card_colorFinset`, `complete_properMK3_of_lt_card_colorFinset`, `gallaiTn_satStep_zero_none`, `exists_thm_main2_witness_fin_twentySix` |
| Paper Umbrella | `Papers/arxiv_2402_18053.lean` | Re-exports `Defs`, `Constructions`, `DisjointCliques`, and `CompleteGraphs` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2402_18053'
```
