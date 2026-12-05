# Formalization of *Determining the Locating Rainbow Connection Number of Vertex-Transitive Graphs*

Lean 4 formalization of `arXiv:2403.06004v1` (*Determining the Locating Rainbow Connection Number of Vertex-Transitive Graphs* by Ariestha Widyastuty Bustan, ANM Salman, and Pritta Etriana Putri), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All sound results from Sections 1, 2.1, and 2.2.1 are formalized faithfully alongside the exact locating rainbow connection number of complement cycle graphs $R_{(n,3)} = \overline{C_n}$ for all $n \ge 5$, while Theorem 9 (`teo5`, `advance.tex:324-336`) in Section 2.2.2 and the cited `rvc(C_n)` formula in Theorem 5 (`cn1`, `advance.tex:90-105`) do not hold as stated and are formally disproved (with `cn1` repaired and Theorem 9 / `teo5` refuted on both $K_{3,3}$ and $R_{(14,3)}$; see `## Refuted Key Results` and `## Formalization Notes`).

## Formalization Notes

The notes below record mathematical discrepancies encountered when formalizing Bustan, Salman, and Putri, *Determining the Locating Rainbow Connection Number of Vertex-Transitive Graphs* (`arXiv:2403.06004v1`, `advance.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 5 (`cn1`, Rainbow Vertex Connection Number of Cycles, `advance.tex:90-105`)

- **Compiled statement (`advance.tex:90-105`, `cn1`, citing Li and Liu 2014)**: For $n \ge 3$, the paper states
  - $\mathrm{rvc}(C_n) = \lceil n / 2 \rceil - 2$ for $n \in \{3, 5, 9\}$,
  - $\mathrm{rvc}(C_n) = \lceil n / 2 \rceil - 1$ for $n \in \{4, 6, 7, 8, 10, 12, 13, 15\}$,
  - $\mathrm{rvc}(C_n) = \lceil n / 2 \rceil$ for $n = 14$ or $n \ge 16$.
- **Discrepancies**:
  1. At $n = 3$, the first branch gives $\lceil 3 / 2 \rceil - 2 = 0$, whereas $\mathrm{rvc}(C_3) = 1 = \lceil 3 / 2 \rceil - 1$.
  2. The order $n = 11$ is omitted from all three branches; $\mathrm{rvc}(C_{11}) = 5 = \lceil 11 / 2 \rceil - 1$.
- **Formalization**: Both witnesses (`Papers.arxiv_2403_06004.cn1_erratum_n3` and `Papers.arxiv_2403_06004.cn1_erratum_n11`) and the repaired classification (`Papers.arxiv_2403_06004.cn1_repaired`, proved from `SimpleGraph.rainbowVertexConnectionNumber_cycleGraph_eq_half_ceil`) are proved under standard Lean axioms in [`IntroResults.lean`](Papers/arxiv_2403_06004/IntroResults.lean).

### 2. Theorem 6 (`thm1`), Case 6 Odd Coloring (`advance.tex:198-206`)

- **Compiled claim**: Theorem 6 (`thm1`, `advance.tex:110-124`) itself is true and proved in full in `Papers.arxiv_2403_06004.thm1`. However, the explicit coloring given in Case 6(1) (`advance.tex:198-204`) for odd $n$ (`m = ⌈n / 2⌉` colors, setting $c(v_i) = i \bmod m$ for $i \neq m$ and $c(v_m) = m$) is not locating whenever $m$ is even ($n \equiv 3 \pmod 4$, $n \ge 19$).
- **Counterexample**: For $n = 19$ ($m = 10$), vertices $v_5$ and $v_{15}$ (0-indexed `4` and `14`) satisfy $d(v_5, v_{10}) = d(v_{15}, v_{10}) = 5$ and share identical distances to every color class in $C_{19}$. Formally verified under standard Lean axioms in `Papers.arxiv_2403_06004.thm1_case6_odd_coloring_erratum` in [`CycleColorings.lean`](Papers/arxiv_2403_06004/CycleColorings.lean).
- **Formalization**: When $m$ is even, swapping the colors assigned to vertices `3 * m / 2 - 1` and `3 * m / 2` (0-indexed) breaks the antipodal symmetry while keeping equal-color vertices at distance at least $m - 2$ along $C_{2m - 1}$. Formalized in `Papers.arxiv_2403_06004.case6OddColoring` and `Papers.arxiv_2403_06004.case6OddColoring_isLocatingRainbowColoring`. (Also note `advance.tex:206` prints `$n \neq 0$` for odd $n$.)

### 3. Theorem 9 (`teo5`) and the `(n, 3)`-Regular Class (`advance.tex:313-336, 358-391`)

- **Edge-set notation at `advance.tex:313`**: Line 313 prints `$j = (i+1)~\mathrm{mod}~n$` instead of `$j \neq (i+1)~\mathrm{mod}~n$`; Figure `fig7` (`Figure/n3reg.png`) and the prose defining $R_{(n,3)}$ as removing a cycle from $K_n$ fix the intended graph as `(cycleGraph n)ᶜ` (`Papers.arxiv_2403_06004.complCycleGraph` in [`ComplCycleBasic.lean`](Papers/arxiv_2403_06004/ComplCycleBasic.lean)).
- **Compiled statement (`advance.tex:324-336`, `teo5`) and isomorphism remark (`advance.tex:391`)**: Theorem `teo5` states that for every integer $n \ge 5$, if $R_{(n,3)}$ is a regular graph of order $n$ with all vertices of degree $n - 3$, then
  $$\mathrm{rvcl}(R_{(n,3)}) = \left\lceil \frac{n}{2} \right\rceil - \left\lceil \frac{n}{10} \right\rceil + \begin{cases} 2, & \text{if } n \equiv 2 \text{ or } 4 \pmod{10}, \\ 1, & \text{otherwise}, \end{cases}$$
  and line 391 states that all regular graphs in the studied classes are isomorphic within each class.
- **Disproofs under standard Lean axioms**:
  1. **General $(n - 3)$-regular connected vertex-transitive graphs (`n = 6`)**: The complete bipartite graph $K_{3,3}$ (`completeBipartiteGraph (Fin 3) (Fin 3)`) is connected, vertex-transitive, of order $6 \ge 5$, $(6 - 3)$-regular, and has diameter $2$, yet is not isomorphic to `complCycleGraph 6` and satisfies $\mathrm{rvcl}(K_{3,3}) = 4 \neq 3 = \mathrm{teo5Formula}(6)$ (`Papers.arxiv_2403_06004.teo5_disproof_general_regular`, `Papers.arxiv_2403_06004.teo5_not_forall_general`, and `Papers.arxiv_2403_06004.k33_locatingRainbowConnectionNumber` in [`ComplCycleGraphs.lean`](Papers/arxiv_2403_06004/ComplCycleGraphs.lean)).
  2. **Complement cycle graph `complCycleGraph 14` (`n = 14`)**: Even on the explicit complement cycle graph $R_{(n,3)} = (C_n)^c$, the standing hypotheses hold (`Papers.arxiv_2403_06004.teo5_standing_hypotheses_nonempty`), yet at $n = 14$, $\mathrm{teo5Formula}(14) = 7$ whereas $\mathrm{rvcl}(R_{(14,3)}) = 6$ (`Papers.arxiv_2403_06004.teo5_disproof_complCycleGraph_14` and `Papers.arxiv_2403_06004.teo5_not_forall_complCycleGraph`).
- **Exact classification and proof discrepancies**: `Papers.arxiv_2403_06004.complCycleGraph_locatingRainbowConnectionNumber` proves that for all $n \ge 5$,
  $$\mathrm{rvcl}(\overline{C_n}) = \begin{cases} 3, & n = 6, \\ \lfloor n / 3 \rfloor + 2 = (n + 6) / 3, & n = 5 \text{ or } n \ge 7. \end{cases}$$
  This agrees with `teo5Formula n` for $5 \le n \le 13$ (`Papers.arxiv_2403_06004.teo5_agrees_le_thirteen`, including Figures `R56`, `R456`, and `R7-22`), and first diverges at $n = 14$ (coinciding again only at $n \in \{15, 16, 18, 21\}$, and strictly differing for all $n \ge 22$). In the proof (`advance.tex:354-365`), the counting argument omits singleton color classes that do not leave two adjacent vertices uncolored and leaves gaps of length $5$ instead of $3$ in the coloring rule (and Step (b) at line 361 prints "even $r$" in place of "odd $r$").

## Source & Attribution

- **Title**: *Determining the Locating Rainbow Connection Number of Vertex-Transitive Graphs*
- **Author(s)**: Ariestha Widyastuty Bustan, ANM Salman, Pritta Etriana Putri
- **Copyright**: Copyright © 2024 Ariestha Widyastuty Bustan, ANM Salman, Pritta Etriana Putri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.06004 (`arXiv:2403.06004v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- Theorem 9 (advance.tex:324) (`teo5`, lines 324–336, `arXiv:2403.06004v1`) and the isomorphism remark at line 391 are refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`ComplCycleGraphs.lean`](Papers/arxiv_2403_06004/ComplCycleGraphs.lean) via `Papers.arxiv_2403_06004.teo5_disproof_general_regular` and `Papers.arxiv_2403_06004.teo5_not_forall_general` (on $K_{3,3}$ at $n = 6$, with `Papers.arxiv_2403_06004.k33_locatingRainbowConnectionNumber` proving `rvcl(K_{3,3}) = 4`) as well as `Papers.arxiv_2403_06004.teo5_disproof_complCycleGraph_14` and `Papers.arxiv_2403_06004.teo5_not_forall_complCycleGraph` (on `complCycleGraph 14`), paired with the standing-hypothesis non-vacuity witness `Papers.arxiv_2403_06004.teo5_standing_hypotheses_nonempty`, exact classification `Papers.arxiv_2403_06004.complCycleGraph_locatingRainbowConnectionNumber`, and `Papers.arxiv_2403_06004.teo5_agrees_le_thirteen` ($5 \le n \le 13$); see `## Formalization Notes`. Downstream results not formalized (depend on refuted Theorem 9 / teo5): None — Theorem 9 (`teo5`) is the final theorem in Section 2.2.2; the independent small-order observations at lines 374–389 (Figures `R456` and `R7-22`) hold and are proved directly as `Papers.arxiv_2403_06004.figR456` and `Papers.arxiv_2403_06004.figR722`.

## Module Inventory

| Module | Source Coverage (`advance.tex`) | Key Declarations (`Papers.arxiv_2403_06004`) |
|:--- |:--- |:--- |
| [`IntroResults.lean`](Papers/arxiv_2403_06004/IntroResults.lean) | Section 1 (`eq1`, `lemma1`, `lemamemuatliangkaran`, `lemakn`, `theoremdiam`) and Section 2.1 (`cn1`, L43–105) | `eq1`, `lemma1`, `lemamemuatliangkaran`, `lemakn`, `theoremdiam`, `cn1_repaired`, `cn1_erratum_n3`, `cn1_erratum_n11` |
| [`CycleColoringsBasic.lean`](Papers/arxiv_2403_06004/CycleColoringsBasic.lean) | Section 2.1 cycle symmetry, distance/arc helpers, Figure 3 (`fig3`), Case 1 (`3 ≤ n ≤ 7`, L110–140) | `cycleGraph_isVertexTransitive`, `cycleGraph_isRegularOfDegree`, `cycleGraph_edist_eq`, `isLocatingRainbowColoring_cycleGraph_iff_check`, `fig3`, `thm1_case1` |
| [`CycleSmallCases.lean`](Papers/arxiv_2403_06004/CycleSmallCases.lean) | Section 2.1 Figures 4–5 (`fig4`, `fig5`) and Cases 2–5 (`n ∈ {8, 9, 10, 11, 12, 13, 15}`, L141–190) | `fig4`, `fig5`, `thm1_case2`, `thm1_case3`, `thm1_case4`, `thm1_case5` |
| [`CycleColorings.lean`](Papers/arxiv_2403_06004/CycleColorings.lean) | Section 2.1 Case 6 (`n = 14` or `16 ≤ n`) and full `thm1` (L110–124, L191–225) | `thm1_case6_odd_coloring_erratum`, `case6OddColoring`, `case6EvenColoring`, `thm1_case6`, `thm1` |
| [`RegularDiamTwo.lean`](Papers/arxiv_2403_06004/RegularDiamTwo.lean) | Section 2.2 diameter-`2` helpers and Lemma `co2` (L228–252) | `ediam_eq_two_of_isRegularOfDegree_sub`, `isRainbowVertexColoring_of_ediam_le_two`, `co2_part1`, `co2_part2`, `co2_part3`, `co2_for_coloring`, `co2` |
| [`RegularGraphs.lean`](Papers/arxiv_2403_06004/RegularGraphs.lean) | Subsection 2.2.1 (`regTwoGraph`, `mainteo1`, Figures 8–9, L254–308) | `regTwoGraph`, `exists_antipodal_involution_and_equiv_of_isRegularOfDegree_sub_two`, `iso_regTwoGraph_of_isRegularOfDegree_sub_two`, `mainteo1`, `mainteo1_regTwoGraph`, `fig9`, `fig8` |
| [`ComplCycleBasic.lean`](Papers/arxiv_2403_06004/ComplCycleBasic.lean) | Subsection 2.2.2 `complCycleGraph`, Figure `fig7`, color-code helpers, and Figures `R56`/`R456`/`R7-22` colorings (L310–320, L344–389) | `complCycleGraph`, `complCycleGraph_isRegularOfDegree`, `complCycleGraph_isVertexTransitive`, `complCycleGraph_diam_eq_two`, `fig7`, `figR56_5Coloring`–`figR722_13Coloring` |
| [`ComplCycleLower.lean`](Papers/arxiv_2403_06004/ComplCycleLower.lean) | Sharp lower bound `(n + 6) / 3 ≤ r` on `complCycleGraph n` (`n ≥ 7`) | `le_of_isKLocatingRainbowColored_complCycleGraph` |
| [`ComplCycleGraphs.lean`](Papers/arxiv_2403_06004/ComplCycleGraphs.lean) | Subsection 2.2.2 exact classification, Theorem `teo5` disproofs, and Figures `R56`, `R456`, `R7-22` (L321–391) | `complCycleUpperColoring`, `complCycleGraph_locatingRainbowConnectionNumber`, `teo5Formula`, `teo5_standing_hypotheses_nonempty`, `teo5_disproof_general_regular`, `k33_locatingRainbowConnectionNumber`, `teo5_disproof_complCycleGraph_14`, `teo5_not_forall_general`, `teo5_not_forall_complCycleGraph`, `teo5_agrees_le_thirteen`, `figR56`, `figR456`, `figR722` |

## Upstream Foundation Modules

Reusable paper-independent definitions and theorems sit in `PaperLib/`:

- `PaperLib.Combinatorics.SimpleGraph.RainbowVertexConnection`: `SimpleGraph.Walk.IsRainbowVertex`, `SimpleGraph.IsRainbowVertexColoring`, and `SimpleGraph.rainbowVertexConnectionNumber`.
- `PaperLib.Combinatorics.SimpleGraph.RainbowVertexCycle`: cyclic walk dichotomy and complete classification `SimpleGraph.rainbowVertexConnectionNumber_cycleGraph` / `_eq_half_ceil` for $n \ge 3$.
- `PaperLib.Combinatorics.SimpleGraph.LocatingRainbowConnection`: `SimpleGraph.IsLocatingRainbowColoring`, `SimpleGraph.locatingRainbowConnectionNumber`, twin color separation (`ne_of_edist_eq`), non-acyclic lower bound (`three_le_locatingRainbowConnectionNumber_of_not_isAcyclic`), complete-graph characterization (`locatingRainbowConnectionNumber_eq_card_iff_iso_top`), and diameter bound (`card_le_mul_diam_pow_of_locatingRainbowConnectionNumber_eq`).
