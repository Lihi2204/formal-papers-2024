# Generating Trees and Fibonacci Polyominoes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Generating Trees and Fibonacci Polyominoes* by Juan F. Pulido, José L.
Ramírez, and Andrés R. Vindas-Meléndez (`arXiv:2411.17812v1`).

## Formalization Notes

All main theorems and generating-function closed forms in *Generating Trees and Fibonacci
Polyominoes* by Juan F. Pulido, José L. Ramírez, and Andrés R. Vindas-Meléndez
(`arXiv:2411.17812v1`, submitted 2024-11-26) hold as stated. Below we record three minor numerical
and exposition discrepancies encountered while formalizing `main.tex`
(`arXiv:2411.17812v1`), together with their Lean counterexamples and amended statements.

---

### 1. Subsubsection 2.2.2, Table 2: Printed Value of $d_2(9)$

- **Source location**: `main.tex`, line 388 (`arXiv:2411.17812v1`, Table 2, row $p = 2$, column $n = 9$).
- **Observation**: Table 2 lists the sequence $d_2(n)$ (the number of $2$-Fibonacci polyominoes of area $n$) for $1 \le n \le 10$ as `0, 1, 1, 1, 2, 2, 3, 4, 4, 7`, printing $d_2(9) = 4$. Under the fixed-area generating function $(1 - y^2 - y^3)^{-1}$ (line 379, Padovan sequence) and the composition bijection of Theorem 2.2 (`\label{bijcom}`, parts in $A_2 = \{2, 3\}$), the exact count at $n = 9$ is $d_2(9) = 5$: the five compositions of $9$ with parts in $\{2, 3\}$ are $(3, 3, 3)$, $(3, 2, 2, 2)$, $(2, 3, 2, 2)$, $(2, 2, 3, 2)$, and $(2, 2, 2, 3)$, corresponding to the five $2$-Fibonacci words `212121`, `21222`, `22122`, `22212`, and `22221`. All other entries in rows $p = 2$ and $p = 3$ of Table 2 agree with $d_p(n)$.
- **Lean verification and counterexample** (`Papers/arxiv_2411_17812/PolyominoBijections.lean`):
  - `Papers.arxiv_2411_17812.fibPolyFixedAreaCount_two_nine` (`fibPolyFixedAreaCount 2 9 = 5`)
  - `Papers.arxiv_2411_17812.fibPolyFixedAreaCount_two_nine_ne_four` (`fibPolyFixedAreaCount 2 9 ≠ 4`)
  - `Papers.arxiv_2411_17812.fibWordsOfArea_two_nine_eq` and `Papers.arxiv_2411_17812.fibWordsOfArea_two_nine_compositions` (explicit 5-element enumeration)
  - `Papers.arxiv_2411_17812.fibPolyFixedAreaCount_table_two` and `Papers.arxiv_2411_17812.fibPolyFixedAreaCount_table_three`

---

### 2. Subsection 2.1 & Proof of Theorem 2.1: Left-Prepending vs. Right-Appending in Last-Column Decomposition

- **Source location**: `main.tex`, lines 241–249 and line 285 (`arXiv:2411.17812v1`, Subsection 2.1 Case 1 / Case 2 and Subsection 2.2 Case 2).
- **Observation**: Subsection 2.1 partitions $\mathcal{B}_n^{(p)}$ into subsets $\mathcal{B}_n^{(p,i)}$ according to the height $i$ of the *last* column. In the prose description of Case 1 ($1 \le i \le p - 1$, lines 242–244) and Case 2 ($i = p$, lines 246–248), $P \in \mathcal{B}_n^{(p,i)}$ ($n > 1$) is described as starting with a column of $p$ cells on the left followed by a polyomino $P' \in \mathcal{B}_{n-1}^{(p, i+1)}$ (Case 1) or $P' \in \mathcal{B}_{n-1}^{(p, j)}$ (Case 2). Literally prepending a column of height $p$ on the left leaves the last column equal to that of $P'$ (so $i + 1$ rather than $i$ in Case 1); the decomposition illustrated in Figure 5 and used in the generating-function recurrences (`\label{genfunteo1}` and `\label{thmarea}`) instead appends/removes the *last* column on the right ($P'$ in $\mathcal{B}_{n-1}^{(p, i+1)}$ followed by a rightmost column of height $i$ in Case 1, and $P'$ in $\mathcal{B}_{n-1}^{(p, j)}$ followed by a rightmost column of height $p$ in Case 2). In addition, the inline display in Case 2 of the proof of Theorem 2.1 (line 285) writes $F_{p,i}(x; y, z)$ inside the sum over $j = 1, \dots, p$, which is written accurately as $F_{p,j}(x; y, z)$ in the system on line 291.
- **Lean counterexample and amended statements**:
  - Counterexample to literal left-prepending (`Papers/arxiv_2411_17812/WordsAndTrees.lean`): `Papers.arxiv_2411_17812.prepend_col_not_mem_fibWordsLastCol` (`∀ u ∈ fibWordsLastCol 3 1 3, (3 :: u) ∉ fibWordsLastCol 3 2 2`).
  - Repaired right-suffix decompositions and recurrences: `Papers.arxiv_2411_17812.fibWordsLastColCase1Equiv`, `Papers.arxiv_2411_17812.fibWordsLastColCase2Equiv` (`WordsAndTrees.lean`), `Papers.arxiv_2411_17812.fibPolyLastColCase1Equiv`, `Papers.arxiv_2411_17812.fibPolyLastColCase2Equiv` (`PolyominoBijections.lean`), and `Papers.arxiv_2411_17812.fibPolyAreaSperLastColSeries_case2` (`AreaSperSeries.lean`).

---

### 3. Subsection 2.4, Proof of Theorem 2.4: Bit Polarity in the Inverse Map

- **Source location**: `main.tex`, lines 534–537 (`arXiv:2411.17812v1`, proof of Theorem 2.4).
- **Observation**: Paragraph 1 of the proof (line 534) defines the forward map from a length-$n$ $p$-Fibonacci word $u$ to a length-$(n - 1)$ binary word by assigning `0` to increases or unchanged steps ($u_{k+1} = p \ge u_k$) and `1` to decreases ($u_{k+1} = u_k - 1 < u_k$), illustrated by $32323 \mapsto 1010$. Under this encoding, the image avoids $p$ consecutive `1`'s because a $p$-Fibonacci word starting at $p$ and bounded below by $1$ can take at most $p - 1$ consecutive *descending* steps (paragraph 1 writes "at most $p - 1$ ascents", though $3333 \in \mathcal{W}_4^{(3)}$ maps to `000`). Paragraph 2 (line 536) reverses the bit convention when describing the inverse map, appending the descending digit on `0` and the ascending/unchanged digit on `1` (giving $1011011 \mapsto 33233233$, whose paragraph-1 forward image is `0100100` rather than `1011011`). Keeping the paragraph-1 convention consistently in both directions yields the stated bijection with binary words avoiding $p$ consecutive `1`'s.
- **Lean counterexamples and repaired bijection** (`Papers/arxiv_2411_17812/WordBijections.lean`):
  - `Papers.arxiv_2411_17812.avoidsFactorSet_replicate_three_false` and `Papers.arxiv_2411_17812.no_fibWord_three_consecutive_descents` (for $p = 3$, `[false, false, false]` avoids `111`, while no $3$-Fibonacci word can take three consecutive descending steps).
  - Repaired mutual-inverse bijections: `Papers.arxiv_2411_17812.fibWordsBinaryAvoidEquiv`, `Papers.arxiv_2411_17812.fibWordsOfLenBinaryEquiv`, and `Papers.arxiv_2411_17812.fibWordsBinaryAvoid_example`.

## Source & Attribution

- **Title**: *Generating Trees and Fibonacci Polyominoes*
- **Author(s)**: Juan F. Pulido, José L. Ramírez, Andrés R. Vindas-Meléndez
- **Copyright**: Copyright © 2024 Juan F. Pulido, José L. Ramírez, Andrés R. Vindas-Meléndez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.17812 (`arXiv:2411.17812v1`, submitted 2024-11-26); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, bijections, and generating-function identities in `arXiv:2411.17812v1`
(Sections 1 and 2, through `\end{document}`), together with all inline worked examples and
representative numerical checks from Tables 1–4 ($p \in \{2, 3, 4\}, 1 \le n \le 5$ for Tables 1,
3, and 4; $p \in \{2, 3\}, 1 \le n \le 10$ for Table 2; and the boldface $[x^3]$ polynomials of
$F_4(x; y, z)$ and $G_4(x; q)$), are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms or unformalized sections. Every
paper-specific declaration lives inside `namespace Papers.arxiv_2411_17812`.

Key mathematical structures and results include:

- **$p$-generalized Fibonacci numbers & generating trees**: the recurrence $F_{p,n}$ (`genFib`,
  `genFibNat`), $F_{p,n} = 2^{n-2}$ for $1 < n \le p$ (`genFibNat_eq_two_pow`), production rule
  $\Omega_p$ (`omegaProdSystem`), and level enumeration $a_n = F_{p,n+2}$
  (`generatingTreeSeq_omegaProdSystem`).
- **$p$-Fibonacci words & combinatorial bijections**: step relation (`IsFibStep`), $p$-Fibonacci
  words (`IsFibWord`, `fibWordsOfLen`, `fibWordsLastCol`), enumeration
  $|\mathcal{W}_n^{(p)}| = F_{p,n+1}$ (`card_fibWordsOfLen_eq_genFibNat`), the bijection to
  length-$(n - 1)$ binary words avoiding $p$ consecutive $1$'s (`binaryWordsAvoiding`,
  `fibWordsOfLenBinaryEquiv`, `card_binaryWordsAvoiding_eq_genFibNat`), and the maximal-decreasing
  block bijection to compositions with parts in $A_p = \{(p + i)(p - i + 1)/2 : 1 \le i \le p\}$
  (`fibWordsAreaCompositionEquiv`).
- **Lattice and Euclidean bargraph geometry**: unit-cell bargraphs (`bargraphCells`) as connected
  grid polyominoes (`Combinatorics.Grid.IsPolyomino`, `isPolyomino_bargraphCells`), area,
  exposed-perimeter parity (`even_polyominoPerimeter`), semi-perimeter (`polyominoSper`), inner
  and boundary lattice vertices (`polyominoInn`, `boundaryPointFinset`), Euclidean planar regions
  (`polyominoRegion`, `volume_real_polyominoRegion`), and both combinatorial and Euclidean planar
  Pick's theorem for bargraphs (`polyominoArea_bargraphCells_add_one`,
  `volume_real_polyominoRegion_bargraphCells_eq_pick`).
- **$p$-Fibonacci polyominoes & Pick–Fibonacci identity**: polyomino families $\mathcal{B}_n^{(p)}$
  and $\mathcal{B}_n^{(p,i)}$ (`fibPolyominoesOfLen`, `fibPolyominoesLastCol`, `IsFibPolyomino`),
  Case 1 and Case 2 suffix bijections with exact $(\mathrm{area}, \mathrm{sper}, \mathrm{inn})$
  shifts (`fibPolyLastColCase1Equiv`, `fibPolyLastColCase1_params`, `fibPolyLastColCase2Equiv`,
  `fibPolyLastColCase2_params`), aggregate sequences $a_p(n), s_p(n), i_p(n)$ (`totalArea`,
  `totalSper`, `totalInn`), Equation (3) $F_{p,n+1} = i_p(n) + s_p(n) - a_p(n)$
  (`genFib_succ_eq_totalInn_add_totalSper_sub_totalArea`,
  `genFibNat_succ_eq_totalInn_add_totalSper_sub_totalArea`), and the fixed-area polyomino
  composition bijection (`fibPolyAreaCompositionEquiv`).
- **Multivariate and univariate generating functions**:
  - Trivariate length–area–semi-perimeter series $F_p(x; y, z)$ in `MvPowerSeries (Fin 3) K` and
    `(MvPolynomial (Fin 2) K)⟦X⟧`, rational closed form (`fibPolyAreaSperMvSeries_eq_rat`), and
    specializations for $p = 2, 3, 4$.
  - Total area series $A_p(x) = \left.\frac{\partial F_p(x; y, 1)}{\partial y}\right|_{y=1}$ and
    both rational forms (`totalAreaSeries_eq_pderiv_eval_one`, `totalAreaSeries_eq_rat_sum`,
    `totalAreaSeries_eq_rat_closed`).
  - Fixed-area series $\sum_{n \ge 0} d_p(n) y^n = F_p(1; y, 1)$ and rational closed form
    (`map_eval_one_one_fibPolyByAreaSeries`, `fibPolyFixedAreaSeries_eq_rat`).
  - Total semi-perimeter series $S_p(x) = \left.\frac{\partial F_p(x; 1, z)}{\partial z}\right|_{z=1}$
    and rational closed form (`totalSperSeries_eq_pderiv_eval_one`, `totalSperSeries_eq_rat`).
  - Bivariate length–inner-point series $G_p(x; q)$ in `MvPowerSeries (Fin 2) K` and
    `(Polynomial K)⟦X⟧`, rational closed form (`fibPolyInnMvSeries_eq_rat`), specializations for
    $p = 2, 3, 4$, total inner-point series
    $I_p(x) = \left.\frac{\partial G_p(x; q)}{\partial q}\right|_{q=1}$ and rational closed form
    (`totalInnSeries_eq_pderiv_eval_one`, `totalInnSeries_eq_rat`), and generating-function
    Pick–Fibonacci identity (`totalAreaSeries_add_genFibSuccSeries_eq`, `genFibSuccSeries_eq_rat`).

## Module Structure

| Module | Paper Sections (`arXiv:2411.17812v1`) | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2411_17812/WordsAndTrees.lean` | Section 1, Subsection 2.1 | $p$-generalized Fibonacci numbers, generating tree $\Omega_p$, $p$-Fibonacci words, suffix decompositions, word enumeration |
| `Papers/arxiv_2411_17812/WordBijections.lean` | Subsubsection 2.2.2 (word side), Subsection 2.4 | Binary words avoiding $1^p$, Bernini enumeration, maximal decreasing blocks, area-to-composition word bijection |
| `Papers/arxiv_2411_17812/BargraphGeometry.lean` | Section 1 (bargraphs), Section 2 (parameters & Pick's theorem) | Grid polyomino connectivity, area, semi-perimeter, inner/boundary lattice vertices, Euclidean planar region & Pick's theorem |
| `Papers/arxiv_2411_17812/PolyominoBijections.lean` | Section 1, Section 2, Subsection 2.1, Subsubsection 2.2.2, Subsection 2.4 | $\mathcal{B}_n^{(p)}$ and $\mathcal{B}_n^{(p,i)}$, parameter-shift bijections, $a_p(n), s_p(n), i_p(n)$, Pick–Fibonacci identity, fixed-area bijection, table checks |
| `Papers/arxiv_2411_17812/AreaSperSeries.lean` | Subsection 2.2 and Subsubsections 2.2.1–2.2.3 | Trivariate generating function $F_p(x; y, z)$, $p = 2, 3, 4$ specializations, $A_p(x)$, $\sum d_p(n) y^n$, and $S_p(x)$ |
| `Papers/arxiv_2411_17812/InnerPointsSeries.lean` | Subsection 2.3 and Subsubsection 2.3.1 | Bivariate generating function $G_p(x; q)$, $p = 2, 3, 4$ specializations, $I_p(x)$, and Pick–Fibonacci series identity |
| `Papers/arxiv_2411_17812.lean` | All sections | Top-level umbrella re-exporting all six modules |

See `## Formalization Notes` for minor exposition and table discrepancies noted during
formalization.
