# On the Central Ball in a Translation Invariant Involutive Field

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Cristian Cobeli, Aaditya Raghavan, Alexandru Zaharescu, *On the central ball in a translation invariant involutive field*, `arXiv:2408.01864v2` (`ParabolicBall_arxiv_CombinedFigures.tex`).

### 1. Section 2.2.1: Discrete parabola vertex $(-m, -m)$ vs. $(m, m)$

- **Compiled claim**: The caption of Figure 3 writes the discrete parabola equation as $x + y + 2m = (x - y)^2$ with $m \in \mathbb{Z}$, while the preceding paragraph refers to a parabola of vertex $(m, m)$ where $m$ is the minimum of all coordinates of points on it.
- **Note**: Setting $x = y$ in $x + y + 2m = (x - y)^2$ yields $2x + 2m = 0$, so the vertex is $(-m, -m)$ and the minimum coordinate is $-m$ (whereas vertex $(m, m)$ corresponds to $x + y - 2m = (x - y)^2$).
- **Formalized statements**: `Papers.arxiv_2408_01864.discreteParabola`, `Papers.arxiv_2408_01864.vertex_mem_discreteParabola`, `Papers.arxiv_2408_01864.le_coords_of_mem_discreteParabola`, `Papers.arxiv_2408_01864.discreteParabola_eq_diag_translate`, and `Papers.arxiv_2408_01864.exists_alternating_parabolicCompSeq_eq_vertex` (`Papers/arxiv-2408.01864/ParabolasAndChords.lean`), which preserve the caption equation $x + y + 2m = (x - y)^2$ and state the exact vertex $(-m, -m)$ and minimum coordinate $-m$.

### 2. Section 2.2.2, Problem 2.1(iii): Sphere-diameter notation shorthand and predecessor choice

- **Compiled claim**: The proof of Problem 2.1(iii) writes $\partial\mathscr{B}_{\mathrm{pc}}(O, 1) \le 2$ and $\partial\mathscr{B}_{\mathrm{pc}}(O, r) \le 2r$ and selects arbitrary vertices $P', Q' \in V(G)$ adjacent to $P, Q \in \partial\mathscr{B}_{\mathrm{pc}}(O, r + 1)$.
- **Note**: The inequalities stand for $\mathrm{diam}(\partial\mathscr{B}_{\mathrm{pc}}(O, 1)) \le 2$ and $\mathrm{diam}(\partial\mathscr{B}_{\mathrm{pc}}(O, r)) \le 2r$, and the inductive step requires $P', Q'$ to be chosen on $\partial\mathscr{B}_{\mathrm{pc}}(O, r)$ rather than arbitrarily in $V(G)$.
- **Formalized statements**: `Papers.arxiv_2408_01864.parabolicSetDiam_parabolicSphere_origin_one`, `Papers.arxiv_2408_01864.parabolicSetDiam_parabolicSphere_add_one_le`, and `Papers.arxiv_2408_01864.parabolicSetDiam_parabolicSphere_le_two_mul` (`Papers/arxiv-2408.01864/ParabolasAndChords.lean`).

### 3. Section 2.2.2, Table 1: Swapped rows for $P = (2, 8)$ and $P = (21, 15)$

- **Compiled claim**: For $r = 6$, Table 1 lists the numbers of points $Q \in \partial\mathscr{B}_{\mathrm{pc}}(O, 6)$ at parabolic-taxicab distances $d \in \{2, 4, 6, 8, 10\}$ from $P = (2, 8)$ as $(6, 23, 37, 19, 0)$ and from $P = (21, 15)$ as $(9, 32, 41, 3, 0)$.
- **Note**: The rows for $P = (2, 8)$ and $P = (21, 15)$ are transposed in Table 1. Direct evaluation in the parabolic-taxicab graph shows that $P = (2, 8)$ has $9$ sphere points at distance $2$, whereas $P = (21, 15)$ has $6$ sphere points at distance $2$.
- **Lean counterexample**: `Papers.arxiv_2408_01864.tableChords_r6_row_swap_counterexample` (`Papers/arxiv-2408.01864/TableChordsSix.lean`), proving `chordCountSix (2, 8) 2 ≠ 6 ∧ chordCountSix (21, 15) 2 ≠ 9`.
- **Formalized statement**: `Papers.arxiv_2408_01864.tableChords_r6` (`Papers/arxiv-2408.01864/TableChordsSix.lean`), proving the exact distance counts $(7, 13, 32, 29, 4)$ for $P = (-6, -6)$, $(9, 32, 41, 3, 0)$ for $P = (2, 8)$, and $(6, 23, 37, 19, 0)$ for $P = (21, 15)$.

### 4. Section 2.2.3, Equations (8) and (9): Domain of strict Euclidean distance monotonicity in $\mathcal{Q}_{\mathrm{III}}$

- **Compiled claim**: Equations (8) and (9) state that for $Q(r) = (\binom{r + 1}{2}, \binom{r + 1}{2} - r)$ and every $(x, y) \in \mathcal{Q}_{\mathrm{III}} = \{(x, y) \in \mathbb{Z}^2 : x \le 0, y \le 0\}$, one has $d_E(Q, (x, y)) > d_E(Q, (x + 1, y - 1))$ and $d_E(Q, (x, y)) > d_E(Q, (x, y + 1))$.
- **Note**: Comparing squared Euclidean distances to $Q(r)$ shows that $d_E(Q(r), (x, y)) > d_E(Q(r), (x + 1, y - 1))$ holds if and only if $y - x > 1 - r$ (which fails at the bottom corner $(0, -r) \in \mathscr{B}_{\mathrm{pc}}(O, r) \cap \mathcal{Q}_{\mathrm{III}}$ for every $r \ge 1$), and $d_E(Q(r), (x, y)) > d_E(Q(r), (x, y + 1))$ holds if and only if $y < \binom{r}{2}$ (which holds on all of $\mathcal{Q}_{\mathrm{III}}$ for $r \ge 2$, but fails at $r = 1$ and $(-1, 0) \in \mathscr{B}_{\mathrm{pc}}(O, 1) \cap \mathcal{Q}_{\mathrm{III}}$).
- **Lean counterexamples**: `Papers.arxiv_2408_01864.euclidDist_farPoint_lt_step_down_right_at_bottom` and `Papers.arxiv_2408_01864.euclidDist_farPoint_lt_step_up_at_radius_one` (`Papers/arxiv-2408.01864/EuclideanGeometry.lean`).
- **Amended statements**: `Papers.arxiv_2408_01864.euclidDist_farPoint_step_down_right_iff`, `Papers.arxiv_2408_01864.euclidDist_farPoint_step_up_iff`, and `Papers.arxiv_2408_01864.euclidDiam_parabolicBall_origin` (`Papers/arxiv-2408.01864/EuclideanGeometry.lean`), which establish the exact conditions and recover the global Euclidean diameter formula for all $r \ge 0$.

### 5. Section 2.2.3: Initial values of $\mathrm{diam}_E(\mathscr{B}_{\mathrm{pc}}(O, r))^2$ at $r = 6$ and $r = 9$

- **Compiled claim**: In the prose list of initial values of $\mathrm{diam}_E(\mathscr{B}_{\mathrm{pc}}(O, r))^2$ following the unnumbered Euclidean diameter formula in Section 2.2.3, the entries at $r = 6$ and $r = 9$ are written as $1360$ and $6516$.
- **Note**: Evaluating the unnumbered Euclidean diameter formula in Section 2.2.3 gives $(6 \cdot 5)^2 + (6 \cdot 5 - 8)^2 = 30^2 + 22^2 = 1384$ at $r = 6$ and $(9 \cdot 7)^2 + (9 \cdot 7 - 12)^2 = 63^2 + 51^2 = 6570$ at $r = 9$.
- **Lean counterexamples**: `Papers.arxiv_2408_01864.euclidDiamSq_parabolicBall_origin_six_ne_1360` and `Papers.arxiv_2408_01864.euclidDiamSq_parabolicBall_origin_nine_ne_6516` (`Papers/arxiv-2408.01864/EuclideanGeometry.lean`).
- **Formalized statement**: `Papers.arxiv_2408_01864.euclidDiamSq_parabolicBall_origin_initial_values` (`Papers/arxiv-2408.01864/EuclideanGeometry.lean`).

### 6. Section 2.2.4: Mirror symmetry midpoint for off-diagonal starting points

- **Compiled claim**: States that for any $F_1, \dots, F_n \in \mathcal{L} \cup \mathcal{M}$ and any $(a, b) \in \mathbb{Z}^2$, the midpoint of $F_1 \circ \dots \circ F_n(a, b)$ and $\widetilde{F_1} \circ \dots \circ \widetilde{F_n}(a, b)$ lies on the main diagonal $x = y$.
- **Note**: Because $\widetilde{F} = \mathrm{swap} \circ F \circ \mathrm{swap}$, conjugation gives $(\widetilde{F_1} \circ \dots \circ \widetilde{F_n})(b, a) = \mathrm{swap}((F_1 \circ \dots \circ F_n)(a, b))$, so the midpoint lies on $x = y$ when the mirrored composition is applied to the reflected starting point $(b, a)$ (or when $a = b$), whereas applying both compositions to the same off-diagonal point $(a, b)$ need not produce a midpoint with equal coordinates.
- **Lean counterexample**: `Papers.arxiv_2408_01864.midpoint_coords_ne_at_same_off_diag_point` (`Papers/arxiv-2408.01864/BallsAndSymmetry.lean`), showing that for $(a, b) = (1, 0)$ and $F_1 = M'$, $M'(1, 0) = (2, 0)$ and $\widetilde{M'}(1, 0) = (1, 1)$ have midpoint $(3/2, 1/2)$ with unequal coordinates.
- **Amended statements**: `Papers.arxiv_2408_01864.midpoint_coords_eq_of_foldr_mirrorOp_swap` and `Papers.arxiv_2408_01864.midpoint_coords_eq_of_foldr_mirrorOp_diag` (`Papers/arxiv-2408.01864/BallsAndSymmetry.lean`).

### 7. Section 3, Lemma 3.3: Anti-diagonal subtraction $\{(0, -r)\}$ vs. $\{(r, 0)\}$

- **Compiled claim**: Lemma 3.3 states $\mathcal{F}(r, -r) \setminus \mathcal{Q}_{\mathrm{I}} = (\mathscr{L}(-r) \cap \mathcal{Q}_{\mathrm{IV}}) \setminus \{(0, -r)\}$ for all $r \ge 0$.
- **Note**: For $r \ge 1$, the point $(0, -r)$ belongs to $\mathcal{F}(r, -r) \setminus \mathcal{Q}_{\mathrm{I}}$, whereas $(r, 0) \in \mathscr{L}(-r) \cap \mathcal{Q}_{\mathrm{IV}} \cap \mathcal{Q}_{\mathrm{I}}$ is the point in $\mathcal{Q}_{\mathrm{I}}$ that must be excluded.
- **Formalized statement**: `Papers.arxiv_2408_01864.frontierSlice_antiDiag_sdiff_quadrantI` (`Papers/arxiv-2408.01864/BoundarySlices.lean`), proving $\mathcal{F}(r, -r) \setminus \mathcal{Q}_{\mathrm{I}} = (\mathscr{L}(-r) \cap \mathcal{Q}_{\mathrm{IV}}) \setminus \{(r, 0)\}$ for all $r \ge 0$.

### 8. Section 5: Anti-diagonal notation $\mathcal{S}_-(r - 1, -(r - 1))$ in the Lemma 5.1 recursion

- **Compiled claim**: When $c = r - 2 > 0$, Section 5 writes $\mathcal{S}_-(r - 1, -(r - 1)) = [0, r - 2] \cap \mathbb{Z}$ inside the recursive expansion of $\mathcal{S}_-(r, c)$ in Lemma 5.1, while defining $\mathcal{S}_-(r', c') = \mathcal{S}(r', c') \cap (-\infty, -1]$ in Section 1.
- **Note**: Along the anti-diagonal $c' = -r'$ ($r' \ge 0$), $\mathcal{S}(r', -r') = [0, \binom{r' + 1}{2}] \cap \mathbb{Z}$ consists entirely of nonnegative integers, so $\mathcal{S}_-(r', -r') = \emptyset$, whereas the non-first-quadrant slice projection $\{x \in \mathcal{S}(r', -r') : x \le 0 \lor x - r' \le 0\}$ equals $[0, r' - 1] \cap \mathbb{Z}$ (which is $[0, r - 2] \cap \mathbb{Z}$ when $r' = r - 1$).
- **Lean counterexample**: `Papers.arxiv_2408_01864.frontierProjNeg_antiDiag` (`Papers/arxiv-2408.01864/NegativeSlices.lean`), proving `frontierProjNeg r (-r) = ∅` for all $r \ge 0$, alongside `frontierProjNonQI_antiDiag` proving `frontierProjNonQI r (-r) = Set.Icc 0 (r - 1)`.
- **Formalized statement**: `Papers.arxiv_2408_01864.frontierProjNeg_recursion` (`Papers/arxiv-2408.01864/NegativeSlices.lean`), expressing the Lemma 5.1 recursion via `frontierProjNonQI` (which coincides with `frontierProjNeg` whenever $|c'| < r'$).

## Source & Attribution

- **Title**: *On the central ball in a translation invariant involutive field*
- **Author(s)**: Cristian Cobeli, Aaditya Raghavan, Alexandru Zaharescu
- **Copyright**: Copyright © 2024 Cristian Cobeli, Aaditya Raghavan, Alexandru Zaharescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.01864v2 (`arXiv:2408.01864v2`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Cristian Cobeli, Aaditya Raghavan, and Alexandru Zaharescu, *On the central ball in a translation invariant involutive field* (`arXiv:2408.01864`, source file `ParabolicBall_arxiv_CombinedFigures.tex`), built over `Mathlib` and `PaperLib.Combinatorics.Grid.Polyomino` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper studies the parabolic-taxicab metric graph $G = (\mathbb{Z}^2, E)$ generated by the two translation-invariant involutive parabolic operators
$$L'(x, y) = (-x + 2y + 1, y), \qquad L''(x, y) = (x, -y + 2x + 1)$$
together with the four taxicab unit translations $M', M'', M''', M^{\mathrm{iv}}$, and determines the exact structure, diagonal slice projections, cardinality, perimeter, chords, Euclidean width, and Euclidean diameter of the central ball $\mathscr{B}_{\mathrm{pc}}(O, r)$ and sphere $\partial\mathscr{B}_{\mathrm{pc}}(O, r)$.

## Module Map

- `Papers/arxiv-2408.01864.lean`: Top-level umbrella re-exporting all intra-paper modules.
- `Papers/arxiv-2408.01864/Defs.lean`: Core parabolic and taxicab operators ($L', L'', M', M'', M''', M^{\mathrm{iv}}$), the parabolic-taxicab graph $G$ (`parabolicTaxicabGraph`), connectedness, distance $d_{\mathrm{pc}}$ (`parabolicTaxicabDist`), coordinate-sum parity / bipartiteness, and integer $\binom{n}{2}$ identities.
- `Papers/arxiv-2408.01864/SignedCounter.lean`: The signed counter function $z$, its $k$-fold iterates $z^{(k)}$ (Remark 5.1), and alternating sums along integer intervals.
- `Papers/arxiv-2408.01864/BallsAndSymmetry.lean`: Closed balls $\mathscr{B}_{\mathrm{pc}}(c, r)$, spheres $\partial\mathscr{B}_{\mathrm{pc}}(c, r)$, set-centered balls, diagonal frontier slices $\mathcal{F}(r, c)$, first-coordinate projections $\mathcal{S}(r, c)$ and $\mathcal{S}_-(r, c)$, finiteness, small-radius explicit evaluations, and diagonal mirror symmetry $\sim$ (Section 2.2.4).
- `Papers/arxiv-2408.01864/ParabolasAndChords.lean`: The discrete parabola partition $x + y + 2m = (x - y)^2$ of $\mathbb{Z}^2$, vertex minimality, triangular-number points, repetition-free alternating stairways (Section 2.2.1), chord parity, and the $2r$ sphere-diameter upper bound (Section 2.2.2, Problem 2.1(ii)–(iii)).
- `Papers/arxiv-2408.01864/BoundarySlices.lean`: Diagonal slice parity/vanishing (Theorem 1, Part I), the extremal diagonal and anti-diagonal slices (Lemmas 3.1–3.2), the main-diagonal inward propagation (Lemmas 3.3–3.4 and Theorem 1, Part II(d)), and the nonnegative coordinate characterization $\mathcal{S}(r, c) \cap [0, \infty)$ (Section 4, Theorem 1, Part II(a)).
- `Papers/arxiv-2408.01864/NegativeSlices.lean`: The negative slice recursion (Lemma 5.1), closed-form negative slice characterization via $z^{(k)}$ (Lemma 5.2, Theorem 1, Parts II(b)–(c)), and the unified characterization `frontierProj_characterization` of $\mathcal{S}(r, c)$ for all $r \ge 0$ and $c \in \mathbb{Z}$ (Theorem 1).
- `Papers/arxiv-2408.01864/AreaAndPerimeter.lean`: Exact closed-form formulas for the sphere cardinality $|\partial\mathscr{B}_{\mathrm{pc}}(O, r)|$ and ball cardinality $|\mathscr{B}_{\mathrm{pc}}(O, r)|$ (Theorem 2, Sections 3 and 6).
- `Papers/arxiv-2408.01864/EuclideanGeometry.lean`: Exact Euclidean strip width $\sqrt{2}\,r$ and exact Euclidean diameter $\mathrm{diam}_E(\mathscr{B}_{\mathrm{pc}}(O, r))$ for all $r \ge 0$ (Section 2.2.3).
- `Papers/arxiv-2408.01864/OperatorClassification.lean`: Uniqueness of $L', L''$ among translation-invariant involutive componentwise-affine maps on $\mathbb{Z}^2$ (Section 1).
- `Papers/arxiv-2408.01864/ChordsAndClassification.lean`: Exact computation of $|\partial\mathscr{B}_{\mathrm{pc}}(O, 6)| = 86$ and $\mathrm{diam}(\partial\mathscr{B}_{\mathrm{pc}}(O, 6)) = 10$ (Section 2.2.2).
- `Papers/arxiv-2408.01864/TableChordsSix.lean`: Exact $r = 6$ chord distance frequencies in Table 1 and counterexample to the swapped rows for $P = (2, 8)$ and $P = (21, 15)$ (Section 2.2.2, Table 1).

## Main Formalized Results

| Paper Location | Result | Lean Declaration(s) |
| --- | --- | --- |
| Section 1 | Uniqueness of $L', L''$ as translation-invariant involutive affine operators | `horizAffine_diagTransInv_involutive_eq`, `vertAffine_diagTransInv_involutive_eq` |
| Section 1, Theorem 1 (`Theorem0`) | Complete characterization of diagonal frontier slice projections $\mathcal{S}(r, c)$ | `frontierProj_eq_empty_of_not_modEq_or_abs_gt`, `frontierProj_diag`, `frontierProj_antiDiag`, `frontierProj_inter_nonneg`, `frontierProjNeg_of_nonpos`, `frontierProjNeg_of_pos`, `frontierProj_characterization` |
| Section 2.2.1 | Discrete parabola partition of $\mathbb{Z}^2$ and alternating stairways | `discreteParabola`, `parabolaIndex`, `pairwise_disjoint_discreteParabola`, `iUnion_discreteParabola`, `discreteParabola_eq_diag_translate`, `injective_parabolicCompSeq_iff` |
| Section 2.2.2, Problem 2.1(ii)–(iii) | Evenness of sphere chord lengths and $\mathrm{diam}(\partial\mathscr{B}_{\mathrm{pc}}(O, r)) \le 2r$ | `even_parabolicTaxicabDist_of_mem_parabolicSphere`, `parabolicSetDiam_parabolicSphere_le_two_mul` |
| Section 2.2.2, Table 1 | Sphere size $86$, diameter $10$, and chord counts at $r = 6$ | `parabolicSphere_origin_six_card`, `parabolicSetDiam_parabolicSphere_origin_six`, `tableChords_r6` |
| Section 2.2.3 | Euclidean width $\sqrt{2}\,r$ and exact Euclidean diameter of $\mathscr{B}_{\mathrm{pc}}(O, r)$ | `euclidStripWidth_parabolicBall_origin`, `euclidFarPoint`, `euclidOppPoint`, `euclidDiam_parabolicBall_origin`, `euclidDiamSq_parabolicBall_origin_initial_values` |
| Section 2.2.4 | Diagonal mirror symmetry $\sim$ of compositions and balls | `mirrorOp`, `midpoint_coords_eq_of_foldr_mirrorOp_swap`, `swap_image_parabolicSetBall` |
| Sections 3–5 | Boundary slice lemmas (Lemmas 3.1–3.4), signed counter $z^{(k)}$ (Remark 5.1), negative slice recursion (Lemma 5.1), and closed form (Lemma 5.2) | `frontierProj_antiDiag`, `frontierProj_diag`, `frontierProjNeg_recursion`, `frontierProjNeg_of_nonpos`, `frontierProjNeg_of_pos` |
| Sections 3 & 6, Theorem 2 (`Theorem1`) | Exact perimeter $|\partial\mathscr{B}_{\mathrm{pc}}(O, r)|$ and area $|\mathscr{B}_{\mathrm{pc}}(O, r)|$ | `ncard_parabolicSphere_origin`, `ncard_parabolicBall_origin` |

## Scope

- **Scope**: All definitions, lemmas, propositions, theorems, and examples proved in `arXiv:2408.01864v2` (Sections 1–6) are formalized under standard Lean axioms. Problem 2.1(i) is posed in the paper as an open question and therefore has no proof claim to formalize.
- **Formalization notes**: Eight minor discrepancies in the compiled source text (including the discrete parabola vertex in Section 2.2.1, the sphere-diameter shorthand in Problem 2.1(iii), two swapped rows in Table 1, exact domain conditions for Equations (8) and (9) in Section 2.2.3, two arithmetic entries in the initial list of squared Euclidean diameters, the starting-point reflection in Section 2.2.4, the anti-diagonal subtraction in Lemma 3.3, and anti-diagonal notation in Section 5) are documented with formal counterexamples and amended theorems in `## Formalization Notes`.
