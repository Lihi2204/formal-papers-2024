# Finding Fibonacci in the Hyperbolic Plane (`arXiv:2404.04389v1`)

Lean 4 formalization of MurphyKate Montee, *"Finding Fibonacci in the Hyperbolic Plane"* (`arXiv:2404.04389v1`).

## Formalization Notes

All citations below refer to MurphyKate Montee, *"Finding Fibonacci in the Hyperbolic Plane"* (`arXiv:2404.04389v1`), compiled source `main.tex` lines 1–284. Formal refutations on `X7`, `Nat.fib`, and `Real.goldenRatio` live in [`ErrataCounterexamples.lean`](Papers/arxiv_2404_04389/ErrataCounterexamples.lean).

1. **Table 1 perimeter entries at $r = 4$ and $r = 6$ (`main.tex` lines 90–95)**
   - **Printed**: $P_7(4) = 91$ and $P_7(6) = 938$.
   - **Note**: From `combPerimeter_X7_eq` ($P_7(r) = 7 F_{2r}$, matching the paper's subsequent division by $7$ on line 97 yielding $1, 3, 8, 21, 55, 144$), the actual perimeters are $P_7(4) = 7 \cdot 21 = 147 \ne 91$ and $P_7(6) = 7 \cdot 144 = 1008 \ne 938$.
   - **Formalization**: Proved in `combPerimeter_X7_small_values` and refuted in `erratum_table1_r4_ne_91`, `erratum_table1_r6_ne_938`.

2. **Target of the boundary belonging sum (`main.tex` lines 128–132)**
   - **Printed**: "Then the total number of vertices in $D(r+1)$ is the sum of $\#\{\text{vertices that belong to } v\} + \frac{1}{2} \#\{\text{vertices that partially belong to } v\}$, taken over every vertex in $\partial D(r)$."
   - **Note**: For every $r \ge 1$, the sum over $v \in \partial D(r)$ equals the number of *boundary* vertices $|\partial D(r + 1)|$, not the total number of vertices $|V(D(r + 1))|$ (which also includes all inner vertices of $D(r)$). At $r = 1$, the sum evaluates to $|\partial D(2)| = 21$, whereas $|V(D(2))| = 1 + 7 + 21 = 29 \ne 21$.
   - **Formalization**: Proved in `sum_belongsTo_add_half_partiallyBelongsTo` (`DiskRecurrence.lean`); refuted at $r = 1$ in `erratum_vertex_sum_r1_ne_diskVertices` and for every $r = k + 1 \ge 1$ in `erratum_vertex_sum_lt_diskVertices`.

3. **Table 2 shell area differences at $r = 4, 5, 6$ (`main.tex` lines 199–204)**
   - **Printed**: In the row labeled $A(r) - A(r - 1)$, the entries for $r = 4, 5, 6$ are printed as $315, 847, 2240$.
   - **Note**: The values $315, 847, 2240$ are the cumulative areas $A(4), A(5), A(6)$ rather than the shell differences $A(r) - A(r - 1) = 7(4F_{2r-3} + 3F_{2r-4})$. The actual differences are $A(4) - A(3) = 203 \ne 315$, $A(5) - A(4) = 532 \ne 847$, and $A(6) - A(5) = 1393 \ne 2240$.
   - **Formalization**: Exact values in `combArea_X7_small_values` and `combArea_X7_diff_small_values`; refuted in `erratum_table2_diff_r4_ne_315`, `erratum_table2_diff_r5_ne_847`, `erratum_table2_diff_r6_ne_2240`.

4. **Denominator in Binet's formula (`main.tex` line 243)**
   - **Printed**: $F_r = \frac{\phi^r - \psi^r}{2}$.
   - **Note**: The denominator in Binet's formula is $\sqrt{5}$ rather than $2$: $F_r = (\phi^r - \psi^r)/\sqrt{5}$. At $r = 1$, $(\phi - \psi)/2 = \sqrt{5}/2 \ne 1 = F_1$, and the denominator-$2$ formula fails for every $r \ge 1$ (though the constant factor cancels in the ratios $F_{2r-k}/F_{2r}$ used for the limit).
   - **Formalization**: Correct formula in `coe_fib_eq_sub_div_sqrt_five` (`FibonacciIdentities.lean`); refuted for every $r \ge 1$ in `fib_ne_sub_div_two` and `erratum_binet_div_two_refutation`.

5. **Algebraic expansion in the limit display (`main.tex` line 245)**
   - **Printed**: $\lim_{r \to \infty} \frac{A(r)}{P(r)} = 4 \frac{F_{2r-2}}{F_{2r}} + 3 \frac{F_{2r-3}}{F_{2r}} - 2 \frac{-2}{F_{2r}} = \frac{4}{\phi^2} + \frac{3}{\phi^3} = \sqrt{5}$.
   - **Note**: Besides omitting $\lim_{r \to \infty}$ on the middle expression, the trailing term $-2 \frac{-2}{F_{2r}}$ evaluates to $+4 / F_{2r}$ rather than $-2 / F_{2r}$ (used later on line 258). Although the limit as $r \to \infty$ remains $\sqrt{5}$, the algebraic middle expression differs from $A(r) / P(r)$ by $6 / F_{2r} > 0$ for every $r \ge 2$ (for instance, at $r = 2$, $A(2)/P(2) = 5/3 \ne 11/3$).
   - **Formalization**: True limit proved in `tendsto_combArea_div_combPerimeter_X7`; refuted at $r = 2$ in `erratum_limit_expr_r2_ne` and for all $r \ge 2$ in `erratum_limit_expr_ne_for_all`.

## Source & Attribution

- **Title**: *Finding Fibonacci in the Hyperbolic Plane*
- **Author(s)**: MurphyKate Montee
- **Copyright**: Copyright © 2024 MurphyKate Montee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.04389 (`arXiv:2404.04389v1`); arXiv math.GT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source covered**: Sections 1–4 of `main.tex` (`arXiv:2404.04389v1`, lines 1–284 up to `\end{document}`), together with the mathematical constructions illustrated in Figures 1–6 (`X3456.jpg`, `X7.jpg`, `circles.JPG`, `blue_yellow.JPG`, `7tiling.png`, `area.jpg`). The uncompiled file `college_math_journal/college_math_journal.tex` is excluded.
- **Index convention for combinatorial area**: The paper states $A(r) = 7(4F_{2r-2} + 3F_{2r-3} - 2)$ in Section 4, deriving it for $r > 1$. Using the two-sided integer Fibonacci extension `Int.fib` ($F_{-1} = 1$, $F_{-2} = -1$, $F_{-3} = 2$), `combArea_X7_intCast_eq` holds for all $r \ge 0$ (including $A(0) = 0$ and $A(1) = 7$); over `Nat.fib`, `combArea_X7_eq` holds for all $r \ge 2$.
- **Source discrepancies**: Five table/text discrepancies in `arXiv:2404.04389v1` are documented in `## Formalization Notes` with formal refutations in `ErrataCounterexamples.lean` and amended formulations in `MainTheorems.lean`, `DiskRecurrence.lean`, and `FibonacciIdentities.lean`.

## Main Results

| Paper claim (`arXiv:2404.04389v1`) | Formalized statement(s) |
|:--- |:--- |
| Platonic complexes $X_3, X_4, X_5$ & infinite $X_6, X_7$ | `X3_isPseudomanifold`..`X7_isPseudomanifold`, `platonic_and_infinite_complexes_summary` |
| Euclidean disk $P_6(r) = 6r$ & $A_6(r) = 6r^2$ | `combPerimeter_X6_eq`, `combArea_X6_eq` |
| Hyperbolic disk perimeter $P_7(r) = 7 F_{2r}$ (`thm:fib_numbers`) | `combPerimeter_X7_eq`, `combPerimeter_X7_succ_eq_matrix_sum` |
| Exponential perimeter growth $7\phi^{2r-2} \le P_7(r)$ & $P_6(r)/P_7(r) \to 0$ | `combPerimeter_X7_exponential_lower`, `tendsto_combPerimeter_X6_div_X7_zero` |
| Gauss–Bonnet area defect, ideal triangle `π`, `(2,3,7)` tiling, `π/7` triangle | `Hyperbolic.volume_convexTriangle_carrier`, `Hyperbolic.volume_idealHyperbolicTriangle`, `Hyperbolic.volume_equilateralHyperbolicTriangleSeven`, `Hyperbolic.exists_hyperbolic_two_three_seven_tiling` |
| Combinatorial area $A(r) = 7(4F_{2r-2} + 3F_{2r-3} - 2)$ (`thm:fib_area`) | `combArea_X7_intCast_eq` (all $r \ge 0$ via `Int.fib`), `combArea_X7_eq` ($r \ge 2$ via `Nat.fib`) |
| Asymptotic limit $\lim_{r\to\infty} A(r)/P(r) = \sqrt{5}$ | `tendsto_combArea_div_combPerimeter_X7` |
| Linear isoperimetric inequality $P(r) \ge \frac{1}{7} A(r)$ & sharp bound $< \sqrt{5}$ | `combPerimeter_X7_ge_div_seven`, `combArea_div_combPerimeter_X7_lt_sqrt_five`, `not_comb_isoperimetric_above_inv_sqrt_five` |
| Geometric linear isoperimetry on `X7` vs. Euclidean `X6` scaling failure | `hyperbolic_X7_geometric_isoperimetric`, `not_exists_geometric_linear_isoperimetric_X6`, `Euclidean.not_exists_linear_isoperimetric_constant_plane_scaling` |

## Module Structure

All declarations reside strictly in `namespace Papers.arxiv_2404_04389`.

1. [`FibonacciIdentities.lean`](Papers/arxiv_2404_04389/FibonacciIdentities.lean) — Matrix powers (`fibMatrix`, `diskRecMatrix`), Fibonacci summations, telescoping area identities (`Int.fib` and `Nat.fib`), Binet's formula, ratio limit $\sqrt{5}$, and strict/loose isoperimetric bounds.
2. [`HyperbolicGeometry.lean`](Papers/arxiv_2404_04389/HyperbolicGeometry.lean) — Poincaré unit disk `Complex.UnitDisc`, Gauss–Bonnet formula, ideal triangles of area $\pi$, angle-angle and side-side-side congruence, equilateral $2\pi/n$ triangles ($n > 6$) and `n = 7` area $\pi/7$, `(2, 3, n)` / `(2, 3, 7)` tilings, Euclidean unit triangle area $\sqrt{3}/4$, Euclidean scaling failure, and combinatorial-geometric isoperimetric equivalence.
3. [`TriangleComplex.lean`](Papers/arxiv_2404_04389/TriangleComplex.lean) — General inductive combinatorial disks `combDisk`, pseudomanifold boundaries (`combBoundaryEdges`, `combBoundaryVertices`), `combPerimeter`, `combArea`, Platonic complexes `X3`, `X4`, `X5`, and Euclidean `X6` vertex degrees.
4. [`EuclideanDisk.lean`](Papers/arxiv_2404_04389/EuclideanDisk.lean) — Closed weak $2$-pseudomanifold proofs for `X4`, `X5`, `X6`, infinity of `X6`, hexagonal graph metric `hexDist`, explicit boundary bijection (`combBoundaryEdgesX6Equiv`), `combPerimeter_X6_eq`, and `combArea_X6_eq`.
5. [`HyperbolicComplex.lean`](Papers/arxiv_2404_04389/HyperbolicComplex.lean) — Concentric radial shell construction of `X7` via the blue/yellow substitution (`shellStep`, `shellColors`), `childStart`/`leftBridge`/`rightBridge`, and generating triangle families (`centerTri`, `bridgeTri`, `fanTri1`, `fanTri2`, `fanTri3`).
6. [`HyperbolicTriangleIncidences.lean`](Papers/arxiv_2404_04389/HyperbolicTriangleIncidences.lean) — Radial edge classifications, `shellParent` identities, and `x7RingInnerTri` characterizations.
7. [`HyperbolicValence.lean`](Papers/arxiv_2404_04389/HyperbolicValence.lean) — Inward (`x7InnerTriangles`) and outward (`x7OuterTriangles`) triangle stars and exact $7$-valence (`X7_vertex_triangle_ncard`).
8. [`HyperbolicPseudomanifold.lean`](Papers/arxiv_2404_04389/HyperbolicPseudomanifold.lean) — Exact $2$-triangles-per-edge incidence, closed weak $2$-pseudomanifold proof, and strong gallery connectedness (`X7_isPseudomanifold`).
9. [`DiskStructure.lean`](Papers/arxiv_2404_04389/DiskStructure.lean) — Radial characterization of `combDisk X7 .center r`, boundary edges and vertices $\partial D(r)$, `combPerimeter X7 .center (k + 1) = shellLen k`, and intrinsic Blue/Yellow partition (`blueBoundaryVertices`, `yellowBoundaryVertices`).
10. [`SurfaceClassification.lean`](Papers/arxiv_2404_04389/SurfaceClassification.lean) — Exact vertex and triangle counts for `X3, X4, X5` (`4/6/12` vertices, `4/8/20` triangles), strong `2`-pseudomanifold proofs for `X3, X4, X5, X6`, and `platonic_and_infinite_complexes_summary`.
11. [`DiskRecurrence.lean`](Papers/arxiv_2404_04389/DiskRecurrence.lean) — Intrinsic `belongsTo` and `partiallyBelongsTo` relations, boundary vertex-sum identity (`sum_belongsTo_add_half_partiallyBelongsTo`), matrix recurrence (`blueCount_succ_succ`, `yellowCount_succ_succ`), and double-counting shell area step (`combArea_X7_step`).
12. [`MainTheorems.lean`](Papers/arxiv_2404_04389/MainTheorems.lean) — All headline perimeter, area, exponential growth, asymptotic $\sqrt{5}$, linear isoperimetry, and hyperbolic vs. Euclidean geometric results.
13. [`ErrataCounterexamples.lean`](Papers/arxiv_2404_04389/ErrataCounterexamples.lean) — Formal counterexamples for the five discrepancies documented in `## Formalization Notes`.
14. [`../arxiv-2404.04389.lean`](Papers/arxiv_2404_04389/) — Umbrella module importing all components above.
