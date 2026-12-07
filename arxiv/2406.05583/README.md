# Formalization of *The Fibonacci Space-Filling Curve* (`arXiv:2406.05583v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mustafa İsmail Özkaraca's paper *The Fibonacci Space-Filling Curve*
(`arXiv:2406.05583v1`), constructed via a 24-prototile decorated Fibonacci substitution $\omega$
on the golden-ratio rectangular grid under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *The Fibonacci Space-Filling Curve*
- **Author(s)**: Mustafa Ismail Ozkaraca
- **Copyright**: Copyright © 2024 Mustafa Ismail Ozkaraca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.05583 (`arXiv:2406.05583v1`); arXiv math.GT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Reusable Euclidean Tiling Foundations (`PaperLib/`)

- [`PaperLib/Geometry/Euclidean/SubstitutionTiling.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Euclidean/SubstitutionTiling.lean):
  Universe-polymorphic Euclidean tiles (`EuclideanGeometry.EuclideanTile`), axis-aligned coordinate
  boxes (`EuclideanGeometry.boxSet`, `EuclideanGeometry.boxTile`), bounded-set translation
  cancellation (`EuclideanGeometry.vadd_eq_vadd_iff_of_isBounded`), patches
  (`EuclideanGeometry.TilePatch`), decorations (`EuclideanGeometry.TileDecoration`), substitution
  rules and extensions (`EuclideanGeometry.TileSubstitution`), and $k$-supertile patch validity
  and scaling (`EuclideanGeometry.TileSubstitution.support_supertilePatch`).

### Paper Formalization (`Papers/arxiv_2406_05583/`)

All declarations live in `namespace Papers.arxiv_2406_05583` and are re-exported by
[`Papers/arxiv_2406_05583.lean`](Papers/arxiv_2406_05583/):

- [`GoldenGrid.lean`](Papers/arxiv_2406_05583/GoldenGrid.lean): Golden-integer ring $\mathbb{Z}[\phi]$ (`GoldenCoord`),
  $\phi^k = F_k + F_{k+1}\phi$ (`GoldenCoord.phiPow_succ_fib`), coordinate boxes, and rectangular
  grid patch combinators (`patch2x1`, `patch1x2`, `patch2x2`).
- [`CartesianFibonacci.lean`](Papers/arxiv_2406_05583/CartesianFibonacci.lean): The 1D Fibonacci substitution $\mu_1$
  (`fibSub1`) and its 2D Cartesian product $\mu_2 = \mu_1 \times \mu_1$ (`fibSub2`).
- [`FibonacciSubstitution.lean`](Papers/arxiv_2406_05583/FibonacciSubstitution.lean): The 24 decorated rectangle prototiles
  `Proto24` ($p_1, \dots, p_{24} = A^+_1, \dots, D^-_4$), simple boundary/diagonal decorations
  `protoDecoration`, decorated substitution `omegaSub` ($\omega$), and the forgetful projection
  law $\psi \circ \omega = \mu_2$ (`psi_comp_omega`).
- [`Supertiles.lean`](Papers/arxiv_2406_05583/Supertiles.lean): $k$-supertile forgetful projection
  $\psi \circ \omega^k = \mu_2^k$ (`psi_comp_omega_supertile`), 1D Fibonacci grid words
  `fibWord1`, ordered $k$-supertile lists `omegaList`, concatenated supertile decorations
  `supertileDecoration` (`proposition_supertile_decoration`), and the induced total order
  `supertileOrder` ($\lesssim$).
- [`GridTessellation.lean`](Papers/arxiv_2406_05583/GridTessellation.lean): Exact cell-to-offset alignment, Hamiltonian
  grid bijection `Fin (Nat.fib (k + 2) ^ 2) ≃ Fin M × Fin N` (`gridCoordEquiv`), tile counts
  (`supertilePatch_card_A`), and the concrete order $A^-_4 \lesssim B^+_1 \lesssim D^+_4 \lesssim C^-_1$
  in $\omega(A^+_1)$ (`supertileOrder_A1p_example`).
- [`PlaneTessellation.lean`](Papers/arxiv_2406_05583/PlaneTessellation.lean): Manhattan step-1 grid adjacency
  (`manhattan_adj`), self-similar nesting $A^+_1 \in \omega^2(A^+_1)$ (`omegaSub_two_A1p_mem`),
  first-quadrant covering (`firstQuadrant_covered_by_supertiles`), and full-plane tessellation via
  reflections across $x = 0$, $y = 0$, and $x = -y$ (`plane_tessellation_by_reflections`).
- [`SubstitutionMatrix.lean`](Papers/arxiv_2406_05583/SubstitutionMatrix.lean): The induced 1D symbolic substitution $\nu$
  (`nuWord`, `nuSubst`), $24 \times 24$ substitution matrix `omegaMatrix`, kernel-verified
  primitivity via $M_\omega^8 > 0$ (`omegaMatrix_isPrimitive`), and Perron–Frobenius spectral
  analysis at eigenvalue $\phi^2$ (`perronRoot_omegaMatrix`, `isDominantEigenvalue_omegaMatrix`,
  `isSimpleEigenvalue_omegaMatrix`, `exists_pos_eq_smul_areaVec`).
- [`ScaledPartitions.lean`](Papers/arxiv_2406_05583/ScaledPartitions.lean): Level-$k$ scaled square partitions $J^k_i$ of
  $[0, 1]^2$ (`scaledTileSupport`), diameter bound $\sqrt{2}\phi^{-k}$ (`scaledTileSupport_diam_le`),
  consecutive intersection (`scaledTileSupport_adj_inter_nonempty`), unit-interval partitions
  $I^k_i$ (`scaledInterval`, `scaledInterval_properties`), and hierarchical $k \to k + 1$
  refinement.
- [`Curve.lean`](Papers/arxiv_2406_05583/Curve.lean): Nested-intersection limit curves `fibonacciCurve p` and
  `fibCurve = fibonacciCurve .A1p`, well-definedness (`fibonacciCurve_eq_of_nested`), endpoints
  $(0, 0)$ and $(1, 0)$ (`fibCurve_endpoints`), Theorem `t_fibonacci_sfc` (maps into $[0, 1]^2$,
  surjectivity, sharp continuity modulus `t_fibonacci_sfc_modulus`, $1/2$-Hölder continuity
  `t_fibonacci_sfc_holder`), and connectedness (`scaledTiles_share_edge`, `fibonacciCurve_connected`).
- [`Uniqueness.lean`](Papers/arxiv_2406_05583/Uniqueness.lean): Exhaustive $48 \to 24$ pruning of corner-decorated
  prototiles (`pruneStep_iter_three_eq`), combinatorial uniqueness of $\omega$ on `Proto24`
  (`unique_chaining_on_omegaSubset48`), dihedral/time-reversal orbits of the $A$-tiles,
  non-rotational reflection equivalence of $F_{A^-_4}$ (`fibonacciCurve_A4m_not_rotation`), and
  16-symmetry $D_4 \times \mathbb{Z}_2$ orbit separation between $F_{A^+_2}$ and $F_{A^+_1}$
  (`fibonacciCurve_A2p_is_connected_sfc`, `fibonacciCurve_A2p_not_D4_equiv`).
- [`Approximants.lean`](Papers/arxiv_2406_05583/Approximants.lean): $k$-th approximating polygons `approxPolygon`
  (`d_nth-approximant-of-F`), piecewise linearity, strict injectivity (`approxPolygon_injOn`),
  uniform convergence $\le 2\sqrt{2}\phi^{-k}$ (`approxPolygon_dist_fibCurve_le`), and the
  unnormalized center polyline `neatSupertileCurve` (`figure_tesselation_quater_neat`).
- [`Errata.lean`](Papers/arxiv_2406_05583/Errata.lean): Machine-checked counterexamples and sharp repairs for the five
  statement discrepancies documented under `## Formalization Notes` below.

## Source Correspondence (`main.tex`)

| Paper Item | Source Location | Lean Declaration(s) |
| :--- | :--- | :--- |
| Tiles, patches, scaling, decorations | `main.tex:2205–2314` | `EuclideanGeometry.EuclideanTile`, `TilePatch`, `TileDecoration` |
| Definition (Substitution & expansion factor) | `main.tex:2317–2321` | `EuclideanGeometry.TileSubstitution` (`erratum_2318_literal_false`, `erratum_2318_repair`) |
| Remark (Powers of substitutions $\mu'$, $\mu^k$) | `main.tex:2323–2333` | `EuclideanGeometry.TileSubstitution.extend`, `extend_translate` |
| Definition ($k$-supertile $\mu^k(p)$) | `main.tex:2336–2338` | `EuclideanGeometry.TileSubstitution.supertilePatch`, `support_supertilePatch` |
| Example (Fibonacci substitution $\mu_1$) | `main.tex:2340–2342` | `Papers.arxiv_2406_05583.fibSub1` |
| Example (Cartesian product $\mu_2 = \mu_1 \times \mu_1$) | `main.tex:2343–2345` | `Papers.arxiv_2406_05583.fibSub2`, `fibLabel2EquivProd` |
| 24 decorated prototiles $\{p_1, \dots, p_{24}\}$ | `main.tex:2485–2607` | `Papers.arxiv_2406_05583.Proto24`, `protoTile`, `protoDecoration` |
| Decorated substitution $\omega$ & $\psi \circ \omega = \mu_2$ | `main.tex:2609–2690` | `Papers.arxiv_2406_05583.omegaSub`, `psiColor`, `psi_comp_omega`, `psi_comp_omega_supertile` |
| Proposition (`proposition_supertile_decoration`) | `main.tex:2694–2700` | `Papers.arxiv_2406_05583.proposition_supertile_decoration` |
| Definition (Decoration of $\omega^k(p)$) | `main.tex:2704–2706` | `Papers.arxiv_2406_05583.supertileDecoration` |
| Remark (Total order $\lesssim$ on $\omega^k(p)$) | `main.tex:2709–2718` | `Papers.arxiv_2406_05583.supertileOrder`, `supertileOrder_A1p_example` |
| First-quadrant & full-plane tessellations | `main.tex:2722–2751` | `Papers.arxiv_2406_05583.firstQuadrant_covered_by_supertiles`, `plane_tessellation_by_reflections` |
| 1D substitution $\nu$ & $24 \times 24$ Perron–Frobenius matrix | `main.tex:2755–2802` | `Papers.arxiv_2406_05583.nuSubst`, `omegaMatrix`, `omegaMatrix_isPrimitive`, `perronRoot_omegaMatrix`, `isSimpleEigenvalue_omegaMatrix` |
| Scaled partitions $J^k_i$ and $I^k_i$ | `main.tex:2841–2937` | `Papers.arxiv_2406_05583.scaledTileSupport`, `scaledInterval`, `scaledInterval_properties` |
| Theorem (`t_fibonacci_sfc`: continuous surjection $F$) | `main.tex:2837–2956` | `Papers.arxiv_2406_05583.fibCurve`, `t_fibonacci_sfc`, `t_fibonacci_sfc_modulus`, `t_fibonacci_sfc_holder` |
| Connectedness of $F$ | `main.tex:2958` | `Papers.arxiv_2406_05583.scaledTiles_share_edge`, `fibonacciCurve_connected` |
| Theorem (Uniqueness of $F$) | `main.tex:2960–2966` | `Papers.arxiv_2406_05583.unique_chaining_on_omegaSubset48`, `fibonacciCurve_A4m_not_rotation`, `fibonacciCurve_A2p_not_D4_equiv` |
| Definition (`d_nth-approximant-of-F`) | `main.tex:2972–3027` | `Papers.arxiv_2406_05583.approxPolygon`, `approxPolygon_isPL`, `approxPolygon_injOn`, `approxPolygon_dist_fibCurve_le`, `neatSupertileCurve` |

## Formalization Notes

Five minor locally repairable statement discrepancies in `main.tex`
(`arXiv:2406.05583v1`, Mustafa İsmail Özkaraca) are documented below together with machine-checked
counterexamples and sharp repairs proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in [`Errata.lean`](Papers/arxiv_2406_05583/Errata.lean) and the core formalization modules:

1. **Self-scaling typo in the definition of a substitution (`main.tex:2318`):**
   - *Compiled source statement:* A function $\mu : \mathcal{P} \mapsto \mathcal{P}^*$ is called a
     substitution in $\mathbb{R}^n$ if there exists a scalar $\lambda > 1$ such that
     $\mathbf{S}\mu(p) = \lambda \cdot \mathbf{S}\mu(p)$ for each $p \in \mathcal{P}$.
   - *Mathematical discrepancy:* The right-hand side writes $\mathbf{S}\mu(p)$ instead of
     $\mathbf{S}p$. Because every patch support $\mathbf{S}\mu(p)$ is nonempty and bounded in
     $\mathbb{R}^n$ ($n \ge 1$), no $\lambda > 1$ can satisfy
     $\mathbf{S}\mu(p) = \lambda \cdot \mathbf{S}\mu(p)$.
   - *Formalization & repair:* `Papers.arxiv_2406_05583.erratum_2318_literal_false` proves
     `P.support ≠ c • P.support` for every `TilePatch n L` (`n > 0`) and `c > 1`; the intended
     scaling condition `(μ.rule p).support = μ.factor • p.support` is built into
     `EuclideanGeometry.TileSubstitution` and verified for $\mu_1$, $\mu_2$, and $\omega$ in
     `Papers.arxiv_2406_05583.erratum_2318_repair`.

2. **Decoration endpoint of $p_1 = A^+_1$ (`main.tex:2512`):**
   - *Compiled source statement:* The prose states that $l(p_1) = A^+_1$ indicates $p_1$ has color
     $A$ and an attached curve $e_1^+$ with start point $(0, 0)$ and end point $(1, 0)$.
   - *Mathematical discrepancy:* By `main.tex:2487`, $\mathbf{S}(p_1) = [0, \phi] \times [0, \phi]$,
     whose vertices are $(0,0), (\phi,0), (\phi,\phi), (0,\phi)$. The point $(1, 0)$ lies in the
     interior of the bottom edge rather than at a vertex, whereas the TikZ macro `\FAI` in Figure
     `F_fibonacci_substitution_prototiles` (`main.tex:2550`) and Proposition
     `proposition_supertile_decoration` (`main.tex:2695`) place the endpoint of $e_1^+$ at $(\phi, 0)$.
   - *Formalization & repair:* `Papers.arxiv_2406_05583.erratum_2512_end_not_vertex` proves
     `pt2 1 0 ∉ rectVertices (fibWidth2G (psiColor .A1p)).toReal (fibHeight2G (psiColor .A1p)).toReal`,
     and `Papers.arxiv_2406_05583.erratum_2512_repair` proves that `(φ, 0)` belongs to
     `rectVertices` and equals `(protoDecoration .A1p).endPt`.

3. **$D_2^+ / D_4^+$ and $D_1^- / D_3^-$ label swaps in prose $\omega$, $\nu$, and matrix (`main.tex:2609`, `2759–2766`, `2772–2798`):**
   - *Compiled source statements:* `main.tex:2609` states that $\omega(p_1) = \omega(A^+_1)$ consists
     of $A^-_4, B^+_1, D^+_2$, and $C^-_1$; `main.tex:2759–2766` (1D substitution $\nu$) and Figure
     `figure_matrix_rep` (`main.tex:2772–2798`, rows $1, 2, 13, 14$) write $D^+_2$ in row $A^+_1$,
     $D^-_1$ in row $A^+_2$, $D^-_2$ in row $A^-_1$, and $D^+_1$ in row $A^-_2$.
   - *Mathematical discrepancy:* In Figure `F_fibonacci_substitution_supertiles` (`\SFAI`, `\SFAII`,
     `\SFARI`, `\SFARII`, `main.tex:2627–2660`) and in the Remark (`main.tex:2716`,
     `A^-_4 \lesssim B^+_1 \lesssim D^+_4 \lesssim C^-_1`), the upper-right $1 \times 1$ tile at
     $(\phi, \phi)$ is $D^+_4$ in $\omega(A^+_1)$, $D^-_3$ in $\omega(A^+_2)$, $D^-_4$ in
     $\omega(A^-_1)$, and $D^+_3$ in $\omega(A^-_2)$. Placing $D^+_2$ at $(\phi, \phi)$ in
     $\omega(A^+_1)$ breaks decoration endpoint chaining with both $B^+_1$ and $C^-_1$.
   - *Formalization & repair:* `Papers.arxiv_2406_05583.erratum_2609_D2p_breaks_chaining` proves the
     endpoint mismatch for $D^+_2$ in $\omega(A^+_1)$, and
     `Papers.arxiv_2406_05583.erratum_2759_nu_table_differs` records the exact entries of `nuWord`
     matching the TikZ 1-supertiles; `omegaChildren`, `nuWord`, and `omegaMatrix` follow the TikZ
     1-supertile rules, preserving endpoint chaining (`omegaChildren_adj_chain`,
     `proposition_supertile_decoration`) and primitivity (`omegaMatrix_isPrimitive`,
     `perronRoot_omegaMatrix`).

4. **Factor-of-2 modulus gap in the continuity proof (`main.tex:2955`):**
   - *Compiled source statement:* For $x \in [0, 1]$ and $\epsilon > 0$, choosing $N \in \mathbb{N}$
     with $h_N < \epsilon$ is claimed to give $\|F(x) - F(y)\| < \epsilon$ whenever $|x - y| < g_N / 2$.
   - *Mathematical discrepancy:* Assuming $|x - y| < g_N / 2$ (where $g_N = \max_i |I^N_i|$) does
     not force $x$ and $y$ to belong to a single level-$N$ subinterval $I^N_i$; if $x$ and $y$
     straddle a subdivision point $t^* = \min I^N_{i+1} = \max I^N_i$, then $F(x) \in J^N_i$ and
     $F(y) \in J^N_{i+1}$, which only bounds $\|F(x) - F(y)\| \le \mathrm{diam}(J^N_i) +
     \mathrm{diam}(J^N_{i+1}) \le 2 h_N$.
   - *Formalization & repair:* `Papers.arxiv_2406_05583.erratum_2955_crosses_subdiv` constructs
     explicit points $x = \phi^{-2} - \phi^{-5}$ and $y = \phi^{-2} + \phi^{-5}$ with
     $|x - y| < g_1 / 2$ that belong to no common level-1 interval $I^1_i$;
     `Papers.arxiv_2406_05583.t_fibonacci_sfc_modulus` and
     `Papers.arxiv_2406_05583.erratum_2955_repair` prove `dist (fibCurve x) (fibCurve y) < ε`
     whenever $2 h_N < \varepsilon$ and $|x - y| < \phi^{-2N - 2} \le g_N$.

5. **Symmetry group and orbit count in the Uniqueness Theorem (`main.tex:2960–2966`):**
   - *Compiled source statement:* The theorem states that $F$ is the only connected space-filling
     curve generated by decorated tiles of $\mu_2$, with proof noting a single way of visiting
     1-supertiles of $\omega$ up to rotation.
   - *Mathematical discrepancy:*
     1. Even within the orbit of $F = F_{A^+_1}$, the curve $F_{A^-_4}$ is related to $F$ by
        diagonal reflection $(x, y) \mapsto (y, x)$, not by any proper rotation in $SO(2)$ (with or
        without parameter reversal $t \mapsto 1 - t$).
     2. Moreover, the $24$ valid decorated prototiles (`Proto24`) partition into **two** inequivalent
        $D_4 \times \mathbb{Z}_2$-symmetry orbits of connected $\mu_2$-generated space-filling
        curves: $\{A^+_1, A^-_1, A^+_4, A^-_4\}$ and $\{A^+_2, A^-_2, A^+_3, A^-_3\}$.
   - *Formalization & repair:* `Papers.arxiv_2406_05583.pruneStep_iter_three_eq`,
     `Papers.arxiv_2406_05583.subset_omegaSubset48_of_closed`, and
     `Papers.arxiv_2406_05583.unique_chaining_on_omegaSubset48` prove the $48 \to 40 \to 36 \to 24$
     pruning and unique 1-supertile chaining on `Proto24`;
     `Papers.arxiv_2406_05583.fibonacciCurve_A4m_not_rotation` proves non-rotational reflection
     equivalence of $F_{A^-_4}$; and `Papers.arxiv_2406_05583.fibonacciCurve_A2p_is_connected_sfc`,
     `Papers.arxiv_2406_05583.fibonacciCurve_A2p_not_D4_equiv`, and
     `Papers.arxiv_2406_05583.erratum_2960_repair` establish the second connected
     $\mu_2$-generated orbit $F_{A^+_2}$ and full $16$-element $D_4 \times \mathbb{Z}_2$ orbit
     separation.
