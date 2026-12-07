# Six-Vertex Model with Rare Corners and Random Restricted Permutations (`arXiv:2408.14446v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vadim Gorin and Richard Kenyon, *"Six-vertex model with rare corners and random restricted permutations"* (`arXiv:2408.14446v2`, `6v_perm4_revision.tex`), in `namespace Papers.arxiv_2408_14446` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Paper**: Vadim Gorin and Richard Kenyon, *"Six-vertex model with rare corners and random restricted permutations"* (`arXiv:2408.14446v2`, `6v_perm4_revision.tex`)

All main results of `arXiv:2408.14446v2` are formalized in `namespace Papers.arxiv_2408_14446` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). During formalization against `6v_perm4_revision.tex`, seven boundary-hypothesis and normalization discrepancies in literal statement formulations were identified; in each case, both a concrete counterexample to the literal formulation and the repaired theorem (together with all downstream results) are proved in Lean.

---

### 1. Remark 2.2 and Proposition 4.7 (`6v_perm4_revision.tex`) — Global Convex Gluing

- **Source passage (`6v_perm4_revision.tex`, Definition 2.1, Remark 2.2, Proposition 4.7)**: Remark 2.2 states that any convex $k \times \ell$ $0/1$ array (Definition 2.1, requiring the $1$s in every row and every column to form a contiguous non-empty interval) arises from the all-$1$s array by zeroing out four rectilinear corner Young diagrams, and Proposition 4.7 in Section 4.1 glues cellwise Möbius functions $(\phi^{uv}, \psi^{uv})$ across adjacent columns assuming adjacent active column intervals overlap.
- **Discrepancy**: A $3 \times 3$ permutation matrix satisfies `IsConvexArray` and admits non-degenerate grids, yet its zero entries cannot be represented as four monotone corner cutouts without emptying a row or column (`Papers.arxiv_2408_14446.counterexample_convexArray_not_fourCornerComplement` in `ConvexGluing.lean`; see also `Papers.arxiv_2408_14446.not_isFourCornerYoungComplement_perm312Array` in `SixVertex.lean` for strict Young-diagram corner complements on the $312$-avoiding array).
- **Resolution**: Adding adjacent-row overlap `HasAdjacentRowOverlap I` (shown equivalent to `HasAdjacentColOverlap I` for convex arrays in `IsConvexArray.hasAdjacentRowOverlap_iff_hasAdjacentColOverlap`) yields both the four-corner complement characterization (`IsConvexArray.isFourCornerComplement_of_hasAdjacentRowOverlap`) and global projective Möbius gluing (`proposition_convex_single_functions`, `theorem_convex_solution`, `corollary_g_form`).

---

### 2. Theorem 3.7 (`6v_perm4_revision.tex`) — Rate Shift and Lower-Bound Weight

- **Source passage (`6v_perm4_revision.tex`, Theorem 3.7, (10), (11))**: Equation (10) bounds $\limsup_{N \to \infty} \frac{1}{N} \ln\!\left(\frac{1}{N!} \sum_{\sigma : h_\sigma \in A} q^{\mathrm{inv}(\sigma)}\right)$ by $\sup_{h \in A} \mathfrak{E}(h)$, while (11) omits the factor $q^{\mathrm{inv}(\sigma)} = e^{-r\,\mathrm{inv}(\sigma)/N}$ inside the sum over $\sigma : h_\sigma \in A$ and compares against $\sup_{h \in A} \mathfrak{E}(h)$.
- **Discrepancy**: Because $\frac{\mathrm{inv}(\sigma)}{N^2} = \frac{1}{2} - \int_0^1 \int_0^1 h_\sigma \, \partial_x \partial_y h_\sigma \, \mathrm{d}x \, \mathrm{d}y - \frac{1}{4N}$ (`heightQuadTerm_permHeightFun`), the unnormalized Mallows sum differs from $\mathfrak{E}(h_\sigma)$ by the additive constant $-r/2$: on $A = \mathfrak{F}$ for $r < 0$, $\sup_{h} \mathfrak{E}(h) \le 0$ whereas the left-hand side of (10) is at least $-r/4 > 0$ (`Papers.arxiv_2408_14446.counterexample_literal_ldp_upper_neg_r` in `LargeDeviationZero.lean`); for $r > 0$, both the unweighted and Mallows-weighted left-hand sides on $A = \mathfrak{F}$ are $\le 0$ whereas $\sup_h \mathfrak{E}(h) \ge r/4 > 0$ (`Papers.arxiv_2408_14446.counterexample_literal_ldp_lower_pos_r`).
- **Resolution**: Including $q^{\mathrm{inv}(\sigma)} = e^{-r\,\mathrm{inv}(\sigma)/N}$ in both bounds and comparing against the shifted rate functional $\mathfrak{E}(h) - r/2$ yields the large deviation upper and lower bounds (`theorem_ldp_upper`, `theorem_ldp_lower`, `theorem_ldp` in `LargeDeviation.lean`). In Corollary 3.9, the constant $-r/2$ cancels between numerator and partition function, so `corollary_limit_shape_mallows` and `corollary_limit_shape_sixVertex` hold verbatim.

---

### 3. Definition 3.14 (`6v_perm4_revision.tex`) — Active-Support Guard

- **Source passage (`6v_perm4_revision.tex`, Definition 3.14, (15))**: Definition 3.14 states the four-point Euler–Lagrange relation (15), $\ln g(x_2+, y_2+) + \ln g(x_1-, y_1-) - \ln g(x_1-, y_2+) - \ln g(x_2+, y_1-) - 2r \int_{y_1}^{y_2}\int_{x_1}^{x_2} g(x,y)\,dx\,dy = 0$, for all $0 < x_1 \le x_2 < 1$ and $0 < y_1 \le y_2 < 1$, without repeating the active-support requirement present in Proposition 3.11 (12).
- **Discrepancy**: Whenever $I$ contains at least one forbidden cell $I_{u_0, v_0} = 0$ together with active row and column neighbors, $g$ vanishes on the forbidden cell and is bounded below by $c > 0$ on active cells, so the unguarded four-point relation cannot hold across mixed-corner rectangles (`Papers.arxiv_2408_14446.not_isLiteralSmoothELSolution_of_exists_false` in `SmoothPotential.lean`).
- **Resolution**: `IsSmoothELSolution` (`Energy.lean`) restricts the four-point identity to rectangles whose four corners lie in active cells, matching Proposition 3.11 (`proposition_EL`) and all downstream results in Sections 3–5.

---

### 4. Theorem 3.15 and Lemma 3.18 (`6v_perm4_revision.tex`) — Non-Convex Arrays

- **Source passage (`6v_perm4_revision.tex`, Theorem 3.15, Lemma 3.18)**: Theorem 3.15 states for an arbitrary $0/1$ array $I$ that any smooth solution to (15) uniquely maximizes $\mathfrak{E}$ for $|r| < r_0(c, C)$, and the proof of Lemma 3.18 expands $\ln \hat{g}(x, y) - 2r\hat{h}(x, y)$ using reference points $(0, 0), (x, 0), (0, y)$ assumed active.
- **Discrepancy**: On the connected non-convex $3 \times 3$ array `I u v = decide (u != v)` (where all off-diagonal cells are active and diagonal cells are forbidden), `IsSmoothELSolution` does not prevent a smooth EL solution from failing to maximize $\mathfrak{E}$ (`Papers.arxiv_2408_14446.counterexample_nonconvex_smoothELSolution_not_maximizer` in `MaximizerSmallR.lean`).
- **Resolution**: Formulating the additive-potential condition `HasAdditiveELPotential` ($\ln \hat{g}(x, y) - 2r\hat{h}(x, y) = A(x) + B(y)$ on active cells) yields Lemma 3.18 (`lemma_EL_vanish`) and small-$|r|$ strict maximization (`theorem_maximizer_small_r_of_hasAdditiveELPotential`), covering connected non-convex examples such as Section 5.2 (`nonConvex32_smoothELSolution_and_maximizer`). For convex arrays $I$, `IsSmoothELSolution.hasAdditiveELPotential_of_isConvexArray` (`SmoothPotential.lean`) proves that `IsSmoothELSolution` implies `HasAdditiveELPotential`, giving `theorem_maximizer_small_r` without extra hypotheses.

---

### 5. Remark 4.3 (`6v_perm4_revision.tex`) — Stereographic Orientation Sign

- **Source passage (`6v_perm4_revision.tex`, Remark 4.3, (27))**: Remark 4.3 passes from $(\phi, \psi)$ in $\mathbb{R} \cup \{\infty\}$ to circle-valued coordinates $(\theta_1, \theta_2)$ via stereographic projection and writes the trigonometric ansatz (27) with $+\frac{1}{r}$ in place of $-\frac{1}{r}$.
- **Discrepancy**: Under identical orientation $\phi = \tan(\theta_1/2)$, $\psi = \tan(\theta_2/2)$, the Jacobian identity preserves the sign of $-\frac{1}{r}$ (`Papers.arxiv_2408_14446.trigonometric_ansatz_same_orient` in `ProjectiveLine.lean`), whereas opposite stereographic orientation ($\phi = \tan(\theta_1/2)$, $\psi = -\tan(\theta_2/2)$) reverses the derivative sign (`Papers.arxiv_2408_14446.trigonometric_ansatz_opp_orient`), matching the $+\frac{1}{r}$ sign in (27).
- **Resolution**: Both orientation conventions are formalized explicitly in `ProjectiveLine.lean`, and the trigonometric cross-ratio polynomial equations in Section 4.4 hold unchanged via `remark_trigonometric_poly` (`SinkhornLimit.lean`).

---

### 6. Section 4.5 and Section 5.1 (`6v_perm4_revision.tex`) — Small Simple Arrays

- **Source passage (`6v_perm4_revision.tex`, Section 4.5, Section 5.1)**: Section 4.5 remarks after the inductive definition of simple convex arrays that all convex $2 \times 2$, $2 \times 3$, and $3 \times 2$ arrays are simple.
- **Discrepancy**: Every inductively simple convex array satisfies `HasAdjacentRowOverlap` (`IsSimpleConvexArray.hasAdjacentRowOverlap`), whereas $I = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ (`diagTwoByTwo`) is convex and admits non-degenerate grids without being simple (`Papers.arxiv_2408_14446.diagTwoByTwo_convex_nonDegenerate_not_simple` in `SimpleUnique.lean`).
- **Resolution**: Adding `HasAdjacentRowOverlap I` characterizes simplicity for all convex $2 \times 2$, $3 \times 2$, and $2 \times 3$ arrays (`isSimpleConvexArray_two_by_two`, `isSimpleConvexArray_three_by_two`, `isSimpleConvexArray_two_by_three` in `SimpleUnique.lean`), and Theorem 4.16 (`theorem_unique_case`) holds for all simple convex arrays as defined in Section 4.5.

---

### 7. Section 5.1 (`6v_perm4_revision.tex`) — Critical Gauge Point $r = -3 \ln 2$

- **Source passage (`6v_perm4_revision.tex`, Section 5.1)**: In the hexagonal $3 \times 3$ example, the $\mathrm{PGL}_2(\mathbb{R})$ gauge is specialized to $(\psi(\mathrm{y}_0), \psi(\mathrm{y}_1), \psi(\mathrm{y}_2), \psi(\mathrm{y}_3)) = (0, 1, y, \infty)$ and $\phi(\mathrm{x}_3) = 1$ for all $r \ne 0$, leading on the equal-step grid to $y = \frac{p^2 + 2p - (2 + p)\sqrt{p^2 - p + 1}}{p^2 + p - 2}$ with $p = e^{r/3}$.
- **Discrepancy**: At $r = -3 \ln 2$ ($p = 1/2$), the denominator $p^2 + p - 2 = -5/4$ is nonzero and the formula yields $y = 1 = \psi(\mathrm{y}_1)$, violating distinctness of boundary projective values so that no solution exists in the affine gauge $\phi(\mathrm{x}_3) = 1$, $\psi(\mathrm{y}_3) = \infty$ (`Papers.arxiv_2408_14446.hexEqualRoot_at_critical_r` and `Papers.arxiv_2408_14446.not_hex_gauge_at_critical_r` in `ExamplesHexagonal.lean`), because $\phi(\mathrm{x}_3)$ and $\psi(\mathrm{y}_3)$ coincide in $\mathbb{RP}^1$ at $p = 1/2$.
- **Resolution**: `hex_equal_grid_solution` proves the affine-gauge formula for all $r \notin \{0, -3 \ln 2\}$, and `hex_equal_grid_critical_solution` (`ExamplesHexagonal.lean`) constructs the explicit projective solution $\phi = (0, \tfrac{1}{4}, \tfrac{1}{2}, \infty)$, $\psi = (\infty, -\tfrac{1}{2}, -\tfrac{1}{4}, 0)$ at $r = -3 \ln 2$, establishing a valid cross-ratio solution on $\mathbb{RP}^1$ for every $r \ne 0$.

## Source & Attribution

- **Title**: *Six-vertex model with rare corners and random restricted permutations*
- **Author(s)**: Vadim Gorin, Richard Kenyon
- **Copyright**: Copyright © 2025 Vadim Gorin, Richard Kenyon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.14446 (`arXiv:2408.14446`, formalized from `arXiv:2408.14446v2`); Probability Theory and Related Fields
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, lemmas, propositions, theorems, corollaries, examples, and analytical remarks of `6v_perm4_revision.tex` (`arXiv:2408.14446v2`) are formalized across 27 modules exported by `Papers/arxiv_2408_14446.lean` and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Open problems & conjectures in source**: Question 2.6 (`6v_perm4_revision.tex`, §2.1) is the motivating asymptotic limit-shape question addressed by Corollary 3.9 (`corollary_limit_shape_sixVertex`) and Theorem 3.15 (`theorem_maximizer_small_r`). Conjecture 3.12 (`6v_perm4_revision.tex`, §3.3), an open positivity conjecture on maximizers for arbitrary $r \in \mathbb{R}$, is formalized as the `Prop` definition `Papers.arxiv_2408_14446.PositivityConjecture` (`EulerLagrange.lean`).
- **Numerical simulations & plots**: The numerical and exact density plots in `6v_perm4_revision.tex` are backed by formal proofs of Sinkhorn iteration (`tendsto_sinkhornLam_sinkhornMu`), the trigonometric polynomial system (`remark_trigonometric_poly`), and exact closed-form densities and maximizers (`lDomain_exact_solution`, `hex_equal_grid_solution`, `nonConvex32_smoothELSolution_and_maximizer`, `figure_triangle_maximizer`).
- **Statement boundary notes**: Seven boundary-hypothesis and normalization refinements identified during formalization (each accompanied by both a formal counterexample to the unguarded phrasing and the repaired theorem) are documented in `README.md` (`## Formalization Notes`).

## Module Structure

| Module | Lines | Scope (`6v_perm4_revision.tex`) |
| :--- | ---: | :--- |
| `Discrete.lean` | 1,129 | §2.1–2.2, §3.1–3.2: grids, convex & non-degenerate `0/1` arrays, restricted permutations, Mallows measure, empirical permutons |
| `HeightFun.lean` | 1,106 | §3.2: continuum height functions `\mathfrak{F}`, isometric equivalence with copulas and permutons, compact restricted sets `\mathfrak{F}^{\mathrm{x},\mathrm{y},I}` |
| `SixVertex.lean` | 1,098 | §2.1: six-vertex configurations on `\Omega^{X,Y,I}`, ice rule, corner lower bounds, `c \to 0` rare-corner limit |
| `Correspondence.lean` | 1,440 | §2.3: bijection & weight proportionality with restricted Mallows permutations (Theorem 2.11), height-to-permuton identity (Proposition 2.13) |
| `Energy.lean` | 1,226 | §3.2, §3.4: permuton energy `\mathfrak{E}`, quadratic integration by parts, upper semicontinuity, smooth Euler–Lagrange predicates |
| `BlockApprox.lean` | 778 | §3.2: piecewise-uniform block permutons, dyadic grid discretizations, finite-energy witnesses under non-degeneracy |
| `Contingency.lean` | 1,041 | §3.2: contingency matrices of permutations, exact factorial counting, Stirling bounds, marginal rounding |
| `LargeDeviationZero.lean` | 1,282 | §3.2: large deviation upper and lower bounds at $r = 0$, literal-normalization counterexamples for $r \ne 0$ |
| `LargeDeviation.lean` | 801 | §3.2: Varadhan lifting to all $r \in \mathbb{R}$ (Theorem 3.7) and limit-shape variational principles (Corollary 3.9) |
| `EulerLagrange.lean` | 1,415 | §3.3: four-point Euler–Lagrange relation for energy maximizers (Proposition 3.11) and `PositivityConjecture` (Conjecture 3.12) |
| `SmoothPotential.lean` | 836 | §3.4: support guard in Definition 3.14 and additive potential decomposition on convex arrays |
| `ELVanish.lean` | 1,281 | §3.4: quantitative `klFun` bound, Lemma 3.17 (`lemma_product_bound`), and Lemma 3.18 (`lemma_EL_vanish`) |
| `MaximizerSmallR.lean` | 861 | §3.4: strict unique maximization for small $|r|$ (Theorem 3.15) and non-convex counterexample |
| `ProjectiveLine.lean` | 667 | §4.1: projective line `\mathbb{RP}^1` (`OnePoint ℝ`), cross-ratios, $\mathrm{PGL}_2(\mathbb{R})$ Möbius action, trigonometric ansatz |
| `CellIntegralEq.lean` | 1,157 | §4.1: rectangular integral form of the Euler–Lagrange relation and single-cell explicit solution formulas |
| `CellAnsatz.lean` | 741 | §4.1: cellwise Möbius representation $g(x,y) = -\frac{1}{r}\frac{\phi'(x)\psi'(y)}{(\phi(x)-\psi(y))^2}$ (Proposition 4.1) |
| `SmoothSolutions.lean` | 951 | §4.1: vertical/horizontal jump conditions (Proposition 4.4), vertex relation (Proposition 4.5), exponential Möbius form (Proposition 4.6) |
| `ConvexGluing.lean` | 1,233 | §2.1, §4.1: four-corner complement characterization and global $(\phi, \psi)$ gluing on overlapping convex arrays (Proposition 4.7) |
| `ConvexAlgebraic.lean` | 1,102 | §4.2: algebraic cross-ratio system (Theorem 4.9), product compatibility (Remark 4.10), rational-exponential density (Corollary 4.11) |
| `SinkhornLimit.lean` | 1,473 | §4.3–4.4: exact $r = 0$ Sinkhorn maximizer (Theorem 4.12), Sinkhorn iteration convergence, $r \to 0$ limit (Lemma 4.13), trigonometric system |
| `SimpleReduction.lean` | 1,412 | §4.5: inductive simple convex arrays (`IsSimpleConvexArray`) and column/row cross-ratio elimination steps |
| `SimpleUnique.lean` | 1,232 | §4.5: uniqueness up to $\mathrm{PGL}_2(\mathbb{R})$ on simple convex arrays (Theorem 4.16), exact $2 \times 2$ L-domain solution, small-array classification |
| `ExamplesHexagonal.lean` | 1,485 | §5.1: hexagonal $3 \times 3$ convex array, quadratic reduction, equal-step closed form, $r = -3\ln 2$ gauge analysis, $r \to 0$ limit |
| `ExamplesNonConvexBase.lean` | 1,085 | §5.2 (Part 1): non-convex $3 \times 2$ U-pentomino density, strict positivity, boundary ratios, uniform marginals |
| `ExamplesNonConvex.lean` | 927 | §5.2 (Part 2): height function, closed-form additive potential, `IsSmoothELSolution`, and small-$|r|$ strict maximization |
| `ExamplesTriangleBase.lean` | 1,007 | §5.3 (Part 1): triangle-cutout domain $ax + by \ge 1$ ($r = 0$), coupled ODEs, integral equations, uniform marginals |
| `ExamplesTriangle.lean` | 846 | §5.3 (Part 2): restricted height function, strict unique maximization of `permutonEnergy 0`, diagonal $b \to a$ limit |

## Paper-to-Lean Correspondence

| Paper item (`6v_perm4_revision.tex`) | Lean declaration(s) (`namespace Papers.arxiv_2408_14446`) | Module |
| :--- | :--- | :--- |
| Definition 2.1 (convex array) | `IsConvexArray`, `existsUnique_col_interval`, `existsUnique_row_interval` | `Discrete.lean` |
| Remark 2.2 & Example 2.3 | `IsFourCornerComplement`, `counterexample_convexArray_not_fourCornerComplement`, `IsConvexArray.isFourCornerComplement_of_hasAdjacentRowOverlap`, `perm312Array`, `not_isFourCornerYoungComplement_perm312Array` | `ConvexGluing.lean`, `SixVertex.lean` |
| Definition 2.4 ($\Omega^{X,Y,I}$) & Figure 3 | `inDiscreteDomain`, `DiscreteDomain`, `exampleConvexArray3x3` | `Discrete.lean`, `SixVertex.lean` |
| Definition 2.5 (height function) | `sixVertexHeight`, `sixVertexHeight_horiz_step`, `sixVertexHeight_vert_step` | `Correspondence.lean` |
| Six-vertex rare-corner limit $c \to 0$ (§2.1) | `SixVertexConfig`, `DegenerateSixVertexConfig`, `SixVertexConfig.corner_count_ge_and_eq_iff`, `tendsto_sixVertexProb_degenerate` | `SixVertex.lean` |
| Definition 2.8 & (2) (restricted permutations & Mallows) | `IsRestrictedPerm`, `restrictedPermFinset`, `mallowsWeight`, `mallowsPartitionFun`, `mallowsProb`, `mallowsPartitionFun_all_true` | `Discrete.lean`, `SixVertex.lean` |
| Theorem 2.11 | `degenerateSixVertexEquivRestrictedPerm`, `degenerateSixVertexWeight_eq_const_mul_mallowsWeight`, `theorem_correspondence` | `Correspondence.lean` |
| Proposition 2.13 | `permHeightFun_eq_integral_permPermutonDensity`, `proposition_height_to_permuton` | `Correspondence.lean` |
| Height function space $\mathfrak{F}$ & Remark 3.2 (§3.2) | `HeightFun`, `HeightFun.equivCopula`, `HeightFun.equivPermuton`, `HeightFun.homeomorphPermuton`, `HeightFun.antitone_fst`, `HeightFun.monotone_snd` | `HeightFun.lean` |
| Definition 3.3 ($\mathfrak{F}^{\mathrm{x},\mathrm{y},I}$) | `restrictedHeightSet`, `mem_restrictedHeightSet_iff_measure_cellIcc_eq_zero`, `isCompact_restrictedHeightSet` | `HeightFun.lean` |
| Definition 3.5 (non-degenerate) | `IsNonDegenerate`, `isNonDegenerate_iff_exists_sinkhorn_scaling`, `nonempty_restrictedHeightSet_of_isNonDegenerate` | `Discrete.lean`, `HeightFun.lean` |
| Definition 3.6 & (9) (permuton energy) | `heightQuadTerm`, `permutonEnergy`, `heightQuadTerm_eq_half_sub_integral`, `upperSemicontinuous_permutonEnergy` | `Energy.lean` |
| Theorem 3.7 | `theorem_ldp_upper_zero`, `theorem_ldp_lower_zero`, `theorem_ldp_upper`, `theorem_ldp_lower`, `theorem_ldp` | `LargeDeviationZero.lean`, `LargeDeviation.lean` |
| Corollary 3.9 | `corollary_limit_shape_mallows`, `corollary_limit_shape_sixVertex` | `LargeDeviation.lean` |
| Proposition 3.11 | `proposition_EL` | `EulerLagrange.lean` |
| Conjecture 3.12 | `PositivityConjecture` | `EulerLagrange.lean` |
| Definition 3.14 | `IsCellContinuousDensity`, `IsSmoothELSolution`, `HasAdditiveELPotential`, `not_isLiteralSmoothELSolution_of_exists_false` | `Energy.lean`, `SmoothPotential.lean` |
| Theorem 3.15 | `smallRThreshold`, `theorem_maximizer_small_r_of_hasAdditiveELPotential`, `theorem_maximizer_small_r` | `MaximizerSmallR.lean` |
| Lemma 3.17 | `klFun_one_add_ge`, `lemma_product_bound`, `lemma_weighted_product_bound` | `ELVanish.lean` |
| Lemma 3.18 | `lemma_EL_vanish`, `lemma_EL_vanish_of_isConvexArray`, `IsSmoothELSolution.hasAdditiveELPotential_of_isConvexArray` | `ELVanish.lean`, `SmoothPotential.lean` |
| Proposition 4.1 | `proposition_two_functions`, `proposition_two_functions_onePoint` | `CellAnsatz.lean` |
| Remarks 4.2 & 4.3 | `liouville_log_deriv_identity`, `moebius_ansatz_invariant`, `trigonometric_ansatz_same_orient`, `trigonometric_ansatz_opp_orient` | `ProjectiveLine.lean` |
| Proposition 4.4 | `proposition_jumps` | `SmoothSolutions.lean` |
| Proposition 4.5 | `proposition_vertex_relation` | `SmoothSolutions.lean` |
| Proposition 4.6 | `propositions_all_functions_moebius` | `SmoothSolutions.lean` |
| Proposition 4.7 (§4.1 global convex functions) | `proposition_convex_single_functions` | `ConvexGluing.lean` |
| Theorem 4.9 & Remark 4.10 | `theorem_convex_solution`, `remark_poly_product_eq` | `ConvexAlgebraic.lean` |
| Corollary 4.11 | `corollary_g_form` | `ConvexAlgebraic.lean` |
| Theorem 4.12 & Sinkhorn scaling | `IsSinkhornScalingSolution`, `theorem_r_0`, `sinkhorn_matrix_unique`, `sinkhorn_factors_unique_connected`, `tendsto_sinkhornLam_sinkhornMu` | `SinkhornLimit.lean` |
| Lemma 4.13 & trigonometric polynomials | `lemma_r_to_0_crossRatio`, `lemma_r_to_0`, `remark_trigonometric_poly`, `tendsto_trigCrossRatio_log` | `SinkhornLimit.lean` |
| Theorem 4.16 (simple convex arrays & uniqueness) | `IsSimpleConvexArray`, `step_removeLastCol`, `step_mergeFullCols`, `theorem_unique_case`, `lDomain_exact_solution`, `lDomain_density_pos`, `isSimpleConvexArray_two_by_two`, `isSimpleConvexArray_three_by_two`, `isSimpleConvexArray_two_by_three` | `SimpleReduction.lean`, `SimpleUnique.lean` |
| §5.1 Convex $3 \times 3$ hexagonal example | `hexBilinear_iff_linear_and_quadratic`, `hex_system_reconstruction`, `hexEqualRoot_solves_eq_x47`, `hex_equal_grid_solution`, `hex_equal_grid_critical_solution`, `tendsto_hexEqualRoot_rescaled` | `ExamplesHexagonal.lean` |
| §5.2 Non-convex $3 \times 2$ example | `nonConvex32Density`, `nonConvex32Cell_eq_x51`, `nonConvex32Density_uniform_marginals`, `nonConvex32Cell_log_potential`, `nonConvex32_smoothELSolution_and_maximizer` | `ExamplesNonConvexBase.lean`, `ExamplesNonConvex.lean` |
| §5.3 Non-rectangular triangle example | `triangleDensity`, `triangleDensity_eq_factorization`, `triangleDensity_five_branches`, `triangleLam_ode_f2`, `triangleMu_ode_g2`, `triangleLam_second_ode`, `triangleLogLam_ode_and_formula`, `triangle_integral_equations`, `triangleDensity_uniform_marginals`, `triangleHeightFun_strict_maximizer`, `figure_triangle_maximizer`, `tendsto_triangleDensity_diag` | `ExamplesTriangleBase.lean`, `ExamplesTriangle.lean` |
