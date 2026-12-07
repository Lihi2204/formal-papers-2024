# Length-Minimizing LED Trees (`arXiv:2408.11385v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, geometric constructions, topological examples,
manifold parametrization, KKT relaxation, optimality, uniqueness, and Steiner comparison theorems
from *Length-minimizing LED trees* (`arXiv:2408.11385v1`).

## Formalization Notes

The notes below record statement discrepancies observed in the compiled source preprint
`Length-minimizing_LED_Trees_0824.tex` (`arXiv:2408.11385v1`)
under the paper's standing assumptions, together with compiling counterexamples and adjusted formulations
under `namespace Papers.arxiv_2408_11385`.

### 1. Sign Condition in the Disconnected Hyperbola Example (Section 6, line 394)

- **Compiled location**: `Length-minimizing_LED_Trees_0824.tex`,
  Section 6 ("The feasible set of the minimization problem", line 394).
- **Note**: For the 4-leaf configuration $A = (-a, 0)$, $B = (a, 0)$, $C = (-c, 0)$,
  $D = (c, 0)$ illustrating a disconnected two-component feasible set, the compiled text states
  the parameter hypotheses $a < 0$, $c > 0$, $c < a$. Those three inequalities are mutually
  contradictory (since $a < 0 < c$ forces $a < c$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2408_11385.section6_hyperbola_param_unsatisfiable` (in
    `Papers/arxiv-2408.11385/FeasibleSetHyperbola.lean`) proves `a < 0 → 0 < c → c < a → False`.
  - Under the intended sign hypothesis `0 < c` and `c < a` (so `0 < a`),
    `Papers.arxiv_2408_11385.not_isConnected_hyperbolaAdmissible`,
    `Papers.arxiv_2408_11385.isPathConnected_hyperbolaAdmissible_gt`,
    `Papers.arxiv_2408_11385.isPathConnected_hyperbolaAdmissible_lt`,
    `Papers.arxiv_2408_11385.not_isConnected_feasibleSet_hyperbolaLeaves`,
    `Papers.arxiv_2408_11385.isPathConnected_feasibleSet_hyperbolaLeaves_gt`, and
    `Papers.arxiv_2408_11385.isPathConnected_feasibleSet_hyperbolaLeaves_lt` prove the
    two-branch hyperbola separation and path-connectedness of each branch.

### 2. Vertex-Local vs. Tree-Global Angle Dichotomy for Non-Properly-Forked Trees (Section 10, line 926)

- **Compiled location**: `Length-minimizing_LED_Trees_0824.tex`,
  Section 10 ("Comparison of the length-minimizing LED tree with the Euclidean Steiner tree", line 926).
- **Note**: After describing the strict cone-interior bound $\vartheta < \varrho$ for a
  properly forked length minimizer, the concluding sentence of Section 10 writes: *"If the
  length-minimizing tree is not properly forked, then we have $\varrho = \vartheta = \frac{\pi}{2}$."*
  Read tree-globally (at every non-root inner vertex of a tree that is not properly forked as a
  whole), this equality need not hold at other non-root inner vertices where the three incident
  edges remain pairwise distinct: a length-minimizing LED tree can fail to be properly forked
  because one non-root vertex is degenerate ($u_k^L = u_k^U$ or $u_k^R = u_k^U$) while another
  non-root vertex $Y$ satisfies $u_Y^L + u_Y^R \neq 0$ with $\varrho_Y < \pi/2$ and
  $\vartheta_Y < \varrho_Y$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2408_11385.exists_not_properlyForked_minimizer_angle_ne_pi_div_two` (in
    `Papers/arxiv-2408.11385/SteinerComparison.lean`) constructs an explicit 4-leaf configuration on
    `treeFour` in $\mathbb{R}^2$ ($A = (-1, 0)$, $B = (-3, 0)$, $C = (2, \sqrt{3})$,
    $D = (2, -\sqrt{3})$ with inner vertices $R = (0, 0)$, $X = (-2, 0)$, $Y = (1, 0)$) that is
    regular, a stationary point, and a global length minimizer (`IsLengthMinimizer`), yet is not
    properly forked (since $u_X^L = u_X^U = (-1, 0)$) while at $Y$ one has
    $u_Y^L + u_Y^R \neq 0$, $\varrho_Y = \pi/3 \neq \pi/2$, and $\vartheta_Y = 0 \neq \pi/2$.
  - `Papers.arxiv_2408_11385.stationary_vertex_angle_dichotomy` proves the sharp vertex-local
    formulation: at each non-root inner vertex $i$ of any stationary point $\beta$, either $i$ is
    locally forked ($u_i^L \neq u_i^U$ and $u_i^R \neq u_i^U$, giving
    $\vartheta_i < \varrho_i < \pi/2$) or $i$ is locally degenerate ($u_i^L = u_i^U$ or
    $u_i^R = u_i^U$, equivalently $u_i^L = -u_i^R$, giving half-angle $\pi/2$ and orthogonality
    to the hyperboloid tangent space).

## Source & Attribution

- **Title**: *Length-minimizing LED Trees*
- **Author(s)**: Mariana Sarkociová Remešíková, Peter Sarkoci, Mária Trnovská
- **Copyright**: Copyright © 2024 Mariana Sarkociová Remešíková, Peter Sarkoci, Mária Trnovská (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.11385 (`arXiv:2408.11385`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, constructions, propositions, lemmas, remarks, and
topological/geometric witnesses in Sections 1 and 4–10 of
`Length-minimizing_LED_Trees_0824.tex` (`arXiv:2408.11385v1`) are
proved inside `namespace Papers.arxiv_2408_11385` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no `sorry` and no extra axioms or axiomatized external
theorems.

- Sections 2 and 3 provide phylogenetic motivation and a summary of results.
- Section 11 presents empirical historical-linguistics experiments (Swadesh-list cognate
  embeddings on 3/8/18 Indo-European languages, numerical runs via `FindMinimum`, and a heuristic
  stretched-tree initialization algorithm), which are empirical application material rather than
  mathematical theorems.
- Two minor discrepancies in the compiled source text (a contradictory sign condition in Section 6
  and a tree-global vs. vertex-local phrasing in Section 10) are documented with compiling
  counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

### Shared Foundation (`PaperLib`)

- `PaperLib/Optimization/NonlinearProgramming/ConvexKKT.lean`: convex KKT sufficiency and
  strict-convexity uniqueness theorems for `Optimization.NonlinearProgram` over normed spaces,
  together with concrete domain witnesses and sharpness counterexamples on
  `EuclideanSpace ℝ (Fin 2)`.

### Paper Modules (`Papers.arxiv_2408_11385`)

- `Papers/arxiv-2408.11385.lean`: top-level umbrella module re-exporting all paper modules.
- `Papers/arxiv-2408.11385/EuclideanTrees.lean`: general `EuclideanRootedTree`, leaves, Euclidean
  depth, `IsLEDTree`, `IsRootedLEDTree`, `IsHangingEquiv`, recursive LED subtrees, and the
  unconditional `IsLEDTree.isSTree` characterization plus separation counterexample (Section 1).
- `Papers/arxiv-2408.11385/Basic.lean`: canonical full binary trees `BinaryTree Unit`, exact
  counts (`n_v = n_l - 1`, `n_t = 2 n_l - 1`, `n_e = 2 (n_l - 1)`), `toSimpleGraph`,
  `feasibleSet`, hyperboloid characterization, `IsRegular`, `IsSingular`, and
  `IsLengthMinimizer` (Sections 4–6).
- `Papers/arxiv-2408.11385/PathIncidence.lean`: realization `toEuclideanTree`, equivalence of the
  leaf-path feasible set with equal leaf depths and `IsLEDTree`, hanging equivalence, and the
  left/right leaf-path incidence coefficients `phiCoef` (Sections 1, 5, 8).
- `Papers/arxiv-2408.11385/FeasibleSetExamples.lean`: 3-leaf and 4-leaf tree realizations, empty
  feasible set for collinear leaves, and half-line homeomorphism `[0, ∞)` example (Section 6).
- `Papers/arxiv-2408.11385/FeasibleSetHyperbola.lean`: two-component hyperbola feasible set
  separation and branch path-connectedness, plus the Section 6 parameter-sign counterexample
  (Section 6).
- `Papers/arxiv-2408.11385/FeasibleSetRegions.lean`: whole-plane feasible region
  (`wholePlane_admissible`, `feasibleSet_wholePlaneLeaves_surjective`) and path-connected
  quartic-oval exterior with non-simply-connectedness witness
  (`not_simplyConnectedSpace_feasibleSet_quarticOvalLeaves`) (Section 6).
- `Papers/arxiv-2408.11385/FeasibleSetSimplyConnectedBounds.lean`: proper-subset 4-leaf
  configuration (`simplyConnLeaves`), properness and horizontal-line witnesses
  (`simplyConn_proper_subset`, `simplyConn_horizontal_line_admissible`), and polynomial/quadrant
  admissibility bounds (Section 6).
- `Papers/arxiv-2408.11385/FeasibleSetSimplyConnected.lean`: deformation-retraction and
  Seifert–van Kampen proof of simple connectedness for the proper-subset `(s, t)`-region in both
  the midpoint-centered and standard parametrizations (`simplyConn_isSimplyConnected`,
  `simplyConn_std_isSimplyConnected`) (Section 6).
- `Papers/arxiv-2408.11385/SubmanifoldAndTangent.lean`: local `C^∞` hyperboloid submanifold
  parametrization `propParametrization` of dimension `n_v (n - 1)` around any regular point
  (Section 6).
- `Papers/arxiv-2408.11385/TangentSpace.lean`: Fréchet derivatives of `edgeLen`, `totalLen`, and
  `constraintMap`, surjectivity of `DF(β)`, tangent space identification with `range (fderiv σ)`,
  dimension `n_v (n - 1)`, and existence of tangent curves (Sections 6, 6.1).
- `Papers/arxiv-2408.11385/RootPathTangent.lean`: upward root-path tangent construction
  `rootPathTangent`, admissible family `admissibleTangents`, and height-preservation lemma `lemHP`
  (Section 6.1).
- `Papers/arxiv-2408.11385/StationaryPoints.lean`: `IsStationaryPoint`, first-order necessity,
  absence of regular local maxima (`n ≥ 2`), `IsProperlyForked`, `tauH`, root collinearity,
  anti-parallel exclusions, and coplanarity/non-collinearity of incident edges (Section 7).
- `Papers/arxiv-2408.11385/ConvexRelaxation.lean`: convex relaxation `convexRelaxationNLP`,
  Lagrangian `paperLagrangian`, KKT bridge `IsPaperKKT`, convex KKT sufficiency, midpoint
  rigidity, and equivalence of KKT stationarity with `EqKTy` and `EqY` (Section 8).
- `Papers/arxiv-2408.11385/SteinerTrees.lean`: fixed-topology Euclidean Steiner minimizers,
  `2π / 3` angle and unit bisector laws, non-root uniqueness, and 3-leaf coincidence/divergence
  comparison witnesses (Section 10).
- `Papers/arxiv-2408.11385/Optimality.lean`: geometric proof of global optimality for properly
  forked stationary points (`propOptimalConvex`), extension to arbitrary stationary points via
  unique positive multipliers `stationaryX`/`stationaryY`, and stationary-point uniqueness
  (`stationaryPoint_unique`) (Section 9).
- `Papers/arxiv-2408.11385/NoStationaryPoint.lean`: empty-feasible-set, tall-isosceles properly
  forked witness, and short-isosceles singular-minimizer witness lacking any stationary point
  (Section 9).
- `Papers/arxiv-2408.11385/SteinerComparison.lean`: `2π / 3` root-child angle bound, strict cone
  interior `ϑ < ϱ < π / 2`, sharp vertex-local dichotomy, and Section 10 non-properly-forked
  angle counterexample (Section 10).
